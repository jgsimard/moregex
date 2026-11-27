"""Check grouped build selection and cache reuse without invoking the compiler."""

import json
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

import manage


class GroupBuildTests(unittest.TestCase):
    def test_group_cache_filters_invalidation_and_shared_requests(self):
        with tempfile.TemporaryDirectory(dir=manage.ROOT / "build") as directory:
            suite = Path(directory) / "suite"
            definitions = suite / "definitions/curated"
            definitions.mkdir(parents=True)
            build = Path(directory) / "output"
            for source in ("runner.mojo", "dispatch.py"):
                (suite / source).write_text("fixture\n")
            for group, cases in (
                ("01-first", [("exact", "count", False), ("folded", "grep", True)]),
                ("02-second", [("shared", "count", False)]),
            ):
                (definitions / f"{group}.toml").write_text("\n".join(
                    f'[[bench]]\nname = "{name}"\nmodel = "{model}"\n'
                    f'case-insensitive = {str(casei).lower()}\nengines = ["moregex"]\n'
                    for name, model, casei in cases
                ))

            def compile_native(args, **kwargs):
                self.assertEqual(args[:7], ["pixi", "run", "-e", "dev", "mojo", "build", "-O3"])
                Path(args[-1]).write_bytes(b"native fixture")

            def manifest():
                return json.loads((build / "native-manifest.json").read_text())

            with (
                patch.multiple(manage, SUITE=suite, BUILD=build, NATIVE=build / "runner"),
                patch.object(manage, "prepare_suite"),
                patch.object(manage, "tool", return_value=SimpleNamespace(stdout=b"pattern:6:needle\n")),
                patch.object(manage, "output", return_value="Mojo fixture"),
                patch.object(manage, "call", side_effect=compile_native) as compiler,
            ):
                # Building only a later group must make its shared request usable.
                manage.build_moregex({"curated/02-second/shared"})
                self.assertEqual(compiler.call_count, 1)
                exact = next(entry for entry in manifest()["entries"] if entry["model"] == "count")
                self.assertTrue((build / exact["binary"]).is_file())

                manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(compiler.call_count, 2)
                entries = manifest()["entries"]
                self.assertEqual(len(entries), 2)  # Shared requests are deduplicated.
                self.assertEqual(len({entry["binary"] for entry in entries}), 1)
                source = Path(compiler.call_args.args[0][-3]).read_text()
                self.assertEqual(source.count("        run["), 2)

                # A different case filter reuses the complete group's binary.
                manage.build_moregex({"curated/01-first/folded"})
                self.assertEqual(compiler.call_count, 2)
                manage.build_moregex(set())
                self.assertEqual(compiler.call_count, 2)

                version = manifest()["version"]
                (suite / "runner.mojo").write_text("changed fixture\n")
                manage.build_moregex({"curated/01-first/folded"})
                self.assertEqual(compiler.call_count, 3)
                self.assertNotEqual(manifest()["version"], version)


if __name__ == "__main__":
    unittest.main()
