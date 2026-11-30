"""Check grouped build selection and cache reuse without invoking the compiler."""

import json
from pathlib import Path
import subprocess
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
            native_commands = []
            package_commands = []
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
                if args[5] == "precompile":
                    package_commands.append(args)
                    self.assertEqual(Path(args[-1]).name, "moregex.mojoc")
                    Path(args[-1]).write_bytes(b"package fixture")
                    return
                native_commands.append(args)
                self.assertEqual(args[:7], ["pixi", "run", "-e", "dev", "mojo", "build", "-O3"])
                package_directory = Path(args[args.index("-I") + 1])
                self.assertTrue((package_directory / "moregex.mojoc").is_file())
                Path(args[-1]).write_bytes(b"native fixture")
                if "--timing-file" in args:
                    Path(args[args.index("--timing-file") + 1]).write_text('{"mlir": []}')

            def manifest():
                return json.loads((build / "native-manifest.json").read_text())

            with (
                patch.multiple(manage, SUITE=suite, BUILD=build, NATIVE=build / "runner"),
                patch.object(manage, "prepare_suite"),
                patch.object(manage, "tool", return_value=SimpleNamespace(stdout=b"pattern:6:needle\n")) as materialize,
                patch.object(manage, "output", return_value="Mojo fixture"),
                patch.object(manage, "call", side_effect=compile_native) as compiler,
            ):
                # Building only a later group must make its shared request usable.
                pattern_cache = {}
                manage.build_moregex({"curated/02-second/shared"}, pattern_cache=pattern_cache)
                self.assertEqual(materialize.call_count, 3)
                self.assertEqual(len(native_commands), 1)
                self.assertEqual(len(package_commands), 1)
                self.assertFalse(manifest()["builds"][0]["cache_hit"])
                self.assertGreaterEqual(manifest()["builds"][0]["seconds"], 0)
                exact = next(entry for entry in manifest()["entries"] if entry["model"] == "count")
                self.assertTrue((build / exact["binary"]).is_file())

                manage.build_moregex({"curated/01-first/exact"}, pattern_cache=pattern_cache)
                self.assertEqual(materialize.call_count, 3)
                self.assertEqual(len(native_commands), 2)
                self.assertEqual(len(package_commands), 1)
                entries = manifest()["entries"]
                self.assertEqual(len(entries), 2)  # Shared requests are deduplicated.
                self.assertEqual(len({entry["binary"] for entry in entries}), 1)
                source = Path(compiler.call_args.args[0][-3]).read_text()
                self.assertEqual(source.count("        run["), 2)

                # A different case filter reuses the complete group's binary.
                manage.build_moregex({"curated/01-first/folded"})
                self.assertEqual(len(native_commands), 2)
                self.assertTrue(manifest()["builds"][0]["cache_hit"])
                manage.build_moregex(set())
                self.assertEqual(len(native_commands), 2)

                # Python dispatch changes refresh provenance without rebuilding
                # identical Mojo programs.
                version = manifest()["version"]
                (suite / "dispatch.py").write_text("changed dispatch\n")
                manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(len(native_commands), 2)
                self.assertNotEqual(manifest()["version"], version)

                version = manifest()["version"]
                (suite / "runner.mojo").write_text("changed fixture\n")
                manage.build_moregex({"curated/01-first/folded"})
                self.assertEqual(len(native_commands), 3)
                self.assertEqual(len(package_commands), 1)
                self.assertNotEqual(manifest()["version"], version)

                # Changes to generated Mojo still invalidate the native cache.
                with patch.dict(manage.MODELS, {"count": 99}):
                    manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(len(native_commands), 4)
                manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(len(native_commands), 4)

                with patch.dict(manage.os.environ, {"MOREGEX_BUILD_PROFILE": "1"}):
                    (suite / "runner.mojo").write_text("profile fixture\n")
                    manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(len(native_commands), 5)
                self.assertEqual(len(package_commands), 1)
                self.assertIn("--elaboration-stats", compiler.call_args.args[0])
                self.assertTrue((build / manifest()["builds"][0]["profile"]).is_file())

                # An already built native group needs no package rebuild.
                package = next((build / "packages").glob("*/moregex.mojoc"))
                package.unlink()
                manage.build_moregex({"curated/01-first/exact"})
                self.assertEqual(len(native_commands), 5)
                self.assertEqual(len(package_commands), 1)

    def test_package_cache_identity_and_failed_publication(self):
        with tempfile.TemporaryDirectory(dir=manage.ROOT / "build") as directory:
            def compile_package(args, **kwargs):
                Path(args[-1]).write_bytes(b"package fixture")

            with (
                patch.object(manage, "BUILD", Path(directory)),
                patch.object(manage, "call", side_effect=compile_package) as compiler,
            ):
                first = manage.precompile_moregex("source-a", "compiler-a")
                self.assertEqual(manage.precompile_moregex("source-a", "compiler-a"), first)
                self.assertEqual(compiler.call_count, 1)
                changed_source = manage.precompile_moregex("source-b", "compiler-a")
                changed_compiler = manage.precompile_moregex("source-a", "compiler-b")
                self.assertEqual(compiler.call_count, 3)
                self.assertEqual(len({first, changed_source, changed_compiler}), 3)

                def fail(args, **kwargs):
                    Path(args[-1]).write_bytes(b"incomplete")
                    raise subprocess.CalledProcessError(1, args)

                compiler.side_effect = fail
                with self.assertRaises(subprocess.CalledProcessError):
                    manage.precompile_moregex("failed", "compiler-a")
                self.assertEqual(len(list(Path(directory).rglob("moregex.mojoc"))), 3)
                compiler.side_effect = compile_package
                retried = manage.precompile_moregex("failed", "compiler-a")
                self.assertEqual(retried.read_bytes(), b"package fixture")


if __name__ == "__main__":
    unittest.main()
