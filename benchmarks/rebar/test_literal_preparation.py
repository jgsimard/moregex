"""Validate native build-time preparation, embedded tables, and cache reuse."""
import hashlib
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import manage


class LiteralPreparationTests(unittest.TestCase):
    def test_native_tables_roundtrip_priority_unicode_and_cache(self):
        digest = hashlib.sha256()
        for path in sorted((manage.ROOT / "moregex").glob("*.mojo")):
            digest.update(str(path.relative_to(manage.ROOT)).encode())
            digest.update(path.read_bytes())
        version = manage.output(["pixi", "run", "-e", "dev", "mojo", "--version"])
        with tempfile.TemporaryDirectory(dir=manage.BUILD) as temporary:
            build = Path(temporary)
            with patch.object(manage, "BUILD", build):
                pattern = '(?:ab)|(?:a\x00b)|a|(?:猫犬)|猫|ab|"'
                prepared = manage.prepare_literal_data(pattern, digest.hexdigest(), version)
                self.assertFalse(prepared["cache_hit"])
                self.assertEqual(prepared["choices"], 7)
                with patch.object(manage, "call", side_effect=AssertionError("cached data rebuilt")):
                    cached = manage.prepare_literal_data(pattern, digest.hexdigest(), version)
                self.assertTrue(cached["cache_hit"])
                self.assertEqual(cached["module"], prepared["module"])
                self.assertIsNone(manage.prepare_literal_data("a+|b", digest.hexdigest(), version))
                oversized = "|".join(["a" * 400] * 4098)
                with self.assertRaises(subprocess.CalledProcessError) as error:
                    manage.prepare_literal_data(oversized, digest.hexdigest(), version)
                self.assertIn(b"100 MiB", error.exception.stderr)
                wide = manage.prepare_literal_data("'abcdefghi|appliquéing", digest.hexdigest(), version)
                self.assertGreater(wide["profile"][0], 0)
                self.assertEqual(wide["profile"][1:], [39, 195])
            source = build / "check.mojo"
            source.write_text(
                f"from {prepared['module']} import program\n"
                f"from {wide['module']} import program as wide_program\n"
                "from moregex._trie import _trie_count, _trie_find, _trie_full\n"
                "from std.testing import assert_equal\n"
                "def main() raises:\n"
                "    var data = program()\n"
                "    var text = String(\"::ab 猫犬 a\\x00b\\\"\")\n"
                "    assert_equal(_trie_count[False, 0, 0, 255, True](data, text), 4)\n"
                "    assert_equal(_trie_count[True, 0, 0, 255, True](data, text), 12)\n"
                "    var hit = _trie_find[0, 0, 255, True](data, text, 0)\n"
                "    assert_equal(hit.unsafe_value().span.start, 2)\n"
                "    assert_equal(hit.unsafe_value().span.end, 4)\n"
                "    assert_equal(hit.unsafe_value().pattern, 0)\n"
                "    assert_equal(_trie_full(data, \"ab\"), True)\n"
                "    assert_equal(_trie_full(data, \"abc\"), False)\n"
                f"    assert_equal(_trie_count[True, {wide['profile'][0]}, 39, 195, True](wide_program(), \"'abcdefghi appliquéing\"), 22)\n"
            )
            manage.call(["pixi", "run", "-e", "dev", "mojo", "run", "-Werror",
                         "-I", manage.ROOT, "-I", build / "literal-data", source])


if __name__ == "__main__":
    unittest.main()
