"""Exercise the memory watchdog against real child processes."""

from pathlib import Path
import subprocess
import sys
import unittest


WATCHDOG = Path(__file__).resolve().parents[1] / "scripts/run_bounded.py"


class BoundedTests(unittest.TestCase):
    def run_bounded(self, code, limit=128):
        return subprocess.run(
            [sys.executable, str(WATCHDOG), str(limit), sys.executable, "-c", code],
            capture_output=True, text=True, timeout=5,
        )

    def test_preserves_exit_status(self):
        result = self.run_bounded("import sys; sys.exit(7)")
        self.assertEqual(result.returncode, 7, result.stderr)

    def test_preserves_signal_status(self):
        result = self.run_bounded("import os, signal; os.kill(os.getpid(), signal.SIGTERM)")
        self.assertEqual(result.returncode, 143, result.stderr)

    def test_stops_excessive_resident_memory(self):
        result = self.run_bounded("import time; data = bytearray(64 * 1024 * 1024); time.sleep(3)", 32)
        self.assertEqual(result.returncode, 1)
        self.assertIn("exceeded the 32 MiB RAM limit", result.stderr)

    def test_counts_descendant_memory(self):
        result = self.run_bounded(
            "import subprocess, sys, time; "
            "subprocess.Popen([sys.executable, '-c', "
            "'import time; data = bytearray(64 * 1024 * 1024); time.sleep(3)']); "
            "time.sleep(3)", 48,
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("exceeded the 48 MiB RAM limit", result.stderr)


if __name__ == "__main__":
    unittest.main()
