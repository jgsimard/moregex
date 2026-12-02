"""Run one process group with a resident-memory budget on Linux."""

import os
from pathlib import Path
import signal
import subprocess
import sys


def resident_bytes(pid):
    """Include descendants such as compiler workers and the linker."""
    pending = [pid]
    seen = set()
    total = 0
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        try:
            process = Path(f"/proc/{current}")
            total += int((process / "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
            # Compilers are spawned by pool threads, whose children are listed
            # separately from the main thread's children on Linux.
            for thread in (process / "task").iterdir():
                try:
                    pending.extend(int(child) for child in (thread / "children").read_text().split())
                except (FileNotFoundError, ProcessLookupError):
                    pass
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total


def stop(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait()


def main():
    limit = int(sys.argv[1]) * 1024 * 1024
    process = subprocess.Popen(sys.argv[2:], start_new_session=True)
    def terminate(signum, frame):
        raise SystemExit(128 + signum)

    signal.signal(signal.SIGTERM, terminate)
    try:
        while process.poll() is None:
            if resident_bytes(process.pid) > limit:
                print(f"Test process exceeded the {sys.argv[1]} MiB RAM limit; stopping it.", file=sys.stderr)
                stop(process)
                return 1
            try:
                process.wait(timeout=0.05)
            except subprocess.TimeoutExpired:
                pass
    except KeyboardInterrupt:
        stop(process)
        return 130
    except BaseException:
        stop(process)
        raise
    return process.returncode if process.returncode >= 0 else 128 - process.returncode


if __name__ == "__main__":
    sys.exit(main())
