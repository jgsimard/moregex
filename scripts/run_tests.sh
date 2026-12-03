#!/usr/bin/env bash
# stdext suite builds, supervised by one process-tree RAM budget.
set -euo pipefail
repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if ! command -v stdext-test >/dev/null 2>&1; then
  exec pixi run -e dev bash "$repo_root/scripts/run_tests.sh" "$@"
fi
memory_mb="${MOREGEX_TEST_RSS_MB:-$(python - <<'PYMEM'
import re
from pathlib import Path
available = int(re.search(r"(?m)^MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1])
print(min(8192, max(256, available // 4096)))
PYMEM
)}"
if [[ ! "$memory_mb" =~ ^[1-9][0-9]*$ ]]; then
  printf 'MOREGEX_TEST_RSS_MB must be a positive integer: %s\n' "$memory_mb" >&2
  exit 1
fi
export MOREGEX_TEST_RSS_MB="$memory_mb"
exec python "$repo_root/scripts/run_bounded.py" "$memory_mb" \
  python "$repo_root/scripts/run_tests.py" "$@"
