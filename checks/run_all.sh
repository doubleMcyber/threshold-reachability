# Run with a POSIX shell. No local interpreter paths are needed.
set -eu
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -I -B - <<'PY'
"""Run each standalone example once. Compare all stdout, including newlines."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys

cases = [(["replay.py"], 0), (["lemmas.py"], 0), (["replay.py", "--wrong-sign"], 1)]
observed = []
for args, status in cases:
    result = subprocess.run([sys.executable, "-I", "-B", *args], stdout=subprocess.PIPE)
    if result.returncode != status:
        sys.stderr.buffer.write(result.stdout)
        sys.exit(f"{args} exited {result.returncode}, expected {status}")
    observed.append(result.stdout)
actual = b"".join(observed)
expected = Path("expected.txt").read_bytes()
if actual != expected:
    print("".join(unified_diff(expected.decode().splitlines(True),
                               actual.decode().splitlines(True),
                               "expected.txt", "actual")), file=sys.stderr)
    sys.exit("Unexpected output")
sys.stdout.buffer.write(actual)
PY
