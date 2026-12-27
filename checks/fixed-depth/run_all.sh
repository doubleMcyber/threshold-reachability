#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -I -B - <<'PY'
"""Run the examples in isolation. Require the expected status and exact output."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys

programs = ["shallow", "mixed", "transversal", "choices", "ports", "record",
            "four_vertices", "decoder", "rates", "comparators"]
controls = [("shallow", "--wrong-sign"), ("decoder", "--trust-word")]
failures = [("mixed", "--mark-adaptive"), ("mixed", "--closed-derivative"),
            ("transversal", "--count-only"), ("choices", "--no-flips"),
            ("record", "--one-cutoff"), ("record", "--tag-uses-u")]

# Keep the assertion witness without including a machine-dependent traceback.
witness = """
import runpy, sys
sys.argv = sys.argv[1:]
try:
    runpy.run_path(sys.argv[0], run_name="__main__")
except AssertionError as exc:
    print("REJECT", sys.argv[1], str(exc))
    raise SystemExit(1)
"""

def execute(args, status):
    p = subprocess.run([sys.executable, "-I", "-B", *args],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode != status or p.stderr:
        sys.stderr.buffer.write(p.stdout + p.stderr)
        raise SystemExit(f"{args[-2:]} exited {p.returncode}, expected {status} with empty stderr")
    return p.stdout

observed = [execute([name + ".py"], 0) for name in programs]
for name, flag in controls:
    observed.append(execute([name + ".py", flag], 1))
for name, flag in failures:
    observed.append(execute(["-c", witness, name + ".py", flag], 1))

actual, expected = b"".join(observed), Path("expected.txt").read_bytes()
if actual != expected:
    diff = unified_diff(expected.decode().splitlines(True), actual.decode().splitlines(True),
                        "expected.txt", "actual")
    sys.exit("".join(diff) or "Unexpected bytes")
sys.stdout.buffer.write(actual)
PY
