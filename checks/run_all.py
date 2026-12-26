"""Run all checks:  python checks/run_all.py   (about 20 seconds, standard library only)."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROGRAMS = ["upper_bound.py", "canonical.py", "array.py", "far_weight.py"]

if not __debug__:
    sys.exit("The checks are assertions. Run Python without -O.")
running = [(name, subprocess.Popen([sys.executable, "-B", str(HERE / name)], text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
           for name in PROGRAMS]
failed = 0
for name, process in running:
    output, _ = process.communicate()
    failed += process.returncode != 0
    print(f"== {name}: {'passed' if process.returncode == 0 else 'FAILED'}\n{output}")
print("All checks passed." if not failed else f"{failed} program(s) failed.")
sys.exit(failed != 0)
