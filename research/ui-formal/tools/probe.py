"""The hand-written primitives at the boundaries of their representations: the program of UiStudy/Probe.lean run natively and
as generated JavaScript. A finite comparison, not a proof.

    python probe.py <lean project> <ui-native> <prim.js> <out .js>
"""
import subprocess
import sys
from pathlib import Path

lean, native, prim, out = (Path(a).resolve() for a in sys.argv[1:5])
emit = prim.parent / "EmitJs.lean"


def run(*cmd, **kw):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, stdin=subprocess.DEVNULL, timeout=60, **kw)
    return p.returncode, p.stdout.decode("utf-8", "replace").replace("\r\n", "\n"), p.stderr.decode("utf-8", "replace").strip()


rc, text, err = run("lake", "env", "lean", "--run", emit, "UiStudy.Probe", prim, out, "UiStudy.Probe.run=run", cwd=lean)
print(text.strip(), err)
if rc:
    sys.exit(1)
_, want, _ = run(native, "probe")
try:
    _, got, err = run("node", "-e", "process.stdout.write(new Function(require('fs').readFileSync(process.argv[1], 'utf8') + 'return leanCode')().run('') + '\\n')", out)
except subprocess.TimeoutExpired:
    sys.exit("the generated program does not end: its lines differ")
a, b = want.split("\n"), got.split("\n")
diff = [i for i in range(max(len(a), len(b))) if a[i:i + 1] != b[i:i + 1]]
print(f"{len(a) - 1} lines, {len(diff)} differ" + (f"; first: native {a[diff[0]:diff[0] + 1]}, js {b[diff[0]:diff[0] + 1]} {err[:200]}" if diff else ""))
sys.exit(1 if diff or len(a) < 2 else 0)
