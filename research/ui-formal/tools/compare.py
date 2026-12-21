"""The same events through the three forms of one program: native, generated JavaScript, WebAssembly. Every view is compared
byte for byte with the native one. A finite comparison, not a proof.

    python compare.py <ui-native> <generated .js> <ui.js of the wasm build, or -> <events> <seed> <data file> ...
"""
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
native, gen, wasm, events, seed = sys.argv[1:6]
native = str(Path(native).resolve())
bad = 0


def run(*cmd):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, stdin=subprocess.DEVNULL, timeout=300)
    return p.returncode, p.stdout.replace(b"\r\n", b"\n"), p.stderr.decode("utf-8", "replace").strip()


with tempfile.TemporaryDirectory() as d:
    for data in sys.argv[6:]:
        trace = Path(d) / "trace"
        rc, _, err = run(sys.executable, here / "traces.py", native, data, trace, events, seed)
        if rc:
            sys.exit(err)
        rc, want, _ = run(native, "run", data, trace, "300")
        forms = [("js", ("node", here / "run_core.js", gen))]
        if wasm != "-":
            forms.append(("wasm", ("node", here / "run_node.js", wasm)))
        for name, cmd in forms:
            rc2, got, err = run(*cmd, data, trace, "300")
            same = rc == rc2 == 0 and got == want and len(want) > 0
            bad += not same
            print(f"{Path(data).stem} {name}: {'same' if same else 'DIFFERENT'} ({len(want)} bytes of views); {err}")
sys.exit(1 if bad else 0)
