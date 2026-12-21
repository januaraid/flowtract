#!/usr/bin/env python3
"""Generates C for library modules of the Lean toolchain with the toolchain's own compiler (`lean -c`).

    python -I gen_c.py <toolchain dir> <out dir> <jobs> <module or module prefix ending in .*> ...

The toolchain ships the sources of its libraries (src/lean) and native archives, but no C. The C files are written
as <out dir>/<Module.Name>.c; a file that exists is kept. Exit code 1 when a module failed.
"""
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def main(argv):
    tool, out, jobs, names = Path(argv[0]), Path(argv[1]), int(argv[2]), argv[3:]
    src = tool / "src" / "lean"
    lean = tool / "bin" / ("lean.exe" if sys.platform == "win32" else "lean")
    out.mkdir(parents=True, exist_ok=True)
    files = []
    for n in names:
        if n.endswith(".*"):
            files += sorted((src / n[:-2].replace(".", "/")).rglob("*.lean"))
        else:
            files.append(src / (n.replace(".", "/") + ".lean"))

    def one(f):
        rel = f.relative_to(src)
        target = out / (".".join(rel.with_suffix("").parts) + ".c")
        if target.exists():
            return None
        r = subprocess.run([str(lean), "-q", "-R", ".", "-c", str(target), str(rel)], cwd=src, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL)
        return None if r.returncode == 0 else f"{rel}: {(r.stdout + r.stderr)[:400]}"

    with ThreadPoolExecutor(jobs) as pool:
        bad = [x for x in pool.map(one, files) if x]
    print(f"{len(files)} modules, {len(bad)} failed")
    for b in bad:
        print(b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
