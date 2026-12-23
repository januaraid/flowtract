"""Compile the viewer of the catalog (Lean definitions) into one WebAssembly module.

    python3 viewer/build.py --lean <toolchain dir> --lean-src <source of lean4 at the same tag> --wasi-sdk <dir>
        --ir <dir of C files, by module path> [--ir ...] --root <module> --work <dir> --out <file.wasm> [--jobs n] [--opt -O2]

Steps: the C that Lean's own compiler makes of every module in the import closure of the root (the modules of the
toolchain are compiled to C here, those of the project come from `--ir`); that C, the parts of Lean's runtime a pure
program needs (its sources unchanged) and `shim.cpp` with the clang of wasi-sdk; one link. The module is made for one
thread, without GMP, libuv and OpenSSL, and imports nothing: it reaches no clock, no file and no network. Exceptions of
the runtime (out of memory, internal errors) end the program. Only the Python standard library is used.
"""
import argparse, concurrent.futures as cf, hashlib, os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXE = ".exe" if sys.platform == "win32" else ""
RUNTIME = """thread mpz utf8 object apply exception interrupt hash byteslice platform alloc sharecommon object_ref mpn
mutex""".split()


def run(cmd, cwd=None):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.decode("utf-8", "replace")


def main():
    ap = argparse.ArgumentParser()
    for a in ("lean", "lean-src", "wasi-sdk", "work", "out"):
        ap.add_argument("--" + a, type=Path, required=True)
    ap.add_argument("--ir", type=Path, action="append", default=[])
    ap.add_argument("--root", required=True)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    ap.add_argument("--opt", default="-O2")
    ap.add_argument("--names", action="store_true", help="keep the names of functions, to read a stack trace")
    ap.add_argument("--define", action="append", default=[], help="a macro of shim.cpp")
    a = ap.parse_args()
    work, sdk, lsrc = a.work.resolve(), a.wasi_sdk.resolve(), a.lean_src.resolve() / "src"
    lean, tsrc = a.lean.resolve(), a.lean.resolve() / "src" / "lean"
    pool = cf.ThreadPoolExecutor(a.jobs)

    # the runtime sources must be those of the toolchain that made the C
    version = (lean / "include" / "lean" / "version.h").read_text()
    commit = re.search(r"commit ([0-9a-f]{40})", run([lean / "bin" / ("lean" + EXE), "--version"])[1]).group(1)
    head = run(["git", "-C", a.lean_src, "rev-parse", "HEAD"])[1].strip()
    if head != commit:
        sys.exit(f"the source of Lean is {head}, the toolchain is {commit}")
    libc, objs, inc = work / f"c-{commit[:12]}", work / "obj", work / "include" / "lean"
    for d in (libc, objs, inc):
        d.mkdir(parents=True, exist_ok=True)

    # the C of the closure, one layer of imports after the other
    t, c_of, layer = time.time(), {}, [a.root]

    def c_file(m):
        for d in a.ir:
            f = d / Path(*m.split(".")).with_suffix(".c")
            if f.exists():
                return f, None
        rel, f = Path(*m.split(".")).with_suffix(".lean"), libc / (m + ".c")
        if not (tsrc / rel).exists():
            return None, f"no C and no source for {m}"
        if not f.exists():
            rc, text = run([lean / "bin" / ("lean" + EXE), "-q", "-R", ".", "-c", f, rel], cwd=tsrc)
            if rc:
                f.unlink(missing_ok=True)
                return None, f"{m}: {text[:500]}"
        return f, None

    while layer:
        nxt = []
        for m, (f, err) in zip(layer, pool.map(c_file, layer)):
            if err:
                sys.exit(err)
            c_of[m] = f
            text = f.read_text(encoding="utf-8")
            imports = re.search(r"^// Imports: (.*)$", text[:200000], re.M)
            nxt += [d for d in re.findall(r"[^\s]+", imports.group(1) if imports else "") if d not in ("public", "meta", "import", "all")]
        layer = sorted(set(nxt) - set(c_of))
    print(f"{len(c_of)} modules in the import closure of {a.root}: C in {time.time() - t:.0f} s", flush=True)

    (inc / "config.h").write_text("#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n")
    (inc / "version.h").write_text(re.sub(r'(LEAN_PLATFORM_TARGET) ".*"', r'\1 "wasm32"', version))
    (work / "include" / "githash.h").write_text(f'#pragma once\n#define LEAN_GITHASH "{commit}"\n')
    # no path of the machine in the module
    maps = [f"-ffile-prefix-map={p}=/{n}" for p, n in ((work, "work"), (lsrc, "lean"), (sdk, "sdk"), (HERE, "viewer"))]
    flags = ["--target=wasm32-wasip1", a.opt, "-DNDEBUG", "-DLEAN_EMSCRIPTEN", "-ffunction-sections", "-fdata-sections", "-w", *maps,
             f"-I{HERE / 'include'}", f"-I{work / 'include'}", f"-I{lsrc / 'include'}", f"-I{lsrc}"]
    init = re.findall(r"^LEAN_EXPORT lean_object\* (initialize_\w+)\(uint8_t", c_of[a.root].read_text(encoding="utf-8"), re.M)[0]
    cxx = [*(f"-D{d}" for d in a.define), f"-DROOT_INITIALIZE={init}", "-std=c++20", "-fignore-exceptions", "-include", HERE / "compat.h"]
    jobs = [(lsrc / "runtime" / f"{n}.cpp", objs / f"rt_{n}.o") for n in RUNTIME] + [(HERE / "shim.cpp", objs / "shim.o")]
    jobs += [(c_of[m], objs / f"{m}.o") for m in sorted(c_of)]
    stamp = hashlib.sha256(repr([(sdk / "VERSION").read_text(), commit, *map(str, flags)]).encode()).hexdigest()

    def compile_(job):
        source, obj = job
        key = obj.with_suffix(".key")
        k = stamp + hashlib.sha256(source.read_bytes()).hexdigest()
        if source.suffix != ".cpp" and obj.exists() and key.exists() and key.read_text() == k:
            return source, 0, ""
        cpp = source.suffix == ".cpp"
        rc, text = run([sdk / "bin" / (("clang++" if cpp else "clang") + EXE), *flags, *(cxx if cpp else []), "-c", source, "-o", obj])
        if not rc:
            key.write_text(k)
        return source, rc, text

    t = time.time()
    bad = [(s, x) for s, rc, x in pool.map(compile_, jobs) if rc]
    for s, x in bad[:5]:
        print(f"== {s}\n{x[:3000]}")
    if bad:
        sys.exit(f"{len(bad)} of {len(jobs)} files did not compile")
    print(f"{len(jobs)} files compiled in {time.time() - t:.0f} s", flush=True)
    rsp = work / "link.rsp"
    rsp.write_text("\n".join(f'"{o.as_posix()}"' for _, o in jobs))
    t = time.time()
    rc, text = run([sdk / "bin" / ("clang++" + EXE), "--target=wasm32-wasip1", a.opt, "-fno-exceptions", "-mexec-model=reactor", f"@{rsp}", "-o", a.out,
                    "-Wl,--gc-sections", *([] if a.names else ["-Wl,--strip-all"]), "-Wl,-z,stack-size=4194304", "-Wl,--stack-first",
                    "-Wl,--fatal-warnings"])
    if rc:
        sys.exit(text[:6000])
    data = a.out.read_bytes()
    # which C of the project went in: `check_viewer_module.py identity --write` pins the module only if it is that of
    # the present source; the first line names the module itself, so that the list of another module does not count for it
    own = {m: f for m, f in c_of.items() if any(f.is_relative_to(d) for d in a.ir)}
    a.out.with_suffix(".c.txt").write_text(f"{hashlib.sha256(data).hexdigest()}  {a.out.name}\n" + "".join(f"{hashlib.sha256(own[m].read_bytes()).hexdigest()}  {m}\n" for m in sorted(own)), encoding="utf-8", newline="\n")
    print(f"linked in {time.time() - t:.0f} s: {len(data)} bytes, sha256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
