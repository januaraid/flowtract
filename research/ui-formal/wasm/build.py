"""Build the Lean runtime, the needed modules of Init/Std and the study's program into one WebAssembly module.

    LEAN_TOOLCHAIN=<dir> python -I build.py <emsdk dir> <lean source dir> <Init C dir> <formal ir dir> <study ir dir> <work dir> <out .mjs>

The configuration: one thread (no pthread, so no SharedArrayBuffer and no special HTTP headers), no GMP (Lean's own
number code), no libuv, no OpenSSL, no mimalloc. The runtime sources are taken as they are; what they do not find under
these settings is given by compat.h and shim.cpp. Only modules in the import closure of the entry module are compiled.
Exit 1 if a step fails.
"""
import concurrent.futures as cf, os, re, subprocess, sys, time
from pathlib import Path

emsdk, src, initc, formal, study, work, out = (Path(a).resolve() for a in sys.argv[1:8])
here = Path(__file__).resolve().parent
root = sys.argv[8] if len(sys.argv) > 8 else "UiStudy.Wire"
opt = os.environ.get("OPT", "-O2")
env = dict(os.environ, EM_CONFIG=str(emsdk / ".emscripten"), EMSDK_PYTHON=sys.executable)
bin_ = emsdk / "upstream" / "emscripten"
work.mkdir(parents=True, exist_ok=True)
inc = work / "include" / "lean"
inc.mkdir(parents=True, exist_ok=True)
(inc / "config.h").write_text("#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n")
version = (Path(os.environ["LEAN_TOOLCHAIN"]) / "include" / "lean" / "version.h").read_text()
(inc / "version.h").write_text(re.sub(r'(LEAN_PLATFORM_TARGET) ".*"', r'\1 "wasm32"', version))
(work / "include" / "githash.h").write_text('#pragma once\n#define LEAN_GITHASH "v4.36.0"\n')
flags = [opt, "-Wno-constant-conversion", "-Wno-shift-count-overflow", "-DNDEBUG", "-DLEAN_EMSCRIPTEN", "-fwasm-exceptions", "-sSUPPORT_LONGJMP=wasm",
         f"-I{work / 'include'}", f"-I{src / 'src' / 'include'}", f"-I{src / 'src'}"]
RUNTIME = """debug thread mpz utf8 object apply exception interrupt memory stackinfo hash byteslice platform alloc
sharecommon stack_overflow object_ref mpn mutex""".split()


def run(cmd):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, encoding="utf-8", errors="replace", env=env,
                       stdin=subprocess.DEVNULL)
    return p.returncode, p.stdout + p.stderr


def compile_(job):
    source, obj = job
    if obj.exists() and obj.stat().st_mtime > source.stat().st_mtime:
        return source, 0, ""
    cc = bin_ / ("em++.exe" if source.suffix == ".cpp" else "emcc.exe")
    extra = ["-std=c++20", "-include", here / "compat.h"] if source.suffix == ".cpp" else ["-Wno-unused-parameter"]
    rc, text = run([cc, *flags, *extra, "-c", source, "-o", obj])
    return source, rc, text


def c_of(mod):
    rel = Path(*mod.split(".")).with_suffix(".c")
    for f in (initc / f"{mod}.c", formal / rel, study / rel):
        if f.exists():
            return f
    return None


def closure(entry):
    """The modules the generated initializer of `entry` calls, transitively, dependencies first."""
    done, order, missing = set(), [], []

    def visit(mod):
        if mod in done:
            return
        done.add(mod)
        f = c_of(mod)
        if f is None:
            missing.append(mod)
            return
        head = f.read_text(encoding="utf-8", errors="replace")[:20000]
        m = re.search(r"^// Imports: (.*)$", head, re.M)
        for d in (re.findall(r"[\w.]+", m.group(1)) if m else []):
            if d not in ("public", "meta", "import", "all"):
                visit(d)
        order.append(mod)
    visit(entry)
    return order, missing


order, missing = closure(root)
print(f"{len(order)} modules in the closure of {root}; no C file for {len(missing)}: {missing[:12]}")
if missing:
    sys.exit(1)
objs = work / "obj"
objs.mkdir(exist_ok=True)
jobs = [(src / "src" / "runtime" / f"{n}.cpp", objs / f"rt_{n}.o") for n in RUNTIME]
jobs += [(c_of(m), objs / f"{m}.o") for m in order] + [(here / "shim.cpp", objs / "shim.o"), (here / "glue.c", objs / "glue.o")]
t = time.time()
bad = 0
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", "6"))) as ex:
    for source, rc, text in ex.map(compile_, jobs):
        if rc:
            bad += 1
            print(f"== {source.name} rc {rc}\n{text[:1500]}")
print(f"compiled {len(jobs)} files, {bad} failed, {time.time() - t:.1f} s")
if bad:
    sys.exit(1)
rsp = work / "link.rsp"
rsp.write_text("\n".join(f'"{o.as_posix()}"' for _, o in jobs))
t = time.time()
rc, text = run([bin_ / "em++.exe", *flags, f"@{rsp}", "-o", out, "-sMODULARIZE=1", "-sEXPORT_ES6=0", "-sEXPORT_NAME=LeanUi",
                "-sALLOW_MEMORY_GROWTH=1", "-sINCOMING_MODULE_JS_API=wasmBinary", "-sSTACK_SIZE=8388608", "-sINITIAL_MEMORY=33554432", "-sENVIRONMENT=web,node",
                "-sEXPORTED_FUNCTIONS=_boot,_event,_env,_view,_width,_malloc,_free",
                "-sEXPORTED_RUNTIME_METHODS=stringToNewUTF8,UTF8ToString,wasmMemory", "--no-entry", "-sFILESYSTEM=0"])
print(text[:6000])
print(f"linked rc {rc}, {time.time() - t:.1f} s")
sys.exit(1 if rc else 0)
