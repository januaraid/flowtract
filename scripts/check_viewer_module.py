"""Check of the WebAssembly module of the catalog page against the Lean definitions it is made from.

    python scripts/check_viewer_module.py identity [<module built from this source>]
    python scripts/check_viewer_module.py inputs
    python scripts/check_viewer_module.py replay <page.html> <flowtract-viewer executable> [--browser <path>] [--steps n] [--projects a,b]

identity: the module in the repository (crates/flowtract-core/assets/viewer.wasm) has the SHA-256 that viewer/module.sha256
   pins, and so has the module just built from this source, if one is given. viewer/module.sha256 also pins the inputs of the
   build (formal/Flowtract, the build files, the toolchain) and the notices of what is linked into it: a change of one without a new module fails here, on every
   system and without a WebAssembly toolchain. `identity --write <built module>` puts a built module into the repository and
   writes the pins. It builds the Lean definitions first and refuses a module that was made from other C than theirs: the C that
   lies in the build directory may be that of an earlier or a tried state of the source. The list of that C (`.c.txt` beside
   the module, written by viewer/build.py) begins with the SHA-256 of the module it was written with.
inputs: prints the identity of those inputs, the key of the cache in the workflow.
replay: what no proof covers between the definitions and the screen, in one run of a browser:
   replayed  every answer the module gave in the browser has the bytes the same definitions give in Lean's native code
             (formal/ViewerMain.lean) for the same messages: the compilation to WebAssembly and its engine;
   pages     after every operation the page the browser holds — elements, attributes, texts — is the page the definitions
             make: the program that applies the changes (shell.js);
   wired     every event reached the module as what it was, with the way to its element: the program that forwards events;
   inert     no element or attribute that runs or loads something, no address outside the page, also with a catalog whose
             texts contain markup.
A finite check of one browser engine with operations chosen by a fixed sequence of numbers, no proof. Standard library only.
"""
import base64
import gzip
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import check_sections as sections  # noqa: E402
import check_viewer as V  # noqa: E402

MODULE = REPO / "crates" / "flowtract-core" / "assets" / "viewer.wasm"
PIN = REPO / "viewer" / "module.sha256"
SEEN = {}
MARKUP = ' <img src=x onerror="window.HARM=1"><script>window.HARM=1</script> " onclick="window.HARM=1" x="'


def inputs():
    """The identity of what the module is built from; line ends do not count, a checkout may change them."""
    lean = REPO / "formal"
    todo, seen = ["Flowtract.Viewer.Entry"], {}
    while todo:
        m = todo.pop()
        f = lean / (m.replace(".", "/") + ".lean")
        if m in seen or not f.is_file():
            continue
        text = f.read_bytes().replace(b"\r\n", b"\n")
        seen[m] = f
        todo += re.findall(r"^(?:public )?(?:meta )?import (?:all )?(Flowtract[\w.]*)", text.decode("utf-8"), re.M)
    name = lambda f: f.relative_to(REPO).as_posix()  # paths themselves are ordered without regard to case on Windows only
    files = sorted(seen.values(), key=name) + [lean / "lean-toolchain"] + sorted((p for p in (REPO / "viewer").rglob("*") if p.is_file() and p != PIN and "__pycache__" not in p.parts), key=name)
    h = hashlib.sha256()
    for f in files:
        h.update(name(f).encode() + b"\0" + hashlib.sha256(f.read_bytes().replace(b"\r\n", b"\n")).digest())
    return h.hexdigest(), len(files)


def identity(args):
    write = "--write" in args
    args = [a for a in args if a != "--write"]
    sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
    now, n = inputs()
    if write:
        if len(args) != 1:
            sys.exit("check_viewer_module.py: identity --write <built module>")
        subprocess.run(["lake", "build", "Flowtract.Viewer.Entry"], cwd=REPO / "formal", check=True, stdout=subprocess.DEVNULL)
        used = [x.split("  ") for x in Path(args[0]).with_suffix(".c.txt").read_text(encoding="utf-8").splitlines()]
        if used[:1] != [[sha(args[0]), Path(args[0]).name]]:
            sys.exit("check_viewer_module.py: the list of C beside the module is not the one written with it")
        used = used[1:]
        ir = REPO / "formal" / ".lake" / "build" / "ir"
        stale = [m for v, m in used if sha(ir / (m.replace(".", "/") + ".c")) != v]
        if stale or not used:
            sys.exit(f"check_viewer_module.py: the module was not made from the present source, {len(stale)} of {len(used)} files of C differ: {', '.join(stale[:5])}")
        MODULE.write_bytes(Path(args[0]).read_bytes())
        PIN.write_text(f"{sha(MODULE)}  viewer.wasm\n{now}  inputs\n", encoding="utf-8", newline="\n")
    pins = {name: v for v, name in (x.split() for x in PIN.read_text(encoding="utf-8").split("\n") if x)}
    V.check(sha(MODULE) == pins["viewer.wasm"], f"the module of the repository is not the pinned one: {sha(MODULE)}")
    V.check(now == pins["inputs"], f"the {n} inputs of the module changed since it was built: {now}")
    for built in args:
        V.check(sha(built) == pins["viewer.wasm"], f"the module built from this source is not the pinned one: {sha(built)}")
    print(f"identity: module {pins['viewer.wasm'][:16]}, {n} inputs, {len(args)} built module(s) compared")


def parts(html):
    return {p: b for p, b in re.findall(r'<script type="application/gzip" data-part="([^"]*)">([A-Za-z0-9+/=]*)</script>', html)}


def poisoned(html, project):
    """The page with markup in every title of one project."""
    path = next((p for p in parts(html) if p.endswith("/catalog.json") and p.split("/")[-2] == project), None)
    if not V.check(path is not None, f"the catalog of {project} is embedded"):
        return html
    old = parts(html)[path]
    cat = json.loads(gzip.decompress(base64.b64decode(old)))

    def walk(x):
        if isinstance(x, dict):
            return {k: v + MARKUP if k == "title" and isinstance(v, str) else walk(v) for k, v in x.items()}
        return [walk(v) for v in x] if isinstance(x, list) else x
    new = base64.b64encode(gzip.compress(json.dumps(walk(cat), ensure_ascii=False).encode("utf-8"), mtime=0)).decode()
    return html.replace(old, new)


def replay(args):
    opt = lambda k, d: args[args.index(k) + 1] if k in args else d
    page, native, exe, steps = Path(args[0]), Path(args[1]).resolve(), V.browser(opt("--browser", None)), int(opt("--steps", "150"))
    if not V.check(exe is not None, "a browser was found"):
        return
    html = page.read_text(encoding="utf-8")
    ids = [p.split("/")[-2] for p in parts(html) if p.endswith("/catalog.json")]
    small = sorted(ids, key=lambda i: sum(len(b) for p, b in parts(html).items() if i in p.split("/")))
    only = opt("--projects", None)
    only = only.split(",") if only else small[:3] + small[-1:]
    html = poisoned(html, only[0])
    embedded = parts(html)
    code = f"var ONLY = {json.dumps(only)}, STEPS = {steps}, HOSTILE = true;\n" + (HERE / "viewer_replay.js").read_text(encoding="utf-8")
    digest = base64.b64encode(hashlib.sha256(code.encode("utf-8")).digest()).decode()
    if not V.check(html.count("script-src ") == 1 and html.count("<script>") == 1, "the policy and the shell are found once"):
        return
    html = html.replace("<script>", "<script>" + code + "</script><script>").replace("script-src ", f"script-src 'sha256-{digest}' ")
    for size in (1280, 600):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / "page.html").write_text(html, encoding="utf-8", newline="")
            res = V.selfcheck(tmp / "page.html", exe, "#/", f"--window-size={size},900", found="replay")
            if not res:
                continue
            log, given = res["log"], {}
            with open(tmp / "messages", "w", encoding="utf-8", newline="\n") as f:
                for x in log:
                    m, name = json.loads(x["m"]), None
                    if m["e"] == "part":
                        name = given.setdefault(m["path"], str(len(given)))
                    f.write(json.dumps([x["m"], name, bool(x.get("d"))], ensure_ascii=False) + "\n")
            for path, name in given.items():
                (tmp / name).write_bytes(gzip.decompress(base64.b64decode(embedded[path])))
            p = subprocess.run([str(native), str(tmp / "messages"), str(tmp)], stdout=subprocess.PIPE, timeout=3600)
        V.check(p.returncode == 0, f"the native program ended with {p.returncode}")
        lines, i, bad, pages, wrong = p.stdout.split(b"\n"), 0, [], 0, []
        same = lambda line, want: [len(line), zlib.crc32(line)] == want
        for n, x in enumerate(log):
            if not (i < len(lines) and same(lines[i], x["a"])):
                bad.append(n)
            i += 1
            if x.get("d"):
                pages += 1
                if not (i < len(lines) and same(lines[i], x["d"])):
                    wrong.append(n)
                i += 1
        V.check(len(log) > steps and not bad, f"window {size}: {len(bad)} of {len(log)} answers differ from the native ones, the first to {log[bad[0]]['m'][:200] if bad else ''}")
        V.check(pages > steps and not wrong, f"window {size}: {len(wrong)} of {pages} pages in the browser are not the page of the definitions, the first after {log[wrong[0]]['m'][:200] if wrong else ''}")
        V.check(not res["mismatches"], f"window {size}: " + "; ".join(res["mismatches"][:6]))
        V.check(all(res["kinds"].get(k) for k in ("click", "key", "look", "away", "press", "move", "release")), f"every kind of event was made: {res['kinds']}")
        for k, n in (("replayed", len(log)), ("pages", pages), ("wired", res["seen"]["wired"]), ("inert", res["seen"]["inert"])):
            SEEN[k] = SEEN.get(k, 0) + n
        print(f"replay: window {size} px, {', '.join(only)}: replayed {len(log)} answers ({len(bad)} differ), pages {pages} ({len(wrong)} differ), "
              f"wired {res['seen']['wired']} events, inert {res['seen']['inert']} elements; {len(res['mismatches'])} failed")


def main(argv):
    if argv[:1] == ["identity"]:
        identity(argv[1:])
    elif argv[:1] == ["inputs"]:
        print(inputs()[0])
        return 0
    elif argv[:1] == ["replay"] and len(argv) >= 3:
        replay(argv[1:])
    else:
        print(__doc__)
        return 2
    return 1 if V.FAILS else 0


if __name__ == "__main__":
    if sys.argv[1:] == ["inputs"]:  # prints the identity of the inputs and nothing else
        sys.exit(main(sys.argv[1:]))
    sys.exit(sections.recorded(lambda: main(sys.argv[1:]), failures=lambda: V.FAILS))
