#!/usr/bin/env python3
"""Which checks a change needs, running them, and whether a stage of the development is over.

    python scripts/checks.py plan   --stage work|push|pushed|phase|release [--base COMMIT]
    python scripts/checks.py run    --stage S [--base COMMIT] [--only ID,ID] [--again]
    python scripts/checks.py status --stage S [--base COMMIT]     exit 0 only when nothing is open
    python scripts/checks.py record ID [--part i/n] [--more=ARGS] one check, run by a workflow
    python scripts/checks.py build                                the programs the checks start
    python scripts/checks.py import RUN                           the records of a run on GitHub
    python scripts/checks.py self                                 the table against the files

The table, the selection and the end of a stage are Lean (principles/Principles/Checks, run as
`checks`); this script observes and carries out. `push` is what has to be over before `main` is
published, `pushed` what GitHub does afterwards, `phase` the end of a phase.

A record names the content the check ran on: the identities git gives the files the check depends on
(its own script, the toolchain files and its line of the table among them), as they are in the
working directory. It is written only if that content is the same after the run. It says nothing
about another content, and nothing here reuses a result inside the product's `verify`.
Trusted: that the table names what a check depends on, that a built program belongs to the sources
(lake and cargo decide; `run` builds first), and the computer the check ran on. Line ends that git
converts are not part of an identity. A run that was interrupted leaves no record.
Records and logs: out/checks/ (not in git). Exit: 0; 1 something is open or failed; 2 wrong use.
"""
import argparse
import contextlib
import hashlib
import io
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "out/checks"
EXE = ".exe" if os.name == "nt" else ""
SYSTEM = {"Windows": "Windows x86_64", "Linux": "Linux x86_64", "Darwin": "macOS arm64"}.get(platform.system(), "")
# formal modules whose imports are not followed, with the reason in the table (Principles.Checks.parts)
HASHES_ONLY = {"Generator.Formal"}


def git(*args):
    r = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True)
    if r.returncode:
        sys.exit(f"git {' '.join(args)}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout.decode("utf-8")


def lean(mode, doc=None):
    exe = ROOT / f"principles/.lake/build/bin/checks{EXE}"
    r = subprocess.run([str(exe), mode], input=None if doc is None else json.dumps(doc, ensure_ascii=False).encode(), stdout=subprocess.PIPE)
    if r.returncode:
        sys.exit(f"checks {mode} ended with {r.returncode}")
    return json.loads(r.stdout)


def tree():
    """{path: identity of its content} of the working directory, untracked files included."""
    if Path(git("rev-parse", "--show-toplevel").strip()).resolve() != ROOT:
        sys.exit(f"git does not work on {ROOT}")
    ids = {}
    for line in git("ls-files", "-s", "-z").split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            ids[path] = meta.split()[1]
    touched = [p for p in git("ls-files", "-m", "-o", "--exclude-standard", "-z").split("\0") if p and not p.startswith(".claude/")]
    for p in touched:
        ids.pop(p, None)
    there = [p for p in touched if (ROOT / p).is_file()]
    if there:
        r = subprocess.run(["git", "-C", str(ROOT), "hash-object", "--stdin-paths"], input="\n".join(there).encode(), capture_output=True, check=True)
        ids.update(zip(there, r.stdout.decode().split()))
    return ids


def modules(paths):
    """{module of formal/: (path, the modules of formal/ it imports)}"""
    mods = {p[len("formal/"):-len(".lean")].replace("/", "."): p for p in paths if p.startswith("formal/") and p.endswith(".lean")}
    out = {}
    for m, p in mods.items():
        text = (ROOT / p).read_text(encoding="utf-8")
        out[m] = (p, [x for x in re.findall(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([\w.«»]+)", text, re.M) if x in mods])
    return out


def closure(mods, roots):
    seen, todo = set(), list(roots)
    while todo:
        m = todo.pop()
        if m not in mods:
            sys.exit(f"the table names the module {m}, which does not exist")
        if m not in seen:
            seen.add(m)
            todo += [] if m in HASHES_ONLY else mods[m][1]
    return sorted(mods[m][0] for m in seen)


class State:
    def __init__(self):
        self.table = lean("table")
        self.checks = {c["id"]: c for c in self.table["checks"]}
        self.ids = tree()
        mods = modules(self.ids)
        self.found = {p["id"]: closure(mods, p["roots"]) for p in self.table["parts"] if p["roots"]}
        first = self.ask("work", [], {}, [])
        self.files, self.unplaced = first["files"], first["unplaced"]

    def ask(self, stage, changed, subjects, records, paths=None):
        return lean("judge", {"found": self.found, "paths": sorted(self.ids) if paths is None else paths, "stage": stage,
                              "changed": changed, "subjects": subjects, "records": records})

    def subject(self, check):
        h = hashlib.sha256(json.dumps(self.checks[check], sort_keys=True, ensure_ascii=False).encode())
        # a file of no part: its effect is not known, so it belongs to every check
        for p in sorted({*self.files[check], *self.unplaced}):
            h.update(f"\n{self.ids[p]} {p}".encode())
        return h.hexdigest()

    def judge(self, stage, base):
        changed = [p for p in git("diff", "--name-only", "--no-renames", "-z", base).split("\0") if p]
        changed += [p for p in git("ls-files", "-o", "--exclude-standard", "-z").split("\0") if p and not p.startswith(".claude/")]
        return changed, self.ask(stage, changed, {c: self.subject(c) for c in self.checks}, records(), [])


def records():
    """All records in the order the runs ended; parts of one run are one record when all are there."""
    out, parts = [], {}
    for f in (OUT / "records").glob("*.json"):
        r = json.loads(f.read_text(encoding="utf-8"))
        if r.get("part"):
            parts.setdefault((r["check"], r["system"], r["subject"], r["run"]), []).append(r)
        else:
            out.append(r)
    for rs in parts.values():
        # a part that was run again in the same run on GitHub takes the place of its earlier attempt
        rs = list({r["part"]: r for r in sorted(rs, key=lambda r: r["ended"])}.values())
        n = int(rs[0]["part"].split("/")[1])
        whole = sorted(r["part"] for r in rs) == sorted(f"{i}/{n}" for i in range(1, n + 1))
        out.append({**rs[0], "exit": max(r["exit"] for r in rs), "items": sum(r["items"] for r in rs),
                    "complete": whole and all(r["complete"] for r in rs), "ended": max(r["ended"] for r in rs)})
    return sorted(out, key=lambda r: r["ended"])


def carry_out(st, check, command, part=None, more="", shown=True):
    """Runs the commands and writes the record; True when all passed. The end is looked for in the last one."""
    c = st.checks[check]
    # a complete run of a check is also one of the checks that are a part of it
    all_ = [check] + [x for x, d in st.checks.items() if d["within"] == check]
    subjects = {x: st.subject(x) for x in all_}
    start = time.time()
    lines, code = [], 0
    for one in command:  # the next one only when the one before ended well
        p = subprocess.Popen(one, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        first = len(lines)
        for raw in p.stdout:
            lines.append(raw.decode("utf-8", "replace").replace("\r\n", "\n"))
            if shown:
                sys.stdout.write(lines[-1])
                sys.stdout.flush()
        code = p.wait()
        if code:
            break
    text = "".join(lines)
    after = State()
    if any(after.subject(x) != s for x, s in subjects.items()):
        print(f"{check}: the content changed while the check ran; no record is written")
        return False
    end = time.time()
    r = {"check": check, "system": SYSTEM, "subject": subjects[check], "exit": abs(code), "items": sum(map(int, re.findall(c["counted"], text))),
         "complete": bool(re.search(c["ended"], "".join(lines[first:]))) and one is command[-1], "part": part, "seconds": round(end - start), "ended": end,
         "commit": git("rev-parse", "HEAD").strip(), "run": os.environ.get("GITHUB_RUN_ID", "") if part else "",
         "more": more, "python": platform.python_version(), "release": platform.release()}
    for d in ("records", "logs"):
        (OUT / d).mkdir(parents=True, exist_ok=True)
    for x in all_:
        name = f"{x}{'-' + part.replace('/', 'of') if part else ''}-{SYSTEM.split()[0]}-{int(end * 1000)}"
        (OUT / "logs" / f"{name}.txt").write_text(text, encoding="utf-8", newline="\n")
        tmp = OUT / "records" / f"{name}.tmp"
        tmp.write_text(json.dumps({**r, "check": x, "subject": subjects[x]}, indent=1), encoding="utf-8", newline="\n")
        tmp.replace(tmp.with_suffix(".json"))
    good = r["exit"] == 0 and r["complete"] and r["items"] >= (1 if part else c["least"])
    print(f"{check}: {'passed' if good else 'NOT PASSED'}: exit {code}, {r['items']} items (at least {c['least']}), "
          f"{'reached its end' if r['complete'] else 'did not reach its end'}, {r['seconds']} s")
    return good


def expand(command):
    b = "formal/.lake/build/bin/flowtract-"
    names = {"py": sys.executable, "heavy": os.environ.get("CHECK_JOBS_HEAVY", "3"), "light": os.environ.get("CHECK_JOBS_LIGHT", "4"), "bundle": os.environ.get("FLOWTRACT_ANALYZER_BUNDLE", "analyzer/out"), "cli": f"target/release/flowtract{EXE}", "dev": f"target/release/flowtract-dev{EXE}",
             **{k: f"{b}{k}{EXE}" for k in ("read", "translate", "verify", "model", "viewer")}}
    out = []
    for one in command.split("&&"):
        words = [w.format(**names) for w in shlex.split(one)]
        if words[0] == "bash" and os.name == "nt":  # not the bash of WSL, which Windows may find first
            words[0] = str(Path(git("--exec-path").strip()).parents[2] / "bin/bash.exe")
        out.append([sys.executable if w == "python" else w for w in words])
    return out


def table_program():
    """The compiled table and rules of decision are the ones of the sources. A job of a workflow without Lean uses the
    table it was given."""
    there = "GITHUB_ACTIONS" in os.environ
    if shutil.which("lake") or not there:
        if not shutil.which("lake"):
            sys.exit("lake is not on the PATH: whether the table is the present one cannot be known")
        r = subprocess.run(["lake", "build", "checks", *([] if there else ["decide"])], cwd=ROOT / "principles", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            sys.exit("the table of the checks does not build:\n" + r.stdout.decode("utf-8", "replace")[-4000:])


def build():
    """The programs the checks start, from the present sources."""
    env = {**os.environ, "FLOWTRACT_ANALYZER_BUNDLE": str(ROOT / os.environ.get("FLOWTRACT_ANALYZER_BUNDLE", "analyzer/out"))}
    steps = [("formal", ["lake", "build", "Flowtract", *(f"flowtract-{x}" for x in ("read", "translate", "verify", "model", "viewer"))]),
             ("testdata/shop/dataform/flowtract", ["lake", "build"]), ("testdata/shop/dbt/flowtract", ["lake", "build"]), ("research/readback", ["lake", "build", "ReadbackCases.Work"]),
             (".", ["cargo", "build", "--release", "--locked"])]
    flags = subprocess.run([sys.executable, "scripts/check_no_local_paths.py", "--flags"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    env["CARGO_ENCODED_RUSTFLAGS"] = flags
    for d, cmd in steps:
        r = subprocess.run(cmd, cwd=ROOT / d, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            sys.stdout.write(r.stdout.decode("utf-8", "replace")[-4000:])
            sys.exit(f"the build failed: {' '.join(cmd)} in {d}")
    # the requests of the self-test of the analyzer, which a test of `rust` compares; without them it skips
    asked = OUT / "selftest-requests"
    subprocess.run([sys.executable, "analyzer/selftest/make_requests.py", "analyzer/selftest/selftest.json", str(asked / "analyze"), str(asked / "table-names")], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    env["FLOWTRACT_SELFTEST_REQUESTS"] = str(asked)
    os.environ.update(env)


def self_check(st):
    """The table against the repository: every file has a part, every pattern and root names something,
    the scripts of a check are in what it reads, and the module files of formal/ are placed."""
    n, bad = 0, []

    def ok(cond, text):
        nonlocal n
        n += 1
        if not cond:
            bad.append(text)
    for p in sorted(st.ids):
        ok(p not in st.unplaced, f"belongs to no part: {p}")
    for p in ("analyzer-out", "answers", "selftest-requests", "viewer-out", "site", "out"):  # places of the workflows
        ok(subprocess.run(["git", "-C", str(ROOT), "check-ignore", "-q", f"{p}/x"]).returncode == 0, f"{p}/ is not ignored: its files would belong to every check")
    for part in st.table["parts"]:
        for pat in part["paths"]:
            rx = re.escape(pat).replace(r"\*", ".*") + (".*" if pat.endswith("/") else "")
            ok(any(re.fullmatch(rx, p) for p in st.ids), f"{part['id']}: nothing matches {pat}")
    for c in st.checks.values():
        files = set(st.files[c["id"]])
        for s in re.findall(r"(?:\w+/)*scripts/\w+\.(?:py|sh)", c["command"]):
            ok(s in files, f"{c['id']}: its script {s} is not in what it reads")
            text = (ROOT / s).read_text(encoding="utf-8")
            for m in re.findall(r"^\s*(?:import|from) (\w+)", text, re.M) + re.findall(r'"scripts" / "(\w+)\.py"', text) + [x[:-3] for x in re.findall(r"\bcheck_\w+\.py\b", text) if f"scripts/{x}" in st.ids and re.search(rf"^\s*import {x[:-3]}\b", text, re.M)]:
                if f"scripts/{m}.py" in st.ids:
                    ok(f"scripts/{m}.py" in files, f"{c['id']}: {s} imports scripts/{m}.py, which it is not said to read")
        ok((c["command"] or (ROOT / c["runBy"]).is_file() and c["runBy"]) and files, f"{c['id']}: no command and no workflow, or it reads nothing")
    machinery(ok)
    for b in bad:
        print("FAIL", b)
    print(f"{n} checks")
    print("CHECK FAILED" if bad else "CHECK PASSED")
    return 1 if bad else 0


def machinery(ok):
    """What every check rests on and none looks at: a failure must arrive in the record and in the sum of sections."""
    global OUT
    was = OUT
    try:
        with tempfile.TemporaryDirectory() as t:
            t, st = Path(t), State()
            OUT = t
            for code, said, want in ((0, "7 checks\nCHECK PASSED", (0, True)), (1, "7 checks\nCHECK FAILED", (1, False)), (3, "7 checks\nCHECK PASSED", (3, True)), (0, "7 checks", (0, False))):
                shutil.rmtree(t / "records", ignore_errors=True)
                with contextlib.redirect_stdout(io.StringIO()):
                    carry_out(st, "read", [[sys.executable, "-c", f"import sys; print({said!r}); sys.exit({code})"]], shown=False)
                made = [json.loads(f.read_text(encoding="utf-8")) for f in (t / "records").glob("*.json")]
                ok([(r["exit"], r["complete"], r["items"]) for r in made] == [(*want, 7)], f"the record of a run that ends with {code} after {said!r}: {made}")
            script = t / "two.py"
            for bad in ("", "b"):
                script.write_text(f"import sys\nsys.path.insert(0, {str(ROOT / 'scripts')!r})\nimport check_sections as s\n"
                                  "names = sys.argv[2].split(',') if len(sys.argv) > 2 else []\n"
                                  "if not names: sys.exit(s.run_apart(__file__, [], [['a'], ['b']], 2))\n"
                                  f"print('body'); sys.exit(s.finish(names, 2, 1, 0.0, ['wrong'] if {bad!r} in names else []))\n", encoding="utf-8")
                r = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
                ok(r.returncode == bool(bad) and r.stdout.endswith("CHECK PASSED\n") != bool(bad) and "\n4 checks, " in r.stdout, f"two sections, failing {bad!r}: exit {r.returncode}: {r.stdout[-200:]}")
    finally:
        OUT = was


def main():
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", newline="\n")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=["plan", "run", "status", "record", "import", "self", "build"])
    ap.add_argument("name", nargs="?")
    ap.add_argument("--stage", choices=["work", "push", "pushed", "phase", "release"])
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--only")
    ap.add_argument("--part", help="i/n: this run is one of the n parts of the check")
    ap.add_argument("--more", default="", help="further arguments for the last command; they are kept in the record")
    ap.add_argument("--again", action="store_true", help="also what already has a record")
    a = ap.parse_args()
    if a.what == "import":
        with tempfile.TemporaryDirectory() as t:
            subprocess.run(["gh", "run", "download", a.name, "--pattern", "check-records-*", "--dir", t], cwd=ROOT, check=True)
            files = list(Path(t).rglob("*.json"))
            (OUT / "records").mkdir(parents=True, exist_ok=True)
            for f in files:
                (OUT / "records" / f.name).write_bytes(f.read_bytes())
        print(f"{len(files)} records")
        return 0 if files else 1
    if a.what == "build":
        build()
        return 0
    table_program()
    st = State()
    if a.what == "self":
        return self_check(st)
    if a.what == "record":
        if a.name not in st.checks or not st.checks[a.name]["command"]:
            ap.error("record needs the id of a check")
        if "GITHUB_ACTIONS" not in os.environ:  # a workflow builds in steps of its own
            build()
        commands = expand(st.checks[a.name]["command"])
        if {"--only", "--part", "--os-only", "--measure"} & set(shlex.split(a.more)):
            ap.error("--more does not make a run smaller")
        commands[-1] += (["--part", a.part] if a.part else []) + shlex.split(a.more)
        return 0 if carry_out(st, a.name, commands, a.part, a.more) else 1
    if not a.stage:
        ap.error("--stage is needed")
    if a.what == "status" and a.stage != "work" and (dirty := git("status", "--porcelain", "--", ".", ":!.claude")):
        print(f"NOT over: what would be published is the commit, and the working directory differs from it:\n{dirty}")
        return 1
    changed, j = st.judge(a.stage, a.base)
    open_ = {}
    for n in j["outstanding"]:
        open_.setdefault(n["check"], []).append(n["systems"])
    if a.what == "run":
        only = set(a.only.split(",")) if a.only else None
        if only and only - set(st.checks):
            ap.error(f"unknown check {sorted(only - set(st.checks))}")
        todo = [c for c in j["required"] if (only is None or c in only) and (a.again or any(SYSTEM in s for s in open_.get(c, [])))]
        if hand := [c for c in todo if st.checks[c]["runBy"]]:
            print(f"not run here, only by a workflow: {', '.join(hand)}")
            todo = [c for c in todo if c not in hand]
        todo = [c for c in todo if st.checks[c]["within"] not in todo]
        if todo:
            build()
        results = [(c, carry_out(st, c, expand(st.checks[c]["command"]))) for c in todo]
        print("\n".join(f"{'ok  ' if ok else 'FAIL'} {c}" for c, ok in results) or "nothing to run on this system")
        return 0 if all(ok for _, ok in results) else 1
    print(f"stage {a.stage}, {len(changed)} changed paths since {a.base}: {len(j['required'])} of {len(st.checks)} checks")
    for p in changed:
        if p in st.unplaced:
            print(f"  effect not known, everything is checked: {p}")
    for c in j["required"]:
        need = "; ".join("any system" if len(s) == len(st.table["supported"]) else ", ".join(s) for s in open_.get(c, []))
        print(f"  {'open  ' if need else 'passed'} {c}{': ' + need if need else ''} — {st.checks[c]['confirms']}")
    if a.stage in ("pushed", "phase"):
        for x in st.table["outside"]:
            print(f"  no part of this answer — {x}")
    if not changed and not j["required"]:
        print("nothing changed, so nothing was looked at")
    print("over" if j["over"] else f"NOT over: {len(j['outstanding'])} open")
    return 0 if a.what == "plan" or j["over"] else 1


if __name__ == "__main__":
    sys.exit(main())
