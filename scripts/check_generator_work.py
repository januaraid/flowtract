"""Check that no definition of a project keeps the catalog from ending (trust boundary, not a proof).

    python scripts/check_generator_work.py <flowtract-model executable>

`lake build ReadbackCases.Work` in research/readback has to be done before, and formal/ has to be built; `lean` (elan) has to be on the PATH.

The generator evaluates definitions of the project in order to make tables. How long that takes is not
decided by any theorem, so the cases of research/readback/ReadbackCases/Work.lean are given to the real
program: definitions that are cheap to a person and endless to the kernel if it is asked without a
bound, and definitions that really take long. Checked: the program ends, within a time that is far above
what it needs; where a table is expected it is there, with the text; where the work reaches its bound the
reason stands in its place; and two runs give the same bytes, since the bounds count steps and not time.
Exit code 0: all checks passed; 1: a check failed.
"""
import json, os, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sections as sections  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
MODULE = "ReadbackCases.Work"
# per definition the rows of the table, or the code of the reason why there is none
ADVICE = "Then take up the change: remove the link first, and then run the two commands in the project"
EXPECTED = {
    "say": ["fine", "a warning. " + ADVICE],
    "sayMaybe": ["none", "x" + ADVICE + "y"],
    "small": ["999999"],
    "slow": "too-much",
    "slowly": "too-much",
    "long": "too-long",
}
# the safeguard of this check, not a bound of the product: a run needs seconds
SECONDS = 300


def environment():
    """The shared libraries of the Lean toolchain, as the command line sets them for the executables beside it."""
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=os.path.join(ROOT, "formal"), capture_output=True,
                            encoding="utf-8", errors="replace", check=True).stdout.strip()
    env = dict(os.environ)
    if os.name == "nt":
        env["PATH"] = os.path.join(prefix, "bin") + os.pathsep + env.get("PATH", "")
    else:
        for name in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            env[name] = os.pathsep.join([os.path.join(prefix, "lib", "lean")] + ([env[name]] if env.get(name) else []))
    return env


def generate(exe, out, env):
    project = os.path.join(ROOT, "research", "readback")
    formal = os.path.join(ROOT, "formal", ".lake", "build", "lib", "lean")
    started = time.perf_counter()
    done = subprocess.run(
        [exe, "--lib", os.path.join(project, ".lake", "build", "lib", "lean"), "--path", formal,
         "--src", project, "--out", out, "--root", MODULE, "--index", MODULE + ".requirements=requirements"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=SECONDS,
        cwd=project, env=env)
    if done.returncode != 0:
        sys.exit("flowtract-model ended with %d: %s" % (done.returncode, done.stderr.decode("utf-8", "replace")[-800:]))
    with open(out, "rb") as f:
        return f.read(), time.perf_counter() - started


def declarations(value, found):
    """Every object of the data that is a declaration with views, by its name."""
    if isinstance(value, dict):
        if "views" in value and "name" in value:
            found[value["name"]] = value
        for v in value.values():
            declarations(v, found)
    elif isinstance(value, list):
        for v in value:
            declarations(v, found)
    return found


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    exe, bad, env = os.path.abspath(sys.argv[1]), [], environment()
    with tempfile.TemporaryDirectory() as tmp:
        try:
            first, seconds = generate(exe, os.path.join(tmp, "a.json"), env)
            second, _ = generate(exe, os.path.join(tmp, "b.json"), env)
        except subprocess.TimeoutExpired:
            sys.exit("flowtract-model did not end within %d s: some work of the generator has no bound" % SECONDS)
    if first != second:
        bad.append("two runs gave different bytes")
    found = declarations(json.loads(first), {})
    for name, want in EXPECTED.items():
        d = found.get(MODULE + "." + name)
        table = ((d or {}).get("views") or {}).get("table")
        if not table:
            bad.append("%s: neither a table nor a reason" % name)
        elif isinstance(want, str):
            if table.get("none") != want:
                bad.append("%s: expected no table because of %s, found %s" % (name, want, json.dumps(table)[:200]))
        elif "rows" not in table:
            bad.append("%s: expected a table, found %s" % (name, json.dumps(table)[:200]))
        else:
            text = json.dumps(table["rows"], ensure_ascii=False)
            bad += ["%s: the table does not show %s" % (name, w) for w in want if w not in text]
    sections.count(len(EXPECTED) + 1)
    for b in bad:
        print("FAILED", b)
    print("%d definitions, %.1f s for one run, %d failures" % (len(EXPECTED), seconds, len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main()))
