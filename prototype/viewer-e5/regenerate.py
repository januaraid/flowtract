#!/usr/bin/env python3
"""Produces again the REAL data of the viewer prototype with the product as it is built now, in one command
(prototype tool, not a product function).

    python prototype/viewer-e5/regenerate.py <flowtract-dev executable> <dir of the Lean executables>
                                             <analyzer bundle dir> <revision label> [<work dir>]

* `<dir of the Lean executables>` holds `flowtract-model`, `flowtract-translate` and `flowtract-verify`
  (formal/.lake/build/bin after `lake build flowtract-model flowtract-read flowtract-translate
  flowtract-verify` in formal/);
* the command line must have been built with the analyzer bundle (`FLOWTRACT_ANALYZER_BUNDLE`), and the
  fixture project testdata/shop/dataform/flowtract must be built (`lake build` there);
* `<revision label>` is the commit the executables were built from; the caller states it, nothing here
  reads a version control system. It is written into `data/real/PROVENANCE.json` together with the
  commands, and the page shows it;
* `<work dir>` (default `out/e5`) receives what the product wrote; it is cleared first.

Steps, each a run of the product or of a script of this directory:

1. `flowtract-dev catalog` for formal/ and for the fixture project (catalog data);
2. `flowtract-dev translate … --format json` for `mart.valid_orders` (dependency closure, input schema);
3. `collect_real.py` (the reports of `verify --format json`: the established case and the scenes of
   scripts/check_counterexample.py);
4. `extract.py` (selects and copies into `data/real/`);
5. `build.py` (the page).

The readings (`data/real/readings.json`) and the example verdicts (`example-verdicts.json`) are outputs of
the two research prototypes and are not made here: see `build.py --readings` and `--verdicts`.
Nothing is decided here. Standard library only. The exit code is 0 only when every step ended with 0.
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "scripts"))
from check_translate import lean_environment  # noqa: E402

TARGET = "flowtract-fixture.mart.valid_orders"


def main():
    args = sys.argv[1:]
    if len(args) not in (4, 5):
        print(__doc__)
        return 2
    dev, bindir, bundle, revision = Path(args[0]).resolve(), Path(args[1]).resolve(), Path(args[2]).resolve(), args[3]
    work = Path(args[4]).resolve() if len(args) == 5 else REPO / "out" / "e5"
    suffix = ".exe" if sys.platform == "win32" else ""
    model, translator, verifier = (bindir / (n + suffix) for n in ("flowtract-model", "flowtract-translate", "flowtract-verify"))
    for f in (dev, model, translator, verifier):
        if not f.is_file():
            print(f"not found: {f.name}")
            return 2
    shop = REPO / "testdata" / "shop"
    project = shop / "dataform" / "flowtract"
    formal = REPO / "formal"
    env = lean_environment(formal)
    # the generator reads the compiled modules of the formal package when it reads the fixture project
    fixture_env = dict(env)
    fixture_env["LEAN_PATH"] = str(formal / ".lake" / "build" / "lib" / "lean")
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    steps = []   # what was run, with the paths of this machine replaced by names

    def shown(a):
        a = str(a)
        for path, name in ((dev, "<flowtract-dev>"), (model, "<flowtract-model>"), (translator, "<flowtract-translate>"),
                           (verifier, "<flowtract-verify>"), (bundle, "<analyzer bundle>"), (work, "<work>"), (REPO, "."),
                           (Path(sys.executable), "python"), (sys.executable, "python")):
            a = a.replace(str(path), name)
        return a.replace("\\", "/")

    def run(name, command, e, stdout=None):
        p = subprocess.run([str(c) for c in command], cwd=REPO, env=e, capture_output=True)
        steps.append({"step": name, "command": " ".join(shown(c) for c in command), "exit": p.returncode})
        print(f"{name}: exit {p.returncode}")
        if p.returncode != 0:
            sys.stdout.write((p.stdout + p.stderr).decode("utf-8", "replace")[-3000:])
        elif stdout is not None:
            Path(stdout).write_bytes(p.stdout)
        else:
            sys.stdout.write(p.stdout.decode("utf-8", "replace")[-1500:])
        return p.returncode == 0

    ok = run("catalog of formal/", [dev, "catalog", "--requirements", formal, "--out", work / "catalog" / "flowtract",
                                    "--generator", model, "--revision", revision], env)
    ok = run("catalog of the fixture", [dev, "catalog", "--requirements", project, "--out", work / "catalog" / "shop",
                                        "--generator", model, "--revision", revision], fixture_env) and ok
    ok = run("translate", [dev, "translate", "--translator", translator, "--generator", model, "--analyzer-bundle", bundle,
                           "--framework", "dataform", "--dialect", "googlesql", "--engine", "bigquery", "--project", project,
                           "--compiled", shop / "artifacts" / "real" / "dataform" / "compile.json", "--target", TARGET,
                           "--format", "json"], env, stdout=work / "translate-valid-orders.json") and ok
    ok = run("reports of verify", [sys.executable, HERE / "collect_real.py", dev, verifier, model, bundle, shop, work / "reports"], env) and ok
    if not ok:
        print("a step failed: data/real is left as it was")
        return 1
    ok = run("extract", [sys.executable, HERE / "extract.py", work, revision], env)
    if ok:
        p = HERE / "data" / "real" / "PROVENANCE.json"
        prov = json.loads(p.read_text(encoding="utf-8"))
        prov["commands"] = steps
        p.write_text(json.dumps(prov, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
        ok = run("build", [sys.executable, HERE / "build.py"], env)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
