#!/usr/bin/env python3
"""Makes the page of all projects of this repository, for the publication and for the checks of the page.

    python scripts/make_catalog.py --out DIR [--revision R] [--baseline DIR --baseline-revision R]
        [--times 1|2] [--jobs N] [--skip-own | --only-own] [--fresh] [--check contract|screen]

Independent projects are generated at the same time (at most N programs). With `--times 2`
everything is made twice, for the comparison of the two pages by scripts/check_catalog.py; the two
generations of one project are independent processes, so running them side by side changes nothing
of what the comparison shows. DIR must not hold an earlier output: `docs` replaces nothing, and an
old page must never pass for a new one. DIR is a directory two levels below the root (out/page): the
review projects below it name formal/ by a relative path. `--skip-own` leaves out the catalog of formal/ (the longest).
`--only-own` makes no other. `--check contract`
then runs check_catalog.py (the assembly of the page, the words of the specification of this repository) and, where there are
pages of other projects, the contract part of check_viewer.py on them; `--check screen` its other part. The programs have to be
built before (lake, cargo; `scripts/checks.py run` does it).
"""
import argparse
import concurrent.futures as cf
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = ".exe" if os.name == "nt" else ""
B = str(ROOT / f"formal/.lake/build/bin/flowtract-%s{EXE}")
DEV, CLI = ROOT / f"target/release/flowtract-dev{EXE}", ROOT / f"target/release/flowtract{EXE}"


def run(name, *cmd):
    t = time.time()
    r = subprocess.run([str(c) for c in cmd], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = r.stdout.decode("utf-8", "replace")
    print(f"{name}: exit {r.returncode}, {time.time() - t:.0f} s", flush=True)
    if r.returncode:
        print(text[-6000:], flush=True)
        raise SystemExit(f"{name} failed")
    return text


def main():
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", newline="\n")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, required=True)
    env = os.environ.get  # so that a workflow runs the very command of the table of checks
    ap.add_argument("--revision", default=env("CATALOG_REVISION") or "WORK")
    ap.add_argument("--baseline", type=Path, default=env("CATALOG_BASELINE_DIR") or None)
    ap.add_argument("--baseline-revision", default=env("CATALOG_BASELINE_REVISION") or "BASE")
    ap.add_argument("--times", type=int, choices=[1, 2], default=1)
    ap.add_argument("--jobs", type=int, default=int(env("CATALOG_JOBS") or 3))
    ap.add_argument("--skip-own", action="store_true")
    ap.add_argument("--only-own", action="store_true")
    ap.add_argument("--fresh", action="store_true", help="remove what an earlier run of this script left in DIR")
    ap.add_argument("--check", choices=["contract", "screen"])
    a = ap.parse_args()
    out = a.out.resolve()
    if out.parent.parent != ROOT:
        ap.error(f"{a.out} is not two levels below the root of the repository")
    mark = out / "made-by-make_catalog"
    if a.fresh and mark.is_file():
        shutil.rmtree(out)
    if out.exists() and any(out.iterdir()):
        ap.error(f"{a.out} is not empty")
    out.mkdir(parents=True, exist_ok=True)
    mark.touch()
    model, py = B % "model", sys.executable
    for d in () if a.only_own else ("principles", "samples/sales", "samples/sales-baseline"):
        subprocess.run(["lake", "build", *(["Principles"] if d == "principles" else [])], cwd=ROOT / d, check=True, stdout=subprocess.DEVNULL)
    if not a.only_own:
        run("review projects", py, "scripts/review_projects.py", "make", out / "p")
    jobs = []
    for n in range(1, a.times + 1):
        data = out / f"data{n}"
        data.mkdir()
        gen = ["--generator", model, "--revision", a.revision]
        if not a.skip_own:
            base = ["--baseline", a.baseline, "--baseline-revision", a.baseline_revision] if a.baseline else []
            jobs.append((f"flowtract {n}", DEV, "catalog", "--requirements", "formal", "--out", data / "flowtract", *gen, *base))
        if a.only_own:
            continue
        jobs.append((f"principles {n}", DEV, "catalog", "--requirements", "principles", "--out", data / "principles", *gen))
        jobs.append((f"sales {n}", DEV, "catalog", "--requirements", "samples/sales", "--baseline", "samples/sales-baseline", "--out", data / "sales",
                     *gen, "--baseline-revision", f"samples/sales-baseline@{a.revision}"))
        # in one piece: it compares saved results through builds of the same copies
        jobs.append((f"shops {n}", py, "scripts/review_projects.py", "docs", out / "p", data, DEV, model, B % "verify", "--revision", a.revision))
    # the shop projects of the two rounds share their copies, so they follow each other; so do the two generations of the
    # own specification (up to 6 GB each) where fewer than three programs may run
    late = {"shops 2"} | ({"flowtract 2"} if a.jobs < 3 else set())
    jobs.sort(key=lambda j: not j[0].startswith("flowtract"))
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        first = {j[0]: pool.submit(run, *j) for j in jobs if j[0] not in late}
        second = [pool.submit(lambda j=j: (first[j[0][:-1] + "1"].result(), run(*j))) for j in jobs if j[0] in late]
        for f in [*first.values(), *second]:
            f.result()
    pages = []
    for n in range(1, a.times + 1):
        run(f"page {n}", CLI, "docs-site", "--catalogs", out / f"data{n}", "--out", out / f"page{n}")
        pages.append(out / f"page{n}/flowtract-catalog.html")
    if not a.only_own:
        run("display samples", py, "scripts/review_projects.py", "samples", out / "data1", out / "samples", out / "p", DEV, model)
        run("page of the display samples", CLI, "docs-site", "--catalogs", out / "samples", "--out", out / "samples-page")
    if a.check:
        checks = [("check_catalog", py, "scripts/check_catalog.py", pages[0], out / "data1", *pages[1:])] if a.check == "contract" else []
        if not a.only_own:
            checks += [(f"check_viewer {d}", py, "scripts/check_viewer.py", a.check, out / p / "flowtract-catalog.html", out / d, "--native", B % "viewer")
                       for d, p in (("data1", "page1"), ("samples", "samples-page"))]
        with cf.ThreadPoolExecutor(a.jobs) as pool:
            done = list(pool.map(lambda c: run(*c), checks))
        print("".join(done))
        print("PAGES CHECKED")


if __name__ == "__main__":
    main()
