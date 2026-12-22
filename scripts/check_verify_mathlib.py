#!/usr/bin/env python3
"""Check of `flowtract verify` on a project that uses Mathlib (opt-in; trust boundary, not a proof).

    python scripts/check_verify_mathlib.py <flowtract-dev executable> <flowtract-verify executable>
                                           <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                           [--packages <dir>]

Not part of scripts/check_verify.py: it needs Mathlib, fetched and compiled (several GB). The packages are
taken from `<testdata/shop>/mathlib-example/flowtract/.lake/packages` (made there by `lake exe cache get`,
see testdata/shop/mathlib-example/README.md) or from the directory `--packages` names (a `.lake/packages`
directory of any project that has Mathlib at the revision of the example's manifest, with its compiled
files). This script fetches nothing and builds no Mathlib: if the packages are not there it ends with 2.

What a verification is, is decided by the formal specification and the Lean kernel; this script repeats
none of it. It checks, on the real product path, what no proof covers about a project with an external
Lean package:

* the example project (testdata/shop/mathlib-example/flowtract: a requirement written with a definition of
  Mathlib, a proof that uses a theorem of Mathlib) is established: exit 0, every proposition and normal
  execution reported as proved, the axioms of every theorem among the three permitted ones;
* `instruct` writes again, byte for byte, the generated module committed in the example;
* a wrong proof is not established (exit 1): the evidence names, for a proposition, a theorem of another
  proposition; and a proof by `sorry`;
* the mere presence of Mathlib refuses nothing and changes nothing: the fixture project of the shop
  (testdata/shop/dataform/flowtract), with Mathlib added to its lakefile and imported nowhere, is
  established, and the identifications of its statements are those of the project without Mathlib;
* no `.lake/build` is made in a project by the runs;
* measurements: wall time of the first run (no build area), of a run with nothing changed and of a run
  after a change of the proof file; the size of the build area. Peak memory is measured for the
  `flowtract-dev` process only (the verifier it starts, which loads the modules of Mathlib the project
  imports, is not included).

The projects are copies in a temporary directory whose `.lake/packages` is a link to the packages
directory (a junction on Windows, a symbolic link elsewhere); nothing is written into the repository.
Standard library only.
"""
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_verify as cv  # noqa: E402
from check_translate import REPO, lean_environment  # noqa: E402


def copy_project(source, target, formal, packages):
    shutil.copytree(source, target, ignore=shutil.ignore_patterns(".lake", cv.AREA))
    where = json.dumps(formal.resolve().as_posix())
    for name in ("lakefile.toml", "lake-manifest.json"):
        cv.replace_in(target / name, '"../../../../formal"', where)
    (target / ".lake").mkdir()
    if not cv.link_directory(target / ".lake" / "packages", packages):
        return False
    return True


def report_of(out):
    try:
        return json.loads(out)
    except ValueError:
        return {}


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    args = sys.argv[1:]
    packages = None
    if len(args) == 7 and args[5] == "--packages":
        packages = Path(args[6]).resolve()
        args = args[:5]
    if len(args) != 5:
        print(__doc__)
        return 2
    shop = Path(args[4]).resolve()
    example = shop / "mathlib-example" / "flowtract"
    packages = packages or example / ".lake" / "packages"
    if not (packages / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib").is_dir():
        print(f"Mathlib with its compiled files was not found under {packages}: see testdata/shop/mathlib-example/README.md")
        return 2
    formal = REPO / "formal"
    r = cv.Runner(args[0], args[1], args[2], args[3], shop, lean_environment(formal))
    check = cv.check
    started = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="flowtract-check-mathlib-") as tmp:
        tmp = Path(tmp)
        try:
            project = tmp / "example" / "flowtract"
            project.parent.mkdir()
            if not copy_project(example, project, formal, packages):
                print("this system did not let the script link the packages directory")
                return 2
            pipeline = r.pipeline("dataform", project)

            print("the example project (a requirement and proofs that use Mathlib)")
            first = r.measured("verify", pipeline)
            check(first[2] == 0, f"the first run ends with 0 (exit {first[2]})")
            code, out, err = r.run("verify", [*pipeline, "--format", "json"])
            report = report_of(out)
            props = report.get("propositions", [])
            check(code == 0 and report.get("established") is True, f"the report says established (exit {code}: {cv.text(err)[:300]})")
            check(len(props) == 2 and all(p.get("result") == "proved" for p in props) and (report.get("normalExecution") or {}).get("result") == "proved",
                  "two propositions and normal execution, all reported as proved")
            permitted = {"propext", "Classical.choice", "Quot.sound"}
            axioms = set()

            def collect(value):
                if isinstance(value, dict):
                    for key, inner in value.items():
                        if key == "axioms" and isinstance(inner, list):
                            axioms.update(str(a) for a in inner)
                        else:
                            collect(inner)
                elif isinstance(value, list):
                    for inner in value:
                        collect(inner)

            collect(report)
            check(axioms <= permitted, f"every axiom the report names is one of the three permitted ones ({sorted(axioms)})")
            check(not (project / ".lake" / "build").exists() and (cv.copy_dir(project) / ".lake" / "build" / "lib" / "lean").is_dir(), "no .lake/build was made in the project; the modules of the project are in the build area, compiled from the copy of the sources")
            again = r.measured("verify", pipeline)
            with open(project / "ShopMath" / "Proofs.lean", "a", encoding="utf-8", newline="\n") as f:
                f.write("\n-- a line added to the proofs\n")
            edited = r.measured("verify", pipeline)
            check(again[2] == 0 and edited[2] == 0, "the runs after it are established too")
            size = sum(f.stat().st_size for f in (project / cv.AREA).rglob("*") if f.is_file())
            peaks = [p for _, p, _ in (first, again, edited) if p]
            # every run compiles the modules of the project again; the compiled modules of Mathlib are taken as they are
            print(f"  wall time: first run, no build area {first[0]:.1f} s; again, nothing changed {again[0]:.1f} s; after a change of the proof file {edited[0]:.1f} s")
            print(f"  the build area holds {size / 2**20:.1f} MiB; peak resident memory of the flowtract-dev process "
                  f"{f'{max(peaks) / 2**20:.0f} MiB' if peaks else 'not measured'} (the verifier it starts is not included)")

            print("instruct")
            out_dir = tmp / "package"
            code, o, e = r.run("instruct", ["--task", "prove", *pipeline, "--out", out_dir])
            check(code == 0 and (out_dir / "Goals.lean").is_file() and (out_dir / "Goals.lean").read_bytes() == (example / "ShopMath" / "Goals.lean").read_bytes(),
                  f"instruct writes again, byte for byte, the generated module committed in the example (exit {code}: {cv.text(e)[:300]})")

            print("proofs that must not be established")
            proofs = project / "ShopMath" / "Proofs.lean"
            kept = proofs.read_text(encoding="utf-8")
            for name, old, new in (("a theorem of another proposition named as the proof", "proof := `ShopMath.total_post", "proof := `ShopMath.atLeastOne_post"),
                                   ("a proof by sorry", "  simpa using h\n", "  sorry\n")):
                assert old in kept, old
                proofs.write_text(kept.replace(old, new), encoding="utf-8", newline="\n")
                code, out, err = r.run("verify", [*pipeline, "--format", "json"])
                results = [p.get("result") for p in report_of(out).get("propositions", [])]
                check(code == 1 and not cv.says_established(out, err), f"{name}: ends with 1 and is not established (exit {code}: {cv.text(err)[:300]})")
                check(results == ["proved", "notProved"], f"{name}: the first proposition is reported as proved, the second as not proved ({results})")
                print(f"  {name}: exit {code}; propositions: {', '.join(str(x) for x in results)}")
            proofs.write_text(kept, encoding="utf-8", newline="\n")
            code, out, err = r.run("verify", [*pipeline, "--format", "json"])
            check(code == 0, f"with the proofs put back the example is established again (exit {code})")

            print("Mathlib present in a project that does not use it (the fixture project of the shop)")
            plain = tmp / "plain" / "flowtract"
            plain.parent.mkdir()
            shutil.copytree(shop / "dataform" / "flowtract", plain, ignore=shutil.ignore_patterns(".lake", cv.AREA))
            where = json.dumps(formal.resolve().as_posix())
            for name in ("lakefile.toml", "lake-manifest.json"):
                cv.replace_in(plain / name, '"../../../../formal"', where)
            without = cv.verified(r, plain)
            check(without[0] == 0, f"the fixture project is established (exit {without[0]})")
            (plain / ".lake").mkdir(exist_ok=True)
            if cv.link_directory(plain / ".lake" / "packages", packages):
                with open(plain / "lakefile.toml", "a", encoding="utf-8", newline="\n") as f:
                    f.write('\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.36.0"\n')
                manifest = json.loads((plain / "lake-manifest.json").read_text(encoding="utf-8"))
                others = [p for p in json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] if p.get("type") != "path"]
                manifest["packages"] = manifest["packages"] + others
                (plain / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8", newline="\n")
                began = time.perf_counter()
                present = cv.verified(r, plain)
                took = time.perf_counter() - began
                check(present[0] == 0 and present[2], f"with Mathlib required and imported nowhere the project is established (exit {present[0]}: {cv.text(present[4])[:300]})")
                check(present[1] == without[1] and len(present[1]) > 0, "the identifications of the statements are those of the project without Mathlib")
                check(not (plain / ".lake" / "build").exists(), "no .lake/build was made in the project")
                print(f"  exit {present[0]} ({took:.1f} s); the statements are identified as without Mathlib: {'yes' if present[1] == without[1] else 'NO'}")
            else:
                print("  SKIPPED: this system did not let the script link the packages directory")
        finally:
            # the links go before the temporary directory is removed: nothing behind them is touched
            for link in (tmp / "example" / "flowtract" / ".lake" / "packages", tmp / "plain" / "flowtract" / ".lake" / "packages"):
                cv.unlink_directory(link)
    print(f"{cv.CHECKS} checks, {r.runs} runs of flowtract-dev, {time.perf_counter() - started:.0f} s")
    if cv.FAILURES:
        print(f"CHECK FAILED ({len(cv.FAILURES)}):")
        for f in cv.FAILURES:
            print("  -", f)
        return 1
    print("CHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
