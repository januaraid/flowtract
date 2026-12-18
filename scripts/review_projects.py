#!/usr/bin/env python3
"""The fictional projects of the published review page and their saved verification results (a tool of this
repository, not a product function).

    python scripts/review_projects.py make <out dir>
    python scripts/review_projects.py docs <out dir> <catalogs dir> <flowtract-dev> <flowtract-model> <flowtract-verify> [--revision <label>]
    python scripts/review_projects.py save <out dir> <flowtract-dev> <flowtract-model> <flowtract-verify> <analyzer bundle dir>

The published page shows, beside Flowtract's own specification, what a user sees for a data pipeline: requirements
that are proved, a confirmed counterexample, a counterexample to normal execution, saved results that correspond to
the present object, that do not, and whose correspondence cannot be confirmed. Every one of them is a real output of
the product: `verify --save-result` wrote the results (`save`, run by a developer; the files are committed in
testdata/shop/review/results, as a user would keep them in Git), and `docs --results` compares them with the present
object when the catalog is generated (`docs`, run by the catalog workflow). Nothing here writes a result by hand, and
the page says which project is which.

`make` writes the projects into <out dir>/<name> (the directory must lie three levels below the repository root, as
the fixture projects do, so that their path to formal/ resolves): copies of the shop fixture of testdata/shop whose
flowtract.toml names an identifier and a title of their own and, for some, other modules; the files of
testdata/shop/review/<name> are copied over them. It also writes the Dataform compile result with replaced SQL that
the case `shop-runerror` is about (<out dir>/artifacts/runerror.json; generated, never presented as the output of
Dataform).

Cases (project identifier: what it shows):
  shop             the dataform fixture itself (no copy): proved, one condition without a proposition
  shop-dbt         the dbt fixture with an identifier of its own: the same requirements through dbt
  shop-cx          the committed counterexample of the fixture (Shop.CounterexampleTest): a confirmed counterexample
  shop-runerror    `amount_cents + 1` in the SQL: a counterexample to normal execution with its cause
  shop-premises    an assumption stated for R-01 that no proof uses: an assumption unused in this run's proofs
  shop-changed     the result saved for shop compared with the SQL of shop-runerror: needs re-verification, its states
                   shown as the record of the saved object
  shop-stale       the fixture compared with the result saved for shop-cx: needs re-verification
  shop-unconfirmed the fixture, its result compared without the compiled artifacts: cannot be confirmed
Standard library only.
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SHOP = REPO / "testdata" / "shop"
REVIEW = SHOP / "review"
REAL = SHOP / "artifacts" / "real"
TARGET = "flowtract-fixture.mart.valid_orders"
AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
SQL_RUNERROR = ("SELECT order_id, customer_id, amount_cents + 1 AS amount_cents FROM `flowtract-fixture.raw.orders` "
                "WHERE NOT is_cancelled AND 0 < amount_cents")

# name: (fixture, identifier, title, namespace of the [verify] modules or None, results compared, artifacts)
CASES = {
    "shop": ("dataform", None, None, None, "dataform", "dataform"),
    "shop-dbt": ("dbt", "shop-dbt", "Shop fixture through dbt", None, "dbt", "dbt"),
    "shop-cx": ("dataform", "shop-cx", "Shop fixture: a confirmed counterexample", "Shop.CounterexampleTest", "counterexample", "dataform"),
    "shop-runerror": ("dataform", "shop-runerror", "Shop fixture: a counterexample to normal execution", None, "runerror", "runerror"),
    "shop-premises": ("dataform", "shop-premises", "Shop fixture: a stated assumption that no proof uses", "Shop.PremiseReview", "premises", "dataform"),
    "shop-changed": ("dataform", "shop-changed", "Shop fixture: the SQL changed after the result was saved", None, "dataform", "runerror"),
    "shop-stale": ("dataform", "shop-stale", "Shop fixture: a saved result about another object", None, "counterexample", "dataform"),
    "shop-unconfirmed": ("dataform", "shop-unconfirmed", "Shop fixture: correspondence not confirmed", None, "unconfirmed", None),
}
# which project's result each saved result is made from
SAVED = {"dataform": "shop", "dbt": "shop-dbt", "counterexample": "shop-cx", "runerror": "shop-runerror", "premises": "shop-premises",
         "unconfirmed": "shop-unconfirmed"}


def project_dir(out, name):
    if name == "shop":
        return SHOP / "dataform" / "flowtract"
    return Path(out) / name


def toml_edit(text, ident, title, ns):
    out = []
    for line in text.split("\n"):
        if line.startswith("title = ") and title:
            out.append(f'title = "{title}"')
            out.append(f'id = "{ident}"')
            continue
        if ns and line.split(" = ")[0] in ("systems", "evidence", "specification", "proofs", "goals"):
            line = line.replace('"Shop.', f'"{ns}.')
        out.append(line)
    return "\n".join(out)


def make(out):
    out = Path(out).resolve()
    if len(out.relative_to(REPO).parts) != 3:
        sys.exit("review_projects.py: <out dir> must lie three levels below the repository root (as testdata/shop/dataform/flowtract)")
    for name, (fixture, ident, title, ns, _, _) in CASES.items():
        if name == "shop":
            continue
        d = out / name
        if d.exists():
            shutil.rmtree(d)
        src = SHOP / fixture / "flowtract"
        shutil.copytree(src, d, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
        if (src / ".lake").is_dir():
            shutil.copytree(src / ".lake", d / ".lake")
        toml = d / "flowtract.toml"
        toml.write_text(toml_edit(toml.read_text(encoding="utf-8"), ident, title, ns), encoding="utf-8", newline="\n")
        over = REVIEW / name
        if over.is_dir():
            for f in sorted(over.rglob("*")):
                if f.is_file():
                    t = d / f.relative_to(over)
                    t.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(f, t)
    graph = json.loads((REAL / "dataform" / "compile.json").read_text(encoding="utf-8"))
    for t in graph["tables"]:
        if t["target"]["name"] == "valid_orders":
            t["query"] = SQL_RUNERROR
    art = out / "artifacts" / "runerror.json"
    art.parent.mkdir(parents=True, exist_ok=True)
    art.write_text(json.dumps(graph, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    for name, (_, _, _, ns, _, _) in CASES.items():
        if name != "shop":
            # the modules [verify] names, which the root module of the fixture need not import
            extra = [f"{ns}.Requirements", f"{ns}.Proofs"] if ns else []
            subprocess.run(["lake", "build", *extra], cwd=out / name, check=True, stdout=subprocess.DEVNULL)


def artifacts(out, which):
    if which == "dataform":
        return ["--framework", "dataform", *AXES, "--compiled", str(REAL / "dataform" / "compile.json")]
    if which == "runerror":
        return ["--framework", "dataform", *AXES, "--compiled", str(Path(out).resolve() / "artifacts" / "runerror.json")]
    if which == "dbt":
        return ["--framework", "dbt", *AXES, "--compiled", str(REAL / "dbt" / "creation"), "--compiled-incremental", str(REAL / "dbt" / "incremental"),
                "--compiled-full-refresh", str(REAL / "dbt" / "full-refresh")]
    return []


def docs(out, catalogs, dev, model, verify, revision):
    for name, (_, _, _, _, results, arts) in CASES.items():
        target = Path(catalogs) / name
        if target.exists():
            shutil.rmtree(target)
        cmd = [dev, "catalog", "--generator", model, "--verifier", verify, "--requirements", str(project_dir(out, name)), "--out", str(target),
               "--results", str(REVIEW / "results" / results), *artifacts(out, arts)]
        if revision:
            cmd += ["--revision", revision]
        p = subprocess.run(cmd, capture_output=True)
        if p.returncode != 0:
            sys.exit(f"docs of {name} ended with {p.returncode}: {p.stdout.decode('utf-8', 'replace')[-600:]}")
        print(name, json.loads((target / "results.json").read_text(encoding="utf-8"))[0]["correspondence"])


def tidy(directory):
    """`instruct` also writes the work package and the instructions; the review projects keep only the goals module
    (a saved result identifies every source file of the project, so the projects of `make` must have the same files)."""
    for f in ("FLOWTRACT-INSTRUCTIONS.md", "flowtract-work-package.json"):
        if (directory / f).exists():
            (directory / f).unlink()


def save(out, dev, model, verify, bundle):
    sys.path.insert(0, str(REPO / "scripts"))
    import check_counterexample as cx  # the same Lean text of counterexamples as the product check writes
    d = Path(out) / "shop-runerror"
    run = [dev, "instruct", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, "--task", "prove",
           *artifacts(out, "runerror"), "--project", str(d), "--target", TARGET, "--out", str(d / "Shop"), "--overwrite", "yes"]
    subprocess.run(run, check=True, stdout=subprocess.DEVNULL)
    tidy(d / "Shop")
    top = 9223372036854775807
    row = [cx.i(1), cx.i(10), cx.i(top), cx.F]
    stated = cx.cause(".select 2", row, ("$add", [cx.i(top), cx.i(1)]))
    body = (cx.data("boundAmount", [row], None, "The computed amount is outside INT64 for this order.", stated)
            + "\ntheorem boundAmount_refutes : runRefutes Shop.Goals.model [] boundAmount :=\n  runRefutes_of_runs (by decide) (by simp) rfl\n")
    text = cx.proofs_module("Shop", body, [cx.item("Shop", cx.RUN_ID, "boundAmount", kind=cx.RUN_KIND)])
    for f in ("Shop/Goals.lean", "Shop/Proofs.lean"):
        if f.endswith("Proofs.lean"):
            (d / f).write_text(text, encoding="utf-8", newline="\n")
        t = REVIEW / "shop-runerror" / f
        t.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(d / f, t)
    subprocess.run(["lake", "build"], cwd=d, check=True, stdout=subprocess.DEVNULL)
    # the generated goals module of the variant with a stated assumption (its proofs are committed by hand)
    d = Path(out) / "shop-premises"
    subprocess.run([dev, "instruct", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, "--task", "prove", *artifacts(out, "dataform"),
                    "--project", str(d), "--target", TARGET, "--out", str(d / "Shop" / "PremiseReview"), "--overwrite", "yes"], check=True, stdout=subprocess.DEVNULL)
    tidy(d / "Shop" / "PremiseReview")
    shutil.copyfile(d / "Shop" / "PremiseReview" / "Goals.lean", REVIEW / "shop-premises" / "Shop" / "PremiseReview" / "Goals.lean")
    for results, name in SAVED.items():
        target = REVIEW / "results" / results
        if target.exists():
            shutil.rmtree(target)
        target.mkdir(parents=True)
        arts = CASES[name][5] or "dataform"
        p = subprocess.run([dev, "verify", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, *artifacts(out, arts),
                            "--project", str(project_dir(out, name)), "--target", TARGET, "--save-result", str(target)], capture_output=True)
        print(results, "verify ended with", p.returncode)


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    # executables and directories named relative to the current directory
    argv = [argv[0]] + [str(Path(a).resolve()) if not a.startswith("--") and Path(a).exists() else a for a in argv[1:]]
    if argv[0] == "make" and len(argv) == 2:
        make(argv[1])
    elif argv[0] == "docs" and len(argv) in (6, 8):
        docs(argv[1], argv[2], argv[3], argv[4], argv[5], argv[7] if len(argv) == 8 else None)
    elif argv[0] == "save" and len(argv) == 6:
        save(*argv[1:])
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
