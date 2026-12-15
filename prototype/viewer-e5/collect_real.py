#!/usr/bin/env python3
"""Collects the REAL verification reports the viewer prototype shows (prototype tool, not a product function).

    python prototype/viewer-e5/collect_real.py <flowtract-dev executable> <flowtract-verify executable>
                                               <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                               <output dir>

Needs what scripts/check_counterexample.py needs (the Lean toolchain on PATH, the formal package built).
It runs the real product path in temporary copies of the fixture project and writes, into the output
directory, the bytes `verify --format json` and `verify` printed:

* `valid-orders.json` / `.txt`     — `Shop.systems` against the real Dataform compile result of testdata/shop;
* `scene1-filter-removed.*`        — the filter removed from the SQL: an order with the amount 0 is a
                                      confirmed counterexample of R-01 (scene 1 of check_counterexample.py);
* `scene3-run-time-error.*`        — `amount_cents + 1` at the INT64 maximum: a confirmed counterexample of
                                      normal execution (scene 3);
* `scene6-row-the-filter-drops.*`  — the limit of the model on a row the filter drops (scene 6).

The scenes are those of scripts/check_counterexample.py, whose generators this script calls as they are
(the Dataform compile results with replaced SQL are never the output of Dataform). Nothing is decided
here: the reports are what the product printed. Standard library only.
"""
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts"))
import check_counterexample as cc  # noqa: E402
import check_verify as cv  # noqa: E402
from check_translate import lean_environment  # noqa: E402


def main():
    args = sys.argv[1:]
    if len(args) != 6:
        print(__doc__)
        return 2
    out = Path(args[5])
    out.mkdir(parents=True, exist_ok=True)
    shop = Path(args[4]).resolve()
    formal = REPO / "formal"
    r = cv.Runner(args[0], args[1], args[2], args[3], shop, lean_environment(formal))
    with tempfile.TemporaryDirectory(prefix="flowtract-e5-prototype-") as tmp:
        s = cc.Scenes(r, cv.Made(Path(tmp) / "projects", shop, formal), out)
        project = s.project("dataform", "valid-orders", "Shop")
        pipeline = r.pipeline("dataform", project)
        code, text_out, _ = r.run("verify", pipeline)
        jcode, json_out, _ = r.run("verify", [*pipeline, "--format", "json"])
        print(f"valid-orders: exit {code} (text), {jcode} (json)")
        (out / "valid-orders.txt").write_bytes(text_out)
        (out / "valid-orders.json").write_bytes(json_out)
        s.scene1()
        s.scene3()
        s.scene6()
    print(f"{r.runs} runs of flowtract-dev; failed checks of the scene generators: {len(cv.FAILURES)}")
    for f in cv.FAILURES:
        print("  -", f)
    return 1 if cv.FAILURES or code != 0 or jcode != 0 else 0


if __name__ == "__main__":
    sys.exit(main())
