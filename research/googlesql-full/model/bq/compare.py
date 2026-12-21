"""python bq/compare.py [dir]: compare answers.json (BigQuery, observed) with expected.json (the model).

An answer agrees if it is one of the permitted results as a multiset of rows, or a failure
where the model permits one. Agreement of a finite number of runs is not a proof.
"""
import json, pathlib, sys

d = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).parent
answers = json.loads((d / "answers.json").read_text(encoding="utf-8"))
canon = lambda rows: sorted(json.dumps(r, ensure_ascii=True) for r in rows)
agree, bad, unmodelled, missing = 0, [], [], []
failed_where_both, succeeded_where_both = [], []
for e in json.loads((d / "expected.json").read_text(encoding="utf-8")):
    n = e["name"]
    a = answers.get(n)
    if a is None:
        missing.append(n)
    elif not e["modelled"]:
        unmodelled.append(n)
    else:
        ok = canon(a["rows"]) in [canon(r) for r in e["results"]] if a["ok"] else e["error"]
        if ok:
            agree += 1
        else:
            bad.append(n)
        if e["error"] and e["results"]:
            (succeeded_where_both if a["ok"] else failed_where_both).append(n)
print(f"agree {agree}, disagree {len(bad)} {bad}, not modelled {len(unmodelled)}, missing {missing}")
print("model permits failure and success; observed success:", succeeded_where_both)
print("model permits failure and success; observed failure:", failed_where_both)
sys.exit(1 if bad or missing else 0)
