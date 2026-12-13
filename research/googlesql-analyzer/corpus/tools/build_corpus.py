#!/usr/bin/env python3
"""Builds the shared SQL corpus (schema.json, cases/*.sql, cases.json).

usage: python build_corpus.py <corpus dir> <path of testdata/shop in the Flowtract repository>

Everything is fictional. Standard library only; deterministic.
"""
import json, os, sys
from corpus_cases import CASES, T, P, A, SYN, SEM


def col(n, t, mode="NULLABLE", **kw):
    d = {"name": n, "type": t, "mode": mode}; d.update(kw); return d

ORD = [col("order_id", "INT64"), col("customer_id", "INT64"), col("amount_cents", "INT64"),
       col("is_cancelled", "BOOL"), col("ordered_at", "TIMESTAMP"), col("updated_at", "TIMESTAMP")]
EVT = [col("event_id", "INT64"), col("order_id", "INT64"), col("event_type", "STRING"), col("occurred_at", "TIMESTAMP")]

SCHEMA = {
    "project": P,
    "tables": [
        {"dataset": "raw", "name": "orders", "kind": "table", "columns": ORD},
        {"dataset": "raw", "name": "customers", "kind": "table", "columns": [
            col("customer_id", "INT64"), col("country", "STRING"), col("is_test", "BOOL")]},
        {"dataset": "raw", "name": "order_events", "kind": "table", "columns": EVT},
        {"dataset": "raw", "name": "products", "kind": "table", "columns": [
            col("product_id", "INT64", "REQUIRED"), col("name", "STRING"), col("price", "NUMERIC"),
            col("weight_kg", "FLOAT64"), col("released_on", "DATE"),
            col("tags", "ARRAY<STRING>", "REPEATED", element_type="STRING"),
            col("dims", "STRUCT<w INT64, h INT64>", fields=[col("w", "INT64"), col("h", "INT64")]),
            col("attrs", "JSON")]},
        {"dataset": "raw", "name": "order_items", "kind": "table", "columns": [
            col("order_id", "INT64"), col("product_id", "INT64"), col("quantity", "INT64"), col("unit_price", "NUMERIC")]},
        {"dataset": "raw", "name": "page_views", "kind": "table", "partitioning": "ingestion_time_day",
         "pseudo_columns": [col("_PARTITIONTIME", "TIMESTAMP"), col("_PARTITIONDATE", "DATE")],
         "columns": [col("view_id", "INT64"), col("url", "STRING")]},
        {"dataset": "raw", "name": "events_20260101", "kind": "table", "wildcard_family": "events_",
         "columns": [col("event_id", "INT64"), col("payload", "STRING")]},
        {"dataset": "raw", "name": "events_20260102", "kind": "table", "wildcard_family": "events_",
         "columns": [col("event_id", "INT64"), col("payload", "STRING")]},
        {"dataset": "staging", "name": "stg_orders", "kind": "view", "columns": [
            col("order_id", "INT64"), col("customer_id", "INT64"), col("amount_cents", "INT64"),
            col("order_date", "DATE"), col("updated_at", "TIMESTAMP")]},
        {"dataset": "staging", "name": "stg_customers", "kind": "view", "columns": [
            col("customer_id", "INT64"), col("country", "STRING")]},
        {"dataset": "staging", "name": "order_events_log", "kind": "table", "columns": EVT},
        {"dataset": "mart", "name": "valid_orders", "kind": "table", "columns": ORD[:3]},
        {"dataset": "mart", "name": "daily_revenue", "kind": "table", "columns": [
            col("order_date", "DATE"), col("revenue_cents", "INT64"), col("order_count", "INT64")]},
        {"dataset": "mart", "name": "customer_revenue", "kind": "table", "columns": [
            col("customer_id", "INT64"), col("country", "STRING"), col("revenue_cents", "INT64")]},
        {"dataset": "mart", "name": "orders_current", "kind": "table", "columns": ORD[:4] + [ORD[5]]},
        {"dataset": "mart", "name": "event_type_counts", "kind": "table", "columns": [
            col("event_type", "STRING"), col("event_count", "INT64")]},
        {"dataset": "mart", "name": "shipped_events", "kind": "table", "columns": [EVT[0], EVT[1], EVT[3]]},
        {"dataset": "mart", "name": "order_ids_seen", "kind": "table", "columns": [col("order_id", "INT64")]},
        {"dataset": "mart", "name": "events_protected", "kind": "table", "columns": [EVT[0], EVT[1], EVT[3]]},
    ],
    "functions": [
        {"dataset": "lib", "name": "cents_to_units", "language": "SQL",
         "arguments": [{"name": "cents", "type": "INT64"}], "returns": "NUMERIC",
         "body": "CAST(cents AS NUMERIC) / 100"},
    ],
    "sample_rows": {
        "raw.orders": [
            [1, 10, 1200, False, "2026-01-01 10:00:00+00", "2026-01-01 10:00:00+00"],
            [2, 10, None, False, "2026-01-02 11:00:00+00", "2026-01-03 09:00:00+00"],
            [3, None, 0, True, "2026-01-02 12:00:00+00", None]],
        "raw.customers": [[10, "JP", False], [11, None, None], [12, "US", True]],
        "raw.order_events": [
            [100, 1, "paid", "2026-01-01 10:05:00+00"], [101, 1, "shipped", "2026-01-02 08:00:00+00"],
            [102, None, None, None]],
        "raw.order_items": [[1, 500, 2, "5.50"], [1, 501, None, "1.00"], [2, 500, 1, None]],
    },
}


def subst(sql):
    for k in sorted(T, key=len, reverse=True):
        sql = sql.replace("<<%s>>" % k, "`%s.%s`" % (P, T[k]))
    assert "<<" not in sql, sql
    return sql


def fixture_cases(shop):
    """The compiled SQL of the fixture project as the artifacts have it (surrounding blank lines stripped)."""
    out = []
    d = json.load(open(os.path.join(shop, "artifacts", "real", "dataform", "compile.json"), encoding="utf-8"))
    standalone_errors = {"events_incremental_ops": "watermark", "orders_with_ops": "cutoff"}
    for t in sorted(d["tables"], key=lambda t: (t["target"]["schema"], t["target"]["name"])):
        n = t["target"]["name"]
        for key, tag in (("query", "create"), ("incrementalQuery", "incremental")):
            q = t.get(key)
            if not q:
                continue
            if key == "incrementalQuery" and q.strip() == t["query"].strip():
                continue
            exp, note = A, None
            if n in standalone_errors:
                exp = SEM
                note = ("reads the script variable `%s` that a pre-operation declares; as a statement of its own "
                        "the name is unknown" % standalone_errors[n])
            out.append(dict(name="fx_dataform_%s_%s" % (n, tag), category="fixture_dataform",
                            tests="compiled SQL of the Dataform fixture: %s.%s (%s, %s)" % (
                                t["target"]["schema"], n, t.get("type"), key),
                            expected=exp, sql=q.strip("\n"), cols=None, note=note, run=False, params=None))
    base = os.path.join(shop, "artifacts", "real", "dbt")

    def rd(p):
        return open(p, encoding="utf-8", newline="").read().replace("\r\n", "\n")
    for state, tag in (("creation", "create"), ("incremental", "incremental")):
        root = os.path.join(base, state, "compiled", "shop", "models")
        for sub in ("staging", "mart", "branch_deps"):
            for fn in sorted(os.listdir(os.path.join(root, sub))):
                q = rd(os.path.join(root, sub, fn))
                if state == "incremental" and q == rd(os.path.join(base, "creation", "compiled", "shop", "models", sub, fn)):
                    continue
                out.append(dict(name="fx_dbt_%s_%s" % (fn[:-4], tag), category="fixture_dbt",
                                tests="compiled SQL of the dbt fixture: models/%s/%s (%s compile)" % (sub, fn, state),
                                expected=A, sql=q.strip("\n"), cols=None, note=None, run=False, params=None))
    return out


def main():
    corpus, shop = sys.argv[1], sys.argv[2]
    os.makedirs(os.path.join(corpus, "cases"), exist_ok=True)
    for f in os.listdir(os.path.join(corpus, "cases")):
        os.remove(os.path.join(corpus, "cases", f))
    with open(os.path.join(corpus, "schema.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(SCHEMA, f, indent=1); f.write("\n")
    allc = CASES + fixture_cases(shop)
    names = set()
    index = []
    for i, c in enumerate(allc, 1):
        assert c["name"] not in names, c["name"]; names.add(c["name"])
        fn = "%03d_%s.sql" % (i, c["name"])
        sql = c["sql"] if c["name"].startswith("fx_") else subst(c["sql"])
        with open(os.path.join(corpus, "cases", fn), "w", encoding="utf-8", newline="\n") as f:
            f.write(sql + "\n")
        e = {"id": "%03d" % i, "file": "cases/" + fn, "category": c["category"], "tests": c["tests"],
             "expected": c["expected"]}
        if c["expected"] == A:
            e["expected_columns"] = ([{"name": n, "type": t} for n, t in c["cols"]] if c["cols"] else None)
            e["expected_columns_source"] = "expected from docs" if c["cols"] else "not stated"
        if c["note"]: e["note"] = c["note"]
        if c["params"]: e["parameters"] = c["params"]
        if c["run"]: e["run_for_values"] = True
        index.append(e)
    with open(os.path.join(corpus, "cases.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(index, f, indent=1); f.write("\n")
    print(len(index), "cases")


if __name__ == "__main__":
    main()
