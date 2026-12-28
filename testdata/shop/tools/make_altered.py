#!/usr/bin/env python3
"""Derives the altered (negative-case) artifacts from the real ones.

    python testdata/shop/tools/make_altered.py

Reads  testdata/shop/artifacts/real/             (exact CLI output; never modified here;
                                                  of dbt only `creation`, `incremental`
                                                  and `full-refresh`)
Writes testdata/shop/artifacts/altered/          (rewritten from scratch on every run;
                                                  not committed: .gitignore)
       testdata/shop/artifacts/ALTERED-CASES.md  (the list of the cases; committed)

An output directory other than artifacts/altered/ can be named as the only argument (it
must not exist or must be empty); ALTERED-CASES.md is then not rewritten.

Standard library only, deterministic: the same real artifacts give the same bytes.
Every altered artifact is listed in ALTERED-CASES.md with a one-line description and the
outcome of `flowtract read` for it. None of them was produced by Dataform or dbt.

Every dbt case is a complete triple `creation/` + `incremental/` + `full-refresh/`
(manifest.json, run_results.json, compiled/), to be given as --compiled,
--compiled-incremental and --compiled-full-refresh, so that a case is rejected for its
own defect and not for a missing file or for results that do not fit together.

What the cases are kept for (owner directive 2026-12-14, development principle on the
tests of Flowtract itself): they carry one defect each through the real path - files,
strict JSON parsing and hand-over of the shell, transport of the reader - to see that the
judgement of the reader arrives as the exit code, and they are representative examples
of how the reading rules meet artifacts of the real shape. They are not a test of the
logic of the judgement, which is a definition of the formal specification with its
theorems. A second case that differs from a kept one only in which instance of the same
theorem of the specification it is, is therefore not generated: a dependency target
that nothing has, added to a node (the kept `dangling-dependency` is the same defect,
`Adapter.problems` / `Adapter.read_delivered`); `args.select` (the kept `args-defer` is
the same rule, `Dbt.run_unusable`); a full-refresh result without the recorded flag (the
real incremental result given as the full-refresh result, listed among the readings of
real artifacts, is the same rule, `Dbt.wrong_role_unusable`).
"""
import copy
import json
import shutil
import sys
from pathlib import Path

SHOP = Path(__file__).resolve().parent.parent
REAL = SHOP / "artifacts" / "real"
DEFAULT_OUT = SHOP / "artifacts" / "altered"
OUT = DEFAULT_OUT

INDEX = []  # (path relative to altered/, derived from, description)

# The outcome of `flowtract read` for each case: exit code, the --target the case is read
# with ("" = none), and the class its author proposed before the reader existed where
# that differs ("" = the same). The codes are what the reader of the formal specification
# answered when this list was last updated (scripts/check_read.py compares every run with
# it); they are observations of that reader, not decisions made here.
INPUT = "unusable input (3)"
UNSUPPORTED = "unsupported (4)"
DELIVERED = "delivered (0)"
VALID_ORDERS = "flowtract-fixture.mart.valid_orders"
ORDERS_CURRENT = "flowtract-fixture.mart.orders_current"
ALONE = "`--compiled`, no `--compiled-incremental`"
CREATION_ALONE = "The real creation set: the incremental SQL of the incremental models is not given."
PAIR = "`--compiled` and `--compiled-incremental`, no `--compiled-full-refresh`"
PAIR_ALONE = ("The real creation and incremental sets without the full-refresh set: the full-refresh "
              "SQL of the incremental models whose full refresh is allowed is not given.")
TRIPLE = "`--compiled`, with `dbt/incremental/` and `dbt/full-refresh/`"
TRIPLE_WHAT = "The real creation set, read with the real incremental and full-refresh sets."
EVENTS_LOG = "flowtract-fixture.staging.order_events_log"
# (artifact below real/, what it is, read as, target, outcome, earlier proposal);
# scripts/check_read.py knows the readings by the artifact and the text of "read as".
REAL_CASES = [
    ("dataform/compile-with-errors.json",
     "The compile result of a project that does not compile (`graphErrors`).",
     "`--compiled`", "", INPUT, ""),
    ("dbt/incremental-empty-flag/",
     "Compiled with `--empty`: every `ref` and `source` is rewritten into an empty subquery.",
     "`--compiled-incremental`, with `dbt/creation/` as `--compiled`", "", INPUT, ""),
    ("dbt/parse/",
     "`dbt parse` only: a manifest without compiled SQL and without run results.",
     "`--compiled`, with `dbt/incremental/` as `--compiled-incremental`", "", INPUT, ""),
    ("dbt/creation/", CREATION_ALONE, ALONE, "", DELIVERED, INPUT),
    ("dbt/creation/", CREATION_ALONE, ALONE, VALID_ORDERS, DELIVERED, INPUT),
    ("dbt/creation/", CREATION_ALONE, ALONE, "flowtract-fixture.staging.order_events_log", INPUT, ""),
    ("dbt/creation/",
     "The real creation set given twice: one compile result cannot be both states.",
     "`--compiled` and `--compiled-incremental` (the same directory)", "", INPUT, ""),
    ("dbt/creation/", PAIR_ALONE, PAIR, "", DELIVERED, ""),
    ("dbt/creation/", PAIR_ALONE, PAIR, VALID_ORDERS, DELIVERED, ""),
    ("dbt/creation/", PAIR_ALONE, PAIR, EVENTS_LOG, INPUT, ""),
    ("dbt/creation/", PAIR_ALONE, PAIR, "flowtract-fixture.mart.events_protected", DELIVERED, ""),
    ("dbt/creation/", TRIPLE_WHAT, TRIPLE, "flowtract-fixture.mart.events_since_cutoff", DELIVERED, ""),
    ("dbt/creation/", TRIPLE_WHAT, TRIPLE, "flowtract-fixture.mart.events_protected_flag_branch", UNSUPPORTED, ""),
    ("dbt/creation/", TRIPLE_WHAT, TRIPLE, "flowtract-fixture.mart.orders_flag_table", UNSUPPORTED, ""),
    ("dbt/full-refresh/",
     "Compiled with `--full-refresh`, given as the incremental state: the recorded flag does not fit the role.",
     "`--compiled-incremental`, with `dbt/creation/` as `--compiled`", "", INPUT, ""),
    ("dbt/incremental/",
     "Compiled without `--full-refresh`, given as the full-refresh result (with another copy of itself "
     "it would also be the same invocation; here with the real creation set only).",
     "`--compiled-full-refresh`, with `dbt/creation/` as `--compiled`", "", INPUT, ""),
    ("dataform/compile.json",
     "The real compile result: `mart.jit_event_summary` is compiled at run time (`jitCode`), the "
     "artifact has no query for it. `read` carries the table with its program; `translate` asks for an "
     "external contract and refuses the target without one (4; TRANSLATE-CASES.md).",
     "`--compiled`", "flowtract-fixture.mart.jit_event_summary", DELIVERED, ""),
    ("dataform/compile.json",
     "The real compile result: the SQL of the view `mart.daily_revenue_ambiguous` "
     "(`definitions/invalid/`) is invalid in BigQuery (the column `amount_cents` is ambiguous). "
     "`read` analyses no SQL, so the reading is delivered. `flowtract translate` refuses this "
     "target as outside the supported range (4; TRANSLATE-CASES.md) - in the present version "
     "already because of a node the view depends on (`staging.stg_orders`, an expression of type "
     "DATE), so the analysis does not reach the ambiguous column itself.",
     "`--compiled`", "flowtract-fixture.mart.daily_revenue_ambiguous", DELIVERED, ""),
]
EXPECTED = {
    "dataform/dangling-dependency.json": (INPUT, "", ""),
    "dataform/missing-query.json": (INPUT, "", ""),
    "dataform/duplicate-target.json": (INPUT, "", ""),
    "dataform/dependency-cycle.json": (INPUT, "", ""),
    "dataform/incremental-query-missing.json": (INPUT, "", ""),
    "dataform/unknown-table-type.json": (UNSUPPORTED, VALID_ORDERS, ""),
    "dataform/type-and-enum-type-disagree.json": (INPUT, "", ""),
    "dataform/unknown-incremental-strategy.json": (UNSUPPORTED, ORDERS_CURRENT, ""),
    "dataform/unknown-core-version.json": (DELIVERED, "", UNSUPPORTED),
    "dataform/blank-core-version.json": (INPUT, "", ""),
    "dataform/core-version-without-digit.json": (INPUT, "", ""),
    "dataform/unknown-top-level-key.json": (UNSUPPORTED, "", ""),
    "dataform/source-and-table.json": (INPUT, "", ""),
    "dataform/truncated.json": (INPUT, "", ""),
    "dataform/not-json.json": (INPUT, "", ""),
    "dataform/number-huge-exponent.json": (INPUT, "", ""),
    "dataform/empty-query.json": (INPUT, "", ""),
    "dataform/unknown-nested-key.json": (UNSUPPORTED, VALID_ORDERS, ""),
    "dataform/jit-compilation-mode.json": (UNSUPPORTED, VALID_ORDERS, ""),
    "dataform/duplicate-key-columns.json": (DELIVERED, ORDERS_CURRENT, UNSUPPORTED),
    "dataform/settings-accepted.json": (DELIVERED, VALID_ORDERS, ""),
    "dataform/partition-expiration.json": (DELIVERED, VALID_ORDERS, ""),
    "dbt/dangling-dependency/": (INPUT, "", ""),
    "dbt/node-not-compiled/": (INPUT, "", ""),
    "dbt/duplicate-relation/": (INPUT, "", ""),
    "dbt/dependency-cycle/": (INPUT, "", ""),
    "dbt/unknown-resource-type/": (UNSUPPORTED, VALID_ORDERS, ""),
    "dbt/unknown-materialization/": (DELIVERED, VALID_ORDERS, ""),
    "dbt/settings-accepted/": (DELIVERED, VALID_ORDERS, ""),
    "dbt/hook-rendered-at-run-time/": (UNSUPPORTED, VALID_ORDERS, ""),
    "dbt/own-config-key/": (DELIVERED, VALID_ORDERS, ""),
    "dbt/own-config-key-unconfirmed-version/": (DELIVERED, VALID_ORDERS, ""),
    "dbt/unknown-schema-version/": (INPUT, "", UNSUPPORTED),
    "dbt/other-adapter/": (INPUT, "", UNSUPPORTED),
    "dbt/source-and-model/": (UNSUPPORTED, VALID_ORDERS, ""),
    "dbt/empty-compiled-code/": (INPUT, "", ""),
    "dbt/macro-override-merge/": (DELIVERED, "", UNSUPPORTED),
    "dbt/is-incremental-override/": (DELIVERED, "", UNSUPPORTED),
    "dbt/package-macro-star/": (DELIVERED, "", ""),
    "dbt/args-defer/": (INPUT, "", ""),
    "dbt/duplicate-json-key/": (INPUT, "", ""),
    "dbt/truncated/": (INPUT, "", ""),
    "dbt/compiled-file-disagrees/": (INPUT, "", ""),
    "dbt/compiled-file-missing/": (INPUT, "", ""),
    "dbt/pair-incremental-branch-missing/": (INPUT, "", ""),
    "dbt/pair-incremental-branch-not-rendered/": (DELIVERED, "", INPUT),
    "dbt/pair-different-column-order/": (INPUT, "", ""),
    "dbt/pair-different-project-state/": (INPUT, "", ""),
    "dbt/pair-different-macro/": (INPUT, "", ""),
    "dbt/pair-different-project/": (INPUT, "", ""),
    "dbt/pair-different-dbt-version/": (INPUT, "", ""),
    "dbt/creation-with-flag/": (INPUT, "", ""),
    "dbt/refresh-different-project-state/": (INPUT, "", ""),
    "dbt/refresh-code-missing/": (INPUT, "", ""),
    "dbt/hook-path-parent-segment/": (INPUT, "", ""),
    "dbt/unconfirmed-dbt-version/": (DELIVERED, "", ""),
    "dbt/dbt-version-without-digit/": (INPUT, "", ""),
    "dbt/blank-dbt-version/": (INPUT, "", ""),
}

# ---------------------------------------------------------------- writing

def write_bytes(rel, data):
    path = OUT / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def dataform_bytes(graph):
    # The Dataform CLI prints the graph with an indentation of four spaces.
    return (json.dumps(graph, indent=4, ensure_ascii=False) + "\n").encode("utf-8")


def dbt_bytes(manifest):
    # dbt writes the manifest on one line with the default separators.
    return json.dumps(manifest, ensure_ascii=False).encode("utf-8")


def entry(rel, source, description):
    INDEX.append((rel, source, description))


# ---------------------------------------------------------------- Dataform

DF_SOURCE = "real/dataform/compile.json"


def df_load():
    return json.loads((REAL / "dataform" / "compile.json").read_text(encoding="utf-8"))


def df_table(graph, schema, name):
    for t in graph["tables"]:
        if t["target"]["schema"] == schema and t["target"]["name"] == name:
            return t
    raise KeyError((schema, name))


def df_case(name, description, change):
    graph = df_load()
    change(graph)
    rel = f"dataform/{name}.json"
    write_bytes(rel, dataform_bytes(graph))
    entry(rel, DF_SOURCE, description)


def df_remove_stg_orders(g):
    gone = {"schema": "staging", "name": "stg_orders"}
    g["tables"] = [t for t in g["tables"]
                   if (t["target"]["schema"], t["target"]["name"]) != ("staging", "stg_orders")]
    g["targets"] = [t for t in g["targets"]
                    if (t["schema"], t["name"]) != (gone["schema"], gone["name"])]


def df_no_query(g):
    del df_table(g, "mart", "valid_orders")["query"]


def df_duplicate(g):
    t = copy.deepcopy(df_table(g, "mart", "daily_revenue"))
    t["query"] = "\n\nSELECT 1 AS order_date, 2 AS revenue_cents, 3 AS order_count\n"
    g["tables"].append(t)


def df_cycle(g):
    stg = df_table(g, "staging", "stg_orders")
    stg["dependencyTargets"].append(copy.deepcopy(df_table(g, "mart", "daily_revenue")["target"]))
    stg["query"] = stg["query"].replace(
        "WHERE NOT is_cancelled",
        "WHERE NOT is_cancelled\n  AND DATE(ordered_at) IN "
        "(SELECT order_date FROM `flowtract-fixture.mart.daily_revenue`)")


def df_no_incremental_query(g):
    del df_table(g, "staging", "order_events_log")["incrementalQuery"]


def df_unknown_type(g):
    t = df_table(g, "mart", "valid_orders")
    t["type"] = "external"
    t["enumType"] = "EXTERNAL"


def df_type_disagrees(g):
    df_table(g, "mart", "valid_orders")["enumType"] = "INCREMENTAL"


def df_unknown_version(g):
    g["dataformCoreVersion"] = "99.0.0"


def df_blank_version(g):
    g["dataformCoreVersion"] = " "


def df_version_without_digit(g):
    g["dataformCoreVersion"] = "\u00a0"


def df_unknown_top_level(g):
    g["futureActions"] = [{"target": {"schema": "mart", "name": "future",
                                      "database": "flowtract-fixture"}}]


def df_source_and_table(g):
    t = copy.deepcopy(df_table(g, "mart", "valid_orders"))
    t["target"] = {"schema": "raw", "name": "orders", "database": "flowtract-fixture"}
    t["canonicalTarget"] = dict(t["target"])
    t["dependencyTargets"] = []
    t["query"] = "\n\nSELECT 1 AS order_id\n"
    g["tables"].append(t)


def df_unknown_strategy(g):
    df_table(g, "mart", "orders_current")["incrementalStrategy"] = "DELETE_INSERT"


def df_empty_query(g):
    df_table(g, "mart", "valid_orders")["query"] = ""


def df_nested_unknown_key(g):
    df_table(g, "mart", "valid_orders")["target"]["futureKey"] = "x"


def df_settings(g):
    t = df_table(g, "mart", "valid_orders")
    t["tags"] = ["daily"]
    t["bigquery"] = {"labels": {"team": "shop"}, "clusterBy": ["order_id"]}


def df_expiration(g):
    t = df_table(g, "mart", "valid_orders")
    t["bigquery"] = {"partitionBy": "order_date", "partitionExpirationDays": 30}


def df_jit(g):
    # The value is the one the real artifact has for mart.jit_event_summary; here it is
    # written on a table that also has a query.
    df_table(g, "mart", "valid_orders")["actionDescriptor"]["compilationMode"] = "ACTION_COMPILATION_MODE_JIT"


def df_duplicate_key_columns(g):
    df_table(g, "mart", "orders_current")["uniqueKey"] = ["order_id", "order_id"]


def dataform_cases():
    df_case("dangling-dependency",
            "The view staging.stg_orders is removed although mart.daily_revenue and others depend on it.",
            df_remove_stg_orders)
    df_case("missing-query",
            "The table mart.valid_orders has no `query` (no compiled SQL).",
            df_no_query)
    df_case("duplicate-target",
            "Two tables have the target mart.daily_revenue, with different queries.",
            df_duplicate)
    df_case("dependency-cycle",
            "staging.stg_orders depends on mart.daily_revenue, which depends on staging.stg_orders.",
            df_cycle)
    df_case("incremental-query-missing",
            "The incremental table staging.order_events_log has no `incrementalQuery`.",
            df_no_incremental_query)
    df_case("unknown-table-type",
            "mart.valid_orders has the unknown type `external` / enumType `EXTERNAL`.",
            df_unknown_type)
    df_case("type-and-enum-type-disagree",
            "mart.valid_orders has type `table` but enumType `INCREMENTAL`.",
            df_type_disagrees)
    df_case("unknown-incremental-strategy",
            "mart.orders_current has the unknown incrementalStrategy `DELETE_INSERT`.",
            df_unknown_strategy)
    df_case("unknown-core-version",
            "dataformCoreVersion is 99.0.0 (a version that was not examined; every key of the "
            "document is one the reading rules know, so it is read with a warning).",
            df_unknown_version)
    df_case("blank-core-version",
            "dataformCoreVersion is a blank text: the document names no tool version, which is "
            "its provenance.", df_blank_version)
    df_case("core-version-without-digit",
            "dataformCoreVersion is one no-break space (U+00A0): a text without any digit names "
            "no tool version.", df_version_without_digit)
    df_case("unknown-top-level-key",
            "The graph has an unknown top-level list of actions, `futureActions`.",
            df_unknown_top_level)
    df_case("source-and-table",
            "raw.orders is a declaration (source) and also the target of a table.",
            df_source_and_table)

    raw = (REAL / "dataform" / "compile.json").read_bytes()
    write_bytes("dataform/truncated.json", raw[: len(raw) * 3 // 5])
    entry("dataform/truncated.json", DF_SOURCE,
          "The first three fifths of the bytes: not valid JSON.")
    write_bytes("dataform/not-json.json", b"Compiling...\n\nCompiled 24 action(s).\n")
    entry("dataform/not-json.json", "(written by the script)",
          "Human-readable CLI output instead of JSON (`--json` forgotten).")

    marker = b'"dataformCoreVersion"'
    assert raw.count(marker) == 1
    write_bytes("dataform/number-huge-exponent.json",
                raw.replace(marker, b'"zzNumber":1e999999999,' + marker))
    entry("dataform/number-huge-exponent.json", DF_SOURCE,
          "A member `zzNumber` with the number `1e999999999` is inserted: a number the reader "
          "cannot represent. The strict JSON parsing of the shell refuses a number whose exponent "
          "has more than four digits.")

    df_case("empty-query", "The table mart.valid_orders has the empty `query`.", df_empty_query)
    df_case("unknown-nested-key",
            "The `target` of mart.valid_orders has the unknown key `futureKey`.",
            df_nested_unknown_key)
    df_case("jit-compilation-mode",
            "The `actionDescriptor` of mart.valid_orders has `compilationMode` "
            "`ACTION_COMPILATION_MODE_JIT` (compilation at run time) although the table has a "
            "`query`.", df_jit)
    df_case("duplicate-key-columns",
            "mart.orders_current has the uniqueKey `[order_id, order_id]`.",
            df_duplicate_key_columns)
    df_case("settings-accepted",
            "mart.valid_orders has tags, `bigquery.labels` and `bigquery.clusterBy`: settings with "
            "no effect on the result, or with a fact to confirm outside.", df_settings)
    df_case("partition-expiration",
            "mart.valid_orders is partitioned and has `bigquery.partitionExpirationDays` 30: rows "
            "disappear by age; the model allows the loss of every row that can be old enough.", df_expiration)


# ---------------------------------------------------------------- dbt

def dbt_load(variant):
    return json.loads((REAL / "dbt" / variant / "manifest.json").read_text(encoding="utf-8"))


def dbt_complete(variant, rel_dir, manifest_bytes=None):
    """A complete artifact directory: the real set `variant`, with another manifest if given."""
    shutil.copytree(REAL / "dbt" / variant, OUT / rel_dir)
    if manifest_bytes is not None:
        (OUT / rel_dir / "manifest.json").write_bytes(manifest_bytes)


VARIANTS = ("creation", "incremental", "full-refresh")


def dbt_both(name, description, change, files=None):
    """The same change in the three artifacts: a complete triple that agrees with itself,
    so that the comparison of the compile results is not what rejects the case."""
    rel = f"dbt/{name}"
    for variant in VARIANTS:
        manifest = dbt_load(variant)
        change(manifest)
        dbt_complete(variant, f"{rel}/{variant}", dbt_bytes(manifest))
        if files:
            files(f"{rel}/{variant}")
    entry(rel + "/", "real/dbt/creation/, real/dbt/incremental/ and real/dbt/full-refresh/ "
          "(the same change in all three)", description)


def dbt_creation_only(name, description, manifest_bytes=None, files=None):
    """A defect of the creation artifact alone; the other two artifacts are the real ones."""
    rel = f"dbt/{name}"
    dbt_complete("creation", f"{rel}/creation", manifest_bytes)
    dbt_complete("incremental", f"{rel}/incremental")
    dbt_complete("full-refresh", f"{rel}/full-refresh")
    if files:
        files(f"{rel}/creation")
    entry(rel + "/", "real/dbt/creation/; real/dbt/incremental/ and real/dbt/full-refresh/ unchanged",
          description)


def compiled_file(rel_dir, node):
    return OUT / rel_dir / "compiled" / "shop" / "models" / node


def dbt_remove_stg_orders(m):
    del m["nodes"]["model.shop.stg_orders"]


def dbt_not_compiled(m):
    n = m["nodes"]["model.shop.valid_orders"]
    n["compiled"] = False
    del n["compiled_code"]
    n["compiled_path"] = None


def dbt_duplicate_relation(m):
    n = copy.deepcopy(m["nodes"]["model.shop.daily_revenue"])
    n["unique_id"] = "model.shop.daily_revenue_copy"
    n["name"] = "daily_revenue_copy"
    n["fqn"] = ["shop", "mart", "daily_revenue_copy"]
    # database, schema, alias and relation_name stay those of mart.daily_revenue
    m["nodes"]["model.shop.daily_revenue_copy"] = n


def dbt_cycle(m):
    m["nodes"]["model.shop.stg_orders"]["depends_on"]["nodes"].append("model.shop.daily_revenue")
    m["nodes"]["model.shop.stg_orders"]["refs"].append(
        {"name": "daily_revenue", "package": None, "version": None})
    m["parent_map"]["model.shop.stg_orders"].append("model.shop.daily_revenue")
    m["child_map"]["model.shop.daily_revenue"].append("model.shop.stg_orders")


def dbt_unknown_resource_type(m):
    m["nodes"]["model.shop.valid_orders"]["resource_type"] = "future_model"


def dbt_unknown_schema_version(m):
    m["metadata"]["dbt_schema_version"] = "https://schemas.getdbt.com/dbt/manifest/v99.json"


def dbt_unknown_materialization(m):
    m["nodes"]["model.shop.valid_orders"]["config"]["materialized"] = "future_table"


def dbt_settings(m):
    n = m["nodes"]["model.shop.valid_orders"]
    n["config"].update({
        "tags": ["daily"], "labels": {"team": "shop"}, "cluster_by": ["order_id"],
        "persist_docs": {"relation": True, "columns": True},
        "sql_header": "CREATE TEMP FUNCTION one() AS (1);",
        "contract": {"enforced": True, "alias_types": True}})
    n["contract"] = {"enforced": True, "alias_types": True, "checksum": None}
    for name, c in n["columns"].items():
        c["data_type"] = {"order_id": "int64", "amount_cents": "int64"}.get(name, "string")
    n["columns"]["order_id"]["constraints"] = [
        {"type": "not_null", "name": None, "expression": None, "warn_unenforced": True,
         "warn_unsupported": True, "to": None, "to_columns": []}]


def dbt_hook_jinja(m):
    m["nodes"]["model.shop.valid_orders"]["config"]["post-hook"] = [
        {"sql": "INSERT INTO `flowtract-fixture`.mart.run_log (event) VALUES ('{{ run_started_at }}')",
         "transaction": True, "index": None}]


def dbt_own_key(m):
    m["nodes"]["model.shop.valid_orders"]["config"]["shop_owner"] = "team-orders"


def dbt_own_key_other_version(m):
    dbt_own_key(m)
    m["metadata"]["dbt_version"] = "1.11.0"


def dbt_other_adapter(m):
    m["metadata"]["adapter_type"] = "snowflake"


def dbt_source_and_model(m):
    n = copy.deepcopy(m["nodes"]["model.shop.valid_orders"])
    n["unique_id"] = "model.shop.orders"
    n["name"] = "orders"
    n["alias"] = "orders"
    n["schema"] = "raw"
    n["fqn"] = ["shop", "mart", "orders"]
    n["relation_name"] = m["sources"]["source.shop.raw.orders"]["relation_name"]
    n["depends_on"]["nodes"] = []
    n["sources"] = []
    n["compiled_code"] = "\n\nSELECT 1 AS order_id\n"
    n["path"] = "mart\\orders.sql"
    n["original_file_path"] = "models\\mart\\orders.sql"
    n["compiled_path"] = n["compiled_path"].replace("valid_orders.sql", "orders.sql")
    m["nodes"]["model.shop.orders"] = n


def dbt_source_and_model_file(rel_dir):
    # the compiled file of the added model, so that the file check is not what rejects
    compiled_file(rel_dir, "mart/orders.sql").write_bytes(b"\r\n\r\nSELECT 1 AS order_id\r\n")


def dbt_cases():
    dbt_both("dangling-dependency",
             "The node model.shop.stg_orders is removed although model.shop.daily_revenue "
             "and others depend on it.", dbt_remove_stg_orders)
    dbt_both("node-not-compiled",
             "model.shop.valid_orders is not compiled: `compiled` false, no `compiled_code`.",
             dbt_not_compiled)
    dbt_both("duplicate-relation",
             "A second model, model.shop.daily_revenue_copy, has the relation of "
             "mart.daily_revenue (same database, schema, alias, relation_name).",
             dbt_duplicate_relation)
    dbt_both("dependency-cycle",
             "model.shop.stg_orders depends on model.shop.daily_revenue, which depends on "
             "model.shop.stg_orders.", dbt_cycle)
    dbt_both("unknown-resource-type",
             "model.shop.valid_orders has the unknown resource_type `future_model`.",
             dbt_unknown_resource_type)
    dbt_both("unknown-materialization",
             "model.shop.valid_orders has a materialization that is not one of dbt, `future_table`: a macro of the project "
             "makes the table. `read` carries it with its code; `translate` asks for an external contract.",
             dbt_unknown_materialization)
    dbt_both("settings-accepted",
             "model.shop.valid_orders has tags, labels, `cluster_by`, `persist_docs`, a `sql_header` "
             "and an enforced contract with data types and a NOT NULL column.", dbt_settings)
    dbt_both("hook-rendered-at-run-time",
             "model.shop.valid_orders has a post-hook with `{{ run_started_at }}`: the text that is "
             "sent is known only when the model runs.", dbt_hook_jinja)
    dbt_both("own-config-key",
             "model.shop.valid_orders has the config key `shop_owner`, which the project invented.",
             dbt_own_key)
    dbt_both("own-config-key-unconfirmed-version",
             "The same key in artifacts of dbt 1.11.0, another version of dbt 1: accepted with a fact to "
             "confirm, because the key may be a setting of that version.", dbt_own_key_other_version)
    dbt_both("unknown-schema-version",
             "metadata.dbt_schema_version is manifest/v99 (a format that is not known).",
             dbt_unknown_schema_version)
    dbt_both("other-adapter",
             "metadata.adapter_type is `snowflake` (not the adapter the fixture was compiled with).",
             dbt_other_adapter)
    dbt_both("source-and-model",
             "The model model.shop.orders (with its compiled file) has the relation of the "
             "source raw.orders.", dbt_source_and_model, dbt_source_and_model_file)

    def empty_code(m):
        m["nodes"]["model.shop.valid_orders"]["compiled_code"] = ""

    dbt_both("empty-compiled-code",
             "model.shop.valid_orders has the empty `compiled_code` (and an empty compiled file).",
             empty_code,
             lambda rel_dir: compiled_file(rel_dir, "mart/valid_orders.sql").write_bytes(b""))

    def add_macro(package, name):
        def change(m):
            macro = copy.deepcopy(m["macros"]["macro.shop.generate_schema_name"])
            macro["name"] = name
            macro["package_name"] = package
            macro["unique_id"] = f"macro.{package}.{name}"
            macro["path"] = f"macros\\{name}.sql"
            macro["original_file_path"] = f"macros\\{name}.sql"
            macro["macro_sql"] = "{% macro " + name + "() %}{% endmacro %}"
            m["macros"][macro["unique_id"]] = macro
        return change

    dbt_both("macro-override-merge",
             "The project has the macro `bigquery__get_merge_sql` (macro.shop.bigquery__get_merge_sql): "
             "by its name it can replace the built-in macro that writes the MERGE statement.",
             add_macro("shop", "bigquery__get_merge_sql"))
    dbt_both("is-incremental-override",
             "The project has the macro `is_incremental` (macro.shop.is_incremental): by its name "
             "it can replace the built-in macro that chooses the branch.",
             add_macro("shop", "is_incremental"))
    dbt_both("package-macro-star",
             "The invented package `shop_utils` has the macro `default__star` "
             "(macro.shop_utils.default__star): no built-in macro of dbt or dbt-bigquery is named "
             "`star`, so nothing built-in is replaced.", add_macro("shop_utils", "default__star"))

    def run_args(key, value):
        def files(rel_dir):
            path = OUT / rel_dir / "run_results.json"
            results = json.loads(path.read_text(encoding="utf-8"))
            results["args"][key] = value
            path.write_bytes(json.dumps(results, ensure_ascii=False).encode("utf-8"))
        return files

    dbt_both("args-defer", "run_results.json says the compile was made with `args.defer: true`.",
             lambda m: None, run_args("defer", True))

    # A key that occurs twice in the JSON text of `nodes` (two different bodies).
    m = dbt_load("creation")
    second = copy.deepcopy(m["nodes"]["model.shop.valid_orders"])
    second["compiled_code"] = "\n\nSELECT 1 AS order_id\n"
    m["nodes"]["@@DUPLICATE@@"] = second
    text = json.dumps(m, ensure_ascii=False)
    assert text.count('"@@DUPLICATE@@"') == 1
    text = text.replace('"@@DUPLICATE@@"', '"model.shop.valid_orders"')
    dbt_creation_only("duplicate-json-key",
                      "In the creation manifest the key model.shop.valid_orders occurs twice in "
                      "the JSON object `nodes`, with different compiled SQL.",
                      text.encode("utf-8"))

    raw = (REAL / "dbt" / "creation" / "manifest.json").read_bytes()
    dbt_creation_only("truncated",
                      "The first three fifths of the bytes of the creation manifest: not valid JSON.",
                      raw[: len(raw) * 3 // 5])

    def file_disagrees(rel_dir):
        sql = compiled_file(rel_dir, "mart/valid_orders.sql")
        data = sql.read_bytes()
        assert b"0 < amount_cents" in data
        sql.write_bytes(data.replace(b"0 < amount_cents", b"0 <= amount_cents"))

    dbt_creation_only("compiled-file-disagrees",
                      "In the creation artifact compiled/shop/models/mart/valid_orders.sql says "
                      "`0 <= amount_cents`; compiled_code in the unchanged manifest says "
                      "`0 < amount_cents`.", files=file_disagrees)
    dbt_creation_only("compiled-file-missing",
                      "In the creation artifact compiled/shop/models/mart/valid_orders.sql is "
                      "missing; the unchanged manifest names it in compiled_path.",
                      files=lambda rel_dir: compiled_file(rel_dir, "mart/valid_orders.sql").unlink())

    # One artifact of the triple is changed; the other two are the real ones.
    def pair(name, description, change_one, change_files=None, changed="incremental"):
        rel = f"dbt/{name}"
        for variant in VARIANTS:
            if variant == changed:
                m = dbt_load(variant)
                change_one(m)
                dbt_complete(variant, f"{rel}/{variant}", dbt_bytes(m))
            else:
                dbt_complete(variant, f"{rel}/{variant}")
        if change_files:
            change_files(rel)
        others = " and ".join(f"real/dbt/{v}/" for v in VARIANTS if v != changed)
        entry(rel + "/", f"real/dbt/{changed}/; {others} unchanged", description)

    def inc_branch_missing(m):
        n = m["nodes"]["model.shop.orders_current"]
        n["compiled"] = False
        del n["compiled_code"]
        n["compiled_path"] = None

    def inc_same_as_creation(m):
        creation = dbt_load("creation")
        n = m["nodes"]["model.shop.order_events_log"]
        n["compiled_code"] = creation["nodes"]["model.shop.order_events_log"]["compiled_code"]

    def inc_same_as_creation_file(rel):
        # the compiled file follows the manifest, so that the file check is not what rejects
        shutil.copyfile(compiled_file(f"{rel}/creation", "staging/order_events_log.sql"),
                        compiled_file(f"{rel}/incremental", "staging/order_events_log.sql"))

    def other_project_state_file_of(rel, variant):
        f = compiled_file(f"{rel}/{variant}", "mart/valid_orders.sql")
        data = f.read_bytes()
        assert b"0 < amount_cents" in data
        f.write_bytes(data.replace(b"0 < amount_cents", b"100 < amount_cents"))

    def other_project_state_file(rel):
        other_project_state_file_of(rel, "incremental")

    def other_project_state(m):
        n = m["nodes"]["model.shop.valid_orders"]
        n["raw_code"] = n["raw_code"].replace("0 < amount_cents", "100 < amount_cents")
        n["compiled_code"] = n["compiled_code"].replace("0 < amount_cents", "100 < amount_cents")
        n["checksum"]["checksum"] = "0" * 64

    def other_macro_state(m):
        macro = m["macros"]["macro.shop.generate_schema_name"]
        macro["macro_sql"] = macro["macro_sql"].replace("custom_schema_name | trim",
                                                        "custom_schema_name | trim | lower")

    def other_project(m):
        m["metadata"]["project_name"] = "shop_copy"
        m["metadata"]["project_id"] = "0" * 32

    def other_dbt_version(m):
        m["metadata"]["dbt_version"] = "1.11.0"

    pair("pair-incremental-branch-missing",
         "In the incremental artifact the incremental model model.shop.orders_current is not "
         "compiled (no compiled_code): its incremental query is missing.", inc_branch_missing)
    pair("pair-incremental-branch-not-rendered",
         "In the incremental artifact model.shop.order_events_log has the SQL of the creation "
         "branch (also in compiled/): both artifacts show the same branch.",
         inc_same_as_creation, inc_same_as_creation_file)
    def inc_columns_reordered(m):
        cols = m["nodes"]["model.shop.valid_orders"]["columns"]
        assert len(cols) > 1
        m["nodes"]["model.shop.valid_orders"]["columns"] = dict(reversed(list(cols.items())))

    pair("pair-different-column-order",
         "In the incremental artifact the declared columns of model.shop.valid_orders are listed "
         "in the reverse order (the same columns with the same content).", inc_columns_reordered)
    pair("pair-different-project-state",
         "The two artifacts come from different project states: in the incremental artifact "
         "model.shop.valid_orders has another raw_code, compiled_code (also in compiled/) "
         "and checksum.", other_project_state, other_project_state_file)
    pair("pair-different-macro",
         "The two artifacts come from different project states: in the incremental artifact "
         "the macro macro.shop.generate_schema_name has another macro_sql.", other_macro_state)
    pair("pair-different-project",
         "The two artifacts belong to different projects: metadata.project_name and project_id "
         "differ.", other_project)
    pair("pair-different-dbt-version",
         "The two artifacts were written by different dbt versions (metadata.dbt_version).",
         other_dbt_version)

    # The full-refresh artifact.
    def set_run_arg(variant, key, value):
        def files(rel):
            path = OUT / rel / variant / "run_results.json"
            results = json.loads(path.read_text(encoding="utf-8"))
            if value is None:
                results["args"].pop(key, None)
            else:
                results["args"][key] = value
            path.write_bytes(json.dumps(results, ensure_ascii=False).encode("utf-8"))
        return files

    def refresh_code_missing(m):
        n = m["nodes"]["model.shop.events_since_cutoff"]
        n["compiled"] = False
        del n["compiled_code"]
        n["compiled_path"] = None

    def hook_parent_segment(m):
        hooks = [n for n in m["nodes"].values() if n["resource_type"] == "operation"]
        assert hooks and all("\\.\\" in n["compiled_path"] for n in hooks)
        n = hooks[0]
        n["compiled_path"] = n["compiled_path"].replace("\\.\\", "\\hooks\\..\\", 1)

    pair("creation-with-flag",
         "The run_results.json of the creation artifact says `args.full_refresh: true`.",
         lambda m: None, set_run_arg("creation", "full_refresh", True), changed="creation")
    pair("refresh-different-project-state",
         "The full-refresh artifact comes from another project state: model.shop.valid_orders "
         "has another raw_code, compiled_code (also in compiled/) and checksum.",
         other_project_state,
         lambda rel: other_project_state_file_of(rel, "full-refresh"), changed="full-refresh")
    pair("refresh-code-missing",
         "In the full-refresh artifact the incremental model model.shop.events_since_cutoff is "
         "not compiled (no compiled_code): its full-refresh query is missing.",
         refresh_code_missing, changed="full-refresh")
    pair("hook-path-parent-segment",
         "In the creation manifest the compiled_path of an on-run hook has a `..` segment "
         "(`hooks\\..\\` inserted): the reader does not resolve `..`, so no compiled file is "
         "found under that path.", hook_parent_segment, changed="creation")
    dbt_both("unconfirmed-dbt-version",
             "metadata.dbt_version is 1.11.0 in all three artifacts (manifest v12; a version that "
             "was not examined).", other_dbt_version)

    def blank_dbt_version(m):
        m["metadata"]["dbt_version"] = ""

    def dbt_version_without_digit(m):
        m["metadata"]["dbt_version"] = "\u00a0"

    dbt_both("dbt-version-without-digit",
             "metadata.dbt_version is one no-break space (U+00A0) in all three artifacts: a text "
             "without any digit names no tool version.", dbt_version_without_digit)

    dbt_both("blank-dbt-version",
             "metadata.dbt_version is empty in all three artifacts: the manifests name no tool "
             "version, which is their provenance.", blank_dbt_version)


# ---------------------------------------------------------------- main

def main():
    sys.stdout.reconfigure(errors="replace")
    global OUT
    if len(sys.argv) > 2:
        print("usage: make_altered.py [<output directory>]", file=sys.stderr)
        return 2
    if len(sys.argv) == 2:
        OUT = Path(sys.argv[1]).resolve()
        if OUT.exists() and (not OUT.is_dir() or any(OUT.iterdir())):
            print("the output directory named exists and is not empty", file=sys.stderr)
            return 2
    elif OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir(parents=True, exist_ok=True)
    dataform_cases()
    dbt_cases()
    assert [rel for rel, _, _ in INDEX] == list(EXPECTED), "EXPECTED lists the cases in order"
    if OUT != DEFAULT_OUT:
        print(f"wrote {len(INDEX)} altered artifacts to the directory named")
        return 0
    lines = [
        "# Altered artifacts (negative cases)",
        "",
        "Written by `python testdata/shop/tools/make_altered.py`, which derives the files below",
        "`altered/` from the real artifacts in `real/` (of dbt: `real/dbt/creation`,",
        "`real/dbt/incremental` and `real/dbt/full-refresh`). The files themselves are not committed (large; the",
        "script is deterministic); this list is. **None of these files is the output of",
        "Dataform or dbt.** Each one differs from a real artifact in exactly the way its",
        "description says. Do not edit by hand; change the script and run it again.",
        "",
        "A Dataform case is one file, given as `--compiled`. Every dbt case is a directory with",
        "a complete triple `creation/`, `incremental/` and `full-refresh/` (each `manifest.json`,",
        "`run_results.json`, `compiled/`), given as `--compiled`, `--compiled-incremental` and",
        "`--compiled-full-refresh`.",
        "",
        "*Outcome* is the outcome and exit code of `flowtract read --framework ... --dialect",
        "googlesql --engine bigquery` for the case, with `--target` where one is named. It is",
        "what the reader of the formal specification answers (`scripts/check_read.py` compares",
        "every run with this list), not a decision made here. *Earlier proposal* is filled where",
        "the author of the case had expected another class before the reader existed.",
        "",
        "A node outside the supported range does not change the outcome of a reading without",
        "`--target` (the reading is delivered and the node is listed as unsupported); it makes",
        "the outcome *unsupported* when the node is in the closure of the target. The cases",
        "with a target below are of this kind: without `--target` their outcome is delivered (0).",
        "",
        "None of the cases is a wrong use of the command line (exit code 2): that class concerns",
        "the options (for example `--compiled-incremental` with Dataform), not an artifact.",
        "",
        "| Artifact (below `altered/`) | Derived from | What was changed | Target | Outcome | Earlier proposal |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for rel, source, description in INDEX:
        outcome, target, earlier = EXPECTED[rel]
        target = f"`{target}`" if target else ""
        lines.append(f"| `{rel}` | `{source}` | {description} | {target} | {outcome} | {earlier} |")
    lines += [
        "",
        "`dbt/macro-override-merge/` and `dbt/is-incremental-override/` are delivered with the",
        "warning `macro_may_replace_builtin` for the macro (owner decision 2026-12-13, seventh",
        "directive: a macro is not a reason to refuse; that the update follows the standard",
        "processing is an outside confirmation). `dbt/package-macro-star/` is delivered without",
        "that warning: `star` is not the name of a built-in macro. `dataform/unknown-core-version.json`",
        "and `dbt/unconfirmed-dbt-version/` are delivered with the warning `version_not_confirmed`",
        "(no refusal for a version number alone); a document that names no version at all",
        "(`dataform/blank-core-version.json`, `dbt/blank-dbt-version/`; a text without any digit",
        "counts as no version: `dataform/core-version-without-digit.json`,",
        "`dbt/dbt-version-without-digit/`) is unusable input. Which",
        "warning a case gets is defined by the specification and is not asserted by",
        "`scripts/check_read.py`, which compares the exit codes of this list only.",
        "",
        "`dbt/pair-incremental-branch-not-rendered/` is delivered: a model whose incremental",
        "SQL equals its creation SQL is a legitimate model, so nothing in the two artifacts",
        "tells that the second one was not compiled in the incremental state. Which directory",
        "holds which branch is the caller's statement (a trust boundary the report names). With",
        "a target whose closure has such a model, the report lists it in `target.sameBranches`.",
        "",
        "## Real artifacts, read in other ways than the real pair",
        "",
        "Unmodified CLI output, committed in `real/` (see `real/PROVENANCE.md`). The first three",
        "are artifacts a reader has to reject. The creation set of dbt alone is readable: each",
        "incremental model is then not read as an incremental node, which matters only for a",
        "target whose closure has one — for such a target a required compile result is missing,",
        "and the outcome is unusable input (3), not unsupported (owner decision 2026-12-13,",
        "eighth directive). The same holds without the full-refresh set for the",
        "incremental models whose full refresh is allowed (`staging.order_events_log`); a model",
        "declared never to be rebuilt (`mart.events_protected`) needs no full-refresh set. With",
        "all three sets, a model whose code under the flag fits no query of the model",
        "(`mart.events_protected_flag_branch`, `mart.orders_flag_table`) is outside the",
        "supported range.",
        "",
        "| Artifact (below `real/`) | What it is | Read as | Target | Outcome | Earlier proposal |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for artifact, what, read_as, target, outcome, earlier in REAL_CASES:
        target = f"`{target}`" if target else ""
        lines.append(f"| `{artifact}` | {what} | {read_as} | {target} | {outcome} | {earlier} |")
    lines.append("")
    (SHOP / "artifacts" / "ALTERED-CASES.md").write_bytes("\n".join(lines).encode("utf-8"))
    print(f"wrote {len(INDEX)} altered artifacts to {OUT.relative_to(SHOP.parent.parent)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
