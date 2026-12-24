"""Writes the AnalyzeRequest files of the self-test from selftest.json, with no library (compare/pbwire.py).

The requests state everything ft_analyze requires (bridge/bridge.cc): language options with an explicit feature
list and product mode, an explicit default time zone, a catalog with explicit builtin function options. The
feature list, the statement kinds and the tables are settings of THIS self-test (selftest.json); they are not
the settings of the product.

A case may override "default_timezone", and may name a "defect": a deliberately incomplete request the bridge
must refuse (no_default_timezone, no_builtin_function_options, no_language_options, no_prune_unused_columns,
no_preserve_column_aliases, garbage).

"table_name_cases" become ExtractTableNamesFromStatementRequest files for ft_extract_table_names, "script_cases"
ParseRequest files for ft_parse_script (their defects: no_options, no_allow_script).

usage: make_requests.py <selftest.json> <out dir for ft_analyze> <out dir for ft_extract_table_names>
                        <out dir for ft_parse_script>
"""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compare"))
import pbwire as w  # noqa: E402

TYPE_KIND = {"INT64": 2, "BOOL": 5, "DOUBLE": 7, "STRING": 8, "DATE": 10, "TIMESTAMP": 19, "DATETIME": 21, "NUMERIC": 23}
PRODUCT_EXTERNAL = 1
ERROR_MESSAGE_ONE_LINE = 1


def table(t, name_in_catalog):
    columns = [(4, w.msg((1, c["name"]), (2, w.msg((1, TYPE_KIND[c["type"]]))))) for c in t["columns"]]
    full = "%s.%s" % (t["dataset"], t["name"])
    return w.msg((1, full), *columns, (5, name_in_catalog), (10, full))    # SimpleTableProto


def language_options(spec):
    return w.emit([(3, w.VARINT, PRODUCT_EXTERNAL)]
                  + [(5, w.VARINT, f) for f in spec["enabled_language_features"]]
                  + [(6, w.VARINT, k) for k in spec["supported_statement_kinds"]])   # LanguageOptionsProto


def request(spec, case):
    defect = case.get("defect")
    if defect == "garbage":
        return b"\xff\xff\xff\xff not a protocol buffer"
    language = language_options(spec)
    options = w.msg((1, None if defect == "no_language_options" else language),
                    (6, ERROR_MESSAGE_ONE_LINE),
                    (7, None if defect == "no_default_timezone" else case.get("default_timezone", spec["default_timezone"])),
                    (9, None if defect == "no_prune_unused_columns" else bool(spec["prune_unused_columns"])),
                    (17, None if defect == "no_preserve_column_aliases" else bool(spec["preserve_column_aliases"])))
    datasets = {}
    for t in spec["tables"]:
        datasets.setdefault(t["dataset"], []).append(t)
    sub = [(4, w.msg((1, d), *[(2, table(t, t["name"])) for t in ts])) for d, ts in sorted(datasets.items())]
    builtin = None if defect == "no_builtin_function_options" else w.msg((1, language))
    catalog = w.msg((1, "root"), *sub, (5, builtin))                           # SimpleCatalogProto
    return w.msg((1, options), (2, catalog), (5, case["sql"]))                 # AnalyzeRequest


def table_names_request(spec, case):
    if case.get("defect") == "no_options":
        return w.msg((1, case["sql"]))
    return w.msg((1, case["sql"]), (2, language_options(spec)))      # ExtractTableNamesFromStatementRequest


def script_request(spec, case):
    defect = case.get("defect")
    return w.msg((1, case["sql"]), (2, None if defect == "no_options" else language_options(spec)),
                 (4, None if defect == "no_allow_script" else True))  # ParseRequest


def main(spec_path, out, out_tables, out_scripts):
    spec = json.load(open(spec_path, encoding="utf-8"))
    for directory, cases, build in ((out, spec["cases"], request), (out_tables, spec["table_name_cases"], table_names_request),
                                    (out_scripts, spec["script_cases"], script_request)):
        os.makedirs(directory, exist_ok=True)
        for case in cases:
            open(os.path.join(directory, case["id"] + ".request.pb"), "wb").write(build(spec, case))
    print("requests written: %d for ft_analyze, %d for ft_extract_table_names, %d for ft_parse_script"
          % (len(spec["cases"]), len(spec["table_name_cases"]), len(spec["script_cases"])))


if __name__ == "__main__":
    main(*sys.argv[1:5])
