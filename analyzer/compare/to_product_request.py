"""Turn the AnalyzeRequest files of the investigation (research/googlesql-analyzer/official-native, written for the
entry point of the investigated module) into requests the product entry ft_analyze serves, changing nothing else.

The investigated entry point added the builtin functions for the language options of the request when the catalog
named none. ft_analyze completes nothing: the same choice is written into the request instead, as
simple_catalog.builtin_function_options.language_options = a copy of options.language_options.

With --tz=NAME options.default_timezone is replaced. With --template and --cases one request per case is written
over the catalog and options of the template request: cases.json is a list of {"id": .., "sql": ..}.

usage: to_product_request.py <in dir with *.request.pb> <out dir> [--tz=NAME]
       to_product_request.py --template=<one .request.pb> --cases=<cases.json> <out dir> [--tz=NAME]
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pbwire as w  # noqa: E402

OPTIONS, CATALOG, SQL = 1, 2, 5            # AnalyzeRequest
LANGUAGE, DEFAULT_TIMEZONE = 1, 7          # AnalyzerOptionsProto
PRUNE_UNUSED_COLUMNS, PRESERVE_COLUMN_ALIASES = 9, 17
BUILTIN_FUNCTION_OPTIONS = 5               # SimpleCatalogProto
BUILTIN_LANGUAGE = 1                       # GoogleSQLBuiltinFunctionOptionsProto


def convert(request, tz=None, sql=None):
    top = w.parse(request)
    (options,) = w.get(top, OPTIONS)
    (catalog,) = w.get(top, CATALOG)
    opt = w.parse(options)
    (language,) = w.get(opt, LANGUAGE)
    if tz is not None:
        opt = w.replace(opt, DEFAULT_TIMEZONE, w.LEN, [tz.encode("utf-8")])
    for field in (PRUNE_UNUSED_COLUMNS, PRESERVE_COLUMN_ALIASES):   # the value an absent field has: false
        if not w.get(opt, field):
            opt.append((field, w.VARINT, 0))
    cat = w.parse(catalog)
    if not w.get(cat, BUILTIN_FUNCTION_OPTIONS):
        cat.append((BUILTIN_FUNCTION_OPTIONS, w.LEN, w.msg((BUILTIN_LANGUAGE, language))))
    top = w.replace(top, OPTIONS, w.LEN, [w.emit(opt)])
    top = w.replace(top, CATALOG, w.LEN, [w.emit(cat)])
    if sql is not None:
        top = w.replace(top, SQL, w.LEN, [sql.encode("utf-8")])
    return w.emit(top)


def main(argv):
    flags = {a.split("=", 1)[0]: a.split("=", 1)[1] for a in argv if a.startswith("--")}
    args = [a for a in argv if not a.startswith("--")]
    tz = flags.get("--tz")
    if "--template" in flags:
        (out,) = args
        os.makedirs(out, exist_ok=True)
        template = open(flags["--template"], "rb").read()
        n = 0
        for case in json.load(open(flags["--cases"], encoding="utf-8")):
            open(os.path.join(out, case["id"] + ".request.pb"), "wb").write(convert(template, tz, case["sql"]))
            n += 1
    else:
        src, out = args
        os.makedirs(out, exist_ok=True)
        n = 0
        for f in sorted(os.listdir(src)):
            if f.endswith(".request.pb"):
                open(os.path.join(out, f), "wb").write(convert(open(os.path.join(src, f), "rb").read(), tz))
                n += 1
    print("requests written: %d%s" % (n, " (default time zone %s)" % tz if tz else ""))


if __name__ == "__main__":
    main(sys.argv[1:])
