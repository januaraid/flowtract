"""Asks the pinned analyzer module (under Node) about SQL texts. Development aid of the inventory; not product code.
analyze({id: sql}, kinds) -> {id: ("ok", AnalyzeResponse) | ("rejected"|"invalid"|"failure", text)}"""
import glob, os, re, shutil, subprocess, sys, tempfile
from google.protobuf import descriptor_pb2, descriptor_pool, message_factory
HERE = os.path.dirname(os.path.abspath(__file__))
MOD = os.environ["FLOWTRACT_ANALYZER_BUNDLE"]          # directory with flowtract_analyzer.{wasm,desc}
PINNED = os.environ["FLOWTRACT_PINNED_LEAN"]           # formal/Flowtract/GoogleSql/Analyzer/Pinned.lean
_fds = descriptor_pb2.FileDescriptorSet.FromString(open(os.path.join(MOD, "flowtract_analyzer.desc"), "rb").read())
pool = descriptor_pool.DescriptorPool()
for _f in _fds.file:
    pool.Add(_f) if hasattr(pool, "Add") else pool.AddSerializedFile(_f.SerializeToString())
def cls(name): return message_factory.GetMessageClass(pool.FindMessageTypeByName(name))
def enum(name): return pool.FindEnumTypeByName(name)
Req, Resp = cls("googlesql.local_service.AnalyzeRequest"), cls("googlesql.local_service.AnalyzeResponse")
FEATURES = re.findall(r'"(FEATURE_\w+)"', re.search(r"def languageFeatures.*?\n\n", open(PINNED, encoding="utf-8").read(), re.S).group(0))
KINDS = [v.name for v in enum("googlesql.ResolvedNodeKind").values if v.name.endswith("_STMT")]
QUERY = ["RESOLVED_QUERY_STMT"]
RESERVED = []   # the product reserves no optional keyword; set it to try
def fill_language(lang, kinds, features=None):
    lang.product_mode = 1
    fe = enum("googlesql.LanguageFeature").values_by_name
    lang.enabled_language_features.extend(fe[f].number for f in (features or FEATURES))
    ke = enum("googlesql.ResolvedNodeKind").values_by_name
    lang.supported_statement_kinds.extend(ke[k].number for k in kinds)
    lang.reserved_keywords.extend(RESERVED)
def set_type(t, spec):
    tk = enum("googlesql.TypeKind").values_by_name
    if isinstance(spec, str): t.type_kind = tk["TYPE_" + {"FLOAT64": "DOUBLE"}.get(spec, spec)].number
    elif spec[0] == "ARRAY":
        t.type_kind = tk["TYPE_ARRAY"].number; set_type(t.array_type.element_type, spec[1])
    elif spec[0] == "RANGE":
        t.type_kind = tk["TYPE_RANGE"].number; set_type(t.range_type.element_type, spec[1])
    else:
        t.type_kind = tk["TYPE_STRUCT"].number
        for n, s in spec[1]:
            f = t.struct_type.field.add(); f.field_name = n; set_type(f.field_type, s)
def request(sql, tables, kinds=QUERY, features=None):
    r = Req(); o = r.options
    fill_language(o.language_options, kinds, features)
    o.default_timezone = "UTC"; o.error_message_mode = 1
    o.prune_unused_columns = False; o.preserve_column_aliases = True
    r.simple_catalog.name = "root"
    fill_language(r.simple_catalog.builtin_function_options.language_options, kinds, features)
    for name, cols in tables.items():
        for full in (name,):
            t = r.simple_catalog.table.add(); t.name = full; t.name_in_catalog = full
            for c, ty in cols:
                x = t.column.add(); x.name = c; set_type(x.type, ty)
    r.sql_statement = sql
    return r.SerializeToString(deterministic=True)
def analyze(cases, tables, kinds=QUERY, features=None):
    d = tempfile.mkdtemp(dir=os.environ.get("INV_TMP")); q, a = d + "/q", d + "/a"; os.mkdir(q)
    ids = {("%06d" % i): k for i, k in enumerate(cases)}
    for i, k in ids.items():
        open(f"{q}/{i}.request.pb", "wb").write(request(cases[k], tables, kinds, features))
    p = subprocess.run(["node", HERE + "/run_node.mjs", MOD + "/flowtract_analyzer.wasm", q, a], stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if p.returncode: raise SystemExit(p.stderr[-3000:])
    print(p.stdout.strip(), file=sys.stderr)
    out = {}
    for f in os.listdir(a):
        i, e = f.split(".", 1); b = open(f"{a}/{f}", "rb").read()
        out[ids[i]] = ("ok", Resp.FromString(b)) if e == "response.pb" else (e[:-4], b.decode("utf-8", "replace"))
    shutil.rmtree(d); return out
def walk(m, seen):
    """names of the resolved node messages in a response, functions by name"""
    seen["nodes"].add(m.DESCRIPTOR.name)
    for f, v in m.ListFields():
        if f.name == "function" and f.message_type and f.message_type.name == "FunctionRefProto": seen["functions"].add(v.name)
        if f.message_type and f.message_type.full_name.startswith("googlesql."):
            for x in (v if f.is_repeated else [v]):
                if hasattr(x, "ListFields"): walk(x, seen)
