#!/usr/bin/env python3
"""Bring a Resolved AST in two forms into one comparable list of tokens (research probe, not product code).

  tokens_from_text(debug text of the native tool)        -- ResolvedNode::DebugString()
  tokens_from_proto_json(AnyResolvedStatementProto JSON) -- what the WebAssembly build returns

Both forms become a tree of tokens; canon() turns a tree into one string. A token is the node kind, and for the kinds where both forms carry it
without ambiguity also: type and value of a literal, column of a column reference, function with its
signature, source and target type of a cast, table and columns of a table scan, name and type of an
output column, name and type of a parameter.
What is NOT compared: every other scalar field (join type, null order, hints, parse locations ...).
The two forms do not print the fields of a node in the same order, and the proto form does not name the
kind of a node that sits in a field of a concrete node type (OutputColumn, OrderByItem, WithEntry ...; list
TRANSPARENT below). Therefore: the children of a node are grouped by the field they are in, the order
inside a field is kept, the order of the fields is not; a TRANSPARENT node is replaced by its children.
Equality of the canonical strings is therefore weaker than equality of the trees.
"""
import json, re

SIMPLE = {"TYPE_DOUBLE": "DOUBLE", "TYPE_FLOAT": "FLOAT"}


def type_str(t):
    k = t.get("typeKind", "?")
    if k == "TYPE_ARRAY":
        return "ARRAY<%s>" % type_str(t["arrayType"]["elementType"])
    if k == "TYPE_STRUCT":
        fs = t.get("structType", {}).get("field", [])
        return "STRUCT<%s>" % ", ".join(((f.get("fieldName") + " ") if f.get("fieldName") else "") + type_str(f["fieldType"]) for f in fs)
    if k == "TYPE_ENUM" and t.get("enumType", {}).get("enumName"):
        return "ENUM<%s>" % t["enumType"]["enumName"]
    if k == "TYPE_RANGE":
        return "RANGE<%s>" % type_str(t["rangeType"]["elementType"])
    return SIMPLE.get(k, k[5:] if k.startswith("TYPE_") else k)


def col_str(c):
    return "%s.%s#%s" % (c.get("tableName", ""), c.get("name", ""), c.get("columnId", ""))


def expr_type(node):
    p = node
    while isinstance(p, dict):
        if "type" in p and isinstance(p["type"], dict) and "typeKind" in p["type"]:
            return type_str(p["type"])
        p = p.get("parent")
    return "?"


def find_up(node, key):
    p = node
    while isinstance(p, dict):
        if key in p:
            return p[key]
        p = p.get("parent")
    return None


def sig_str(sig):
    def arg(a):
        t = type_str(a["type"]) if "type" in a else "<%s>" % a.get("kind", "?")
        o = a.get("options", {})
        card = o.get("cardinality", "REQUIRED")
        s = t
        if card == "REPEATED":
            s = "repeated(%s) %s" % (a.get("numOccurrences", 0), t)
        elif card == "OPTIONAL":
            s = "optional(%s) %s" % (a.get("numOccurrences", 0), t)
        if o.get("argumentName"):
            s += " " + o["argumentName"]
        return s
    return "(%s) -> %s" % (", ".join(arg(a) for a in sig.get("argument", [])), arg(sig["returnType"]) if "returnType" in sig else "?")


NODE_KEY = re.compile(r"^resolved(\w+)Node$")


def literal_value(v):
    """only the value kinds whose text form is unambiguous in both representations"""
    if not isinstance(v, dict) or len(v) != 1:
        return None if v else "NULL"
    (k, x), = v.items()
    if k in ("int64Value", "uint64Value", "int32Value", "uint32Value"):
        return str(x)
    if k == "boolValue":
        return "true" if x else "false"
    if k == "stringValue":
        return json.dumps(x, ensure_ascii=False)
    return None


TRANSPARENT = {"AnalyticFunctionGroup", "ColumnDefinition", "ColumnHolder", "ComputedColumn", "DeferredComputedColumn",
               "DMLValue", "GroupingSet", "InsertRow", "MergeWhen", "OrderByItem", "OutputColumn", "SetOperationItem",
               "UpdateItem", "WindowFrame", "WindowFrameExpr", "WindowOrdering", "WindowPartitioning", "WithEntry",
               "Rollup", "Cube", "PivotColumn", "UnpivotArg", "GroupingSetMultiColumn", "Option", "ArgumentDef", "ArgumentList", "FunctionSignatureHolder"}


def canon(node):
    tok, groups = node
    return tok + ("[" + "|".join(sorted(",".join(canon(c) for c in g) for g in groups if g)) + "]" if any(groups) else "")


def all_tokens(node, out=None):
    out = [] if out is None else out
    out.append(node[0])
    for g in node[1]:
        for c in g:
            all_tokens(c, out)
    return out


def tree_from_proto_json(doc):
    """-> list of top-level nodes (normally one statement)"""

    def nodes_under(o, key=None):
        """visible nodes beneath o, pre-order, not descending into a visible node"""
        res = []
        if isinstance(o, list):
            for x in o:
                res += nodes_under(x, key)
        elif isinstance(o, dict):
            # fields whose declared type is a concrete node class carry no kind in the proto form
            if "isCorrelated" in o and isinstance(o.get("column"), dict):
                return [(token("ColumnRef", o), [])]
            if key == "tableScan" and "table" in o:
                return [(token("TableScan", o), groups_of(o))]
            if "hasExplicitType" in o and isinstance(o.get("value"), dict) and "type" in o["value"]:
                return [(token("Literal", o), [])]
            for k, v in o.items():
                m = NODE_KEY.match(k)
                if m and isinstance(v, dict):
                    inner = [kk for kk in v if NODE_KEY.match(kk)]
                    if len(v) == 1 and inner:
                        res += nodes_under(v); continue
                    kind = m.group(1); kind = kind[0].upper() + kind[1:]
                    if kind in TRANSPARENT:
                        res += nodes_under(v)
                    else:
                        res.append((token(kind, v), groups_of(v)))
                else:
                    res += nodes_under(v, k)
        return res

    def groups_of(v):
        gs = []
        for k, x in v.items():
            if k == "parent" and isinstance(x, dict):
                gs += groups_of(x)
            else:
                g = nodes_under(x, k)
                if g:
                    gs.append(g)
        return gs

    def token(kind, n):
        if kind == "Literal":
            val = n.get("value", {})
            lv = literal_value(val.get("value", {}))
            t = type_str(val.get("type", {})) if "type" in val else expr_type(n)
            return "Literal(%s%s)" % (t, "" if lv is None else ", " + lv)
        if kind == "ColumnRef":
            return "ColumnRef(%s, %s)" % (expr_type(n), col_str(n.get("column", {})))
        if kind == "Parameter":
            return "Parameter(%s, %s)" % (expr_type(n), n.get("name", ""))
        if kind == "Cast":
            src = "?"
            e = n.get("expr", {})
            while isinstance(e, dict) and len(e) == 1 and NODE_KEY.match(next(iter(e))):
                e = next(iter(e.values()))
            src = expr_type(e)
            return "Cast(%s -> %s)" % (src, expr_type(n))
        if kind == "TableScan":
            cols = find_up(n, "columnList") or []
            return "TableScan(%s; %s)" % (n.get("table", {}).get("name", ""), ",".join(col_str(c) for c in cols))
        if kind == "OutputColumn":
            c = n.get("column", {})
            return "OutputColumn(%s %s)" % (n.get("name", ""), type_str(c.get("type", {})))
        fn = find_up(n, "function")
        sig = find_up(n, "signature")
        if isinstance(fn, dict) and "name" in fn and isinstance(sig, dict):
            safe = "{SAFE_ERROR_MODE} " if find_up(n, "errorMode") == "SAFE_ERROR_MODE" else ""
            return "%s(%s%s%s)" % (kind, safe, fn["name"], sig_str(sig))
        return kind

    return nodes_under(doc)


PREFIX = re.compile(r"^(?:\| |\+-|  )*")


def split_top(s):
    """split 'a, b(c, d), e' at top-level commas"""
    parts, depth, cur, q = [], 0, "", None
    i = 0
    while i < len(s):
        ch = s[i]
        if q:
            cur += ch
            if ch == "\\":
                cur += s[i + 1]; i += 1
            elif ch == q:
                q = None
        elif ch in "\"'":
            q = ch; cur += ch
        elif ch in "([<":
            depth += 1; cur += ch
        elif ch in ")]>" and not (ch == ">" and cur.endswith("-")):
            depth -= 1; cur += ch
        elif ch == "," and depth == 0:
            parts.append(cur.strip()); cur = ""
        else:
            cur += ch
        i += 1
    if cur.strip():
        parts.append(cur.strip())
    return parts


def expand_cols(s):
    """'t.[a#1, b#2]' or '[t.a#1, u.b#2]' or 't.a#1' -> ['t.a#1', ...]"""
    s = s.strip()
    m = re.match(r"^(.*)\.\[(.*)\]$", s)
    if m:
        return ["%s.%s" % (m.group(1), x.strip()) for x in m.group(2).split(", ")]
    if s.startswith("[") and s.endswith("]"):
        return [x.strip() for x in s[1:-1].split(", ")] if s[1:-1] else []
    return [s]


def text_token(line):
    """one node line without tree prefix -> (kind, token)"""
    m = re.match(r"^([A-Z]\w*)(?:\((.*)\))?$", line)
    if not m:
        return ("?", "?" + line)
    kind, body = m.group(1), m.group(2)
    if body is None:
        return (kind, kind)
    fields = lambda: dict(p.split("=", 1) for p in split_top(body) if "=" in p)
    if kind == "Literal":
        f = fields()
        t, v = f.get("type", "?"), f.get("value")
        keep = None
        if v is not None:
            if re.match(r"^-?\d+$", v) and t in ("INT64", "UINT64", "INT32", "UINT32"):
                keep = v
            elif v in ("true", "false") and t == "BOOL":
                keep = v
            elif v == "NULL":
                keep = "NULL"
            elif t == "STRING" and v[:1] in "\"'":
                try:
                    keep = json.dumps(unquote(v), ensure_ascii=False)
                except Exception:
                    keep = "<unparsed %s>" % v
        return (kind, "Literal(%s%s)" % (t, "" if keep is None else ", " + keep))
    if kind == "ColumnRef":
        f = fields()
        return (kind, "ColumnRef(%s, %s)" % (f.get("type", "?"), f.get("column", "?")))
    if kind == "Parameter":
        f = fields()
        return (kind, "Parameter(%s, %s)" % (f.get("type", "?"), f.get("name", "").strip('"')))
    if kind == "Cast":
        return (kind, "Cast(%s)" % body)
    if kind == "TableScan":
        f = fields()
        return (kind, "TableScan(%s; %s)" % (f.get("table", ""), ",".join(expand_cols(f.get("column_list", "[]")))))
    if "->" in body and re.match(r"^(\{\w+\} )?[\w$ ]+:", body):
        return (kind, "%s(%s)" % (kind, body))
    return (kind, kind)


def tree_from_text(text):
    """-> list of top-level nodes. Raw items: [depth, type, payload, children] with type node|label|transparent"""
    root = [-1, "label", "", []]
    stack = [root]
    for raw in text.split("\n"):
        if not raw.strip():
            continue
        pl = PREFIX.match(raw).end()
        depth, line = pl // 2, raw[pl:]
        while stack[-1][0] >= depth:
            stack.pop()
        parent = stack[-1]
        if parent[1] == "label" and parent[2] == "output_column_list":
            continue  # 'col AS name [TYPE]' lines; compared through the output columns of the result
        m = re.match(r"^(\S+#\d+) :=\s*(.*)$", line)
        if m:  # ComputedColumn
            item = [depth, "transparent", "ComputedColumn", []]
            parent[3].append(item); stack.append(item)
            if m.group(2):
                k, t = text_token(m.group(2))
                item[3].append([depth + 1, "node", t, []])
            continue
        m = re.match(r"^([a-z_0-9]+)=(.*)$", line)
        if m:
            item = [depth, "label", m.group(1), [], m.group(2)]
            parent[3].append(item); stack.append(item)
            if re.match(r"^[A-Z]\w*\(", m.group(2)):
                k, t = text_token(m.group(2))
                item[3].append([depth + 1, "transparent" if k in TRANSPARENT else "node", t, []])
            continue
        k, t = text_token(line)
        item = [depth, "transparent" if k in TRANSPARENT else "node", t, []]
        parent[3].append(item); stack.append(item)

    def visible(items):
        res = []
        for it in items:
            if it[1] == "node":
                direct = [c for c in it[3] if c[1] != "label"]
                gs = [visible(direct)] + [visible(c[3]) for c in it[3] if c[1] == "label"]
                tok = it[2]
                if tok == "TableScan":  # printed over several lines when it has node children
                    f = {c[2]: c[4] for c in it[3] if c[1] == "label"}
                    tok = "TableScan(%s; %s)" % (f.get("table", ""), ",".join(expand_cols(f.get("column_list", "[]"))))
                res.append((tok, [g for g in gs if g]))
            else:
                res += visible(it[3])
        return res

    return visible(root[3])


def unquote(v):
    """string literal as the debug text prints it (GoogleSQL escaping) -> text"""
    q = v[0]
    assert v[-1] == q
    s, out, i = v[1:-1], "", 0
    while i < len(s):
        c = s[i]
        if c == "\\":
            n = s[i + 1]
            simple = {"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"', "'": "'", "`": "`", "a": "\a", "b": "\b", "f": "\f", "v": "\v", "?": "?"}
            if n in simple:
                out += simple[n]; i += 2
            elif n == "x":
                out += chr(int(s[i + 2:i + 4], 16)); i += 4
            elif n == "u":
                out += chr(int(s[i + 2:i + 6], 16)); i += 6
            elif n == "U":
                out += chr(int(s[i + 2:i + 10], 16)); i += 10
            elif n in "01234567":
                out += chr(int(s[i + 1:i + 4], 8)); i += 4
            else:
                raise ValueError(v)
        else:
            out += c; i += 1
    return out
