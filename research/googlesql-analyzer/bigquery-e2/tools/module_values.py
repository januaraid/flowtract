#!/usr/bin/env python3
"""What the analyzer module answered for the cases of group A, in a form that can be compared with BigQuery.

usage: python module_values.py <descriptor set> <cases/analyzer.json> <answers dir> <out json>

<answers dir> holds the files the self-test runner writes (`ft-analyzer-selftest <module> run <requests> <dir>`):
<id>.response.pb (accepted), <id>.rejected.txt, <id>.invalid.txt, <id>.failure.txt, <id>.trap.txt.
The responses are decoded with the descriptor set of the module (python protobuf; a development tool, the
product decodes with the Lean definitions).

Per case: the status; the statement kind; the output columns with their types; per output column whether its
expression is a literal after folding, and then its value; every literal of the statement.
Values are written the way tools/bq_compare.py writes BigQuery's cells.
"""
import datetime
import decimal
import json
import os
import sys

from google.protobuf import descriptor_pb2, descriptor_pool, message_factory

KIND = {"TYPE_INT64": "INT64", "TYPE_DOUBLE": "FLOAT64", "TYPE_BOOL": "BOOL", "TYPE_STRING": "STRING",
        "TYPE_BYTES": "BYTES", "TYPE_DATE": "DATE", "TYPE_TIMESTAMP": "TIMESTAMP", "TYPE_DATETIME": "DATETIME",
        "TYPE_TIME": "TIME", "TYPE_NUMERIC": "NUMERIC", "TYPE_BIGNUMERIC": "BIGNUMERIC", "TYPE_JSON": "JSON",
        "TYPE_GEOGRAPHY": "GEOGRAPHY", "TYPE_INTERVAL": "INTERVAL"}
EPOCH = datetime.datetime(1970, 1, 1)


def kind_name(type_proto):
    return type_proto.DESCRIPTOR.fields_by_name["type_kind"].enum_type.values_by_number[type_proto.type_kind].name


def type_text(t):
    k = kind_name(t)
    if k == "TYPE_ARRAY":
        return "ARRAY<%s>" % type_text(t.array_type.element_type)
    if k == "TYPE_STRUCT":
        return "STRUCT<" + ", ".join("%s %s" % (f.field_name, type_text(f.field_type)) for f in t.struct_type.field) + ">"
    if k == "TYPE_RANGE":
        return "RANGE<%s>" % type_text(t.range_type.element_type)
    return KIND.get(k, k)


def unwrap(m):
    """Follows the `Any...Proto` wrappers down to the node itself."""
    while m.DESCRIPTOR.name.startswith("AnyResolved"):
        fields = m.ListFields()
        if len(fields) != 1:
            return m
        m = fields[0][1]
    return m


def timestamp_text(seconds, nanos):
    v = EPOCH + datetime.timedelta(seconds=seconds, microseconds=nanos // 1000)
    return v.isoformat(sep=" ", timespec="microseconds") + "+00"


def value_json(t, v):
    which = v.WhichOneof("value")
    if which is None:
        return None
    x = getattr(v, which)
    if which in ("int64_value", "bool_value", "string_value"):
        return x
    if which == "double_value":
        return repr(x)
    if which == "date_value":
        return (datetime.date(1970, 1, 1) + datetime.timedelta(days=x)).isoformat()
    if which == "timestamp_value":
        return timestamp_text(x.seconds, x.nanos)
    if which == "numeric_value":
        return str(decimal.Decimal(int.from_bytes(x, "little", signed=True)).scaleb(-9).normalize())
    if which == "datetime_value":
        s = x.bit_field_datetime_seconds
        d = datetime.datetime(s >> 26, (s >> 22) & 15, (s >> 17) & 31, (s >> 12) & 31, (s >> 6) & 63, s & 63, x.nanos // 1000)
        return d.isoformat(sep=" ", timespec="microseconds")
    if which == "time_value":
        s, nanos = x >> 30, x & ((1 << 30) - 1)
        return str(datetime.time((s >> 12) & 31, (s >> 6) & 63, s & 63, nanos // 1000))
    if which == "bytes_value":
        return {"bytes": x.hex()}
    if which == "array_value":
        return [value_json(t.array_type.element_type, e) for e in x.element]
    if which == "struct_value":
        return [value_json(f.field_type, e) for f, e in zip(t.struct_type.field, x.field)]
    if which == "range_value":
        return {"start": value_json(t.range_type.element_type, x.start), "end": value_json(t.range_type.element_type, x.end)}
    return {"unread": which}


def literals(m, out):
    """Every ResolvedLiteralProto below m, in the order of the tree."""
    if m.DESCRIPTOR.name == "ResolvedLiteralProto":
        out.append({"type": type_text(m.value.type), "value": value_json(m.value.type, m.value.value)})
        return
    for fd, v in m.ListFields():
        if fd.type != fd.TYPE_MESSAGE:
            continue
        repeated = fd.is_repeated if hasattr(fd, "is_repeated") else fd.label == fd.LABEL_REPEATED
        for x in (v if repeated else [v]):
            literals(x, out)


def top_project(scan):
    """The expressions of the top-most ProjectScan: column id -> expression node."""
    node = unwrap(scan)
    found = {}
    if node.DESCRIPTOR.name == "ResolvedProjectScanProto":
        for e in node.expr_list:
            found[e.column.column_id] = unwrap(e.expr)
    return found


def describe(response):
    stmt = unwrap(response.resolved_statement)
    r = {"statement": stmt.DESCRIPTOR.name}
    lits = []
    literals(stmt, lits)
    r["literals"] = lits
    if stmt.DESCRIPTOR.name == "ResolvedQueryStmtProto":
        exprs = top_project(stmt.query)
        cols, outs = [], []
        for oc in stmt.output_column_list:
            cols.append({"name": oc.name, "type": type_text(oc.column.type)})
            e = exprs.get(oc.column.column_id)
            if e is None:
                outs.append({"kind": "column"})
            elif e.DESCRIPTOR.name == "ResolvedLiteralProto":
                outs.append({"kind": "literal", "value": value_json(e.value.type, e.value.value)})
            else:
                outs.append({"kind": e.DESCRIPTOR.name})
        r["columns"], r["outputs"] = cols, outs
    return r


def main(desc, cases_path, answers, out_path):
    fds = descriptor_pb2.FileDescriptorSet()
    fds.ParseFromString(open(desc, "rb").read())
    pool = descriptor_pool.DescriptorPool()
    for f in fds.file:
        pool.Add(f)
    cls = message_factory.GetMessageClass(pool.FindMessageTypeByName("googlesql.local_service.AnalyzeResponse"))
    out = []
    for c in json.load(open(cases_path, encoding="utf-8"))["cases"]:
        r = {"id": c["id"]}
        p = os.path.join(answers, c["id"] + ".response.pb")
        if os.path.exists(p):
            m = cls()
            m.ParseFromString(open(p, "rb").read())
            r["status"] = "accepted"
            r.update(describe(m))
        else:
            for kind, label in (("rejected.txt", "rejected"), ("invalid.txt", "invalid_request"), ("failure.txt", "failure"), ("trap.txt", "trap")):
                q = os.path.join(answers, c["id"] + "." + kind)
                if os.path.exists(q):
                    r["status"] = label
                    r["message"] = open(q, encoding="utf-8").read().strip()
                    break
            else:
                raise SystemExit("no answer for " + c["id"])
        out.append(r)
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
        f.write("\n")
    tally = {}
    for r in out:
        tally[r["status"]] = tally.get(r["status"], 0) + 1
    print("cases: %d %s" % (len(out), tally))


if __name__ == "__main__":
    main(*sys.argv[1:5])
