#!/usr/bin/env python3
"""Byte comparison of the answers of two builds of the official source to the SAME AnalyzeRequest bytes.

usage: compare_bridge.py <label> <requests dir> <answers of build A> <answers of build B> <out.json>
An answers directory holds <case>.response.pb (serialized AnalyzeResponse) or <case>.error.txt per request.
Also writes <out without .json>.hashes.tsv: per request the sha256 of the request and of both answers.
Build A = bridge_native (unpatched official source, native x86_64); build B = the WebAssembly module.
"""
import hashlib, json, os, sys

label, req, a, b, out = sys.argv[1:]
names = sorted(f[:-len(".request.pb")] for f in os.listdir(req) if f.endswith(".request.pb"))
rows, stat = [], {"requests": len(names), "both_proto_identical": 0, "both_proto_different": 0,
                  "both_error_identical": 0, "both_error_different": 0, "verdict_different": 0}


def get(d, n):
    for ext, kind in ((".response.pb", "proto"), (".error.txt", "error")):
        p = os.path.join(d, n + ext)
        if os.path.exists(p):
            return kind, open(p, "rb").read()
    return "missing", b""


for n in names:
    (ka, da), (kb, db) = get(a, n), get(b, n)
    if ka != kb:
        stat["verdict_different"] += 1
        rows.append({"case": n, "a": ka, "b": kb, "a_error": da.decode("utf-8", "replace") if ka == "error" else None,
                     "b_error": db.decode("utf-8", "replace") if kb == "error" else None})
    elif da == db:
        stat["both_%s_identical" % ka] += 1
    else:
        stat["both_%s_different" % ka] += 1
        r = {"case": n, "kind": ka}
        if ka == "error":
            r.update(a_error=da.decode("utf-8", "replace"), b_error=db.decode("utf-8", "replace"))
        else:
            r.update(a_bytes=len(da), b_bytes=len(db), a_sha256=hashlib.sha256(da).hexdigest(), b_sha256=hashlib.sha256(db).hexdigest())
        rows.append(r)
# per request: the hashes, so that a re-run can be compared with this run line by line
h = lambda kind, data: "-" if kind == "missing" else hashlib.sha256(data).hexdigest()
with open(out[:-5] + ".hashes.tsv", "w", encoding="utf-8", newline="\n") as f:
    f.write("case\trequest_sha256\tA_kind\tA_sha256\tB_kind\tB_sha256\tequal\n")
    for n in names:
        (ka, da), (kb, db) = get(a, n), get(b, n)
        rq = hashlib.sha256(open(os.path.join(req, n + ".request.pb"), "rb").read()).hexdigest()
        f.write("\t".join([n, rq, ka, h(ka, da), kb, h(kb, db), "yes" if (ka, da) == (kb, db) else "NO"]) + "\n")
doc = {"label": label, "summary": stat, "differences": rows}
json.dump(doc, open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
print(label, json.dumps(stat))
for r in rows:
    print("  ", json.dumps(r, ensure_ascii=False)[:400])
