"""Compare two sets of answers to the same request files byte by byte.

An answer set is a directory with one file per request: <case>.response.pb (accepted), <case>.rejected.txt,
<case>.invalid.txt or <case>.failure.txt (compare/native_main.cc, selftest/run_node.mjs and the wasmtime runner
write this layout).

usage: compare_answers.py <label> <requests dir> <answers A> <answers B> <out.json>
Writes <out.json> (summary and every difference) and <out>.hashes.tsv (per request: sha256 of the request, kind
and sha256 of both answers, equal). Exit code 0 also when there are differences: the caller reads the summary.
"""
import hashlib
import json
import os
import sys

KINDS = (("response.pb", "accepted"), ("rejected.txt", "rejected"), ("invalid.txt", "invalid_request"),
         ("failure.txt", "analyzer_failure"), ("trap.txt", "trap"))


def answer(d, case):
    for ext, kind in KINDS:
        p = os.path.join(d, case + "." + ext)
        if os.path.exists(p):
            return kind, open(p, "rb").read()
    return "missing", b""


def main(label, req, a, b, out):
    sha = lambda x: hashlib.sha256(x).hexdigest()
    cases = sorted(f[:-len(".request.pb")] for f in os.listdir(req) if f.endswith(".request.pb"))
    rows, diffs, tally = [], [], {}
    for c in cases:
        ka, ba = answer(a, c)
        kb, bb = answer(b, c)
        equal = ka == kb and ba == bb
        key = ("identical " + ka) if equal else ("DIFFERENT " + (ka if ka == kb else ka + " / " + kb))
        tally[key] = tally.get(key, 0) + 1
        rows.append((c, sha(open(os.path.join(req, c + ".request.pb"), "rb").read()), ka, sha(ba), kb, sha(bb), "yes" if equal else "NO"))
        if not equal:
            text = lambda k, x: x.decode("utf-8", "replace")[:300] if k != "accepted" else "(%d bytes)" % len(x)
            diffs.append({"case": c, "a": ka, "b": kb, "a_text": text(ka, ba), "b_text": text(kb, bb)})
    summary = {"label": label, "requests": len(cases), "identical": sum(v for k, v in tally.items() if k.startswith("identical")),
               "different": len(diffs), "tally": dict(sorted(tally.items())), "differences": diffs}
    json.dump(summary, open(out, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    with open(os.path.splitext(out)[0] + ".hashes.tsv", "w", encoding="utf-8", newline="\n") as f:
        f.write("case\trequest_sha256\ta_kind\ta_sha256\tb_kind\tb_sha256\tequal\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    print("%s: requests=%d identical=%d different=%d %s" % (label, len(cases), summary["identical"], len(diffs), json.dumps(summary["tally"])))


if __name__ == "__main__":
    main(*sys.argv[1:6])
