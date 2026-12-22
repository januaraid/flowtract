"""Turn a catalog directory (the output of `flowtract docs`) into the data file of the study's page.

    python convert.py <catalog dir> <out file> [<expected states .json>]

Only values are carried over. States are not: the page computes them from the recorded results. The third argument
receives the states the product computed for the same data, for the comparison in check_states.py.
"""
import json
import re
import sys
from pathlib import Path

SEP = "\x1f"


def blocks(part, *roles):
    out = []
    for d in part.get("description", []):
        if d["role"] in roles:
            out += [b[1] if isinstance(b[1], str) else json.dumps(b[1], ensure_ascii=False) for b in d.get("blocks", [])]
    return out


def main(cat_dir, out, expected=None):
    root = Path(cat_dir)
    cat = json.loads((root / "catalog.json").read_text(encoding="utf-8"))
    part_of = {row[0]: row[1] for row in cat["index"]}
    cache = {}

    def load(name):
        if name not in cache:
            f = root / name
            cache[name] = json.loads(f.read_text(encoding="utf-8")) if f.exists() else {}
        return cache[name]

    def decl(name):
        n = part_of.get(name)
        if n is None or n < 0:
            return {}, {}
        if f"decl/{n}.json" not in cache:
            cache[f"decl/{n}.json"] = {d["name"]: d for d in json.loads((root / f"decl/{n}.json").read_text(encoding="utf-8"))}
        return cache[f"decl/{n}.json"].get(name, {}), load(f"reading/{n}.json").get(name, {})

    results = json.loads((root / "results.json").read_text(encoding="utf-8")) if (root / "results.json").exists() else []
    verdict, corr = {}, {}
    for r in results:
        t = r["target"] if isinstance(r["target"], str) else r["target"].get("name", "")
        corr[t] = r["correspondence"]
        for p in r["result"].get("propositions", []):
            verdict[t, p["id"]] = p["result"]
        ne = r["result"].get("normalExecution") or {}
        if ne.get("result"):
            verdict[t, ne.get("id", "flowtract:normal-execution")] = ne["result"]

    toks = []

    def put(*xs):
        toks.extend(str(x).replace(SEP, " ") for x in xs)

    def many(xs, f):
        put(len(xs))
        for x in xs:
            f(x)

    def ref(r):
        put(*r)

    def goal(g):
        put(g["id"], g["title"], g["parent"], g.get("kind", ""))
        many(g["requirements"], ref)

    def req(r):
        it = r["item"]
        target = it.get("target") or ""
        names = {s["digest"]: s["name"] for s in r.get("statements", [])}
        put(target, it["id"], it["title"], corr.get(target, ""))

        def prop(p):
            pid, name = p
            d, rd = decl(name)
            lines = rd.get("lines") or []
            text = "\n".join(l[0] + "".join(s[0] for s in l[1:]) for l in lines) if lines else "読み下しはありません。"
            pp = d.get("pp") or {}
            put(pid, d.get("title") or name, text, "".join(x if isinstance(x, str) else x[0] for x in pp.get("signature") or []) or name, d.get("source") or name,
                verdict.get((target, pid), ""))

        def cond(c):
            scene = next((d for d in c.get("description", []) if d["role"] == "scene"), None)
            put(c["title"], f"誰が: {scene['who']}\n状況: {scene['situation']}\nしたいこと: {scene['wants']}" if scene else
                "利用シーンは書かれていません。")
            ps = [(p["id"], p["statement"]) for p in c.get("propositions") or []] or \
                 [(names.get(s, s), names.get(s, s)) for s in c.get("statements", [])]
            limits = ["対象外: " + t for t in blocks(c, "outOfScope", "limits")]
            assumed = sorted({a if isinstance(a, str) else a.get("name", "") for p in c.get("propositions") or []
                              for a in p.get("assumptions", [])})
            limits += ["前提: " + a for a in assumed]
            if not ps:
                limits.append("この条件には形式命題がありません。検証の対象ではありません。")
            many(limits, put)
            many(ps, prop)
        many(it["parts"], cond)

    put(cat["project"].get("title") or cat["project"]["id"])
    many(cat["goals"], goal)
    many(cat["requirements"], req)
    Path(out).write_text(SEP.join(toks), encoding="utf-8", newline="")
    print(f"{out}: {len(cat['goals'])} goals, {len(cat['requirements'])} requirements, "
          f"{sum(len(r['item']['parts']) for r in cat['requirements'])} conditions, {Path(out).stat().st_size} bytes")
    if expected:
        st = cat.get("status") or {}
        ts = st.get("targets", [])
        cc = cat.get("conditionCounts") or {}
        cond, prop_state = {}, {}
        for t in ts:
            for r in (t.get("requirements") or []) if t["correspondence"] == "corresponds" else []:
                for c in r["conditions"]:
                    cond[f"{r['key'][0]}|{r['key'][1]}|{c['index']}"] = c["status"]
                    for p in c["propositions"]:
                        prop_state[f"{r['key'][0]}|{r['key'][1]}|{c['index']}|{p['position']}"] = p["status"]
        Path(expected).write_text(json.dumps({"goals": {g["id"]: g["breakdown"] for g in st["goals"]} if st.get("goals") else
                                                        dict(cc.get("goals") or []), "conditions": cond, "propositions": prop_state,
                                              "correspondence": corr}, ensure_ascii=False, indent=1), encoding="utf-8")


main(*sys.argv[1:4])
