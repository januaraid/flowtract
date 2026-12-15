#!/usr/bin/env python3
"""Extracts, from REAL outputs of the product, the small data files the viewer prototype is built from.

    python prototype/viewer-e5/extract.py <dir with the real outputs> <revision label>

The directory holds what the product wrote (see README.md of this directory for the commands):

    catalog/flowtract/   catalog data of this repository's specification (`flowtract-dev catalog`)
    catalog/shop/        catalog data of the fixture project testdata/shop/dataform/flowtract
    reports/*.json       reports of `verify --format json` (collect_real.py)
    translate-valid-orders.json   the answer of `translate --format json`

Written into prototype/viewer-e5/data/real/: `flowtract.json`, `shop.json`, the reports and the translate
answer as they were printed, and `PROVENANCE.json`. Nothing is computed about a requirement here: the
script selects and copies. The one thing it reads that no product output carries yet is the literal of the
requirement system in the Lean source of the fixture (titles and purposes of requirements), copied as text.
Standard library only; a prototype tool, not a product function.
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OUT = HERE / "data" / "real"

# The requirements of Flowtract's own specification that are shown in full (directive: REQ-01 condition 1,
# a complex proposition, one with many variables, normal execution and proof checking — REQ-08).
FULL = ["REQ-01", "REQ-08"]
REPORTS = ["valid-orders", "scene1-filter-removed", "scene1-cancelled-order", "scene3-run-time-error", "scene3-abs",
           "scene6-row-the-filter-drops", "scene6-cause-stated", "scene9-common", "scene9-individual"]


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    # compact and with sorted keys: the same input gives the same bytes
    path.write_text(json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def declarations(catalog_dir):
    decls = {}
    for part in sorted((catalog_dir / "decl").glob("*.json")):
        for d in load(part):
            decls[d["name"]] = d
    return decls


def slim(d):
    """The members of a declaration the prototype shows (the display model of the formula as the product made it)."""
    math = (d.get("views") or {}).get("math")
    return {"name": d["name"], "kind": d["kind"], "module": d["module"], "lines": d["lines"], "doc": d.get("doc"),
            "about": d.get("about"), "source": d.get("source"), "signature": (d.get("pp") or {}).get("signature"),
            "math": math, "axioms": d.get("axioms") or [], "references": [r[0] for r in d.get("references") or []]}


def brief(d):
    """A referred definition: enough to say what the name means, as its author wrote it."""
    return {"name": d["name"], "kind": d["kind"], "module": d["module"], "about": d.get("about"),
            "doc": (d.get("doc") or "")[:600]}


def flowtract(catalog_dir):
    c = load(catalog_dir / "catalog.json")
    decls = declarations(catalog_dir)
    out = {"project": c["project"], "goals": c["goals"], "symbols": c["symbols"], "requirements": [], "decls": {}, "refs": {}}
    for r in c["requirements"]:
        item = r["item"]
        names = {s["digest"]: s["name"] for s in r["statements"]}
        full = item["id"] in FULL
        parts = [{"title": p["title"], "about": p["about"], "statements": [names[x] for x in p["statements"]]} for p in item["parts"]]
        direct = {n for p in parts for n in p["statements"]}
        entry = {"id": item["id"], "title": item["title"], "category": item["category"], "purpose": item["purpose"],
                 "subject": item["subject"], "full": full,
                 "conditions": len(parts), "formalized": sum(1 for p in parts if p["statements"]),
                 "supporting": [names[x] for x in item["statements"] if names[x] not in direct]}
        if full:
            entry["parts"] = parts
            entry["notes"] = item["notes"]
            for n in sorted(direct):
                out["decls"][n] = slim(decls[n])
                for ref in (decls[n].get("views") or {}).get("math", {}) and decls[n]["views"]["math"].get("consts", []) or []:
                    if ref in decls and ref not in out["refs"]:
                        out["refs"][ref] = brief(decls[ref])
        out["requirements"].append(entry)
    return out


def lean_string(text, key, start=0):
    m = re.compile(key + r'\s*:=\s*"((?:[^"\\]|\\.)*)"').search(text, start)
    return (m.group(1), m.end()) if m else (None, start)


def systems(source):
    """The literal `Shop.systems` of the fixture, read as text: titles, purposes, conditions, propositions."""
    body = source[source.index("def systems"):]
    target, at = lean_string(body, "target")
    title, at = lean_string(body, "title", at)
    purpose, at = lean_string(body, "purpose", at)
    reqs = []
    for chunk in re.split(r"\{\s*id\s*:=\s*\"(R-[0-9]+)\"", body[at:])[1:]:
        reqs.append(chunk)
    out = []
    for rid, chunk in zip(reqs[0::2], reqs[1::2]):
        rtitle, a = lean_string(chunk, "title")
        rpurpose, a = lean_string(chunk, "purpose", a)
        conds = []
        for piece in chunk[a:].split("{ text :=")[1:]:
            text = re.match(r'\s*"((?:[^"\\]|\\.)*)"', piece).group(1)
            props = [{"id": i, "statement": s} for i, s in re.findall(r'id\s*:=\s*"([^"]+)",\s*statement\s*:=\s*``([A-Za-z0-9_.]+)', piece)]
            conds.append({"text": text, "propositions": props})
        out.append({"id": rid, "title": rtitle, "purpose": rpurpose, "conditions": conds})
    return [{"target": target, "title": title, "purpose": purpose, "requirements": out}]


def shop(catalog_dir, real):
    decls = declarations(catalog_dir)
    keep = {n: slim(d) for n, d in decls.items()
            if n.startswith("Shop.") and not any(x in n for x in ("PipelineTest", "CounterexampleTest", "ProofAux", "._", ".eq_", ".match_"))}
    project = REPO / "testdata" / "shop" / "dataform" / "flowtract"
    compiled = load(REPO / "testdata" / "shop" / "artifacts" / "real" / "dataform" / "compile.json")
    sql = {}
    for t in compiled.get("tables", []):
        name = ".".join([t["target"]["database"], t["target"]["schema"], t["target"]["name"]])
        if name == "flowtract-fixture.mart.valid_orders":
            sql[name] = t.get("query", "")
    sys.path.insert(0, str(REPO / "scripts"))
    import check_counterexample as cc  # the SQL the scene generators put into the compile result
    scene_sql = {"scene1-filter-removed": cc.SQL["no-filter"], "scene3-run-time-error": cc.SQL["plus-one"],
                 "scene6-row-the-filter-drops": cc.SQL["guarded"], "scene6-cause-stated": cc.SQL["guarded"],
                 "scene1-cancelled-order": cc.SQL["no-filter"], "scene3-abs": cc.SQL["abs"],
                 "scene9-common": cc.SQL["plus-one"], "scene9-individual": cc.SQL["plus-one"]}
    return {"systems": systems((project / "Shop" / "Requirements.lean").read_text(encoding="utf-8")), "decls": keep, "sql": sql,
            "sceneSql": scene_sql,
            "symbols": load(catalog_dir / "catalog.json")["symbols"]}


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    real, revision = Path(sys.argv[1]), sys.argv[2]
    dump(OUT / "flowtract.json", flowtract(real / "catalog" / "flowtract"))
    dump(OUT / "shop.json", shop(real / "catalog" / "shop", real))
    for name in REPORTS:
        (OUT / f"{name}.json").write_bytes((real / "reports" / f"{name}.json").read_bytes())
    (OUT / "translate-valid-orders.json").write_bytes((real / "translate-valid-orders.json").read_bytes())
    dump(OUT / "PROVENANCE.json", {"revision": revision, "files": sorted(p.name for p in OUT.glob("*.json") if p.name != "PROVENANCE.json")})
    for p in sorted(OUT.glob("*.json")):
        print(f"{p.stat().st_size:>9} {p.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
