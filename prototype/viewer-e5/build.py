#!/usr/bin/env python3
"""Builds the viewer prototype of E5-B: ONE self-contained HTML file (prototype tool, not a product function).

    python prototype/viewer-e5/build.py [--out out/prototype/index.html]
                                        [--readings <readings.json>] [--verdicts <verdicts.json>]

Inputs: the data files of prototype/viewer-e5/data (real/: what the product printed, see extract.py and
collect_real.py; mock/: data written by hand for the prototype) and the assets (assets/*.js, style.css).
Output: one HTML page without any external address. Everything from the data files is treated as
untrusted text: it is embedded as JSON in a script element that is not executed, with the characters
`<`, `>`, `&` and the line separators written as \\u escapes, and the page's own script builds the DOM from
it with text nodes only. A Content-Security-Policy allows exactly the one script and the one style sheet
of the page, by their SHA-256, and nothing else.

What this script computes is display only and is labelled on the screen as derived by the prototype:
the normalised form of a report (`adapt_report`, the one place that knows the report format), and the
display aliases of repeated sub-terms of a formula model (`aliases`). It decides nothing about a
requirement, a proof or a verdict. Standard library only. The same inputs give the same bytes.
"""
import base64
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
REAL, MOCK, ASSETS = HERE / "data" / "real", HERE / "data" / "mock", HERE / "assets"
SCRIPTS = ["core.js", "formula.js", "parts.js", "pages.js", "main.js"]


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------------------------------------
# The report adapter: the only code that knows the members of `flowtract-verify-output/1`. A change of the
# report format (INT64 values as decimal strings, common and individual assumptions, a confirmed kind and
# place of an error) is absorbed here; the page reads the normalised form only.

def cell(v):
    """A value of a table cell as {t, v}: INT64 as a decimal string whether the report wrote a JSON number
    (the present format) or a string (the format under way), so that no value passes through a float."""
    if v is None:
        return {"t": "null"}
    if isinstance(v, bool):
        return {"t": "bool", "v": "TRUE" if v else "FALSE"}
    if isinstance(v, int):
        return {"t": "int", "v": str(v)}
    if isinstance(v, str):
        return {"t": "int", "v": v} if re.fullmatch(r"-?[0-9]+", v) else {"t": "text", "v": v}
    if isinstance(v, dict) and len(v) == 1:
        return cell(next(iter(v.values())))
    return {"t": "text", "v": json.dumps(v, ensure_ascii=False)}


def table(t):
    return {"table": t.get("table"), "columns": t.get("columns") or [], "rows": [[cell(v) for v in r] for r in t.get("rows") or []]}


def names(items):
    return [a.get("name") if isinstance(a, dict) else str(a) for a in items or []]


def proposition(p):
    return {"id": p.get("id"), "kind": p.get("kind"), "requirement": p.get("requirement"), "condition": p.get("condition"),
            "statement": p.get("statement"), "statementDigest": p.get("statementDigest"), "result": p.get("result"),
            "reasons": p.get("reasons") or [], "scope": p.get("scope"), "text": p.get("text"), "goal": p.get("goal"),
            "stated": names(p.get("statedAssumptions")), "used": names(p.get("usedAssumptions")),
            "evidence": [{"role": e.get("role"), "proof": e.get("proof"), "witness": e.get("witness"), "accepted": e.get("accepted"),
                          "facts": e.get("facts") or {}} for e in p.get("evidence") or []]}


def assumptions(a):
    """The stated assumptions in their classes. `scope` (common / individual) is read where the report gives
    it under one of the names tried here; the present format gives none, and the page then says so."""
    out = []
    for cls, key in (("outside", "needingOutsideConfirmation"), ("unused", "unusedInThisRun"), ("undetermined", "undetermined")):
        for x in (a or {}).get(key) or []:
            scope = x.get("scope") or x.get("level") or ("common" if x.get("common") is True else None)
            out.append({"name": x.get("name"), "digest": x.get("digest"), "tables": x.get("tables") or [], "about": x.get("about"),
                        "class": cls, "scope": scope if scope in ("common", "individual") else None,
                        "propositions": x.get("propositions") or [], "text": x.get("text")})
    return out


def counterexample(c):
    content = c.get("content") or {}
    outcome = content.get("outcome") or {}
    details = []
    # a detail the kernel confirmed (format under way) is kept apart from one the evaluator computed
    for key, confirmed in (("confirmedDetail", True), ("computedDetail", False)):
        for d in outcome.get(key) or []:
            details.append({"node": d.get("node"), "row": [cell(v) for v in d.get("row") or []], "error": d.get("error"),
                            "kind": d.get("kind"), "place": d.get("place") or d.get("expression"), "confirmed": confirmed})
    return {"proposition": c.get("proposition"), "violates": c.get("violates"), "requirement": c.get("requirement"),
            "requirementTitle": c.get("requirementTitle"), "condition": c.get("condition"), "statement": c.get("statement"),
            "refutedGoal": c.get("refutedGoal"), "target": c.get("target"), "upstream": c.get("upstream") or {},
            "premises": c.get("premisesThatHold") or {}, "expected": c.get("expected"), "reason": c.get("reason"),
            "confirmed": c.get("confirmed") or {}, "scope": c.get("scope"), "scopeText": c.get("scopeText"),
            "inputs": [table(t) for t in content.get("inputs") or []],
            "outcome": {"kind": outcome.get("kind"), "text": outcome.get("text"), "computedNote": outcome.get("computedNote"),
                        "details": details, **(table(outcome) if outcome.get("kind") == "success" else {})},
            "authorNote": (content.get("authorNote") or {}).get("text")}


def adapt_report(raw):
    return {"schema": raw.get("schema"), "established": raw.get("established"), "exit": raw.get("exit"),
            "reason": raw.get("reason") or {}, "message": raw.get("message"),
            "target": (raw.get("identity") or {}).get("target"), "identity": raw.get("identity") or {},
            "props": [proposition(p) for p in raw.get("propositions") or []],
            "normal": proposition(raw["normalExecution"]) if raw.get("normalExecution") else None,
            "unformalized": raw.get("unformalizedConditions") or [], "assumptions": assumptions(raw.get("assumptions")),
            "premises": raw.get("outsidePremises") or [], "trust": raw.get("trustBoundary") or [],
            "counterexamples": [counterexample(c) for c in raw.get("counterexamples") or []],
            "closure": raw.get("closure") or {}, "notAnalysed": raw.get("notAnalysed") or [],
            "conditions": raw.get("conditions") or [], "unusedEvidence": raw.get("unusedEvidence") or [], "warnings": raw.get("warnings") or []}


def adapt_translate(raw):
    return {"target": raw.get("target"), "order": raw.get("order") or [],
            "nodes": [{"name": n.get("name"), "kind": n.get("kind"), "reads": n.get("reads") or [], "columns": n.get("columns") or []} for n in raw.get("nodes") or []],
            "sources": [{"table": s.get("table"), "columns": s.get("columns") or [], "model": s.get("model") or [], "dropped": s.get("dropped") or []} for s in raw.get("sources") or []],
            "notAnalysed": raw.get("notAnalysed") or []}


def rows(rs):
    return None if rs is None else [[cell(v) for v in r] for r in rs]


def adapt_examples(raw):
    """The verdict tables of the example-judgement research prototype (`flowtract-example-judgement-prototype/1`),
    the only code that knows that format."""
    judgements = {}
    for j in raw.get("judgements") or []:
        judgements[j["system"] + "|" + j["example"]] = {
            "premisesHold": j.get("premisesHold"), "failedPremises": j.get("failedPremises") or [],
            "permitted": None if j.get("permittedOutputs") is None else [rows(o) for o in j["permittedOutputs"]],
            "implViolates": j.get("implementationViolates") or [], "implSatisfies": j.get("implementationSatisfiesSpecification"),
            "claims": {c["claim"]: {"verdict": c.get("verdict"), "ground": c.get("ground"), "theorem": c.get("theorem"),
                                    "with": rows(c.get("witnessWith")), "without": rows(c.get("witnessWithout")),
                                    "implHas": c.get("implementationHasIt"), "implDeviates": c.get("implementationDeviates")}
                       for c in j.get("claims") or []}}
    return {"schema": raw.get("schema"), "notice": raw.get("notice"), "target": raw.get("target"), "outputColumns": raw.get("outputColumns") or [],
            "inputTables": raw.get("inputTables") or [],
            "systems": [{"id": s["id"], "title": s.get("title"), "about": s.get("about"), "method": s.get("method"),
                         "statements": [x.get("id") for x in s.get("statements") or []], "assumptions": s.get("assumptions") or []} for s in raw.get("systems") or []],
            "examples": [{"id": e["id"], "title": e.get("title"), "note": e.get("note"),
                          "inputs": [{"table": t.get("table"), "rows": rows(t.get("rows") or [])} for t in e.get("inputs") or []],
                          "claims": [{"id": c["id"], "title": c.get("title")} for c in e.get("claims") or []],
                          "implementation": {"computed": (e.get("implementation") or {}).get("computed"), "outcome": (e.get("implementation") or {}).get("outcome"),
                                             "rows": rows((e.get("implementation") or {}).get("rows"))}} for e in raw.get("examples") or []],
            "judgements": judgements}


# ---------------------------------------------------------------------------------------------------------
# Display aliases of repeated sub-terms (issue #3), derived from the formula model of the catalog.

def walk(n, path="r"):
    yield path, n
    for i, c in enumerate(n.get("c") or []):
        yield from walk(c, f"{path}.{i}")
    if isinstance(n.get("f"), dict):
        yield from walk(n["f"], path + ".f")


def aliases(math):
    """Sub-terms that occur more than once, are applications, contain no binder and mention only variables
    of the leading universal quantifiers: each may be shown under one name without touching a binding."""
    if not math or not math.get("m"):
        return []
    prefix, node, body = set(), math["m"], "r"
    while node.get("k") == "all":
        prefix.add(node["v"])
        node, body = node["c"][0], body + ".0"
    found = {}
    for path, n in walk(node, body):
        if n.get("k") != "app" or not n.get("c"):
            continue
        inner = list(walk(n))
        if any(x.get("k") in ("all", "ex", "lam") for _, x in inner):
            continue
        if not {x["v"] for _, x in inner if x.get("k") == "var" and x.get("v") is not None} <= prefix:
            continue
        if len(inner) < 4:
            continue
        found.setdefault(json.dumps(n, sort_keys=True), []).append((path, len(inner)))
    chosen, taken = [], []
    used = {v.get("n") for v in math.get("vars") or []}
    free = [x for x in "pqsuwz" if x not in used]
    for key, occ in sorted(found.items(), key=lambda kv: (-kv[1][0][1], kv[1][0][0])):
        occ = [(p, s) for p, s in occ if not any(p.startswith(t + ".") for t in taken)]
        if len(occ) < 2 or not free:
            continue
        chosen.append({"name": free.pop(0), "paths": [p for p, _ in occ]})
        taken.extend(p for p, _ in occ)
    return chosen


# ---------------------------------------------------------------------------------------------------------

def hostile(raw):
    for r in raw["requirements"]:
        for c in r["conditions"]:
            if "repeat" in c:
                c["text"] = c["repeat"]["unit"] * c["repeat"]["times"]
                del c["repeat"]
    return raw


def data(readings_path, verdicts_path):
    prov = load(REAL / "PROVENANCE.json")
    flowtract, shop = load(REAL / "flowtract.json"), load(REAL / "shop.json")
    for d in flowtract["decls"].values():
        d["aliases"] = aliases(d.get("math"))
    overlays = load(MOCK / "overlays.json")
    reports = {f[:-5]: adapt_report(load(REAL / f)) for f in prov["files"] if f.startswith(("valid-", "scene"))}
    readings = {"real": False, **load(MOCK / "readings.json")}
    if readings_path:
        readings = {"real": True, "source": load(readings_path)}
    examples = adapt_examples(load(verdicts_path or REAL / "example-verdicts.json"))
    return {"revision": prov["revision"], "flowtract": flowtract, "shop": shop, "reports": reports,
            "translate": adapt_translate(load(REAL / "translate-valid-orders.json")),
            "scenes": load(MOCK / "scenes.json"), "leanref": load(MOCK / "leanref.json")["entries"], "readings": readings,
            "examples": examples, "diff": load(MOCK / "diff.json"), "overlays": overlays, "hostile": hostile(load(MOCK / "hostile.json"))}


def embed(value):
    """JSON that cannot close its element or become markup, whatever the data contain."""
    s = json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    for ch in ("<", ">", "&", " ", " "):
        s = s.replace(ch, "\\u%04x" % ord(ch))
    return s


def sha(text):
    return "sha256-" + base64.b64encode(hashlib.sha256(text.encode("utf-8")).digest()).decode("ascii")


def page(value):
    script = "\n".join((ASSETS / f).read_text(encoding="utf-8") for f in SCRIPTS)
    style = (ASSETS / "style.css").read_text(encoding="utf-8")
    for name, text in (("script", script), ("style", style)):
        if "</" + name in text.lower():
            raise SystemExit(f"the {name} of the page contains a closing tag of its own element")
    csp = f"default-src 'none'; script-src '{sha(script)}'; style-src '{sha(style)}'; base-uri 'none'; form-action 'none'"
    return ("<!DOCTYPE html>\n<html lang=\"ja\">\n<head>\n<meta charset=\"utf-8\">\n"
            f"<meta http-equiv=\"Content-Security-Policy\" content=\"{csp}\">\n"
            "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
            "<meta name=\"robots\" content=\"noindex\">\n"
            "<title>【試作】Flowtract ビューワー E5-B（本番のカタログではありません）</title>\n"
            f"<style>{style}</style>\n</head>\n<body>\n"
            "<noscript>この試作ページの表示には JavaScript が必要です。</noscript>\n"
            f"<script type=\"application/json\" id=\"data\">{embed(value)}</script>\n"
            f"<script>{script}</script>\n</body>\n</html>\n")


def main():
    args = sys.argv[1:]
    opts = {"--out": str(REPO / "out" / "prototype" / "index.html"), "--readings": None, "--verdicts": None}
    while args:
        if args[0] not in opts or len(args) < 2:
            print(__doc__)
            return 2
        opts[args[0]] = args[1]
        args = args[2:]
    out = Path(opts["--out"])
    out.parent.mkdir(parents=True, exist_ok=True)
    html = page(data(opts["--readings"], opts["--verdicts"]))
    out.write_text(html, encoding="utf-8", newline="\n")
    print(f"{out} ({len(html.encode('utf-8'))} bytes, sha256 {hashlib.sha256(html.encode('utf-8')).hexdigest()[:16]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
