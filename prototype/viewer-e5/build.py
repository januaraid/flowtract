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

What this script computes is display only:
the normalised form of a report (`adapt_report`, the one place that knows the report format). Readings
are records of the read-back research prototype, selected with --readings and embedded unchanged in their
words (`select_readings`, `adapt_readings`). It decides nothing about a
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
# The report adapter: the only code that knows the members of `flowtract-verify-output/2` (typed values with
# INT64 as decimal strings, common and individual assumptions, the confirmed cause of a run-time error apart
# from the evaluator's auxiliary output, realizability). The page reads the normalised form only.

def cell(v):
    """A value of a table cell as {t, v}. The reports (`flowtract-verify-output/2`) write a value with its
    type, an INT64 as a decimal string: that string is handed on as it is and is never read as a number.
    The other forms are those of the example-judgement research output."""
    if v is None:
        return {"t": "null"}
    if isinstance(v, dict) and set(v) == {"type", "value"}:
        if v["value"] is None:
            return {"t": "null", "ty": v["type"]}
        if v["type"] == "BOOL":
            return {"t": "bool", "ty": "BOOL", "v": "TRUE" if v["value"] is True else "FALSE" if v["value"] is False else str(v["value"])}
        return {"t": "int" if v["type"] == "INT64" else "text", "ty": v["type"], "v": v["value"] if isinstance(v["value"], str) else json.dumps(v["value"])}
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
    return {"table": t.get("table"), "columns": t.get("columns") or [], "columnTypes": t.get("columnTypes") or [], "rows": [[cell(v) for v in r] for r in t.get("rows") or []]}


def names(items):
    return [a.get("name") if isinstance(a, dict) else str(a) for a in items or []]


def proposition(p):
    return {"id": p.get("id"), "kind": p.get("kind"), "requirement": p.get("requirement"), "condition": p.get("condition"),
            "statement": p.get("statement"), "statementDigest": p.get("statementDigest"), "result": p.get("result"),
            "reasons": p.get("reasons") or [], "scope": p.get("scope"), "text": p.get("text"), "goal": p.get("goal"),
            "stated": names(p.get("statedAssumptions")), "used": names(p.get("usedAssumptions")),
            "common": p.get("commonAssumptions"), "individual": p.get("individualAssumptions"), "assumptionsText": p.get("assumptionsText"),
            "evidence": [{"role": e.get("role"), "proof": e.get("proof"), "witness": e.get("witness"), "accepted": e.get("accepted"),
                          "facts": e.get("facts") or {}} for e in p.get("evidence") or []]}


def assumptions(a):
    """The stated assumptions in their classes, each with its `scope` (`declaredSchema`, `common` or
    `individual`) and the propositions an individual one is stated for, as the report gives them."""
    out = []
    for cls, key in (("outside", "needingOutsideConfirmation"), ("unused", "unusedInThisRun"), ("undetermined", "undetermined")):
        for x in (a or {}).get(key) or []:
            out.append({"name": x.get("name"), "digest": x.get("digest"), "tables": x.get("tables") or [], "about": x.get("about"),
                        "class": cls, "scope": x.get("scope"), "propositions": x.get("statedForPropositions") or [], "text": x.get("text")})
    return out


def stated(a):
    s = (a or {}).get("stated") or {}
    return {"common": s.get("common") or [], "individual": [{"name": x.get("name"), "propositions": x.get("propositions") or []} for x in s.get("individual") or []],
            "text": s.get("text")}


def counterexample(c):
    content = c.get("content") or {}
    outcome = content.get("outcome") or {}
    cause, aux, real = outcome.get("cause"), outcome.get("auxiliary") or {}, c.get("realizability") or {}
    if cause:   # what the kernel confirmed (or, for a candidate, did not): kept apart from the evaluator's output
        call = cause.get("call")
        cause = {"confirmed": cause.get("confirmedByKernel") is True, "node": cause.get("node"), "sourceTable": cause.get("sourceTable"),
                 "part": cause.get("part") or {}, "partText": cause.get("partText"), "row": [cell(v) for v in cause.get("row") or []],
                 "error": cause.get("error") or {}, "text": cause.get("text"),
                 "rowColumns": cause.get("rowColumns") or [], "rowColumnTypes": cause.get("rowColumnTypes") or [],
                 "call": None if not call else {"function": call.get("function"), "safe": call.get("safe"), "arguments": [cell(v) for v in call.get("arguments") or []],
                                                 "argumentTypes": call.get("argumentTypes") or [], "text": call.get("text")}}
    details = [{"node": d.get("node"), "row": [cell(v) for v in d.get("row") or []], "error": d.get("error") if isinstance(d.get("error"), str) else json.dumps(d.get("error"), ensure_ascii=False),
                "raw": json.dumps({k: v for k, v in d.items() if k not in ("node", "row", "error")}, ensure_ascii=False)} for d in aux.get("computedDetail") or []]
    return {"proposition": c.get("proposition"), "violates": c.get("violates"), "requirement": c.get("requirement"),
            "requirementTitle": c.get("requirementTitle"), "condition": c.get("condition"), "statement": c.get("statement"),
            "refutedGoal": c.get("refutedGoal"), "target": c.get("target"), "upstream": c.get("upstream") or {},
            "premises": c.get("premisesThatHold") or {}, "expected": c.get("expected"), "reason": c.get("reason"),
            "confirmed": c.get("confirmed") or {}, "scope": c.get("scope"), "scopeText": c.get("scopeText"),
            "reproducedOnBigQuery": c.get("reproducedOnBigQuery"),
            "realizability": {"inFormalModel": real.get("inFormalModel"), "inRealEnvironment": real.get("inRealEnvironment"), "text": real.get("text"),
                              "nullInRequired": real.get("nullInRequiredColumns") or [], "nullInRequiredText": real.get("nullInRequiredColumnsText")},
            "inputs": [table(t) for t in content.get("inputs") or []],
            "outcome": {"kind": outcome.get("kind"), "text": outcome.get("text"), "cause": cause, "causeText": outcome.get("causeText"),
                        "auxiliary": {"confirmed": aux.get("confirmedByKernel"), "text": aux.get("text"), "note": aux.get("computedNote"), "details": details},
                        **(table(outcome) if outcome.get("kind") == "success" else {})},
            "authorNote": (content.get("authorNote") or {}).get("text")}


def adapt_report(raw):
    return {"schema": raw.get("schema"), "established": raw.get("established"), "exit": raw.get("exit"),
            "reason": raw.get("reason") or {}, "message": raw.get("message"),
            "target": (raw.get("identity") or {}).get("target"), "identity": raw.get("identity") or {},
            "props": [proposition(p) for p in raw.get("propositions") or []],
            "normal": proposition(raw["normalExecution"]) if raw.get("normalExecution") else None,
            "unformalized": raw.get("unformalizedConditions") or [], "assumptions": assumptions(raw.get("assumptions")), "stated": stated(raw.get("assumptions")),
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
            # `fixture`: the study names the requirement system of the fixture itself `full`; every other system was
            # made by the study for comparison (the output has no member that says so)
            "systems": [{"id": s["id"], "fixture": s["id"] == "full", "title": s.get("title"), "about": s.get("about"), "method": s.get("method"),
                         "statements": [x.get("id") for x in s.get("statements") or []], "assumptions": s.get("assumptions") or []} for s in raw.get("systems") or []],
            "examples": [{"id": e["id"], "title": e.get("title"), "note": e.get("note"),
                          "inputs": [{"table": t.get("table"), "rows": rows(t.get("rows") or [])} for t in e.get("inputs") or []],
                          "claims": [{"id": c["id"], "title": c.get("title")} for c in e.get("claims") or []],
                          "implementation": {"computed": (e.get("implementation") or {}).get("computed"), "outcome": (e.get("implementation") or {}).get("outcome"),
                                             "rows": rows((e.get("implementation") or {}).get("rows"))}} for e in raw.get("examples") or []],
            "judgements": judgements}


# ---------------------------------------------------------------------------------------------------------
# Readings of the read-back research prototype (`flowtract-readback-prototype/1`, research/readback).
# Nothing here writes or changes a word of a reading: records are selected, whole members are left out, and
# nodes of the table form that are identical to nodes of the reading are stored once.

READING_EXTRA = ["Flowtract.report_ignores_unformalized",            # shown on the screen of strong and weak cases
                 "Flowtract.Catalog.nameTable_get", "Flowtract.Catalog.tableOf_get",   # the corrected map lookups
                 # two generated goals whose readings differ in the full name of one constant only
                 "Shop.PipelineTest.Goals.normalExecution"]
# constructed test propositions of the read-back prototype (corpus `cases`): pairs that must read differently.
# They are shown on #/readings only, labelled as test cases of the prototype, never as project data.
READING_CASES = [["ReadbackCases.atList", "ReadbackCases.atMap"], ["ReadbackCases.subNat", "ReadbackCases.subInt"],
                 ["ReadbackCases.existsImp", "ReadbackCases.existsAnd"],
                 ["ReadbackCases.namedProof"],
                 ["ReadbackCases.hiddenOne", "ReadbackCases.hiddenSame"],   # the hidden value argument (second review)
                 # pairs of the third review, and one record that has no reading (`reading: null`)
                 ["ReadbackCases.Third.carrierOne", "ReadbackCases.Third.carrierTwo"],
                 ["ReadbackCases.Third.weighNat", "ReadbackCases.Third.weighInt"],
                 ["ReadbackCases.Third.nilNat", "ReadbackCases.Third.nilBool"],
                 ["ReadbackCases.Third.matchOne", "ReadbackCases.Third.matchTwo"],
                 ["ReadbackCases.Priv.usesA", "ReadbackCases.Priv.usesB"],
                 # pairs of the fourth review (docs/readback-study.md 10.6: C-1, C-2, C-3, M-1, M-2)
                 ["ReadbackCases.Fourth.someNat", "ReadbackCases.Fourth.someBool"],
                 ["ReadbackCases.Fourth.letNat", "ReadbackCases.Fourth.letInt"],
                 ["ReadbackCases.Fourth.exVarLeft", "ReadbackCases.Fourth.exVarRight"],
                 ["ReadbackCases.Fourth.wordTrueVar", "ReadbackCases.Fourth.wordTrueConst"],
                 ["ReadbackCases.Fourth.fieldSign", "ReadbackCases.Fourth.fieldEscape"]]
READING_PROJECT = ["Shop.amountsPositive", "Shop.onlyQualifyingOrders", "Shop.allQualifyingOrders",
                   "Shop.Goals.normalExecution", "Shop.Goals.«R-01.amounts-positive».post",
                   "Shop.Goals.«R-02.only-qualifying».post", "Shop.Goals.«R-03.all-qualifying».post",
                   "Shop.CounterexampleTest.noZeroAmountOrders"]
READING_KEEP = ["id", "corpus", "kind", "context", "author", "lean", "checks", "frame", "formula", "parameters", "reading",
                "table", "aliases", "text", "textUnfolded", "tableText", "linearText", "constantsWithoutAuthorMeaning",
                "distributionConstantsWithoutPhrase", "names", "leanNames", "said", "notationSteps", "part",
                "stats", "none"]


def _number(node, seen):
    seen.setdefault(json.dumps(node, sort_keys=True, ensure_ascii=False), len(seen["#"]))
    seen["#"].append(None)
    for c in node.get("items") or []:
        _number(c, seen)
    if node.get("expand"):
        _number(node["expand"]["reading"], seen)


def _shrink(record):
    """A node of the table form that equals a node of the reading becomes a reference to it (`{"ref": n}`,
    n = position in a pre-order walk of the reading that also enters unfolded definitions)."""
    if not (record.get("reading") and record.get("table")):
        return record
    seen = {"#": []}
    _number(record["reading"], seen)
    table = dict(record["table"])
    for part in ("premises", "conclusions"):
        table[part] = [({"ref": seen[k]} if (k := json.dumps(n, sort_keys=True, ensure_ascii=False)) in seen else n)
                       for n in table.get(part) or []]
    return {**record, "table": table}


def select_readings(full, flowtract):
    """From the full output of the research run, the records the screens show (written to data/real)."""
    wanted = [s for r in flowtract["requirements"] if r.get("full") for p in r["parts"] for s in p["statements"]]
    wanted = list(dict.fromkeys(wanted + READING_EXTRA + READING_PROJECT + [x for pair in READING_CASES for x in pair]))
    by_id = {r["id"]: r for r in full["records"]}
    classes = {}
    for r in full["records"]:
        key = r["corpus"] + "|" + ((r.get("stats") or {}).get("class") or "D")
        classes[key] = classes.get(key, 0) + 1
    # counted here from the full output, never typed: the records of the projects (every corpus but `cases`), those of
    # them whose reading says nothing that nobody wrote (`said` = 0), and the records without a reading per reason
    real = [r for r in full["records"] if r["corpus"] != "cases"]
    none = {}
    for r in full["records"]:
        if r.get("reading") is None:
            key = r["corpus"] + "|" + str(r.get("none"))
            none[key] = none.get(key, 0) + 1
    return {"schema": full.get("schema"), "note": full.get("note"), "settings": full.get("settings"),
            "phrases": [p for p in full.get("phrases") or [] if p["id"] in ("nested", "unfold", "names", "lean-names")],
            "corpus": {"records": len(full["records"]), "classes": classes, "real": len(real),
                       "realSaidZero": sum(1 for r in real if r.get("said") == 0),
                       "realWithoutReading": sum(1 for r in real if r.get("reading") is None), "withoutReading": none},
            "phraseCount": len(full.get("phrases") or []), "casePairs": READING_CASES,
            "missing": [i for i in wanted if i not in by_id],
            "records": [_shrink({k: by_id[i][k] for k in READING_KEEP if k in by_id[i]}) for i in wanted if i in by_id]}


def adapt_readings(raw):
    """The shape the page uses: records by name, with two things computed from the plain text."""
    records = {}
    names_phrases = tuple(p["phrase"] for p in raw.get("phrases") or [] if p["id"] in ("names", "lean-names"))
    for r in raw["records"]:
        r = dict(r)
        lines = (r.get("text") or "").split("\n")
        frame = 1 if r.get("frame") and lines and lines[0] == r["frame"] else 0
        # the line that names the leading parameters exists in the plain text only; it is taken from there as it is
        r["parameterLine"] = lines[frame] if r.get("parameters") and len(lines) > frame else None
        # the last one or two lines of every text form list names (phrases `names`, `lean-names`); they are not counted as a line of the reading
        def body(text):
            ls = (text or "").split("\n")
            while names_phrases and ls and ls[-1].startswith(names_phrases):
                ls = ls[:-1]
            return ls
        r["measure"] = {"lines": len(body(r.get("text"))), "longest": max((len(x) for x in body(r.get("text"))), default=0),
                        "linesUnfolded": len(body(r.get("textUnfolded")))}
        records[r["id"]] = r
    phrases = {p["id"]: p["phrase"] for p in raw.get("phrases") or []}
    return {"schema": raw.get("schema"), "note": raw.get("note"), "settings": raw.get("settings"), "phrases": phrases,
            "corpus": raw.get("corpus"), "phraseCount": raw.get("phraseCount"), "casePairs": raw.get("casePairs") or [], "missing": raw.get("missing") or [], "records": records}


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
    overlays = load(MOCK / "overlays.json")
    reports = {f[:-5]: adapt_report(load(REAL / f)) for f in prov["files"] if f.startswith(("valid-", "scene"))}
    if readings_path:   # the full output of the research run: select again what the screens show
        (REAL / "readings.json").write_text(json.dumps(select_readings(load(readings_path), flowtract), ensure_ascii=False,
                                                       separators=(",", ":"), sort_keys=True), encoding="utf-8", newline="\n")
    readings = adapt_readings(load(REAL / "readings.json"))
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
