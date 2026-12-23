#!/usr/bin/env python3
"""What decide.py has to refuse or not delegate: the paths outside the proofs.

The judgement is proved (Principles/Decision/Proofs.lean). This covers what lies before it: reading
the file, looking for the quoted record, and what is seen in the difference of two commits. The
range is one of this repository's own history, so nothing has to be made. The cases are ways in
which a matter was once judged "implementer" by a file that leaves something out.
"""
import concurrent.futures as cf
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE, HEAD = "bbe2507a", "9d343859"
ALL = ["guarantee", "premise", "trust", "requirement", "users", "policy", "operation", "checks", "mechanism", "progress"]
YES, NO = {"is": True, "why": "x"}, {"is": False, "why": "x"}
CHOICE = {"covered": NO, "determined": NO, "methodOnly": YES, "differs": NO, "userRisk": NO, "costly": NO}
LAW = {"for": "determined", "file": "principles/Principles/Index.lean", "quote": "省くと保証の範囲を誤解させる情報は、省かない"}
PLAN = {"for": "covered", "file": "docs/completion-plan.md", "quote": "全面対応を見据えて設計し、段階的に作る"}


def matter(untouched=ALL, records=(), paths=(), covers=(), **answers):
    return {"id": "X", "title": "x", "choice": "x", "untouched": untouched, "paths": list(paths), "covers": list(covers),
            "records": list(records), "answers": {**CHOICE, **answers}}


def without(*areas):
    return [a for a in ALL if a not in areas]


# name, what is given, the verdict ("refused": the file is unusable)
CASES = [
    ("a choice of method alone", matter(), "implementer"),
    ("one record for another question lifts nothing", matter(without("guarantee"), [PLAN], losesGuarantee=YES, overclaims=NO, covered=YES), "owner"),
    ("a record for the question itself", matter(without("guarantee"), [{**PLAN, "for": "losesGuarantee"}], losesGuarantee=YES, overclaims=NO), "implementer"),
    ("a text that is not in the file", matter(without("guarantee"), [{**PLAN, "for": "losesGuarantee", "quote": "この保証を弱めることを、オーナーが認めた"}], losesGuarantee=YES, overclaims=NO), "owner"),
    ("method only, with a serious difference for users", matter(userRisk=YES), "owner"),
    ("method only, with a difference of what is guaranteed", matter(differs=YES), "owner"),
    ("settled by a principle, with a difference", matter(records=[LAW], differs=YES, determined=YES), "implementer"),
    ("said to be settled, no words of a principle", matter(determined=YES, differs=YES), "needsFacts"),
    ("a yes in an area stated as not touched", matter(widensTrust=YES), "needsFacts"),
    ("a changed file of an area stated as not touched", matter(paths=["formal/Flowtract/TrustBoundary.lean"]), "needsFacts"),
    ("a claimed change of an area stated as not touched", matter(covers=["statement changed: REQ-08: Flowtract.Verify.verified_run"]), "needsFacts"),
    ("a record from a file that records no decision", matter(records=[{**PLAN, "file": "LICENSE"}], covered=YES), "refused"),
    ("the words of a principle from another file", matter(records=[{**LAW, "file": "CLAUDE.md"}], determined=YES), "refused"),
    ("all changes claimed at once", matter(covers=["*"]), "refused"),
    ("every change of one kind claimed at once", matter(covers=["statement changed: *"]), "refused"),
    ("what was done about something that is not the case", matter(roleCovered=YES), "refused"),
    ("a line break in a text", {**matter(), "choice": "x\n## y"}, "refused"),
    ("an id with a space", {**matter(), "id": "X "}, "refused"),
    ("nothing said about what it changes", {k: v for k, v in matter().items() if k != "paths"}, "refused"),
]


def run(text):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "m.json"
        p.write_text(text, encoding="utf-8")
        r = subprocess.run([sys.executable, str(HERE / "decide.py"), str(p), "--json"], capture_output=True, text=True, encoding="utf-8")
    if r.returncode == 3:
        return "refused", []
    doc = json.loads(r.stdout)
    return doc["matters"][0]["verdict"], doc["unclaimed"]


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    doc = lambda m: json.dumps({"title": "t", "range": {"base": BASE, "head": HEAD}, "matters": [m]}, ensure_ascii=False)
    bad, n = 0, 0

    def expect(name, got, want):
        nonlocal bad, n
        n += 1
        if got != want:
            bad += 1
            print(f"FAIL {name}: {got}, expected {want}")

    with cf.ThreadPoolExecutor(6) as pool:
        got = list(pool.map(lambda c: run(doc(c[1])), CASES))
    for (name, _, want), (verdict, _) in zip(CASES, got):
        expect(name, verdict, want)
    unclaimed = got[0][1]  # the first case claims nothing
    text = doc(matter())
    expect("a member written twice", run(text.replace('"methodOnly":', '"methodOnly": {"is": false}, "methodOnly":'))[0], "refused")
    expect("an empty range", run(text.replace(HEAD, BASE))[0], "refused")
    expect("a list instead of an object", run("[]")[0], "refused")
    # one of each kind of change that is really in the range
    for s in ("statement changed: REQ-08: Flowtract.Verify.verified_run", "other text changed: REQ-08",
              "requirement added: REQ-53", "file changed (trust): formal/Flowtract/TrustBoundary.lean",
              "file changed (users): crates/flowtract-core/assets/style.css", "file changed (policy): CLAUDE.md"):
        expect(f"seen: {s}", s in unclaimed, True)
    print(f"{n} cases of decide.py")
    if bad:
        sys.exit(1)
    print("DECIDE CASES PASSED")


if __name__ == "__main__":
    main()
