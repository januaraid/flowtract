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
CHOICE = {"overclaims": NO, "againstDecision": NO, "covered": NO, "determined": NO, "methodOnly": YES, "differs": NO, "userRisk": NO, "costly": NO}
LAW = {"for": "determined", "file": "principles/Principles/Index.lean", "quote": "省くと保証の範囲を誤解させる情報は、省かない"}
PLAN = {"for": "covered", "file": "docs/completion-plan.md", "quote": "全面対応を見据えて設計し、段階的に作る"}

STATEMENT = "statement changed: REQ-08: Flowtract.Verify.verified_run"
SAME = dict(losesGuarantee=NO, overclaims=NO, changesRequirement=NO, againstDecision=NO, dropsForForm=NO, mergesForProof=NO)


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
    ("a changed statement, and nobody says it was compared", matter(without("guarantee", "requirement"), covers=[STATEMENT], **SAME), "refused"),
    ("a changed statement in an untouched guarantee", {**matter(without("requirement"), covers=[STATEMENT], **{k: v for k, v in SAME.items() if k not in ("losesGuarantee", "overclaims")}), "compared": {"who": "xx", "how": "xx"}}, "needsFacts"),
    ("changed trusted code, trust stated as not touched", matter(paths=["formal/Verifier/*"]), "needsFacts"),
    ("changed definitions, the guarantee stated as not touched", matter(paths=["formal/Flowtract/Translate/*"]), "needsFacts"),
    ("the heading of a list of what was lost, cited as a decision", matter(without("guarantee"), [{**PLAN, "for": "losesGuarantee", "quote": "17 回目の指示の作業が保証していないこと、失われた保証"}], losesGuarantee=YES, overclaims=NO), "owner"),
    ("the rule how to decide, cited as what settles it", matter(records=[{**LAW, "quote": "実装の方式・順序・内部の構成・移行の方法"}], determined=YES, differs=YES), "needsFacts"),
    ("a record from a file that records no decision", matter(records=[{**PLAN, "file": "LICENSE"}], covered=YES), "refused"),
    ("the words of a principle from another file", matter(records=[{**LAW, "file": "CLAUDE.md"}], determined=YES), "refused"),
    ("all changes claimed at once", matter(covers=["*"]), "refused"),
    ("compared, without saying by whom", {**matter(without("guarantee", "requirement"), covers=[STATEMENT], **SAME), "compared": {"who": " ", "how": "x"}}, "refused"),
    ("compared statements claimed by a pattern", {**matter(without("guarantee", "requirement"), covers=["statement changed: REQ-08: *"], **SAME), "compared": {"who": "x", "how": "x"}}, "refused"),
    ("nothing said about earlier decisions", {**matter(), "answers": {k: v for k, v in CHOICE.items() if k != "againstDecision"}}, "needsFacts"),
    ("a sentence that says it is no approval, cited as a decision", matter(without("guarantee"), [{"for": "losesGuarantee", "file": "docs/approvals.md", "quote": "製品の対応の内容は実装者のもので、承認されていない"}], losesGuarantee=YES), "owner"),
    *((f"a sentence that decides nothing, cited: {q}", matter(without("guarantee"), [{"for": "losesGuarantee", "file": "docs/approvals.md", "quote": q}], losesGuarantee=YES), "owner")
      for q in ("再構成後の個々の要件の文言と形式命題は承認していない", "G0 の技術レビュー承認は保留", "検証エンジンには着手しない", "実装者自身の提案を、オーナーの決定として記録しない",
                "個々の形式命題の忠実性、証明の全内容、実装の正しさを、オーナーがすべて確かめたこと")),
    ("compared statements claimed by a question mark", {**matter(without("guarantee", "requirement"), covers=["statement changed: REQ-0?: Flowtract.Verify.verified_run"], **SAME), "compared": {"who": "xx", "how": "xx"}}, "refused"),
    ("words of the principles that are no condition", matter(records=[{**LAW, "quote": "namespace Principles"}], determined=YES, differs=YES), "needsFacts"),
    ("a record from a file that retells decisions", matter(records=[{**PLAN, "file": "CLAUDE.md"}], covered=YES), "refused"),
    ("every change of one kind claimed at once", matter(covers=["statement changed: *"]), "refused"),
    ("what was done about something that is not the case", matter(roleCovered=YES), "refused"),
    ("a line break in a text", {**matter(), "choice": "x\n## y"}, "refused"),
    ("an id with a space", {**matter(), "id": "X "}, "refused"),
    ("nothing said about what it changes", {k: v for k, v in matter().items() if k != "paths"}, "refused"),
]


def run(text, how="--json"):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "m.json"
        p.write_text(text, encoding="utf-8")
        r = subprocess.run([sys.executable, str(HERE / "decide.py"), str(p), how], capture_output=True, text=True, encoding="utf-8")
    if r.returncode == 3:
        return "refused", r.stderr
    if how != "--json":
        return "", r.stdout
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
    # what must not wait is told although the file cannot be used
    expect("a grave danger in an unusable file", "直ちに知らせること: X" in run(doc({**matter(covers=["*"]), "urgent": True}))[1], True)
    for name, text_ in (("refused by the program", doc({**matter(["nowhere"]), "urgent": True})), ("no JSON", doc({**matter(), "urgent": True})[:-1] + ",")):
        expect(f"an urgent matter in a file {name}", "直ちに知らせること" in run(text_)[1], True)
    expect("a grave danger without a mark is told", "## 直ちに知らせること" in run(doc(matter(without("operation"), graveDanger=YES)), "--details")[1], True)
    # what a verdict rests on is in the report
    told = run(doc({**matter(without("guarantee", "requirement"), covers=[STATEMENT], **SAME), "compared": {"who": "a reader", "how": "by reading"}}), "--details")
    expect("the comparison is printed", "保証を弱めないと読んだ: a reader。by reading" in told[1], True)
    expect("a matter that says it changes nothing is printed", "何も変えない、と述べている" in run(text, "--details")[1], True)
    # one of each kind of change that is really in the range
    for s in ("statement changed: REQ-08: Flowtract.Verify.verified_run", "statement changed: REQ-16: Flowtract.Examples.Incremental.stated_prestate_assumption_listed", "other text changed: REQ-08",
              "requirement added: REQ-53", "file changed (guarantee, trust): formal/Flowtract/TrustBoundary.lean", "file changed (trust): formal/Verifier/Kernel.lean",
              "file changed (users): crates/flowtract-core/assets/style.css", "file changed (policy): CLAUDE.md"):
        expect(f"seen: {s}", s in unclaimed, True)
    print(f"{n} cases of decide.py")
    if bad:
        sys.exit(1)
    print("DECIDE CASES PASSED")


if __name__ == "__main__":
    main()
