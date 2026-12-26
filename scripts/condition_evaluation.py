"""Renews docs/condition-evaluation.md: the traceable record of the evaluation, one row per condition.

    python scripts/condition_evaluation.py            renews the document
    python scripts/condition_evaluation.py --check    writes nothing, ends with 1 if the document is not up to date

Taken from formal/Flowtract/Traceability.lean at every run: the numbers, the condition texts, the theorems and what
remains. Judged by hand and kept in the document alone: the columns KEPT. They are carried over by the text of the
condition, or, where it was reworded, by its theorems and the likeness of the text. A condition that cannot be found
again gets TODO in those columns, and a row whose condition is gone is printed; both end the run with 1.

The theorems marked with a plus sign were not listed for any condition of that requirement at the commit START; the
git history is asked for that, and nothing is marked anew where it lacks the commit. This is a tool for a record of
our own development. It checks no proof, and a class it carries over is a judgement, not a result.
"""
import difflib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOC = ROOT / "docs" / "condition-evaluation.md"
LEAN = "formal/Flowtract/Traceability.lean"
START = "0a9373e"
TODO = "要記入"
HEAD = ["番号", "条件", "開始時", "開始時の評価", "行ったこと", "いまの分類", "残ること・命題が無い理由", "定理"]
KEPT = [2, 3, 4, 5]
STRING = r'"((?:[^"\\]|\\.)*)"'


def conditions(text):
    """[(requirement, number, title, body, theorems)] in the order of the file"""
    out, requirement, number, body = [], None, 0, None

    def close():
        if body is not None:
            t = "\n".join(body)
            listed = t[t.rfind("statements :="):] if "statements :=" in t else ""
            out.append((requirement, number, re.search("title := " + STRING, t).group(1), t,
                        re.findall(r"``([\w.'«»?!]+)", listed)))

    for line in text.replace("\r\n", "\n").split("\n"):
        new = re.match(r'  \{ id := "(REQ-\d+)"', line)
        if new or (requirement and (re.match(r"      \[?\s*\{ title :=", line) or re.match(r"    \w+ := |end ", line))):
            close()
            body = None
        if new:
            requirement, number = new.group(1), 0
        elif requirement and re.match(r"      \[?\s*\{ title :=", line):
            number, body = number + 1, [line]
        elif body is not None:
            body.append(line)
    return out


def remains(body, text):
    """The first sentence of what the author wrote about what is not covered (in place, or as a named text of the file)"""
    named = re.search(r"\bnotFormal := (\w+)", body)
    if named:
        return re.search(r"\bdef " + named.group(1) + r" : String :=\s*" + STRING, text).group(1).split("。")[0] + "。"
    for field in ("notFormal", "state", "limits"):
        # A text is one string, or a list of blocks (`.paragraph "…"`, `.list ["…", …]`); a heading says nothing by itself.
        found = re.search(r"\b" + field + r" := (?:\[\s*)?(?:\.heading " + STRING.replace("((", "(?:(", 1) + r",\s*)*"
                          r"(?:\.paragraph )?(?:\.list \[\s*)?" + STRING, body)
        if found:
            return found.group(1).split("。")[0] + "。"
    return ""


def cell(text):
    return text.replace("\\\"", '"').replace("|", "\\|").replace("\n", " ").strip()


def split_row(line):
    return [c.strip() for c in re.split(r"(?<!\\)\|", line.strip())[1:-1]]


def short(theorem):
    return theorem.removeprefix("Flowtract.")


# Names at START that were renamed later without a change of meaning (the GoogleSQL area, docs/dialect-separation.md):
# a renamed theorem is not marked as new.
RENAMED = [("Flowtract.Sql.", "Flowtract.GoogleSql."), ("Flowtract.Resolved.", "Flowtract.GoogleSql.Resolved."),
           ("Flowtract.Analyzer.", "Flowtract.GoogleSql.Analyzer.")]


def renamed(theorem):
    for old, new in RENAMED:
        if theorem.startswith(old):
            return new + theorem[len(old):]
    return theorem


def carry(now, rows):
    """index of the present condition -> old row"""
    found, free = {}, list(rows)
    for i, c in enumerate(now):
        for r in free:
            if r[0].split(" ")[0] == c[0] and r[1] == cell(c[2]):
                found[i] = r
                free.remove(r)
                break
    for i, c in enumerate(now):
        if i in found:
            continue
        best, score = None, 0.5
        for r in free:
            if r[0].split(" ")[0] != c[0]:
                continue
            names = set(re.findall(r"`([^`]+)`", r[7]))
            mine = {short(t) for t in c[4]}
            common = len(names & mine) / max(1, len(names | mine))
            value = max(difflib.SequenceMatcher(None, r[1], cell(c[2]), autojunk=False).ratio(), common)
            if value > score:
                best, score = r, value
        if best:
            found[i] = best
            free.remove(best)
    return found, free


def main(check):
    old = DOC.read_text(encoding="utf-8")
    head, _, rest = old.partition("\n## 条件ごとの記録\n")
    _, _, tail = rest.partition("\n## ")
    rows = [split_row(l) for l in rest.partition("\n## ")[0].split("\n") if l.startswith("| REQ-")]
    source = (ROOT / LEAN).read_text(encoding="utf-8")
    now = conditions(source)
    show = subprocess.run(["git", "-C", str(ROOT), "show", START + ":" + LEAN], capture_output=True)
    before = {}
    for c in conditions(show.stdout.decode("utf-8")) if show.returncode == 0 else []:
        before.setdefault(c[0], set()).update(renamed(t) for t in c[4])
    found, gone = carry(now, rows)
    lines, todo = [], []
    for i, (requirement, number, title, body, theorems) in enumerate(now):
        kept = [found[i][k] for k in KEPT] if i in found else [TODO] * len(KEPT)
        if TODO in kept:
            todo.append(f"{requirement} {number}: {title}")
        if not lines or not lines[-1].startswith(f"| {requirement} "):
            lines += ["", f"### {requirement}", "", "| " + " | ".join(HEAD) + " |", "|" + "---|" * len(HEAD)]
        was = set(re.findall(r"＋`([^`]+)`", found[i][7])) if i in found else set()
        mark = lambda t: "＋" if (t not in before.get(requirement, ()) if before else short(t) in was) else ""
        lines.append("| " + " | ".join(
            [f"{requirement} の {number}", cell(title), *kept, cell(remains(body, source)),
             "、".join(mark(t) + f"`{short(t)}`" for t in theorems) or "無し"]) + " |")
    new = head + "\n## 条件ごとの記録\n" + "\n".join(lines) + "\n\n## " + tail
    names = {t for c in now for t in c[4]}
    print(f"requirements {len({c[0] for c in now})}, conditions {len(now)}, with propositions "
          f"{sum(bool(c[4]) for c in now)}, without {sum(not c[4] for c in now)}, theorems listed "
          f"{sum(len(c[4]) for c in now)} ({len(names)} different)")
    for t in todo:
        print("to fill in:", t)
    for r in gone:
        print("condition gone:", r[0], r[1])
    stale = new != old
    if check:
        print("the document is", "not up to date" if stale else "up to date")
    elif stale:
        DOC.write_text(new, encoding="utf-8", newline="\n")
    return 1 if todo or gone or (check and stale) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main("--check" in sys.argv[1:]))
