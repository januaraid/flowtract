#!/usr/bin/env python3
"""Who decides: judge the matters written in principles/decisions/*.json.

    python principles/scripts/decide.py principles/decisions/<file>.json [--details | --json | --sensitivity] [--strict]
    python principles/scripts/decide.py --questions        the questions a matter can answer
    python principles/scripts/decide.py --signals BASE HEAD the changes that need a matter

The judgement itself is Lean (principles/Decide.lean). This script adds what can be seen without
interpreting anything, and keeps it apart from what the author of the file stated:

* whether a cited record exists: the quoted text is looked for in the named file, as it was at
  the end of the range (a record outside the repository cannot be confirmed);
* which areas the paths of a matter touch, from the difference of the two commits;
* the changes of the range nobody wrote a matter for (`covers`): conditions and propositions that
  left the requirements, trust statements that were changed, premises Flowtract adds, principles,
  and check scripts, workflows or licence files that were changed or removed.

It sees text, not meaning: a proposition that changed is reported as changed, never as weaker.
A file is one object: {"title", "range": {"base", "head"}, "matters": [...]}. A matter has `id`,
`title`, `choice`, `untouched` (areas), `answers` ({question: {"is": bool, "why": text}}), and may
have `records` ([{"for": question, "file", "quote"}]), `paths`, `covers`, `urgent`.
Exit: 0 judged; 1 with --strict when something is open; 2 wrong use; 3 the file is unusable.
"""
import fnmatch
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROOT = HERE.parent
TRACE = "formal/Flowtract/Traceability.lean"
AREAS = [  # what a changed path touches at least; one path can touch several
    ("trust", ["formal/Flowtract/TrustBoundary.lean", "analyzer/*", "*/lean-toolchain"]),
    ("premise", ["formal/Flowtract/GoogleSql/Core/Premise.lean", "formal/Flowtract/GoogleSql/Core/Contract.lean",
                 "formal/Flowtract/Verify/InputPremises.lean"]),
    ("policy", ["principles/Principles/Index.lean"]),
    ("operation", ["LICENSE", "NOTICE", ".github/workflows/release.yml"]),
    ("checks", ["scripts/check_*", "formal/scripts/*", "principles/scripts/verify.sh",
                ".github/workflows/*", "scripts/viewer_*"]),
]


class Unusable(Exception):
    pass


def git(*args):
    top = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--show-toplevel"], capture_output=True, text=True, encoding="utf-8")
    if top.returncode or Path(top.stdout.strip()).resolve() != ROOT:
        raise Unusable(f"git does not work on {ROOT}")
    r = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, encoding="utf-8")
    if r.returncode:
        raise Unusable(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def show(rev, path):
    """The file at the revision; the empty text where it does not exist there."""
    if not git("ls-tree", "--name-only", rev, "--", path).strip():
        return ""
    return git("show", f"{rev}:{path}")


def requirements(text):
    """{requirement: (condition titles, names of propositions)} as written, by their layout."""
    out, current = {}, None
    for m in re.finditer(r'id\s*:=\s*"([A-Z]+-\d+)"|title\s*:=\s*"((?:[^"\\]|\\.)*)"|``?([A-Za-z_][\w.\']*)', text):
        if m[1]:
            current = out.setdefault(m[1], (set(), set()))
        elif current:
            current[0 if m[2] is not None else 1].add(m[2] if m[2] is not None else m[3])
    return out


def changed(base, head):
    rows = []
    for line in git("diff", "--name-status", "--no-renames", base, head).splitlines():
        state, path = line.split("\t", 1)
        rows.append((state, path))
    return rows


def signals(base, head):
    """The changes that ask for a matter, as stable texts."""
    out = []
    old, new = requirements(show(base, TRACE)), requirements(show(head, TRACE))
    if not old or not new:
        raise Unusable("the requirements could not be read")
    for r in sorted(old):
        if r not in new:
            out.append(f"requirement removed: {r}")
            continue
        for t in sorted(old[r][0] - new[r][0]):
            out.append(f"text removed or changed: {r}: {t}")
        for n in sorted(old[r][1] - new[r][1]):
            out.append(f"proposition no longer listed: {r}: {n}")
    out += [f"requirement added: {r}" for r in sorted(set(new) - set(old))]
    pold, pnew = (set(re.findall(r'title := "([^"]+)"', show(x, "principles/Principles/Index.lean"))) for x in (base, head))
    out += [f"principle text removed or changed: {t}" for t in sorted(pold - pnew)]
    out += [f"principle text added: {t}" for t in sorted(pnew - pold)]
    for state, path in changed(base, head):
        hit = [a for a, pats in AREAS for p in pats if fnmatch.fnmatch(path, p)]
        if path != "principles/Principles/Index.lean" and hit:
            verb = {"A": "added", "D": "removed"}.get(state, "changed")
            out.append(f"file {verb} ({', '.join(sorted(set(hit)))}): {path}")
    return out


def observed(base, head, paths):
    areas = set()
    rows = [(s, p) for s, p in changed(base, head) if any(fnmatch.fnmatch(p, q) for q in paths)]
    if paths and not rows:
        raise Unusable(f"no path of the range matches {paths}")
    for _, path in rows:
        areas |= {a for a, pats in AREAS for q in pats if fnmatch.fnmatch(path, q)}
        if path == TRACE:
            areas.add("requirement")
    return sorted(areas)


def squeeze(text):
    return re.sub(r"\s+", "", text)


def prepare(doc):
    unknown = set(doc) - {"title", "range", "matters", "note", "signals"}
    if unknown:
        raise Unusable(f"unknown member {sorted(unknown)}")
    base, head = doc["range"]["base"], doc["range"]["head"]
    # `"signals": false`: the matters are examples, and the changes of the range are not gone through
    texts, seen, out = {}, signals(base, head) if doc.get("signals", True) else [], []
    claimed = set()
    for m in doc["matters"]:
        m = dict(m)
        records, paths, covers = m.pop("records", []), m.pop("paths", []), m.pop("covers", [])
        found = []
        for r in records:
            # a decision taken on the finished range is recorded after it: `at` names the commit
            at = r.get("at", head)
            text = texts.setdefault((at, r["file"]), squeeze(show(at, r["file"])))
            if len(squeeze(r["quote"])) < 12:
                raise Unusable(f"{m['id']}: the quoted text is too short to identify a record")
            if squeeze(r["quote"]) in text:
                found.append(r["for"])
        m["recorded"] = sorted(set(found))
        m["observed"] = observed(base, head, paths) if paths else []
        for c in covers:
            hit = {s for s in seen if fnmatch.fnmatchcase(s, c.replace("[", "[[]"))}
            if not hit:
                raise Unusable(f"{m['id']}: nothing in the range matches {c!r}")
            claimed |= hit
        out.append(m)
    title = doc["title"] + ("" if doc.get("signals", True) else "（範囲の変化との照合はしていない）")
    return {"format": "flowtract-decisions-input/1", "title": title, "matters": out,
            "unclaimed": [s for s in seen if s not in claimed]}


def sensitivity(exe, doc):
    """For every matter the stated answers that alone carry the verdict: with this one answer
    turned round (or left out), somebody else would decide. Says where a wrong statement matters."""
    base = judge(exe, doc)
    trials = []
    for m in doc["matters"]:
        for q, a in m.get("answers", {}).items():
            for how, new in (("turned", {**a, "is": not a["is"]}), ("left out", None)):
                answers = {k: v for k, v in m["answers"].items() if k != q}
                if new:
                    answers[q] = new
                recorded = m["recorded"] + ([q] if new and new["is"] and q in ("covered", "permitted", "determined") else [])
                trials.append({**m, "id": f"{m['id']}\t{q}\t{how}", "answers": answers, "recorded": recorded})
    after = judge(exe, {**doc, "matters": trials})
    for key, v in after.items():
        i, q, how = key.split("\t")
        if v != base[i]:
            print(f"{i}\t{base[i]} -> {v}\t{q} {how}")


def judge(exe, doc):
    r = subprocess.run([str(exe), "--json"], input=json.dumps(doc, ensure_ascii=False).encode(), stdout=subprocess.PIPE, check=True)
    return {m["id"]: m["verdict"] for m in json.loads(r.stdout)["matters"]}


def main(argv):
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", newline="\n")
    exe = next((p for p in (HERE / ".lake/build/bin/decide.exe", HERE / ".lake/build/bin/decide") if p.exists()), None)
    try:
        if argv[:1] == ["--signals"] and len(argv) == 3:
            print("\n".join(signals(*argv[1:])))
            return 0
        if exe is None:
            raise Unusable("run `lake build decide` in principles/ first")
        if argv == ["--questions"]:
            return subprocess.run([str(exe), "--questions"]).returncode
        flags = [a for a in argv if a.startswith("--")]
        files = [a for a in argv if not a.startswith("--")]
        if len(files) != 1 or set(flags) - {"--details", "--json", "--strict", "--sensitivity"}:
            print(__doc__, file=sys.stderr)
            return 2
        doc = prepare(json.loads(Path(files[0]).read_text(encoding="utf-8")))
        if "--sensitivity" in flags:
            sensitivity(exe, doc)
            return 0
        r = subprocess.run([str(exe), *flags], input=json.dumps(doc, ensure_ascii=False).encode(), stdout=subprocess.PIPE)
        sys.stdout.write(r.stdout.decode())
        return r.returncode
    except (Unusable, OSError, ValueError, KeyError) as e:
        print(f"decide.py: {type(e).__name__}: {e}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
