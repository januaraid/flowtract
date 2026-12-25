#!/usr/bin/env python3
"""Who decides: judge the matters written in principles/decisions/*.json.

    python principles/scripts/decide.py principles/decisions/<file>.json [--details | --json | --sensitivity] [--strict]
    python principles/scripts/decide.py --current           the open work: every file whose range ends with HEAD, strictly
    python principles/scripts/decide.py --questions         the questions a matter can answer
    python principles/scripts/decide.py --signals BASE HEAD some changes that need a matter

The judgement itself is Lean (principles/Decide.lean). This script adds what can be seen without
interpreting anything, and keeps it apart from what the author of the file stated:

* whether a quoted record exists: the text is looked for in the named file, as it was at the end of
  the range. A decision counts only from the places that record the owner's decisions (`decided_part`),
  the words that settle an answer only from the principles, without G-1, which says how to decide
  and settles nothing. Whether the text decides the point is not seen: the report lists the quote;
* which areas a matter touches, from its paths and from the changes it claims;
* changes nobody wrote a matter for (`covers`): conditions and propositions that left the
  requirements, statements of listed theorems and other texts of a requirement that changed, and
  changed files of the kinds in AREAS.

**This is not every change that needs a matter.** It sees text, not meaning: a statement that
changed is reported as changed, never as weaker, and a changed definition or `variable` under an
unchanged statement is seen only as a changed file. So a weakening whose author does not state it is
judged like any other choice. What the verdict then rests on is printed in a list of its own: who
compared the changed statements, which files of the guarantee changed, what one line claims, which
answers have no reason, and that nothing was changed.
What a difference means is read by people and reviewers.

A file is one object: {"title", "range": {"base", "head"}, "matters": [...]}. A matter has `id`,
`title`, `choice`, `untouched` (areas), `answers` ({question: {"is": bool, "why": text}}), `paths`
(what it changes; [] says: nothing), `compared` (needed when it claims changed statements,
propositions or titles without saying that a guarantee gets weaker: {"who", "how"}), and may have `records` ([{"for": question, "file", "quote"}]:
the record decides this question and no other), `covers`, `urgent`. A question that asks what was
done about another one (FOLLOW) needs an answer only when that one is a yes.
An unusable file is no reason to wait: matters marked `urgent` or as a grave danger are printed all the same.
Exit: 0 judged; 1 with --strict when something is open; 2 wrong use; 3 the file is unusable.
"""
import fnmatch
import io
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROOT = HERE.parent
TRACE = "formal/Flowtract/Traceability.lean"
INDEX = "principles/Principles/Index.lean"
DECISIONS = {"docs/approvals.md", "docs/completion-plan.md"}  # CLAUDE.md retells them, mixed with judgements of the implementer
NO_DECISION = re.compile("(承認|許可|決定|判断|記録|着手|公開|開始)(は|も|を)?(し|され|でき|では|の記録では|示され)[^、。]{0,4}(ない|ません)|示されていない|未承認|未着手|保留|実装者のもの|実装者の判断|実装者自身|してはいけない")
AREAS = [  # what a changed path touches at least; one path can touch several
    ("guarantee", ["formal/Flowtract/*"]),
    ("trust", ["formal/Flowtract/TrustBoundary.lean", "formal/Flowtract/SemanticsDigest.lean",
               "formal/Flowtract/GoogleSql/Analyzer/Pinned.lean", "analyzer/*", "*/lean-toolchain", "rust-toolchain.toml", "formal/Verifier*",
               "formal/Translator*", "formal/Reader*", "formal/Generator*", "formal/*Main.lean", "crates/*/src/*", "crates/*/build.rs",
               "Cargo.*", "*/Cargo.toml", "*/lakefile.toml", "*/lake-manifest.json", "viewer/*"]),
    ("premise", ["formal/Flowtract/GoogleSql/Core/Premise.lean", "formal/Flowtract/GoogleSql/Core/Contract.lean",
                 "formal/Flowtract/Verify/InputPremises.lean"]),
    ("requirement", ["formal/Flowtract/Purposes.lean", "formal/Flowtract/Obligations.lean"]),
    ("users", ["formal/Flowtract/Cli.lean", "formal/Flowtract/Report.lean", "formal/Flowtract/SelfDescription.lean",
               "formal/Flowtract/Viewer/*", "crates/*/assets/*", "skills/*"]),
    ("policy", ["principles/Principles/*", "CLAUDE.md", "docs/approvals.md"]),
    ("operation", ["LICENSE", "NOTICE", ".github/workflows/release.yml", "scripts/release_*", "*THIRD*"]),
    ("checks", ["scripts/check*", "scripts/make_catalog.py", "formal/scripts/*", "principles/scripts/*",
                "principles/Principles/Checks/*", ".github/workflows/*", "scripts/viewer_*", "crates/*/tests/*",
                "scripts/translate-corpus-cases.txt", "testdata/shop/artifacts/*-CASES.md", "testdata/shop/tools/*", "principles/Checks.lean",
                "principles/Decide.lean", "research/readback/*", "analyzer/selftest/*"]),
]
COMPARED = ("statement changed: ", "proposition no longer listed: ", "proposition no longer under its condition: ",
            "text removed or changed: ", "requirement removed: ")
TRUSTED = re.compile(r"file (changed|removed) \([^)]*(guarantee|trust)")
KINDS = {"requirement": "requirement", "text": "requirement", "other text": "requirement",
         "proposition": "requirement", "statement": "requirement", "principle": "policy"}
GUARANTEE = ("statement ", "proposition ", "text ", "requirement removed")
PREMISE = ("sharedEnvironment", "premiseGrounded", "premiseWeakest", "premiseWhereUsed", "premiseShown")  # `premiseFacts` of the rules
EXTERNAL = ("madeOutside", "contractsStated", "contractsReported")  # `externalFacts` of the rules
PART = ("partNeeded", "repeatsWithInput", "searches", "holdsMuch", "sharedByMany", "wasSlow", "costStated")  # with `costKinds` of the rules
FOLLOW = {"effectChecked": "removesFeature", "versionRenewed": "breaksCompat", "neededChecked": "changesRequirement",
          "roleCovered": "dropsCheck", "needNamed": "addsMechanism", "limitGrounded": "addsLimit",
          "repeatsCostProof": "keepsTest", **dict.fromkeys(PART, "changesPart"),
          **dict.fromkeys(PREMISE, "narrowsRange")}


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


def uncommented(text):
    """Lean source without its comments: they can hold a `:=` and say nothing the kernel sees."""
    out, k, depth = [], 0, 0
    code, comment = re.compile(r"""'(?:\\[^\n]|[^\\'\n])'|\br(#*)".*?"\1|"(?:[^"\\]|\\.)*"|/-|--[^\n]*""", re.S), re.compile(r"/-|-/")
    while m := (comment if depth else code).search(text, k):
        if depth:
            depth += 1 if m[0] == "/-" else -1
        elif m[0][0] in "\"'r":
            out.append(text[k:m.end()])
        else:
            out.append(text[k:m.start()] + " ")
            depth = m[0] == "/-"
        k = m.end()
    return "".join(out) + ("" if depth else text[k:])


def requirements(text):
    """{requirement: (condition titles, names of propositions, all other strings, {(title, name)})} as written."""
    out, current, title, joined = {}, None, "", False
    for m in re.finditer(r'id\s*:=\s*"([A-Z]+-\d+)"|(theorems\s*:=)|(title\s*:=\s*|\+\+\s*)?"((?:[^"\\]|\\.)*)"|``?([A-Za-z_][\w.\']*)', text):
        if m[1]:
            current = out.setdefault(m[1], (set(), set(), [], set()))
            title = ""
        elif m[2]:
            title = ""  # the list of all theorems of a requirement belongs to no condition
        elif current:
            if m[5]:
                current[1].add(m[5])
                current[3].add((title, m[5]))
            elif m[3]:
                if m[3][0] == "+" and joined:  # a title written in pieces
                    current[0].discard(title)
                    title += m[4]
                elif m[3][0] == "+":
                    current[2].append(m[4])
                    continue
                else:
                    title = m[4]
                current[0].add(title)
                joined = True
                continue
            else:
                current[2].append(m[4])
            joined = False
    return out


def statements(rev, names):
    """{last part of a listed name: the statements written under it}, from `theorem` to the `:=` of the
    proof: outside brackets, and not that of a `let` or `have` of the statement."""
    want = {n.split(".")[-1] for n in names}
    r = subprocess.run(["git", "-C", str(ROOT), "archive", rev, "formal/Flowtract"], capture_output=True)
    if r.returncode:
        raise Unusable(f"git archive {rev}: {r.stderr.decode(errors='replace').strip()}")
    out = {}
    with tarfile.open(fileobj=io.BytesIO(r.stdout)) as tar:
        for f in tar:
            if not f.name.endswith(".lean"):
                continue
            text = uncommented(tar.extractfile(f).read().decode("utf-8"))
            for m in re.finditer(r"^(?:private |protected |@\[[^\]]*\]\s*)*(?:theorem|lemma|def|abbrev)\s+([\w.']+)", text, re.M):
                last = m[1].split(".")[-1]
                if last not in want:
                    continue
                depth, k, bound = 0, m.end(), 0
                while k < len(text):
                    if depth == 0 and text.startswith(":=", k):
                        if not bound:
                            break
                        bound -= 1
                    elif depth == 0 and re.compile(r"\b(let|have|letI|haveI)\b").match(text, k):
                        bound += 1
                    depth += (text[k] in "([{⟨") - (text[k] in ")]}⟩")
                    k += 1
                out.setdefault(last, set()).add(squeeze(text[m.end():k]))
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
        for t, n in sorted(old[r][3] - new[r][3]):  # a condition that lost a proposition another one still has
            if t in new[r][0] and n in new[r][1]:
                out.append(f"proposition no longer under its condition: {r}: {n}: {t}")
        if old[r][2] != new[r][2]:
            out.append(f"other text changed: {r}")
    kept = {(r, n) for r in old if r in new for n in old[r][1] & new[r][1]}
    was, now = (statements(x, {n for _, n in kept}) for x in (base, head))
    if lost := sorted({n for _, n in kept if n.split(".")[-1] not in was and n.split(".")[-1] not in now}):
        raise Unusable(f"no statement found in either version: {lost[:5]}")
    for r, n in sorted(kept):
        if was.get(n.split(".")[-1]) != now.get(n.split(".")[-1]):
            out.append(f"statement changed: {r}: {n}")
    out += [f"requirement added: {r}" for r in sorted(set(new) - set(old))]
    pold, pnew = (set(re.findall(r'title := "([^"]+)"', show(x, INDEX))) for x in (base, head))
    out += [f"principle text removed or changed: {t}" for t in sorted(pold - pnew)]
    out += [f"principle text added: {t}" for t in sorted(pnew - pold)]
    for state, path in changed(base, head):
        hit = [a for a, pats in AREAS for p in pats if fnmatch.fnmatch(path, p)]
        if hit:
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
    return areas


def signal_areas(s):
    m = re.match(r"file \w+ \(([^)]*)\)", s)
    if m:
        return set(m[1].split(", "))
    return {a for k, a in KINDS.items() if s.startswith(k + " ")} | ({"guarantee"} if s.startswith(GUARANTEE) else set())


def decided_part(path, text):
    """What of a file states decisions of the owner. The plan holds proposals and records of work beside them:
    only the parts of chapter 5 whose heading names a decision or a directive, and the lines that give the
    owner's answer to an item (`N 回目の指示での決定`). In both files not the lines that say
    what is not approved or not to be done. Of the principles only the titles of the conditions."""
    if path == "docs/completion-plan.md":
        parts = re.split(r"^(?=#{2,3} )", text, flags=re.M)
        answered = [x for x in text.split("\n") if re.search(r"\*\*\d+ 回目の指示での決定", x)]
        text = "".join(p for p in parts if re.match(r"### 5\.\d+ .*(決定|指示)", p) and "実装者の提案" not in p.split("\n", 1)[0]) + "\n".join(answered)
    if path == INDEX:
        text = re.sub(r'\{ id := "G-1".*?(?=\{ id := ")', "", text, flags=re.S)
        return "\n".join(re.findall(r'\{ title := "([^"]+)"', text))
    # what a list "this does not mean ..." holds reads as its opposite when it stands alone: dropped to its end
    cells = (re.split(r"意味しない|保証しない|含まない|してはいけない", c)[0] for c in re.split(r"\n| \| ", text))
    return "\n".join(x for c in cells for x in re.split(r"(?<=。)", c) if not NO_DECISION.search(x))


def once(pairs):
    out = dict(pairs)
    if len(out) != len(pairs):
        raise Unusable(f"a member is written twice among {[k for k, _ in pairs]}")
    return out


def plain(x):
    """No line break or other control character: a text must not be able to look like a part of the report."""
    if isinstance(x, str) and re.search(r"[\x00-\x1f\x7f\u2028\u2029]", x):
        raise Unusable(f"control character in {x[:60]!r}")
    for y in (x.values() if isinstance(x, dict) else x if isinstance(x, list) else ()):
        plain(y)


def squeeze(text):
    return re.sub(r"\s+", "", text)


def read(path):
    doc = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=once)
    plain(doc)
    return doc


def prepare(doc):
    unknown = set(doc) - {"title", "range", "matters", "note", "signals"}
    if unknown:
        raise Unusable(f"unknown member {sorted(unknown)}")
    base, head = doc["range"]["base"], doc["range"]["head"]
    # `"signals": false`: the matters are examples, and the changes of the range are not gone through
    examples = doc.get("signals", True) is False
    if not examples and git("rev-parse", base) == git("rev-parse", head):
        raise Unusable("the range is empty")
    texts, seen, out = {}, [] if examples else signals(base, head), []
    claimed = set()
    for m in doc["matters"]:
        m = dict(m)
        if not re.fullmatch(r"[A-Za-z0-9-]+", m["id"]):
            raise Unusable(f"{m['id']!r} is no id")
        if not examples and "paths" not in m:
            raise Unusable(f"{m['id']}: say what it changes (`paths`; [] when it changes nothing)")
        paths, covers = m.pop("paths", []), m.pop("covers", [])
        records = []
        for r in m.pop("records", []):
            if r["file"] not in ({INDEX} if r["for"] == "determined" else DECISIONS):
                raise Unusable(f"{m['id']}: {r['file']} records no decision")
            # a decision taken on the finished range is recorded after it: `at` names the commit
            at = r.get("at", head)
            if at != head and git("merge-base", at, "HEAD").strip() != git("rev-parse", at + "^{commit}").strip():
                raise Unusable(f"{m['id']}: {at} is not in the history of this work")
            text = texts.setdefault((at, r["file"]), squeeze(decided_part(r["file"], show(at, r["file"]))))
            if len(squeeze(r["quote"])) < 12:
                raise Unusable(f"{m['id']}: the quoted text is too short to identify a record")
            records.append({"for": r["for"], "file": r["file"], "quote": r["quote"], "found": squeeze(r["quote"]) in text})
        m["records"] = records
        for q in FOLLOW:
            if q in m.get("answers", {}) and not m["answers"].get(FOLLOW[q], {}).get("is"):
                raise Unusable(f"{m['id']}: {q} says what was done about {FOLLOW[q]}, which is no yes")
        areas = observed(base, head, paths) if paths else set()
        notes, compared, compares, files = [], m.pop("compared", None), 0, set()
        if not examples and not paths and not covers:
            notes.append("何も変えない、と述べている。範囲の変化とは照らしていない")
        for c in covers:
            if not re.match(r"[a-z ]+(\([^)]*\))?: [^*?]", c):
                raise Unusable(f"{m['id']}: {c!r} would claim changes of any kind")
            if ("*" in c or "?" in c and c not in seen) and c.startswith(COMPARED):
                raise Unusable(f"{m['id']}: {c!r}: what was compared is named one by one")
            hit = {s for s in seen if fnmatch.fnmatchcase(s, c.replace("[", "[[]"))}
            if not hit:
                raise Unusable(f"{m['id']}: nothing in the range matches {c!r}")
            if "*" in c and len(hit) > 1:
                notes.append(f"1 行で {len(hit)} 件の変化を引き受けた: {c}（{'、'.join(sorted(s.split(': ', 1)[1] for s in hit))}）")
            files |= {s.split(": ", 1)[1] for s in hit if TRUSTED.match(s)}
            compares += sum(s.startswith(COMPARED) for s in hit)
            claimed |= hit
            areas |= {a for s in hit for a in signal_areas(s)}
        if compares and not m.get("answers", {}).get("losesGuarantee", {}).get("is"):
            if not (isinstance(compared, dict) and set(compared) == {"who", "how"} and all(isinstance(x, str) and len(x.strip()) > 1 for x in compared.values())):
                raise Unusable(f"{m['id']}: {compares} changed statements are claimed: say who compared them and how (`compared`: {{\"who\", \"how\"}})")
            notes.insert(0, f"変わった文・外れた定理 {compares} 件は、保証を弱めないと読んだ: {compared['who']}。{compared['how']}")
        if files and not m.get("answers", {}).get("losesGuarantee", {}).get("is"):
            notes.append(f"保証か信頼する部分のファイル {len(files)} 件が変わった。文の変わらない定理の下の定義や前提の変化は、道具には見えない: {'、'.join(sorted(files))}")
        if all(m.get("answers", {}).get(q, {}).get("is") for q in PREMISE) and not any(r["for"] == "narrowsRange" and r["found"] for r in records):
            notes.append("共通の実行環境の前提として、記録なしで加える。5 つの条件への答えに拠る")
        if all(m.get("answers", {}).get(q, {}).get("is") for q in EXTERNAL):
            notes.append("外部の入力か契約として扱う。3 つの条件への答えに拠る。個別の契約が成り立つことは、利用者が確かめる")
        bare = [q for q, a in m.get("answers", {}).items() if not str(a.get("why", "")).strip()]
        if bare:
            notes.append(f"理由を書いていない答え: {'、'.join(bare)}")
        m["notes"] = notes
        m["observed"] = sorted(areas)
        out.append(m)
    title = f"{doc['title']}（{base}〜{head}）" + ("（範囲の変化との照合はしていない）" if examples else "")
    return {"format": "flowtract-decisions-input/2", "title": title, "matters": out,
            "unclaimed": [s for s in seen if s not in claimed]}


def sensitivity(exe, doc):
    """For every matter the statements that alone carry the verdict: with this one answer turned
    round or left out, or with this one yes in an area stated as not touched, somebody else would
    decide. Says where a wrong statement matters."""
    base = judge(exe, doc)
    r = subprocess.run([str(exe), "--questions"], stdout=subprocess.PIPE, check=True)
    area = dict(line.split("\t")[:2] for line in r.stdout.decode().splitlines())
    trials = []

    def trial(m, q, how, answer, untouched):
        answers = {k: v for k, v in m["answers"].items() if k != q}
        if answer:
            answers[q] = answer
        found = [{"for": q, "file": "", "quote": "", "found": True}] if answer and answer["is"] and q in ("covered", "determined") else []
        trials.append({**m, "id": f"{m['id']}\t{q}\t{how}", "answers": answers, "untouched": untouched, "records": m["records"] + found})

    for m in doc["matters"]:
        for q, a in m.get("answers", {}).items():
            trial(m, q, "turned", {**a, "is": not a["is"]}, m["untouched"])
            trial(m, q, "left out", None, m["untouched"])
        for q, a in area.items():
            if a in m["untouched"] and q not in FOLLOW:
                trial(m, q, "in truth yes", {"is": True}, [x for x in m["untouched"] if x != a])
    after, lines = judge(exe, {**doc, "matters": trials}), {}
    for key, v in after.items():
        i, q, how = key.split("\t")
        if v != base[i]:
            lines.setdefault((i, base[i], v, how), []).append(q)
    for (i, old, new, how), qs in lines.items():
        print(f"{i}\t{old} -> {new}\t{how}: {', '.join(qs)}")


def current(exe):
    """The open work, for the check of a stage. Without a file for it there is nothing to pass."""
    files = [p for p in sorted((HERE / "decisions").glob("*.json"))
             if "range" in (d := read(p)) and d["range"]["head"] == "HEAD"]
    if not files:
        raise Unusable("no file in principles/decisions has a range that ends with HEAD")
    if git("status", "--porcelain", "--", ".", ":!.claude").strip():
        raise Unusable("the working directory has changes that are not committed, which the range up to HEAD does not show")
    worst, owner = 0, 0
    for p in files:
        doc = read(p)
        if doc.get("signals", True) is False:
            raise Unusable(f"{p.name}: the open work is compared with its changes; `signals` cannot be off")
        published = git("merge-base", "origin/main", doc["range"]["base"]).strip()
        if published != git("rev-parse", doc["range"]["base"] + "^{commit}").strip():
            raise Unusable(f"{p.name}: the range begins after what was published last, so changes would be left out")
        given = prepare(doc)
        owner += sum(v == "owner" for v in judge(exe, given).values())
        r = subprocess.run([str(exe), "--strict"], input=json.dumps(given, ensure_ascii=False).encode(), stdout=subprocess.PIPE)
        print(f"## {p.name}\n" + r.stdout.decode())
        worst = max(worst, r.returncode)
    if worst == 0:
        print(f"全事項を判定した。オーナーの判断待ち {owner} 件")
    return worst


def judge(exe, doc):
    r = subprocess.run([str(exe), "--json"], input=json.dumps(doc, ensure_ascii=False).encode(), stdout=subprocess.PIPE, check=True)
    return {m["id"]: m["verdict"] for m in json.loads(r.stdout)["matters"]}


def tell_urgent(files):
    """What must not wait, from files that cannot be used otherwise. Never fails."""
    mark = re.compile(r'"urgent"\s*:\s*(true|"|1)|"graveDanger"\s*:\s*\{\s*"is"\s*:\s*true')
    for f in files:
        try:
            text = Path(f).read_text(encoding="utf-8-sig", errors="replace")
            told = 0
            try:
                for m in json.loads(text)["matters"]:
                    if mark.search(json.dumps(m)):
                        told += 1
                        m = m if isinstance(m, dict) else {}
                        print("直ちに知らせること: " + squeeze_lines(f"{m.get('id')} {m.get('title')}"), file=sys.stderr)
            except Exception:
                pass
            if not told and mark.search(text):  # not readable as a file of matters
                print(f"直ちに知らせることが {Path(f).name} に書かれている。ファイルを開いて読む", file=sys.stderr)
        except Exception:  # this only adds a warning to an error that is reported anyway
            pass


def squeeze_lines(text):
    return re.sub(r"\s+", " ", text)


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
        if argv == ["--current"]:
            return current(exe)
        flags = [a for a in argv if a.startswith("--")]
        files = [a for a in argv if not a.startswith("--")]
        if len(files) != 1 or set(flags) - {"--details", "--json", "--strict", "--sensitivity"}:
            print(__doc__, file=sys.stderr)
            return 2
        doc = prepare(read(files[0]))
        if "--sensitivity" in flags:
            sensitivity(exe, doc)
            return 0
        r = subprocess.run([str(exe), *flags], input=json.dumps(doc, ensure_ascii=False).encode(), stdout=subprocess.PIPE)
        sys.stdout.write(r.stdout.decode())
        if r.returncode > 1:
            raise Unusable("the judgement refused the file")
        return r.returncode
    except (Unusable, subprocess.CalledProcessError, OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        tell_urgent([a for a in argv if not a.startswith("--")] or (HERE / "decisions").glob("*.json") if argv != ["--questions"] else [])
        print(f"decide.py: {type(e).__name__}: {e}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
