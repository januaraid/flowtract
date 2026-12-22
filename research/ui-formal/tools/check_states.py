"""Compare the states the study's page shows with those the product computed for the same data.

    python check_states.py <ui-native> <data> <expected .json>

The tree is opened down to the conditions; the counts of the goals and the marks of the conditions are read from the view,
and every requirement a goal names has to stand below it with every one of its conditions. On the page of a requirement every
condition is opened, and the words of every proposition's result and of the counts beside the title are compared too. The
words are written here a second time on purpose: this is what notices that the page says another word for a state.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

native, data, expected = str(Path(sys.argv[1]).resolve()), sys.argv[2], sys.argv[3]
exp = json.loads(Path(expected).read_text(encoding="utf-8"))
NAMES = {"✓ 証明済み": "proved", "？ 未証明": "notProved", "✗ 反例あり": "counterexample", "− 未形式化": "unformalized",
         "● 形式化済み": "formalized"}
with tempfile.TemporaryDirectory() as d:
    tr = Path(d) / "t"

    def views(lines):
        tr.write_text("".join(x + "\n" for x in lines), newline="\n")
        out = subprocess.run([native, "run", data, str(tr), "300"], capture_output=True, stdin=subprocess.DEVNULL, check=True)
        return ["B\x1fapp\x1f" + v for v in out.stdout.decode("utf-8").split("B\x1fapp\x1f")[1:]]

    def facts(view):
        t, i, out = view.split("\x1f"), 0, []
        while i < len(t) - 1:
            k = t[i]
            if k == "F":
                n = int(t[i + 1])
                out.append([t[i + 3 + 2 * j] for j in range(n)])
                i += 2 + 2 * n
            else:
                i += {"T": 2, "B": 4, "C": 5, "S": 8}[k]
        return out
    toks = Path(data).read_text(encoding="utf-8").split("\x1f")
    n, i, goals = int(toks[1]), 2, []
    for _ in range(n):
        gid, title, _, kind = toks[i:i + 4]
        m = int(toks[i + 4])
        i += 5 + 2 * m
        goals.append((gid, title, kind, [toks[i - 2 * m + 2 * k + 1] for k in range(m)]))
    bad = seen = 0
    tree = facts("B\x1fmain\x1f" + views(["e 1.2.1.3 0 0"])[-1].split("B\x1fmain\x1f")[1])
    words = {"purpose": "目的", "goal": "目標", "means": "手段"}
    for gid, title, kind, _ in goals:
        got = next((f for f in tree if f[0] == words.get(kind, "") and f[1] == title), None)
        if got is None:
            continue
        counts = {NAMES[w.rsplit(" ", 1)[0]]: int(w.rsplit(" ", 1)[1]) for w in got[2:]}
        want = {k: v for k, v in (exp["goals"].get(gid) or {}).items() if v}
        seen += 1
        if counts != want:
            bad += 1
            print(f"goal {gid}: page {counts}, product {want}")
    conds = {}
    for k in exp["conditions"]:
        conds.setdefault(k.split("|")[1], set()).add(k.split("|")[2])
    below, goal, req = {}, None, None
    for f in tree:
        if f[0] in words.values():
            goal = (f[0], f[1])
        elif f[0].startswith("条件 "):
            below[goal][req].add(f[0][3:])
        else:
            req = f[0]
            below.setdefault(goal, {}).setdefault(req, set())
    for gid, title, kind, named in goals:
        for r in named:
            if r in conds and (words.get(kind, ""), title) in {(f[0], f[1]) for f in tree if len(f) > 1}:
                seen += 1
                if below.get((words.get(kind, ""), title), {}).get(r) != conds[r]:
                    bad += 1
                    print(f"goal {gid}, requirement {r}: page {sorted(below.get((words.get(kind, ''), title), {}).get(r, []))}, product {sorted(conds[r])}")
    reqs = int(toks[i])
    pages = views([f"e 1.0.{r + 1} 0 0" for r in range(reqs)])[1:]
    if exp["conditions"]:
        # the same pages with every condition open; the place of a condition: after the title
        for r, v in enumerate(pages):
            fs = facts(v[v.index("B\x1fmain\x1f"):])
            n, rid = sum(f[0].startswith("条件 ") for f in fs), fs[0][0]
            # the page stands after the side bar and, where it is drawn, the separator: its lack is not a wrong state
            page = "1.2" if "separator" in v else "1.1"
            opened = views([f"e 1.0.{r + 1} 0 0", *(f"e {page}.{i + 1}.0.0 0 0" for i in range(n))])[-1]
            at, drawn = None, {}
            for f in facts(opened[opened.index("B\x1fmain\x1f"):]):
                if f[0].startswith("条件 "):
                    at = f[0][3:]
                elif f[0].startswith("命題 "):
                    drawn[at + "|" + f[0][3:]] = [NAMES.get(w, w) for w in f[2:]]
            want = {k.split("|", 2)[2]: [v] for k, v in exp["propositions"].items() if k.split("|")[1] == rid}
            seen += len(want)
            for k in sorted(set(want) | set(drawn)):
                if want.get(k) != drawn.get(k):
                    bad += 1
                    print(f"{rid}, proposition {k}: page {drawn.get(k)}, product {want.get(k)}")
            counts = {NAMES[w.rsplit(" ", 1)[0]]: int(w.rsplit(" ", 1)[1]) for w in fs[0][2:]}
            states = [s for k, s in exp["conditions"].items() if k.split("|")[1] == rid]
            seen += 1
            if counts != {s: states.count(s) for s in states}:
                bad += 1
                print(f"{rid}: page {counts}, product {states}")
    for v in pages:
        fs = facts(v[v.index("B\x1fmain\x1f"):])
        rid = fs[0][0]
        drawn = {f[0][3:] for f in fs[1:] if f[0].startswith("条件 ")}
        for k in exp["conditions"]:
            if k.split("|")[1] == rid and k.split("|")[2] not in drawn:
                bad += 1
                print(f"{k}: not on the page, product {exp['conditions'][k]}")
        for f in fs[1:]:
            if f[0].startswith("条件 "):
                key = next((k for k in exp["conditions"] if k.split("|")[1:] == [rid, f[0][3:]]), None)
                if key is None:
                    continue
                seen += 1
                if NAMES[f[2]] != exp["conditions"][key]:
                    bad += 1
                    print(f"{key}: page {f[2]}, product {exp['conditions'][key]}")
print(f"{seen} states compared, {bad} differ")
sys.exit(1 if bad or not seen else 0)
