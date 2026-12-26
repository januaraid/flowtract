"""What the overview, the requirement pages and the difference of a catalog page have to say, as texts with their place,
computed from the catalog data alone (used by scripts/check_viewer.py; compared with the visible page by
scripts/viewer_walk.js, function `facts`).

A fact is {"at": [step, ...], "of": selector, "rows": [[text, ...], ...]}: below the headings named by the steps (a step
is the beginning of a heading, or "@selector|n" for the n-th such element) every row is found in an element of its own, visible, with its
texts in this order. "count" also asks that there is no further element of that kind there, "eq" that an element says
nothing but its row, "signs" which sign stands in the element of each row, "none" that no heading of that name is there. So what is lost, exchanged between two rows or moved
to another section fails. White space is not compared, and the sign before a word only
where "signs" asks for it (elsewhere the walk compares the sign of a state with its word).

The words of the page that are not in the data (how it names a class of premises, a mark, a kind of change) are repeated
here on purpose: a list the page has a part in would change with it. Nothing here decides a state, a class or a
difference: these are read from the data. How the page sorts and shortens is not repeated either. Standard library only.
"""
import json

ORIGIN = {"author": "要件の作成者", "inputSchema": "入力テーブルのスキーマの宣言", "existingSchema": "SQL から決まる、既にあるテーブルの列", "externalContract": "外部の処理の契約", "executionEnvironment": "実行環境の容量",
          "currentTime": "実行の時点"}
SIZE = {"count": "行数", "rowNumber": "行の番号", "length": "文字列や配列の長さ"}
CONTRACTS = "「証明済み」は、外部の処理の契約のもとでの保証です。"
READING = "成果物の読み取り"
WORDS = {"proved": "証明済み", "notProved": "未証明", "counterexample": "反例あり", "unformalized": "未形式化",
         "provedWithUnformalized": "証明済み・未形式化あり", "provedUnderContracts": "証明済み（外部契約が前提）",
         "provedWithUnformalizedUnderContracts": "証明済み（外部契約が前提）・未形式化あり"}
SIGN = {"proved": "✓", "provedUnderContracts": "✓＊", "notProved": "？", "counterexample": "✗", "unformalized": "−"}
HEADLINE = {"allProved": "✓", "notProved": "？", "counterexample": "✗", "nothingFormalized": "−"}
NULLS = {"NULLABLE": "あり得る", "REQUIRED": "なし", "REPEATED": "配列"}
RUNS = "証明済みの条件は、形式モデルで成功する実行の出力についての保証です。"
PAST = "保存した時点の検証対象についての記録です。現在の証明状況ではありません。"
USE = {"needingOutsideConfirmation": "外部で確認する前提", "unusedInThisRun": "この検証の証明では使われていない", "undetermined": "証明に使われたかどうかを確定できない"}
SAME = {"equal": "一致する", "different": "一致しない", "missing": "比べられない"}
MARK = {"added": "追加", "removed": "削除", "changed": "変更"}
GROUP = {"guarantee": ("保証に関わる変更がある要件", "変更"), "target": ("条件・命題・前提の書かれ方は同じで", "変更"), "affected": ("影響の可能性がある要件", "影響の可能性"),
         "unconfirmed": ("影響を確認できない要件", "影響未確認"), "text": (None, "表示の文だけ")}
SUBSTANCE = {"conditionRemoved": "削除された条件", "unformalized": "形式命題が無くなった条件", "propositions": "形式命題が変わった条件", "premises": "前提の変更",
             "unread": "読み取れない宣言の違い", "conditionAdded": "追加された条件", "formalized": "形式命題が付いた条件", "supporting": "補助的な定理の違い",
             "outputColumns": "出力の列の変更", "outputColumnsUnread": "出力の列を比べられない", "inputSchemas": "前提にしている入力テーブルの宣言の変更",
             "inputSchemasUnread": "入力テーブルの宣言を読み取れず", "externalContracts": "前提にしている外部の処理の契約の変更",
             "externalContractsUnread": "外部の処理の契約を読み取れず"}
SOURCE = {"source-unconfirmed": "原文がコンパイルされたものと同じかどうかを確認できませんでした", "source-missing": "原文のファイルが見つからないため"}
UNPROVED = "形式命題がないため、この条件は検証では保証されません。"
UNREAD = "参照している宣言を読み取れませんでした"
CHANGED_PREMISE = "前提が変わっています。"


def fact(at, rows, of="li, tr, p", **more):
    return dict({"at": at, "of": of, "rows": rows}, **more)


def value(v):
    """A value as the page writes it: a text in quotation marks, an array in brackets, a STRUCT in parentheses."""
    kind = v.get("type") if isinstance(v, dict) else None
    if isinstance(v, dict):
        v = v.get("value")
    if isinstance(v, list):
        return ("(%s)" if kind == "STRUCT" else "[%s]") % ", ".join(value(x) for x in v)
    if kind == "STRING" and v is not None:
        return json.dumps(v, ensure_ascii=False)
    return "NULL" if v is None else str(v).lower() if isinstance(v, bool) else str(v)


def callee(f):
    return f["function"] + (f"（モデル {f['model']}）" if f.get("model") else "")


def typeword(t):
    """A declared type as SQL writes it."""
    if not isinstance(t, dict):
        return str(t)
    if t["kind"] == "STRUCT":
        return "STRUCT<" + ", ".join(f["name"] + " " + typeword(f["type"]) + (" " + f["mode"] if f.get("mode", "NULLABLE") != "NULLABLE" else "") for f in t["fields"]) + ">"
    return f"{t['kind']}<{typeword(t['element'])}>" if "element" in t else t.get("name") or t["kind"]


def columns(cs):
    return [[str(i + 1), c[0], c[1]] + ([NULLS[c[2]]] if len(c) > 2 and c[2] else []) for i, c in enumerate(cs)]


def role(c, name):
    return next((s for s in c.get("description") or [] if s["role"] == name), None)


def plain(s):
    return [t for b in s["blocks"] for t in (b[1] if b[0] == "ul" else [b[1]])]


def named(target, status):
    """The name of a state as the page has to show it: what is proved under a contract is never the plain "proved"."""
    return status + "UnderContracts" if target.get("contracts") and status.startswith("proved") else status


class Facts:
    def __init__(self, cat, results, diff, titles, readings, unread=()):
        self.unread = list(unread)
        self.cat, self.results, self.diff, self.titles, self.readings = cat, results or [], diff, titles, readings
        self.reqs = cat["requirements"]
        self.targets = {t["target"]: t for t in (cat.get("status") or {}).get("targets", [])}
        self.places = {x[0]: x[1] for x in cat.get("premises") or []}

    def title(self, name):
        return self.titles.get(name) or name.split(".")[-1]

    def present(self, target):
        t = self.targets.get(target)
        return t if t and t["correspondence"] == "corresponds" and t["run"] == "normal" and not t["incomplete"] else None

    def common(self, r):
        return any(a[0] == "addedBy" for a in r["item"].get("attributes") or [])

    def states(self, target):
        """The state of every condition of a target: (requirement, position, state), in the order of the catalog."""
        rows = {tuple(r["key"]): r for r in self.present(target)["requirements"]}
        for r in self.reqs:
            row = rows.get((r["item"]["target"], r["item"]["id"])) if r["item"]["target"] == target else None
            for c in row["conditions"] if row else []:
                yield r, c["index"], c["status"]

    def premise(self, p):
        """The rows of one premise in the table of premises: a row per table, with the columns the model determined."""
        name, places = p["name"], self.places.get(p["name"])
        if not places:
            return [[t] for t in p.get("tables") or ["特定できない"]]
        return [[t] + ([c[0] if c[0] is not None else f"位置 {c[1]}" for c in cs or []] or ["テーブル全体"]) for t, cs in places]

    # ---------- the overview ----------
    def overview(self):
        cat, out = self.cat, []
        about = cat["project"].get("about") or ""
        if about:
            out.append(fact(["@article|0"], [[about.split("。")[0]]]))
        for which, text in (("project", "現在の Lean のソースより古い可能性"), ("baseline", "比較元の現在の Lean のソースと違う可能性")):
            if which in (cat["project"].get("notCurrent") or []):
                out.append(fact(["@article|0"], [[text]]))
        confirm, unused = [], []
        shown = [sr for sr in self.results if sr["target"] in self.targets]
        for sr in shown:
            out += self.target(sr, confirm, unused)
        stated = {t["name"]: t["columns"] for t in cat["targets"]}
        bare = [t["name"] for t in cat["targets"] if t["name"] not in [sr["target"] for sr in shown]]
        lost = [u.get("target") for u in (cat.get("status") or {}).get("unusable", [])]
        if [t for t in bare if t not in lost]:
            out.append(fact(["検証結果のない検証対象"], [[t] for t in bare if t not in lost], "li", count=True))
        for t in stated:
            if stated[t]:
                at = ["@[data-t]|" + str([sr["target"] for sr in shown].index(t))] if t not in bare else ["検証結果のない検証対象", "@li|" + str([b for b in bare if b not in lost].index(t))]
                out.append(fact(at + [f"出力の列（{len(stated[t])}）"], [["順"]] + columns(stated[t]), "tr", count=True))
        for name, rows in (("外部で確認する前提", confirm), ("証明に使用されなかった前提", unused)):
            out.append(fact([name], [["対象", "対象カラム", "確認内容", "前提の出どころ"]] + [r for r, _ in rows], "tr", count=True) if rows else {"at": [name], "none": True})
            out += [f for _, fs in rows for f in fs]
        if confirm:
            ts = [t for t in self.targets.values() if t["target"] in {f["target"] for r, fs in confirm for f in fs}]
            say = ("検証結果全体を保証として利用するには" if all(t["headline"] == "allProved" for t in ts) else
                   "「証明済み」の条件を保証として利用するには" if any(t["breakdown"]["proved"] for t in ts) else "検証では確かめていない前提です")
            out.append(fact(["外部で確認する前提"], [[say]], "p:not(details p)", count=True))
        names = [t["name"] for t in cat["targets"]] + [sr["target"] for sr in self.results] + [t for t in lost if t]
        own = cat.get("contracts") or {"why": None, "contracts": []}
        if (not names or not all(self.present(n) for n in names)) and (own["why"] or own["contracts"]):
            out.append(fact(["宣言した外部の処理の契約"], [[own["why"]]], "p") if own["why"] else fact(["宣言した外部の処理の契約"], [[callee(c["callee"]), c["name"]] for c in own["contracts"]], "li", count=True))
        else:
            out.append({"at": ["宣言した外部の処理の契約"], "none": True})
        un = [(r, c) for r in self.reqs for c in r["item"]["parts"] if not c["statements"]]
        if un:
            rows = []
            for r, c in un:
                why, conf = role(c, "notFormal"), role(c, "confirm")
                rows.append([c["title"]] + (plain(why) if why else []) + ([x["what"] for x in conf["checks"]] if conf and self.present(r["item"]["target"]) else []))
            out.append(fact([f"形式化していない条件（{len(un)} 件）"], [["要件", "条件"]] + rows, "tr", count=True))
        return out

    def target(self, sr, confirm, unused):
        cat, res, t = self.cat, sr["result"], self.targets[sr["target"]]
        at = ["@[data-t]|" + str([x["target"] for x in self.results if x["target"] in self.targets].index(sr["target"]))]
        out = [fact(at, [[t["headlineJa"]]], "p.hline", count=True, eq=True, signs=[HEADLINE.get(t["headline"], "⚠") + ("＊" if t["headline"] == "allProved" and t.get("contracts") else "")]), fact(at, [[t["target"]]], "h2", count=True)]
        differ = (res.get("outputColumns") or {}).get("differences") or []
        if differ and t["correspondence"] == "corresponds":
            out.append(fact(at + ['@[data-disp="output-columns"]|0'], [["仕様", "SQL"]] + [[str(d["position"] + 1)] + [x for s in ("stated", "sql") for x in ([d[s]["name"], d[s]["type"]] if d[s] else ["なし"])]
                                                                       for d in differ], "tr", count=True))
        p = self.present(sr["target"])
        record = [["比べたもの", "結果", "保存された値", "現在の値"]] + [[c["aboutJa"], SAME[c["result"]]] + [str(c[k])[:16] if c[k] is not None else "なし" for k in ("saved", "current")]
                                                             for c in sr.get("comparisons") or []]
        fold = at + ["検証の記録" if p else "保存された検証の記録"]
        out += [fact(fold, record, "tr", count=True), fact(fold, [[t["provenanceTextJa"]]] + ([[t["provenanceDetailJa"]]] if t["provenanceDetailJa"] else []))]
        if not p:
            return out + [{"at": at + [x], "none": True} for x in ("保証されていること", "保証されていないこと", "別途確認すること")]
        b, ne, by = t["breakdown"], t["normalExecution"], {}
        for r, i, s in self.states(sr["target"]):
            if r["item"]["id"] != t["normalExecutionOf"]:
                by.setdefault(s, []).append(f"{r['item']['id']} 条件 {i}")
        rests = (res.get("contracts") or {}).get("used") or []
        good = ([f"証明済みの条件 {b['proved']} 件"] if b["proved"] else []) + (["正常実行"] if ne == "proved" else []) + (["出力の列の名前・型・順序"] if (res.get("outputColumns") or {}).get("agree") else [])
        out.append(fact(at + ["保証されていること"], [[("外部の処理の契約のもとで、" if rests else "") + "と、".join(good) if b["proved"] or ne == "proved" else "なし"]], "dd", count=True, eq=True))
        # a proved condition says less where normal execution is not proved
        bad = ([["反例あり: " + "、".join(by["counterexample"])]] if b["counterexample"] else []) + ([["正常実行: " + WORDS.get(ne, "結果なし") + "。" + (RUNS if b["proved"] else "")]] if ne != "proved" else [])
        bad += ([["未証明: " + "、".join(by["notProved"])]] if b["notProved"] else []) + ([[f"形式化していない条件 {b['unformalized']} 件"]] if b["unformalized"] else [])
        signs = [SIGN[s] for s, there in (("counterexample", b["counterexample"]), (ne, ne != "proved"), ("notProved", b["notProved"]), ("unformalized", b["unformalized"])) if there]
        out.append(fact(at + ["保証されていないこと"], bad, "li", count=True, signs=signs) if bad else {"at": at + ["保証されていないこと"], "none": True})
        # what follows the names of the conditions would be a condition too many
        out += [fact(at + ["保証されていないこと"], [x], "li", eq=True) for x in bad]
        if ne != "proved" and cat["goals"]:
            out.append(fact(["目的ツリー"], [["正常実行", WORDS[ne], "形式モデルで成功する実行の出力についての保証"]], "p.warn"))
        ja = {a: b for a, b in sr.get("textsJa") or []}
        asm, before = res.get("assumptions") or {}, len(confirm)
        whose = lambda f: dict(f, target=sr["target"])
        outside = lambda kind: [q for q in res.get("outsidePremises") or [] if q["kind"] == kind]
        for q in outside("contract"):
            confirm.append(([callee(q["callee"]), "すべての呼び出し", "宣言した契約のとおりに振る舞う", ORIGIN["externalContract"]],
                            [whose(fact(["外部で確認する前提", "@tr|" + str(len(confirm) + 1), "契約"], [[ja.get(q["text"], q["text"])[:60]]]))]))
        for q in outside("inputSchema"):
            more = [] if not q["columns"] else [fact(["外部で確認する前提", "@tr|" + str(len(confirm) + 1), f"期待するカラム（{len(q['columns'])}）"],
                                                     [["順", "カラム", "型", "NULL"]] + columns([[c["name"], typeword(c["type"]), c["mode"]] for c in q["columns"]]), "tr", count=True)]
            confirm.append(([q["table"], "テーブル全体", "宣言したスキーマと一致する", ORIGIN["inputSchema"]], [whose(f) for f in more] or [whose(fact(["外部で確認する前提"], []))]))
        for kind, rows in (("needingOutsideConfirmation", confirm), ("undetermined", confirm), ("unusedInThisRun", unused)):
            for q in asm.get(kind) or []:
                if q.get("origin") not in (None, "author") and any((p.get("origin") or p["kind"]) == q["origin"] for p in res.get("outsidePremises") or []):
                    continue
                places = self.premise(q)
                places[0] = places[0] + [self.title(q["name"])] + ([USE["undetermined"]] if kind == "undetermined" else []) + [ja.get(x, x) for x in ((q.get("stateBeforeRun") or {}).get("text"), q.get("momentOfRun")) if x] + [ORIGIN.get(q.get("origin"), "記録なし")]
                rows += [(x, [whose(fact([], []))]) for x in places]
        for q in outside("existingSchema"):
            confirm.append(([q["table"], "テーブル全体", "実行の前からあるなら、期待するカラムを、その順序と型で持つ", ORIGIN["existingSchema"]],
                            [whose(fact(["外部で確認する前提", "@tr|" + str(len(confirm) + 1), f"期待するカラム（{len(q['columns'])}）"], [["順", "カラム", "型"]] + [[str(i + 1), c["name"], c["type"]] for i, c in enumerate(q["columns"])], "tr", count=True))]))
        for q in outside("currentTime"):
            for i, n in enumerate(q["nodes"]):
                confirm.append(([n] + ([ja.get(q["text"], q["text"]), ORIGIN["currentTime"]] if i == 0 else []), [whose(fact([], []))]))
        for q in outside("executionEnvironment"):
            for i, n in enumerate(q["nodes"]):
                confirm.append(([n, SIZE.get(q["size"], q["size"])] + ([ja.get(q["text"], q["text"]), ORIGIN["executionEnvironment"]] if i == 0 else []), [whose(fact([], []))]))
        said = {}
        for w in res.get("warnings") or []:
            said.setdefault(w["confirm"], []).append(w["subject"])
        for text, about in said.items():
            for i, n in enumerate(about):
                confirm.append(([n or "特定できない"] + ([ja.get(text, text), READING] if i == 0 else []), [whose(fact([], []))]))
        for q in (res.get("contracts") or {}).get("notCalled") or []:
            unused.append(([q["name"], "この検証対象の SQL は呼び出さない", "宣言した契約", ORIGIN["externalContract"]], [whose(fact([], []))]))
        # a premise is a row per table it is about, and is counted once
        mine = sum(len(outside(k)) for k in ("contract", "inputSchema", "existingSchema", "currentTime", "executionEnvironment")) + len(said) + sum(
            1 for k in ("needingOutsideConfirmation", "undetermined") for q in asm.get(k) or [] if q.get("origin") in (None, "author"))
        open_ = {}
        for q in (res.get("propositions") or []) + ([res["normalExecution"]] if res.get("normalExecution") else []):
            for e in q.get("evidence") or []:
                w = e.get("witnessRows")
                if w and w["code"] != "nonEmptyTables" and q["id"] not in open_.setdefault(w["text"], []):
                    open_[w["text"]].append(q["id"])
        ms = t["modelConditions"]
        out.append(fact(at + ["別途確認すること"], ([[f"外部で確認する前提 {mine} 件"]] if mine else []) + [[ja.get(x, x)] + ids for x, ids in open_.items()] + ([[f"（{len(ms)} 件）", "、".join(m["name"] for m in ms)]] if ms else []), "li", count=True))
        if ms:
            model = at + [f"実行環境について確認すること（{len(ms)} 件）", "@.mc|0"]
            out.append(fact(model, [[m["name"]] + ([m["textJa"]] if m["known"] else []) + m["tables"] for m in ms], "li[data-mc]", count=True))
        if res.get("trustBoundary"):
            out.append(fact(at + ["検証が信頼しているもの（一般）", "@ul|0"], [[ja.get(x, x)[:30]] for x in (y if isinstance(y, str) else y["text"] for y in res["trustBoundary"])], "li", count=True))
        return out

    # ---------- a requirement page ----------
    def requirement(self, r):
        it, out = r["item"], []
        t, p = self.targets.get(it["target"]), self.present(it["target"])
        rows = {tuple(x["key"]): x for x in p["requirements"]} if p else {}
        row = rows.get((it["target"], it["id"]))
        states = {c["index"]: c for c in row["conditions"]} if row else {}
        word = [WORDS["unformalized"] if not c["statements"] else WORDS[named(p, states[i]["status"])] if i in states else "" for i, c in enumerate(it["parts"], 1)]
        if 1 < len(it["parts"]) <= 3:
            out.append(fact(["@.cindex|0"], [[c["title"] + w] for c, w in zip(it["parts"], word)], "li", count=True, eq=True,
                            signs=[SIGN["unformalized"] if not c["statements"] else SIGN[named(p, states[i]["status"])] if i in states else None for i, c in enumerate(it["parts"], 1)]))
        if t and not p and any(tuple(x["key"]) == (it["target"], it["id"]) for x in (t["recorded"] or {}).get("requirements", [])):
            out.append(fact(["過去の検証結果の記録"], [[PAST]], "p", eq=True))
        if p and p["normalExecution"] != "proved" and it["id"] != p["normalExecutionOf"] and row and row["breakdown"]["proved"]:
            out.append(fact(["@article|0"], [["正常実行", "は", WORDS[p["normalExecution"]], "形式モデルで成功する実行の出力についての保証"]], "p.warn"))
        rests = next(((x["result"].get("contracts") or {}).get("used") or [] for x in self.results if x["target"] == it["target"]), []) if p else []
        # said only where something is proved: beside an unproved or violated condition the sentence would speak of nothing
        if not any(q["result"] == "proved" for x in self.results if x["target"] == it["target"] for q in x["result"]["propositions"] + [x["result"].get("normalExecution") or {"result": ""}]):
            rests = []
        out.append(fact(['@[data-role="contracts"]|0'], [[CONTRACTS] + rests], "p", count=True) if rests else {"at": ['@[data-role="contracts"]|0'], "none": True})
        for i, c in enumerate(it["parts"], 1):
            sec = [f"@section.cond|{i - 1}"]
            if not c["statements"] and it["target"]:
                out.append(fact(sec, [[UNPROVED]], "p", eq=True))
            for j, q in enumerate(c.get("propositions") or []):
                uses = [x for x in states[i]["propositions"] if x["position"] == j + 1][0]["assumptions"] if i in states else []
                if uses:
                    out.append(fact(sec + [f"@.prop|{j}", "@.premlist|0"], [[self.title(u["name"])] + ([USE[u["use"]]] if u["use"] else []) for u in uses], ".premlist > li", count=True))
        sr = next((x for x in self.results if x["target"] == it["target"]), None)
        cxs = [c for c in (sr["result"].get("counterexamples") or []) if c["requirement"] == it["id"]] if sr and (p or t["recorded"]) else []
        ja = {a: b for a, b in (sr or {}).get("textsJa") or []}
        for n, c in enumerate(cxs):
            out += self.counterexample([f"@.cxb|{n}"], it, c, sr, ja)
        if not cxs:
            out.append({"at": ["@.cxb|0"], "none": True})
        return out

    def counterexample(self, at, it, c, sr, ja):
        ct, end = c["content"], c["content"]["outcome"]
        cause = end.get("cause") if (end.get("cause") or {}).get("confirmedByKernel") else None
        # the condition that holds the violated proposition now; the position a result recorded may be that of another one. On a
        # record of another object the recorded text stands
        holds = [p["title"] for p in it["parts"] if any(q["id"] == c["proposition"] for q in p.get("propositions") or [])] if self.present(it["target"]) else [ja.get(c["condition"], c["condition"])]
        out = [fact(at, [["反例", "形式モデル上の反例で、本番のデータではありません。"]], "p.cxh", count=True), fact(at + ["違反した条件"], [[x] for x in holds], "p", count=True, eq=True)]

        def table(place, n, cols, rows, marked=None):
            """The heading, and every row as a whole: the row the confirmed cause starts from has the mark, no other has it."""
            body = [[str(i + 1) + ("◀" if marked == [value(v) for v in r] else "")] + [value(v) for v in r] for i, r in enumerate(rows)] or [["行なし（空のテーブル）"]]
            return [fact(at + [place, f"@table.cx|{n}"], [["行番号"] + cols], "tr"), fact(at + [place, f"@table.cx|{n}"], body, "tr:has(td)", count=True, eq=True)]
        cells = [value(x["value"]) if isinstance(x, dict) else "（まだ計算していない）" for x in cause["row"]] if cause else None
        source = cause.get("sourceTable") if cause else None
        out += [fact(at + ["入力データ"], [[x["table"]] for x in ct["inputs"]], "div.meta > code")] + [f for n, x in enumerate(ct["inputs"]) for f in table("入力データ", n, x["columns"], x["rows"], cells if source == x["table"] else None)]
        for n, a in enumerate((ct.get("assumedAnswers") or {}).get("answers") or []):
            out.append(fact(at + ["仮定した外部の処理の答え"], [["観測した値ではありません"]], "p"))
            out.append(fact(at + ["仮定した外部の処理の答え"], [[callee(a["callee"]), a["node"]]], "div.meta"))
            out += [fact(at + ["仮定した外部の処理の答え", f"@table.cx|{2 * n + m}"], [[str(i + 1)] + [value(v) for v in r] for i, r in enumerate(rows)], "tr:has(td)", count=True, eq=True)
                    for m, rows in enumerate([a["input"]] + ([a["answer"]["rows"]] if a["answer"]["kind"] == "rows" else [])) if rows]
        if ct.get("days"):
            out.append(fact(at + ["仮定した実行日"], [[d["node"], d["day"]] for d in ct["days"]], "li", count=True))
        # the failure of a MERGE claims the early evaluation in its data, but does not rest on one; its rows are shown instead
        merge = (cause or {}).get("merge")
        early = (ct.get("evaluation") or {}).get("reference") == "earlyEvaluation"
        out.append(fact(at, [["書かれた位置より早く評価する"]], '[data-role="early"]', count=True) if early and not merge else
                   {"at": at + ['@[data-role="early"]|0'], "none": True})
        if end["kind"] == "success":
            out += [fact(at + ["出力データ"], [[end["table"]]], "div.meta > code"), *table("出力データ", 0, end["columns"], end["rows"]), {"at": at + ["実行時エラー"], "none": True}]
        else:
            out.append(fact(at + ["実行時エラー"], [[ja.get(cause["error"]["text"], cause["error"]["text"]) if cause and cause.get("error") else "許される実行の 1 つが失敗し、その実行に成功した結果はありません。失敗した文より前の文が書いたものは、残ることがあります（取り消されるトランザクションの中を除く）。" if end["kind"] == "failure" else ""]], "p", count=True))
        marked = cause and any(x["table"] == source and any([value(v) for v in r] == cells for r in x["rows"]) for x in ct["inputs"])
        may = "このエラーになり得ます" if early and not (merge and merge["certain"]) or (ct.get("assumedAnswers") or {}).get("answers") or ct.get("days") else "このエラーになります"
        assumed = cause and (cause.get("error") or {}).get("code") == "externalFailure"
        if assumed:
            # an answer the counterexample assumes is no confirmed cause
            out += [{"at": at + ["確認された原因"], "none": True}, fact(at + ["契約が許す失敗"], [["仮定した応答です。", "契約は失敗を許している", "実行が失敗し得ます"]], "p", count=True)]
        else:
            out.append(fact(at + ["確認された原因"], [[("印（◀）の行から" if marked else "処理の途中の次の行から" if cells else "処理の途中で")] + ([cause["place"]["callText"]] + [o["text"] + " = " + value(o["value"]) for o in cause.get("operands") or [] if value(o["value"]) != o["text"]] if cause["place"].get("callText") else []) + [may]], "p") if cause else
                       fact(at + ["確認された違反"], [["この入力に対して", "条件を満たしません" if end["kind"] == "success" else "実行が失敗し得ます"]], "p", count=True))
        # an error in the order of the analyzed query: BigQuery may not compute the select list for what a condition drops
        ordered = cause and not assumed and not early
        out.append(fact(at + ["確認された原因"], [["HAVING、QUALIFY、LIMIT などが除く行やグループ", "エラーにならないことがあります"]], '[data-role="order"]', count=True) if ordered else
                   {"at": at + ['@[data-role="order"]|0'], "none": True})
        if merge:
            out.append(fact(at + ["確認された原因"], [["ソースの複数の行が対応します。"]], '[data-role="merge"]', count=True))
            if merge["row"] is not None:
                out += [f for n, rows in enumerate([[merge["row"]], merge["sourceRows"]]) for f in table("確認された原因", n, merge["columns"] if n == 0 else merge["sourceColumns"], rows)]
        elif cause:
            place = at + ["契約が許す失敗" if assumed else "確認された原因", "@table.cx|0"]
            out.append(fact(place, [["1"] + cells], "tr:has(td)", count=True, eq=True) if cells else {"at": place, "none": True})
        if cause:
            if cause.get("namesText"):
                out.append(fact(at + ["値と処理の詳細"], [[ja.get(cause["namesText"], cause["namesText"])]]))
        held = [x if isinstance(x, str) else x["name"] for x in (c.get("premisesThatHold") or {}).get("statedAssumptions") or []]
        out.append(fact(at + ["この入力が許される理由（スキーマと前提）"], [["入力は、このスキーマに合うことを確認済みです"]] + ([[self.title(x)] for x in held] or [["この条件に明示された前提はありません。"]])))
        return out

    # ---------- the difference ----------
    def marks(self):
        """The word of the mark of every requirement that has one, by its key."""
        d = self.diff["diff"]
        out = {tuple(x["key"]): GROUP[x["group"]][1] for x in d["review"]}
        out.update({tuple(x["item"][k] for k in ("group", "target", "id")): MARK["added"] for x in d["added"]})
        return out

    def list(self):
        marks, rows = self.marks(), []
        for r in self.reqs:
            key = tuple(r["item"][k] for k in ("group", "target", "id"))
            rows.append([r["item"]["title"], marks[key]] if key in marks else [r["item"]["title"]])
        return [fact(["@table.reqs|0"], rows, "tr:not(.catrow):has(td)", count=True),
                fact(["@table.reqs|0"], [[marks[k]] for k in marks if k in {tuple(r["item"][x] for x in ("group", "target", "id")) for r in self.reqs}], ".kind", count=True, eq=True)]

    def difference(self):
        d, out = self.diff["diff"], []
        by = {tuple(r["item"][k] for k in ("group", "target", "id")): r["item"] for r in self.reqs}
        ident = lambda it: "共通" if any(a[0] == "addedBy" for a in it.get("attributes") or []) else it["id"]
        for name, xs in (("削除された要件", d["removed"]), ("追加された要件", d["added"])):
            out.append(fact([f"{name} {len(xs)} 件"], [[ident(x["item"]), x["item"]["title"]] for x in xs], "li[data-rq]", count=True) if xs else {"at": [name], "none": True})
        changed = {tuple(x["new"]["item"][k] for k in ("group", "target", "id")): x for x in d["changed"]}
        for g, (name, _) in GROUP.items():
            xs = [x for x in d["review"] if x["group"] == g]
            if not name:
                continue
            if not xs:
                out.append({"at": [name], "none": True})
                continue
            rows = []
            for x in xs:
                it, ch = by[tuple(x["key"])], changed.get(tuple(x["key"]))
                named = {"conditionRemoved": "removed", "conditionAdded": "added"}
                rows.append([ident(it), it["title"]] + [t for s in x["substance"] for t in [SUBSTANCE[s]] + ([c["title"] for c in ch["conditions"][named[s]]][:5] if s in named and ch else [])])
            out.append(fact([name], rows, "li[data-rq]", count=True))
        if d["premiseDeclarations"]:
            out.append(fact(["@.pwarn|0"], [[CHANGED_PREMISE, "保証される入力の範囲が狭くなっている可能性"]], "p"))
            kind = {n: k for k in ("added", "removed", "changed") for n in self.diff["declChanges"][k]}
            out.append(fact(["@.pwarn|0"], [[MARK[kind[n]], self.title(n) if n in self.titles else n] for n in d["premiseDeclarations"]], "li", count=True))
        if d["outputColumns"]:
            out.append(fact(["出力の列の違い"], [row for t in d["outputColumns"] for row in [["比較対象", "現在"]] + self.moved(t["differences"])], "tr", count=True))
        tables = (d["schemas"] or {}).get("tables") or []
        if tables:
            out.append(fact(["入力テーブルのスキーマの違い", "@ul|0"], [[MARK[t["change"]], t["table"]] + [x for c in t["columns"] for x in [MARK[c["change"]], c["name"]] + [y["type"] + ("" if y["mode"] == "NULLABLE" else " " + y["mode"]) for y in c["old"] + c["new"]]] for t in tables], "li", count=True))
        con = d["contracts"] or {"compared": True, "premiseChanged": False, "contracts": []}
        if con["premiseChanged"]:
            if con["compared"]:
                out.append(fact(["@.pwarn|0"], [[CHANGED_PREMISE, "保証される入力の範囲が狭くなっている可能性"]], "p"))
                out.append(fact(["外部の処理の契約の違い", "@ul|0"], [[MARK[x["change"]], callee(x["new"] or x["old"]), x["name"]] for x in con["contracts"]], "li", count=True))
            else:
                out.append(fact(["外部の処理の契約"], [["比べられませんでした"] + [w for w in (con["oldWhy"], con["newWhy"]) if w]], "p"))
        else:
            out.append({"at": ["外部の処理の契約の違い"], "none": True})
        g = d["goals"]
        name = lambda x: x["id"] + " " + x["title"]
        rows = [[MARK["added"], name(x)] for x in g["added"]] + [[MARK["removed"], name(x)] for x in g["removed"]] + [[MARK["changed"], name(x["new"])] for x in g["changed"] if not x["text"]]
        rows += [[MARK["changed"], x["key"][2], "、".join(x["old"]) or "なし", "→", "、".join(x["new"]) or "なし"] for x in d["links"]]
        if rows:
            out.append(fact(["目的・目標・手段の違い", "@ul|0"], rows, "li", count=True))
        for x in g["changed"]:
            out += self.sides([] if x["text"] else ["目的・目標・手段の違い"], [("題名" if k == "title" else "説明文", x["old"][k], x["new"][k]) for k in ("title", "about") if k in x["kinds"]])
        texts = set(self.diff["declChanges"]["display"]) | set(self.diff["declChanges"]["requirementTexts"])
        written = {e[0] for e in self.cat["index"] if e[2] == 0} | {o["name"] for o in d["oldDecls"] if o["written"] and not any(e[0] == o["name"] for e in self.cat["index"])}
        for k, name in (("changed", "内容（証明の対象）が変更された宣言"), ("added", "追加された宣言"), ("removed", "削除された宣言")):
            xs = [n for n in self.diff["declChanges"][k] if n in written and n not in texts]
            out.append(fact([f"{name} {len(xs)} 件"], [[n] for n in xs], "li:not([data-texts] *)", count=True) if xs else {"at": [name], "none": True})
        return out

    def moved(self, ds):
        return [[str(x["position"] + 1)] + [y for s in ("old", "new") for y in (x[s] or ["なし"])] for x in ds]

    def sides(self, at, texts):
        """Every old text below the heading of the old side, every new one below that of the new side."""
        return [fact(at, [["比較対象（旧）" + "\n".join(old.split("\n")[:1]), "現在（新）" + "\n".join(new.split("\n")[:1])] if old and new else [("削除された文" + old) if old else "追加された文" + new]],
                     ".twoside, .oneside") for _, old, new in texts if old or new]

    def changed(self, r):
        """The difference page of one requirement of both sets."""
        key = tuple(r["item"][k] for k in ("group", "target", "id"))
        d, out = self.diff["diff"], []
        if any(tuple(x["item"][k] for k in ("group", "target", "id")) == key for x in d["added"]):
            return [fact(["@article|0"], [[MARK["added"], "この要件は比較対象には無い。"]], "p")]
        ch = next((x for x in d["changed"] if tuple(x["new"]["item"][k] for k in ("group", "target", "id")) == key), None)
        sub = next((x["substance"] for x in d["review"] if tuple(x["key"]) == key), [])
        if ch:
            c, rows = ch["conditions"], []
            rows += [[MARK["removed"], x["title"], "形式化済み" if x["statements"] else "未形式化"] for x in c["removed"]] + [[MARK["added"], x["title"], "形式化済み" if x["statements"] else "未形式化"] for x in c["added"]]
            rows += [[MARK["changed"], x["new"]["title"], "形式化済み" if x["new"]["statements"] else "未形式化"] for x in c["changed"] if not x["text"]]
            if rows:
                out.append(fact(["満たすべき条件"], rows, ".cd", count=True))
            if "premises" in ch["kinds"]:
                both = [x for x in ch["premisesAdded"] if x in ch["premisesRemoved"]]
                told = both + [x for m in ch["premiseMoves"] for x in m["added"] + m["removed"]]
                rows = [[MARK["changed"], self.title(x)] for x in both] + [[MARK[k], self.title(x)] for m in ch["premiseMoves"] for k in ("removed", "added") for x in m[k]]
                out += [fact(["@.pwarn|0"], [[CHANGED_PREMISE]], "p")] + ([fact(["前提"], rows)] if told else [])
            o, n = ch["old"]["item"], ch["new"]["item"]
            out += self.sides([], [("", o[k], n[k]) for k in ("title", "category", "purpose", "subject") if k in ch["textKinds"]] +
                              [("", x["old"]["about"], x["new"]["about"]) for x in c["changed"] if "about" in x["kinds"]])
        if "outputColumns" in sub:
            out.append(fact(['@[data-disp="output-columns"]|0'], [["比較対象", "現在"]] + [row for t in d["outputColumns"] if t["target"] == r["item"]["target"] for row in self.moved(t["differences"])], "tr", count=True))
        causes = next((x["causes"] for x in d["impacts"] if tuple(x["key"]) == key), [])
        if causes:
            out.append(fact([f"参照している宣言の違い（{len(causes)} 件）"], [[MARK[x["change"]] + x["name"]] + (["参照の経路: " + " → ".join(x["path"])] if len(x["path"]) > 1 else []) for x in causes], "li", count=True))
        if sub:
            tgt = [s for s in sub if s in ("outputColumns", "outputColumnsUnread", "inputSchemas", "inputSchemasUnread", "externalContracts", "externalContractsUnread")]
            out.append(fact(["保証に関わる変更"], [[SUBSTANCE[s]] for s in tgt], "li[data-sub]"))
        return out

    # ---------- what stands beside a source text ----------
    def functions(self):
        """The functions SQL may use without a contract, a row each, and the note about what the table leaves out."""
        x = self.cat.get("supportedFunctions") or {"note": "", "table": []}
        return {"note": x["note"].replace("**", "").replace("`", ""), "rows": [[f["name"], f["useJa"]] + [
            "（" + "、".join(g["arguments"]) + "）→ " + g["result"] for g in f["signatures"]] for f in x["table"]]}

    def sources(self):
        """Declarations whose page has to say something about its source text, with that sentence, and one that has not."""
        told = {x["subject"]: SOURCE[x["what"]] for x in self.cat["diagnostics"] if x.get("what") in SOURCE}
        listed = [s["name"] for r in self.reqs for s in r["statements"] if s["name"]]
        first = {}
        for e in sorted((e for e in self.cat["index"] if e[2] == 0), key=lambda e: e[0] not in listed):
            first.setdefault(self.cat["modules"][e[1]]["name"], e[0])
        out = [[n, told.get(m)] for m, n in first.items()]
        return [x for x in out if x[1]][:3] + [x for x in out if not x[1]][:1] + [[n, UNREAD] for n in self.unread[:2]]

    def unsure(self, r):
        """For every condition the sentence that has to stand beside the source of each of its propositions, or none."""
        told = {x["subject"]: SOURCE[x["what"]] for x in self.cat["diagnostics"] if x.get("what") in SOURCE}
        part = {e[0]: self.cat["modules"][e[1]]["name"] for e in self.cat["index"] if e[2] != 2}
        names = {s["digest"]: s["name"] for s in r["statements"]}
        return [[told.get(part.get(names.get(x))) for x in c["statements"]] for c in r["item"]["parts"]]

    def propositions(self, r):
        """Per condition: title and reading of every proposition, in order (the reading as a number made of its lines)."""
        names = {s["digest"]: s["name"] for s in r["statements"]}
        runs = {x[0]: x[1] for x in self.cat.get("runs") or []}
        def reading(n):
            R = runs.get(r["item"]["target"]) if self.common(r) else self.readings.get(n)
            return number("".join(ln[0] + "".join(s[0] for s in ln[1:]) for ln in R["lines"])) if R and R.get("lines") else None
        return [[[self.title(names[x]), reading(names[x])] if names.get(x) else None for x in c["statements"]] for c in r["item"]["parts"]]


def number(text):
    """The same number as `number` of viewer_walk.js makes of the same text: white space left out, by UTF-16 units."""
    n, data = 7, "".join(ch for ch in text if not ch.isspace() and ch not in "`\u3000").encode("utf-16-le")
    for i in range(0, len(data), 2):
        n = (n * 31 + data[i] + 256 * data[i + 1]) % 4294967296
    return n
