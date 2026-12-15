"""Render the verdict tables of verdicts.json as Markdown (for the study report).

Usage: python tools/tables.py verdicts.json
Nothing is judged here: the script only lays out what the prototype printed.
"""
import json
import sys

LABEL = {
    "required": "必須", "forbidden": "禁止", "optional": "任意",
    "unsatisfiable": "許される出力なし", "outOfPremises": "前提外", "undetermined": "判定不能",
}
GROUND = {"enumeration": "列挙", "witnessSearch": "探索", "proof": "証明", "computedAndProof": "列挙+証明"}


def cell(v):
    if v is None:
        return "NULL"
    if v is True:
        return "TRUE"
    if v is False:
        return "FALSE"
    return str(v)


def table(rows):
    if rows is None:
        return "—"
    if not rows:
        return "（0 行）"
    return " ".join("(" + ", ".join(cell(v) for v in r) + ")" for r in rows)


def main(path):
    doc = json.load(open(path, encoding="utf-8"))
    systems = doc["systems"]
    judgements = {(j["system"], j["example"]): j for j in doc["judgements"]}
    print("### 入力例と実装の結果\n")
    print("| 例 | 入力（raw.orders） | 実装（SQL の形式モデル）の出力 |")
    print("|---|---|---|")
    for ex in doc["examples"]:
        impl = ex["implementation"]
        out = table(impl.get("rows")) if impl.get("outcome") == "success" else impl.get("outcome", "計算しない")
        print(f"| {ex['id']}：{ex['title']} | {table(ex['inputs'][0]['rows'])} | {out} |")
    print("\n### 判定（例 × 候補となる結果 × 要件体系）\n")
    print("| 例 | 候補となる結果 | 実装 | " + " | ".join(s["id"] for s in systems) + " |")
    print("|---|---|---|" + "---|" * len(systems))
    for ex in doc["examples"]:
        for c in ex["claims"]:
            cells = []
            has = None
            for s in systems:
                j = judgements[(s["id"], ex["id"])]
                r = next(x for x in j["claims"] if x["claim"] == c["id"])
                has = r["implementationHasIt"]
                if r["verdict"] == "outOfPremises":
                    cells.append(LABEL[r["verdict"]])
                else:
                    cells.append(f"{LABEL[r['verdict']]}（{GROUND[r['ground']]}）")
            impl = "—" if has is None else ("該当" if has else "非該当")
            print(f"| {ex['id']} | {c['title']} | {impl} | " + " | ".join(cells) + " |")
    print("\n### 仕様が許す出力の全体（列挙できる要件体系）\n")
    bounded = [s for s in systems if s["method"] == "enumeration"]
    print("| 例 | " + " | ".join(s["id"] for s in bounded) + " |")
    print("|---|" + "---|" * len(bounded))
    for ex in doc["examples"]:
        cells = []
        for s in bounded:
            j = judgements[(s["id"], ex["id"])]
            if not j["premisesHold"]:
                cells.append("前提外：" + ", ".join(j["failedPremises"]))
            elif not j["permittedOutputs"]:
                cells.append("**無し**")
            else:
                cells.append(" ／ ".join(table(t) for t in j["permittedOutputs"]))
        print(f"| {ex['id']} | " + " | ".join(cells) + " |")
    dev = [(j["system"], j["example"], c["claim"]) for j in doc["judgements"] for c in j["claims"]
           if c["implementationDeviates"]]
    bad = [(j["system"], j["example"], j["implementationViolates"]) for j in doc["judgements"]
           if j["implementationSatisfiesSpecification"] is False]
    print("\n### 実装の出力が仕様を満たさない組\n")
    for s, e, v in bad:
        print(f"- {s} × {e}: {', '.join(v)}")
    if not bad:
        print("- 無し")
    print(f"\n判定が実装の出力と食い違う候補: {len(dev)} 件")
    for d in dev:
        print(f"- {d[0]} × {d[1]} × {d[2]}")
    counts = {}
    for j in doc["judgements"]:
        for c in j["claims"]:
            counts[c["verdict"]] = counts.get(c["verdict"], 0) + 1
    print("\n件数: " + "、".join(f"{LABEL[k]} {counts.get(k, 0)}" for k in LABEL)
          + f"（計 {sum(counts.values())}）")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1])
