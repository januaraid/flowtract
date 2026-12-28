import Flowtract.Help
import Flowtract.Purposes
import Flowtract.Studied
import Flowtract.Verify.Render

/-!
# Flowtract.Help.Guides — the lists and values that the documents take from the definitions

`docs/requirements.md` and `docs/reference.md` hold these tables between two marks; `scripts/WriteTables.lean` writes them, and
`scripts/verify.sh commit` compares them. Only lists and values are made here. The sentences around them are written by hand.
-/

namespace Flowtract.Help.Guides

/-- 意味: Markdown の表。見出しと、行。項目の中の `|` は、列の区切りにならないように書く。 -/
def table (head : List String) (rows : List (List String)) : String :=
  let line (cells : List String) := "| " ++ " | ".intercalate cells ++ " |\n"
  line head ++ "|" ++ String.join (head.map fun _ => "---|") ++ "\n" ++ String.join (rows.map fun r => line (r.map (·.replace "|" "\\|")))

/-- 意味: docs/requirements.md に載せる、目標、手段、要件の表。 -/
def purposes : String :=
  let below (p : Catalog.Purpose) := Purposes.goals.filter (·.parent = p.id)
  let name (p : Catalog.Purpose) := p.id ++ " " ++ p.title
  table ["目標", "手段", "要件"] <| ((Purposes.goals.filter (·.kind = "goal")).flatMap fun g => (below g).zipIdx.map fun (m, i) =>
    [if i = 0 then name g else "", name m, "、".intercalate (m.requirements.map (·.id))])

/-- 意味: docs/reference.md に載せる、コマンドの一覧。 -/
def commands : String :=
  table ["Command", "What it does"] <| Cli.Operation.all.map (fun o => ["`" ++ o.name ++ "`", about o]) ++
    SelfDescription.aids.map fun (c, t) => ["`" ++ c ++ "`", t]

/-- 意味: docs/reference.md に載せる、終了コードの一覧。 -/
def exits : String :=
  table ["Code", "Name", "Meaning"] <| Cli.exitClasses.map fun k => [toString k.code, "`" ++ SelfDescription.exitClassWord k ++ "`", SelfDescription.exitClassText k]

/-- 意味: docs/reference.md に載せる、上限の既定の値と、調べた製品の版。 -/
def values : String :=
  table ["", "Value"] <|
    [["Default of `--time-limit`", toString Cli.defaultLimits.timeSeconds ++ " seconds"],
      ["Default of `--memory-limit`", toString Cli.defaultLimits.memoryMegabytes ++ " MB"]] ++
    [Studied.Product.dataform, .dbtCore, .dbtAdapters, .dbtBigquery, .googleSql, .lean].map fun p => ["Version studied: " ++ p.name, p.version]

/-- 意味: docs/reference.md に載せる、検証が信頼していることの題名。番号は、報告のものと同じ。 -/
def trust : String :=
  String.join ((Translate.trustTitled ++ Verify.trustTitled).zipIdx.map fun (t, i) => toString (i + 1) ++ ". " ++ t.1 ++ "\n")

end Flowtract.Help.Guides
