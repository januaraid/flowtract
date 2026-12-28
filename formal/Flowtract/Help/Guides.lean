import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt
import Flowtract.Assess.Vocabulary
import Flowtract.Help
import Flowtract.Purposes
import Flowtract.Studied
import Flowtract.Verify.Render

/-!
# Flowtract.Help.Guides — the lists and values that the documents take from the definitions

`docs/requirements.md`, `docs/reference.md` and `docs/settings.md` hold these tables between two marks; `scripts/WriteTables.lean`
writes them, and `scripts/verify.sh commit` compares them. Only lists and values are made here. The sentences around them are written by hand.
Of two texts written by hand it is only checked which names stand in them (`unsaid`), not what they say about a name.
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

/-- 意味: キーの表 `tables` のキーのうち、どの表でもツールの記録で、利用者の設定ではないものの名前。`used` が真なら、どれかの表で `read` が読み取りに使うもの、
偽なら、どの表でも使わないもの。 -/
def recordKeys (tables : List (List Adapter.Field)) (used : Bool) : List String :=
  ((tables.flatten.map (·.key)).eraseDups).filter fun k =>
    let rows := tables.flatten.filter (·.key == k)
    rows.all (·.record) && (rows.any fun f => f.setting != .noEffect) == used

/-- 意味: docs/settings.md に載せる、ツールの記録のキーの一覧。 -/
def records : String :=
  let quoted (l : List String) := "、".intercalate (l.map fun k => "`" ++ k ++ "`")
  table ["ツール", "`read` が読む記録", "読まない記録"] <| [("Dataform", Adapter.Dataform.allFields), ("dbt", Adapter.Dbt.allFields)].map fun (n, t) =>
    [n, quoted (recordKeys t true), quoted (recordKeys t false)]

/-- 意味: docs/settings.md に載せる、dbt 2 が定めている名前の一覧（`Adapter.Dbt.laterFields`）。 -/
def later : String := "、".intercalate (Adapter.Dbt.laterFields.map fun f => "`" ++ f.key ++ "`") ++ "\n"

/-- 意味: 文書 `text` のうち、行 `head` の次から、行 `next` の前まで。どちらかの行が 1 つだけ在るのでなければ「なし」。 -/
def part (text head next : String) : Option String :=
  match text.splitOn ("\n" ++ head ++ "\n") with
  | [_, rest] => match rest.splitOn ("\n" ++ next ++ "\n") with
    | [inner, _] => some inner
    | _ => none
  | _ => none

/-- 意味: 契約が無くても変換が受け付ける関数の、SQL での名前のすべて。別の名前（`STDDEV` など）を含む。 -/
def acceptedNames : List String :=
  SelfDescription.supportedFunctions ++ GoogleSql.Tree.untabledWords ++ GoogleSql.aliases.map (·.1)

-- **Every function the conversion accepts by a name is in the vocabulary of the summary** (`Assess.functionNames`), its other names included. Left out are the operators and forms, whose
-- internal names begin with `$`, and what only the reader writes.
#guard (((GoogleSql.Tree.lazyNames ++ GoogleSql.Tree.tableNames ++ GoogleSql.Tree.typedAll ++ [GoogleSql.Tree.maxByName, GoogleSql.Tree.minByName]).filter fun n =>
    !n.contains '$' && !GoogleSql.Tree.readerNames.contains n).map GoogleSql.functionWord ++ GoogleSql.aliases.map (·.1) ++ ["GROUPING"]).all Assess.functionNames.contains

/-- 意味: 文 `text` の、逆引用符の中にある、BigQuery の公開されている関数の名前（`Assess.functionNames`）。`CAST` のような、関数の呼び出しではなく構文である名前
（`Translate.notCalls`）は除く。 -/
def functionsIn (text : String) : List String :=
  let quoted := (text.splitOn "`").zipIdx.filterMap fun (s, i) => if i % 2 = 1 then some s else none
  let words := quoted.flatMap fun s => (s.splitToList fun c => !(c.isAlphanum || c = '_' || c = '.')).map fun w => if w.startsWith "SAFE." then (w.drop 5).toString else w
  (words.filter fun w => Assess.functionNames.contains w && !Translate.notCalls.contains w).eraseDups

/-- **What the two texts written by hand leave out or say too much**, by name: a setting of a key table that `docs/settings.md` does not name in
the part of its tool or in a common part, and a function that `docs/translate-guide.md` names in its entries about the supported functions and the conversion does not accept.

意味: 手で書いた 2 つの文書と、定義の食い違い。キーの表にある設定で、docs/settings.md が、そのツールの章にも共通の章にも名前を書いていないものと、docs/translate-guide.md が、
対応している関数の項目（「演算と関数」から「定数」の前まで）に書いた関数で、変換が受け付けないもの。名前だけを比べ、説明の中身は比べない。 -/
def unsaid (settings guide : String) : List String :=
  let named (text key : String) := (text.splitOn ("`" ++ key ++ "`")).length > 1
  let written := String.join ((settings.splitOn "<!-- records").zipIdx.filterMap fun (s, i) => if i = 1 then none else some s)
  let keys (tool other next : String) (tables : List (List Adapter.Field)) : List String := match part settings other next with
    | none => [s!"docs/settings.md: the chapter from {other} to {next} was not found"]
    | some there => ((tables.flatten.filter fun f => !f.record && !named (written.replace there "") f.key).map (·.key)).eraseDups.map
        fun k => s!"docs/settings.md does not name the setting {k} of {tool}"
  keys "Dataform" "## dbt" "## 期限" Adapter.Dataform.allFields ++
    keys "dbt" "## Dataform" "## dbt" Adapter.Dbt.allFields ++
    match guide.splitOn "\n- 演算と関数:" with
    | [_, rest] => match rest.splitOn "\n- 定数:" with
      | [entries, _] => ((functionsIn entries).filter fun f => !acceptedNames.contains f).map
          fun f => s!"docs/translate-guide.md names {f} among the supported functions; the conversion does not accept it"
      | _ => ["docs/translate-guide.md: the end of the entries about functions was not found"]
    | _ => ["docs/translate-guide.md: the entries about functions were not found"]

end Flowtract.Help.Guides
