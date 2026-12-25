import Flowtract.Verify.Saved
import Flowtract.Verify.Topics

/-!
# Flowtract.Verify.ModelConditions — what has to be confirmed of the real environment

A verification report lists, under `outsidePremises`, what the formal model needs from the
environment the pipeline runs in, besides the declared schemas: some entries come from the
report, some from the reading of the artifacts, and several say the same fact in other words.
`Flowtract.Verify.Topics` names the fact each entry is about and puts the entries of one fact together, so
that a reader is told every fact once; the text report does the same (`reports_same_premises`). Nothing is left out: an entry whose text is not known
is an item of its own (`itemsOf_covers`), and the entries of an item stay with it.

That the short Japanese text of a fact says what its entries say is not proved: it is a text for
people and a review matter. The entries are kept beside it.

意味: 検証の報告が挙げる外部の前提のうち、宣言されたスキーマ以外のもの（形式モデルが実際の動作と
合うための条件）を、同じ事実ごとに 1 つにまとめる。知らない文はそれだけで 1 項目にするので、漏れない。
-/

namespace Flowtract.Verify.ModelConditions

open Flowtract.Adapter (Json)

-- With `reading_known`: every premise the reading lists has a Japanese text.
#guard readingTopics.all fun t => (ReportJa.ja t.1).isSome

/-- **Whether a premise of this kind is a condition of the model as a whole**, told in the list of this module. Every other kind, among them
every kind nobody has thought of yet, has a row of its own in the table of the premises (`Viewer.premise_there`): the list of kinds stands
here once, and what is not in it is not lost.

意味: 外部の前提 1 件の種類が、形式モデル全体が実際の動作と合うための条件か。そうなら、実行環境について確認することの一覧に、事実ごとにまとめて
示す。ほかの種類は、知らない種類も含めて、前提の表に 1 件ずつ示す。 -/
def general (premise : Json) : Bool :=
  ["noInterference", "standardUpdate", "sqlValidity", "statement", "statementSuccess", "inputsUnchanged", "rowsVisible"].contains
    ((premise.getStr? "kind").getD "")

/-- 意味: 保存した検証結果の外部の前提のうち、形式モデル全体についての条件（`general`）。ほかは、画面の前提の表に出す。 -/
def entriesIn (content : Json) : List Entry :=
  (((content.get? "outsidePremises").bind Json.items?).getD []).filterMap fun p =>
    if general p then some (entryOf p) else none

/-- **The facts to confirm of the real environment, as the catalog carries them**: name and text,
the tables concerned, for interference the nodes found outside the closure (their SQL was not
analysed), and the entries of the report.

意味: 実行環境について確認することの一覧を、カタログのデータにしたもの。 -/
def json (content : Json) : Json :=
  let outside := ((((content.get? "notAnalysed").bind Json.items?).getD []).filterMap
    (·.getStr? "node")).eraseDups
  .arr ((itemsOf (entriesIn content)).map fun i =>
    .obj [("name", .str i.topic.nameJa), ("textJa", .str i.topic.textJa),
      ("known", .bool (match i.topic with | .other _ => false | _ => true)),
      ("tables", .arr (i.tables.map .str)),
      ("candidates", .arr (if i.topic = .interference then outside.map .str else [])),
      ("sources", .arr (i.sources.map .str))])

/-! The template of `ReportJa` repeats the first words of `existingSchemaText`; the rest is one constant. If they part, the build stops here. -/
#guard (ReportJa.ja (existingSchemaText ⟨"p.d.t", [⟨some "a", .int64⟩, ⟨some "b", .string⟩]⟩)).isSome

end Flowtract.Verify.ModelConditions
