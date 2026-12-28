import Flowtract.GoogleSql.Analyzer.Pinned

/-!
# Flowtract.GoogleSql.Ground — the ground on which a rule about an outside product is taken

How BigQuery, Dataform and dbt behave is trusted, not proved. A rule of the semantics about them says here on what it rests: `Grounded` is a rule together with its
grounds, and without one it cannot be written (`Grounded.held` has no proof for an empty list, so that the file does not build). That grounds are named does not say that
they are right, nor that the rule follows from them; both are for people to judge.

It is in the GoogleSQL area because that area may use nothing outside itself (`scripts/DialectBoundary.lean`); the rules about dbt and Dataform use it too, and name
the product and its version from `Flowtract.Studied`.

Where grounds are missing or disagree, the semantics takes the side that permits more, and says so (`Ground.conservative`).
-/

namespace Flowtract

/-- The tag of the source the pinned analyzer is built from, so that it is not written a second time.

意味: 調べた GoogleSQL のソースの版。解析器を作ったソースのタグ。例: `2026.12.2`。 -/
def GoogleSql.studiedVersion : String :=
  ((GoogleSql.Analyzer.pinnedIdentityLines.findSome? (·.dropPrefix? "googlesql_tag=")).map (·.toString)).getD ""

#guard GoogleSql.studiedVersion != ""

/-- 意味: 調べた GoogleSQL のソースの、製品の名前と版。 -/
def GoogleSql.studiedSource : String := "GoogleSQL " ++ GoogleSql.studiedVersion

/-- 意味: 外部の製品のふるまいについての規則の根拠の 1 つ。どれも、合理的な根拠に基づいて信頼するものであり、証明ではない。ページは、公式文書のもの。`#` の後は、ページの中の項目。
* `states` — ページが、規則の述べることをそのまま書いている。
* `never` — ページが、失敗しないと述べている。
* `named` — ページが、失敗する場合を挙げている。挙げていない場合は失敗しないとみなす。ページが、すべての場合を挙げているとは限らない。
* `source` — 公開されている実装のファイルのとおりである。関数が失敗しないことの根拠としては、モデルが挙げた場合のほかに失敗する経路が無いこと。`version` は、調べた製品の名前と版。GoogleSQL の実装が、BigQuery の実装と同じとは限らない。
* `seen` — 実際の製品で観測した。有限回の観測であり、試していないものがあれば、それを書く。
* `concluded` — ページが、近い場合についてだけ述べていて、規則はそこから推し量ったもの。規則そのものは、どのページにも書かれていない。ページの述べることと、述べていないことを書く。安全な側とは限らない。
* `conservative` — 根拠が無いか、足りないか、食い違うので、ありうるものをすべて許す側か、断る側をとった。その理由を書く。 -/
inductive Ground where
  | states (page : String)
  | never (page : String)
  | named (page : String)
  | source (file : String) (version : String := GoogleSql.studiedSource)
  | seen (what : String)
  | concluded (page : String)
  | conservative (why : String)
  deriving DecidableEq, Repr

/-- 意味: 外部の製品のふるまいについての規則と、その根拠。根拠の無い規則は、書けない。 -/
structure Grounded (α : Type) where
  /-- 意味: 規則。 -/
  rule : α
  /-- 意味: 規則の根拠。 -/
  grounds : List Ground
  /-- 意味: 根拠が 1 つ以上あること。 -/
  held : grounds ≠ [] := by exact List.cons_ne_nil _ _

end Flowtract
