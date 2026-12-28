import Flowtract.GoogleSql.Ground

/-!
# Flowtract.Studied — the products whose behaviour was read, and in which version

Flowtract takes the behaviour of these products from their published source and from artifacts they wrote. **This is the only place that says which versions were
read**: the reading of artifacts (`confirmedVersions`), the texts of premises and of the report, and the grounds of the semantics (`Ground.source`)
take the version from here. That another version behaves in the same way is not known. After reading another version, change it here.

A comment beside a rule may still say in which version something was read when it was written: a comment cannot take the value from here, and it is no statement
about the present.
-/

namespace Flowtract.Studied

/-- 意味: 公開されているソースか、書き出した成果物を調べて、ふるまいを定めた製品。 -/
inductive Product where
  | dataform | dbtCore | dbtAdapters | dbtBigquery | googleSql | lean
  deriving DecidableEq, Repr

/-- 意味: 製品の名前。 -/
def Product.name : Product → String
  | .dataform => "Dataform core"
  | .dbtCore => "dbt-core"
  | .dbtAdapters => "dbt-adapters"
  | .dbtBigquery => "dbt-bigquery"
  | .googleSql => "GoogleSQL"
  | .lean => "Lean (Lake and leantar included)"

/-- 意味: 調べた版。GoogleSQL では、解析器を作ったソースのタグ。

例: Dataform core は `3.2.1`。 -/
def Product.version : Product → String
  | .dataform => "3.2.1"
  | .dbtCore => "1.12.8"
  | .dbtAdapters => "1.25.0"
  | .dbtBigquery => "1.12.5"
  | .googleSql => GoogleSql.studiedVersion
  | .lean => "4.36.0"

/-- 意味: 製品の名前と、調べた版。例: `dbt-core 1.12.8`。 -/
def Product.text (p : Product) : String := p.name ++ " " ++ p.version

#guard Product.googleSql.text == GoogleSql.studiedSource

end Flowtract.Studied
