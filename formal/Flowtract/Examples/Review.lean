import Flowtract.Examples.EndToEnd
import Flowtract.Catalog

/-!
# Flowtract.Examples.Review — what the catalog shows of the example requirement

The page of the requirement of `Flowtract.Examples.EndToEnd` (`mart.sales` keeps the
amount of every order) in the requirement catalog (`Flowtract.Catalog`), stated in full,
so that the content of the viewer can be read here. The requirement is its Lean
specification; there is no natural-language requirement text.

* `propositions_shown`, `not_guaranteed_shown` — the proposition with its statement and
  stated assumption; what is not guaranteed as far as the specification shows it.
* `structure_shown`, `parts_shown`, `complete_shown`, `doc_shown` — the logical structure read off the
  statement: two quantified variables with their types, one premise, and an existential
  conclusion with a conjunction and an equality; the reference that the library does
  not resolve is listed as unresolved; the documentation comment as written.
* `dependencies_shown`, `dependencies_unavailable` — what the statement depends on,
  followed to the end; when the dependency information of a definition is not
  available, the dependencies are shown as undetermined, not as none.
* `without_results`, `with_report` — the proof status is "not provided" until a report
  for this specification text is given; then it is the conclusion of that report.
* `comparison_shown` — compared with a set in which the assumption was not yet stated:
  the proposition itself is unchanged and is listed as possibly affected.

All of this is example data. Whether `ORDERS-PRESERVED` states what its author wanted
is not proved here or anywhere: it is the judgment the catalog is shown for.
-/

namespace Flowtract.Examples.ReviewExample

open Flowtract Flowtract.Sql Flowtract.Review Flowtract.Examples.EndToEnd

def view : Canonical := canonicalOf spec

/-! ## Derived from the requirement -/

/-- 題名: 例: 売上の要件の命題は、その文と明示された前提一つとともに、成功の義務なしとして表示される -/
theorem propositions_shown :
    view.propositions =
      [{ key := ("ORDERS-PRESERVED", .post)
         statement := "req:mart.sales:orders-preserved"
         assumptions := [("raw.orders.amount-not-null", "assume:amount-not-null")]
         successObligations := []
         successCovered := false }] := by
  decide

/-- 題名: 例: 成功の義務が無い要件では、実行が成功することは保証されないと表示される

The specification has no success obligation: that a run succeeds is not guaranteed,
and the view says so. -/
theorem not_guaranteed_shown :
    view.notGuaranteed = [.successNotCovered ("ORDERS-PRESERVED", .post)] := by
  decide

/-! ## The logical structure of the statement -/

/-- The elaborated proposition: bound variables by position, with the name of their
binder. The third binder is the premise; nothing below it mentions it. -/
def stmtTerm : Catalog.Tm :=
  .all "db" .default false (.const "Database" []) (.all "t" .default false (.const "Table" [])
    (.all "h" .default true (.app (.const "Admissible" []) (.var 1 "db"))
      (.app (.app (.const "Exists" []) (.const "Rows" []))
        (.lam "rows" .default (.const "Rows" [])
          (.app (.app (.const "And" [])
            (.app (.app (.app (.const "Eq" []) (.app (.const "Option" []) (.const "Rows" [])))
              (.app (.var 3 "db") (.lit (.str "raw.orders"))))
              (.app (.const "some" []) (.var 0 "rows"))))
            (.app (.app (.const "Perm" []) (.app (.const "firstCol" []) (.var 0 "rows")))
              (.var 2 "t")))))))

/-- The statement as the library gives it: a definition of a proposition, with its Lean
text, documentation comment and elaborated body. -/
def stmtEntry : Catalog.Entry :=
  { name := "ordersPreserved"
    kind := .defn
    source := some "def ordersPreserved : Prop := ∀ (db : Database) (t : Table), Admissible db → ∃ rows, db \"raw.orders\" = some rows ∧ Perm (firstCol rows) t"
    doc := some "mart.sales holds the amount of every order of raw.orders: no order is lost, duplicated or altered."
    type := .sort .zero
    value := some stmtTerm
    members := []
    attributes := [] }

/-- A definition without a documentation comment, whose body is not modelled. -/
def firstColEntry : Catalog.Entry :=
  { name := "firstCol", kind := .defn
    source := some "def firstCol (rows : Rows) : Table := rows.map (·.take 1)"
    doc := none
    type := .all "rows" .default false (.const "Rows" []) (.const "Table" [])
    value := some (.other "fun rows => List.map (List.take 1) rows")
    members := [], attributes := [] }

def project : Catalog.Project :=
  { artifacts := [⟨spec, "sales"⟩]
    general := []
    library := fun d =>
      if d = stmt then some stmtEntry
      else if d = "def:first-column" then some firstColEntry else none
    deps := fun d =>
      if d = stmt then some ["def:first-column"]
      else if d = "def:first-column" ∨ d = aNN.2 then some [] else none }

def cat : Catalog.Catalog := Catalog.catalog 100 project [] (fun _ => none) none

/-- 題名: 例: 文の論理構造として、全称の変数、前提、存在、連言、等式が読み取られ、他の定義の適用は適用のまま残る

The structure of the statement: quantifiers, the premise, existence, conjunction and
equality are recognized; applications of other definitions stay applications. -/
theorem structure_shown :
    (Catalog.statementView 100 project stmt).logic = some
      (.all "db" .default false (.ref "Database" []) (.all "t" .default false (.ref "Table" [])
        (.imp "h" .default (.app (.ref "Admissible" []) (.var 1 "db"))
          (.ex [] "rows" .default (.ref "Rows" [])
            (.and
              (.eq [] (.app (.ref "Option" []) (.ref "Rows" []))
                (.app (.var 3 "db") (.lit (.str "raw.orders")))
                (.app (.ref "some" []) (.var 0 "rows")))
              (.app (.app (.ref "Perm" []) (.app (.ref "firstCol" []) (.var 0 "rows")))
                (.var 2 "t"))))))) := by
  decide

/-- 題名: 例: 文の変数と前提が型とともに示され、参照は firstCol だけが定義に解決し、ほかは未解決として並ぶ

Quantified variables with their types, the premise, and the conclusion; and the
references: `firstCol` leads to its definition, the others are not in the library of
this example and are listed as unresolved. -/
theorem parts_shown :
    ((Catalog.statementView 100 project stmt).logic.map fun n => (Catalog.telescope n).1) = some
      [.var "db" .default false (.ref "Database" []), .var "t" .default false (.ref "Table" []),
       .hyp "h" .default (.app (.ref "Admissible" []) (.var 1 "db"))] ∧
    (Catalog.statementView 100 project stmt).references =
      [⟨"Database", .unresolved⟩, ⟨"Table", .unresolved⟩, ⟨"Admissible", .unresolved⟩,
       ⟨"Exists", .unresolved⟩, ⟨"Rows", .unresolved⟩, ⟨"Rows", .unresolved⟩,
       ⟨"And", .unresolved⟩, ⟨"Eq", .unresolved⟩, ⟨"Option", .unresolved⟩,
       ⟨"Rows", .unresolved⟩, ⟨"some", .unresolved⟩, ⟨"Perm", .unresolved⟩,
       ⟨"firstCol", .resolved "def:first-column"⟩] := by
  decide

/-- 題名: 例: 完全形は式の各部分を省略せずに順に示し、モデル化しない本体はその文字列のまま示す

The complete form is shown next to the structure: every field of the term, in order,
nothing folded. A body the catalog does not model is shown as its text. -/
theorem complete_shown :
    (Catalog.statementView 100 project "def:first-column").complete =
      some [.sym "other", .str "fun rows => List.map (List.take 1) rows"] ∧
    ((Catalog.statementView 100 project stmt).complete.map fun ts => ts.take 9) =
      some [.sym "forall", .str "db", .sym "explicit", .sym "no", .sym "const", .str "Database",
            .sym "nil", .sym "forall", .str "t"] := by
  decide

/-- 題名: 例: 説明コメントは書かれたとおりに示され、コメントの無い定義やライブラリに無い文には示されない

The documentation comment is shown as written; a text without one is shown without
one, and a text that is not in the library has none to show. -/
theorem doc_shown :
    (Catalog.statementView 100 project stmt).doc = stmtEntry.doc ∧
    (Catalog.statementView 100 project "def:first-column").doc = none ∧
    (Catalog.statementView 100 project aNN.2).doc = none := by
  decide

/-! ## Dependencies -/

/-- 題名: 例: 文の依存は最後までたどって示され、定義の一覧には firstCol が最終テーブルとともに載る

What the statement depends on, followed to the end, each entry with its direct
dependencies. -/
theorem dependencies_shown :
    ((Catalog.statementView 100 project stmt).closure.map fun r => r.map (·.1)) =
      some [stmt, "def:first-column"] ∧
    cat.definitions = [("def:first-column", "mart.sales")] := by
  decide

/-- 題名: 例: 下にある定義の依存情報が無ければ、文の依存は「無し」ではなく決定できないと示される

If the dependency information of a definition below the statement is not available,
the dependencies of the statement are undetermined: not "none". -/
theorem dependencies_unavailable :
    (Catalog.statementView 100
      { project with deps := fun d => if d = stmt then some ["def:first-column"] else none }
      stmt).closure = none := by
  decide

/-! ## Results -/

/-- 題名: 例: レポートが無ければ証明の状態は提供されておらず、比較の相手が無ければ比較も無い

Without a report the proof status is "not provided". -/
theorem without_results :
    cat.proofStatus.map (·.2.2) = [[]] ∧
    cat.diff = none := by
  decide

/-- The proof status the catalog shows, given the report of this specification text and
the implementation the catalog is generated for. -/
def statusFor (impl : Option ImplIdentity) :
    List (List (Catalog.Relation × Result × List NotProvedReason)) :=
  (Catalog.catalog 100 project [mkReport c req] (fun _ => impl) none).proofStatus.map
    (·.2.2)

/-- 題名: 例: 同じ仕様のレポートは、実装の指定が一致すれば現在の結果、指定が無ければ対応未確認、別の実装なら別の実装の結果と示される

The given report of this specification text is shown with what it is about: as the
result of the present implementation only if the catalog is generated for that
implementation; without one the correspondence is unconfirmed, and for another
implementation it is the result of another implementation. -/
theorem with_report :
    statusFor (some req.impl) = [[(.current, .proved, [])]] ∧
    statusFor none = [[(.implementationUnconfirmed, .proved, [])]] ∧
    statusFor (some { req.impl with implRevision := "rev:other" }) =
      [[(.otherImplementation, .proved, [])]] :=
  ⟨by decide, by decide, by decide⟩

/-! ## Comparison with another requirement set -/

/-- An earlier set, given by the user: the same proposition, the assumption not yet
stated. -/
def earlier : Catalog.Project :=
  { project with
    artifacts := [⟨{ spec with commonAssumptions := [], specDigest := "spec:0" }, "sales"⟩] }

/-- 題名: 例: 前提だけが加わった比較では、命題は追加・変更・削除に挙がらず、影響があるかもしれないものとして挙がる

The proposition is neither added nor changed nor removed; the assumption is new, and
the proposition is listed as possibly affected. -/
theorem comparison_shown :
    (Catalog.catalog 100 project [] (fun _ => none) (some earlier)).diff = some
      { targetsAdded := [], targetsRemoved := [], ambiguousTargets := []
        targets := [{ target := "mart.sales", added := [], changed := [], removed := []
                      assumptions := ⟨[aNN], []⟩, unformalized := ⟨[], []⟩
                      affected := [pE], unconfirmed := [] }]
        general := ⟨[], []⟩, generalAffected := [], generalUnconfirmed := [] } := by
  decide

end Flowtract.Examples.ReviewExample
