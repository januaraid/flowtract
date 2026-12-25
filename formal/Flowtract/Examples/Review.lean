import Flowtract.Extract

/-!
# Flowtract.Examples.Review — what the catalog shows of an example requirement

A small extraction (`now`) — one requirement about `mart.sales` with two conditions, one of
them without a formal proposition, its statement and a definition it uses — and what the
display model that the product builds (`Flowtract.Catalog.display`) holds of it, stated in
full, so that the content of the viewer can be read here.

* `page_shown` — the page: the conditions as written, the one without a proposition included.
* `structure_shown`, `complete_shown`, `doc_shown` — the logical structure read off the
  statement: two quantified variables with their types, one premise, and an existential
  conclusion with a conjunction and an equality; the complete form; the documentation comment
  as written, and none where none is written.
* `references_shown` — the names the statement refers to, each with the declaration it leads to.
* `dependencies_shown`, `dependencies_unavailable` — what the statement depends on, followed to
  the end; when a definition below it was not extracted, the dependencies are undetermined, not
  none, and the missing name is reported.
* `removed_shown` — compared with an earlier set that had one requirement more: the one that
  is gone is listed as removed, and the one whose condition was added as changed.

All of this is example data. Whether `ORDERS-PRESERVED` states what its author wanted is not
proved here or anywhere: it is the judgment the catalog is shown for.
-/

namespace Flowtract.Examples.ReviewExample

open Flowtract Flowtract.Catalog

/-! ## The extraction -/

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

/-- A declaration of the project, with its name as content identity. -/
def own (e : Entry) : Decl :=
  { entry := e, digest := e.name, module := "Sales", lines := none, external := false
    parent := none, axioms := [] }

/-- A declaration of a library outside the project: its body is not followed. -/
def outside (n : String) : Decl :=
  { own { name := n, kind := .defn, source := none, doc := none, type := .sort .zero
          value := none, members := [], attributes := [] } with external := true, module := "Lib" }

/-- The requirement, as the index names it. -/
def ordersItem : IndexItem :=
  { id := "ORDERS-PRESERVED", title := "受注の金額は、漏れも重複もなく売上に載る"
    group := "requirements", attributes := [], target := "mart.sales"
    statements := ["ordersPreserved"]
    parts := [⟨"どの受注の金額も、ちょうど 1 回ずつ載る", "", ["ordersPreserved"], [], []⟩,
              ⟨"取り消された受注は載らない", "", [], [], []⟩] }

/-- A requirement of the earlier set that is gone now. -/
def goneItem : IndexItem :=
  { id := "ORDERS-DATED", title := "受注日が載る", group := "requirements", attributes := []
    statements := [], target := "mart.sales" }

def outsideNames : List String :=
  ["Database", "Table", "Admissible", "Exists", "Rows", "And", "Eq", "Option", "some", "Perm"]

def now : Extraction :=
  { modules := [⟨"Sales", none, [], []⟩]
    decls := own stmtEntry :: own firstColEntry :: outsideNames.map outside
    index := [ordersItem], problems := [] }

/-- The earlier set: one condition less, and one requirement more. -/
def earlier : Extraction :=
  { now with index := [{ ordersItem with parts := ordersItem.parts.take 1 }, goneItem] }

/-! ## The page of the requirement -/

/-- 題名: 例: 要件のページは 2 つの条件を書かれた順に持ち、形式命題の無い条件も、文の無い条件として残る -/
theorem page_shown :
    (display 100 now none).catalog.general.map (fun g =>
      (g.item.id, g.item.target, g.item.parts.map fun p => (p.title, p.statements))) =
      [("ORDERS-PRESERVED", "mart.sales",
        [("どの受注の金額も、ちょうど 1 回ずつ載る", ["ordersPreserved"]),
         ("取り消された受注は載らない", [])])] := by
  rw [display_pages]; decide

/-! ## The statement -/

/-- What is shown of the statement and of the definition it uses. -/
def stmtView : DeclView := declView now.find (some []) [] [] (own stmtEntry)
def firstColView : DeclView := declView now.find (some []) [] [] (own firstColEntry)

/-- 題名: 例: 文の論理構造として、全称の変数、前提、存在、連言、等式が読み取られ、他の定義の適用は適用のまま残る

The structure of the statement: quantifiers, the premise, existence, conjunction and
equality are recognized; applications of other definitions stay applications. -/
theorem structure_shown :
    stmtEntry.value.map ofTm = some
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

/-- 題名: 例: 完全形は式の各部分を省略せずに順に示し、モデル化しない本体はその文字列のまま示す

The complete form is shown next to the structure: every field of the term, in order,
nothing folded. A body the catalog does not model is shown as its text. -/
theorem complete_shown :
    firstColView.valueForm =
      some [.sym "other", .str "fun rows => List.map (List.take 1) rows"] ∧
    (stmtView.valueForm.map fun ts => ts.take 9) =
      some [.sym "forall", .str "db", .sym "explicit", .sym "no", .sym "const", .str "Database",
            .sym "nil", .sym "forall", .str "t"] := by
  decide

/-- 題名: 例: 説明コメントは書かれたとおりに示され、コメントの無い定義には示されない -/
theorem doc_shown :
    stmtView.decl.entry.doc = some "mart.sales holds the amount of every order of raw.orders: no order is lost, duplicated or altered." ∧
    firstColView.decl.entry.doc = none := by
  decide

/-- 題名: 例: 文が参照する名前は、それぞれ 1 度だけ、行き先の宣言とともに載る -/
theorem references_shown :
    stmtView.references = (outsideNames ++ ["firstCol"]).map fun n => (n, some n) := by
  decide

/-! ## Dependencies -/

/-- 題名: 例: 文の依存先は最後までたどって示される

What the statement depends on, followed to the end. -/
theorem dependencies_shown :
    ((display 100 now none).catalog.general.flatMap (·.statements)).map (fun s =>
        (s.available, s.closure.map fun r => r.map (·.1))) =
      [(true, some ("ordersPreserved" :: (outsideNames ++ ["firstCol"])))] := by
  rw [display_pages]
  have h : statementView 100 (projectOf now) = fun d =>
      ⟨d, ((now.byDigest d).map (·.entry)).isSome,
        Reach.reach (fun d => (now.byDigest d).bind (depsOf now.find)) 100 [d] []⟩ := by
    funext d
    have hd : (projectOf now).deps = fun d => (now.byDigest d).bind (depsOf now.find) :=
      funext (projectOf_deps now)
    unfold statementView
    rw [hd]
    simp [projectOf, tableOf_get, Extraction.byDigest]
  simp only [h]
  decide

/-- The set without the definition the statement uses. -/
def incomplete : Extraction := { now with decls := now.decls.filter (·.entry.name != "firstCol") }

/-- 題名: 例: 下にある定義が抽出されていなければ、文の依存先は「無し」ではなく「取得できない」とされ、行き先の無い名前が診断に載る -/
theorem dependencies_unavailable :
    depsOf incomplete.find (own stmtEntry) = none ∧
    .unresolved "ordersPreserved" "firstCol" ∈ (display 100 incomplete none).diagnostics := by
  rw [display_diagnostics]; decide

/-! ## Comparison with another requirement set -/

/-- 題名: 例: 無くなった要件は「削除」に、条件が増えた要件は「変更」に挙がる -/
theorem removed_shown :
    (display 100 now (some earlier)).itemDelta.map (fun d =>
        (d.added.map (·.id), d.removed.map (·.id), d.changed.map fun c => (c.2.1.id, c.2.2))) =
      some ([], ["ORDERS-DATED"], [("ORDERS-PRESERVED", [.guarantees, .statements])]) := by
  rw [(display_comparison 100 now earlier).2.1.1, projectOf_general, projectOf_general]
  decide

end Flowtract.Examples.ReviewExample
