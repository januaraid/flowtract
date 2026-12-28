import Flowtract.Catalog
import Flowtract.Reading.Columns

/-!
# Flowtract.ReadingBasis — whether two readings of one statement differ in their words only

A reading of a proposition rests on more than its term. It names a column by the declared schema of a table or by the output
columns a requirement states, while the term has the position only; it uses the names of definitions whose content may be another
one. So a statement that is the same on both sides and reads differently differs in its **words only** if nothing of that differs.
What differs, or could not be compared, is named (`under`); the empty list is the only ground for "only the words" (`under_nil`,
`columns_same`). Every declared table and contract counts, whether the statement speaks of it or not: that is not decided here.
-/

namespace Flowtract.ReadingBasis

open Flowtract Flowtract.Catalog Flowtract.Reach
open Flowtract.Adapter (Json)

/-- 意味: 命題の文のほかに、その読み下しが拠るもので、比較対象と違うか、比べられないものの種類。 -/
inductive Kind where
  /-- 意味: 命題がたどって参照する定義に、違うものがある。 -/
  | definitions
  /-- 意味: 命題がたどって参照する定義の一部を読み取れず、比べられない。 -/
  | definitionsUnread
  /-- 意味: 宣言した入力テーブルの列に、違うものがある。 -/
  | inputSchemas
  /-- 意味: 仕様が述べる最終テーブルの出力の列に、違うものがある。 -/
  | outputColumns
  /-- 意味: 宣言した外部の処理の契約に、違うものがある。 -/
  | externalContracts
  /-- 意味: 宣言した外部の処理の契約を読み取れず、比べられない。 -/
  | externalContractsUnread
  deriving DecidableEq, Repr

def Kind.key : Kind → String
  | .definitions => "definitions" | .definitionsUnread => "definitionsUnread" | .inputSchemas => "inputSchemas"
  | .outputColumns => "outputColumns" | .externalContracts => "externalContracts" | .externalContractsUnread => "externalContractsUnread"

/-- 意味: 読み下しが拠るもののうち、違うか比べられないもの 1 種類と、その名前（テーブルか契約の名前。定義では空）。 -/
structure Under where
  kind : Kind
  names : List String
  deriving DecidableEq, Repr

/-- 意味: 1 つの版で、読み下しが列の名前と契約に使うもの。宣言された入力テーブル、要件が述べる最終テーブルの出力の列、外部の処理の契約。 -/
structure Names where
  inputs : List Schema.Table := []
  outputs : List Schema.Table := []
  contracts : DeclaredContracts.Declared := .none

/-- The tables that are not declared the same on both sides: changed, added or removed. -/
def tablesDiffer (old new : List Schema.Table) : List String := (Schema.deltaBy (·.table) old new).map (·.1)

def one (k : Kind) (names : List String) : List Under := if names.isEmpty then [] else [⟨k, names⟩]

/-- 意味: 命題（以前の内容識別子 `a`、現在の内容識別子 `b`）の読み下しが拠るもののうち、2 つの版で違うか、比べられないもの。命題の文と、
そこからたどって参照する定義、宣言された入力テーブル、要件が述べる出力の列、外部の処理の契約を比べる。空なら、どれも同じである。

例: 命題は同じで、宣言した `raw.orders` の列の順だけを入れ替えたときは、「入力テーブルの宣言、`raw.orders`」の 1 件。 -/
def under (limit : Nat) (po pn : Project) (a b : Digest) (o n : Names) : List Under :=
  (match impact limit po pn [a] [b] with
    | .unaffected => []
    | .possiblyAffected => [⟨.definitions, []⟩]
    | .unconfirmed => [⟨.definitionsUnread, []⟩])
  ++ one .inputSchemas (tablesDiffer o.inputs n.inputs) ++ one .outputColumns (tablesDiffer o.outputs n.outputs)
  ++ match DeclaredContracts.compare o.contracts n.contracts with
    | .notCompared .. => [⟨.externalContractsUnread, []⟩]
    | .compared cs => one .externalContracts (cs.map (·.name))

theorem one_nil {k : Kind} {names : List String} (h : one k names = []) : names = [] := by
  unfold one at h; split at h
  · simpa using ‹names.isEmpty = true›
  · cases h

theorem tables_same {old new : List Schema.Table} (h : tablesDiffer old new = []) (t : String) :
    old.filter (·.table == t) = new.filter (·.table == t) := by
  apply Decidable.byContradiction
  intro hne
  have := (Schema.deltaBy_iff (·.table) old new t _ _).2 ⟨rfl, rfl, hne⟩
  rw [tablesDiffer, List.map_eq_nil_iff] at h
  rw [h] at this; cases this

/-- What an empty list says: the same statement, the same definitions below it, the same declared tables, output columns and contracts. -/
structure Same (po pn : Project) (a b : Digest) (o n : Names) : Prop where
  statement : a = b
  definitions : ∃ r, Covers po.deps [a] r ∧ Covers pn.deps [b] r
  inputs : ∀ t, o.inputs.filter (·.table == t) = n.inputs.filter (·.table == t)
  outputs : ∀ t, o.outputs.filter (·.table == t) = n.outputs.filter (·.table == t)
  contracts : o.contracts.why = none ∧ n.contracts.why = none ∧ ∀ c, o.contracts.list.filter (·.name == c) = n.contracts.list.filter (·.name == c)

/-- 題名: 読み下しが拠るものに、違うものも比べられないものも挙がらないのは、命題の文、そこからたどる定義、入力テーブルの宣言、出力の列、外部の処理の契約が、どれも同じときに限る

変数:
* `limit` — 定義をたどる歩数の上限
* `po` — 比較対象のプロジェクト
* `pn` — 現在のプロジェクト
* `a` — 命題の、比較対象での内容識別子
* `b` — 命題の、現在の内容識別子
* `o` — 比較対象の、列の名前と契約
* `n` — 現在の、列の名前と契約 -/
theorem under_nil (limit : Nat) (po pn : Project) (a b : Digest) (o n : Names) (h : under limit po pn a b o n = []) : Same po pn a b o n := by
  unfold under at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have hu : impact limit po pn [a] [b] = .unaffected := by
    cases hc : impact limit po pn [a] [b] with
    | unaffected => rfl
    | possiblyAffected => rw [hc] at hi; cases hi
    | unconfirmed => rw [hc] at hi; cases hi
  obtain ⟨he, r, hr⟩ := unaffected_same_dependencies limit po pn [a] [b] hu
  have hab : a = b := by simpa using he
  subst hab
  refine ⟨rfl, ⟨r, hr⟩, tables_same (one_nil h1), tables_same (one_nil h2), ?_⟩
  refine (DeclaredContracts.premiseChanged_iff _ _).1 ?_
  cases hc : DeclaredContracts.compare o.contracts n.contracts with
  | notCompared x y => rw [hc] at h3; cases h3
  | compared cs =>
    rw [hc] at h3
    have := one_nil h3
    simp only [List.map_eq_nil_iff] at this
    simp [DeclaredContracts.Comparison.premiseChanged, this]

/-- 題名: 入力テーブルの宣言と出力の列が同じなら、読み下しは、どのテーブルの列も、2 つの版で同じ位置を同じ名前で呼ぶ

変数:
* `po` — 比較対象のプロジェクト
* `pn` — 現在のプロジェクト
* `a` — 命題の、比較対象での内容識別子
* `b` — 命題の、現在の内容識別子
* `o` — 比較対象の、列の名前と契約
* `n` — 現在の、列の名前と契約
* `t` — テーブルの名前 -/
theorem columns_same {po pn : Project} {a b : Digest} {o n : Names} (h : Same po pn a b o n) (t : String) :
    Reading.columnsFor? (o.inputs ++ o.outputs) t = Reading.columnsFor? (n.inputs ++ n.outputs) t := by
  unfold Reading.columnsFor?
  rw [List.filter_append, List.filter_append, h.inputs t, h.outputs t]

/-! ## The data of the page -/

def Under.json (u : Under) : Json := .obj [("kind", .str u.kind.key), ("names", .arr (u.names.map .str))]

/-- 意味: 読み下しが拠るもののうち、違うか比べられないものの一覧を、カタログのデータとして書いたもの。空の一覧は、空の配列になる。 -/
def json (us : List Under) : Json := .arr (us.map Under.json)

end Flowtract.ReadingBasis
