import Flowtract.Schema

/-!
# Flowtract.Schema.Compare — the difference of two declarations of input schemas

The schemas a project declares for its external input tables are premises of every verification.
The comparison of two sets of requirements shows how they differ **once, per table and per
column**. Which final table reads which input table is not known to the catalog (it is made
without the SQL), so no requirement is marked for such a difference; the page says so.

* `deltaBy` names exactly the keys under which the two lists hold something different
  (`deltaBy_iff`); it is used for the tables and for the columns of a table.
* A declaration that could not be read on one side is **not compared**, with the reason, and
  never shown as unchanged (`compare_unread`).
-/

namespace Flowtract.Schema

/-- 意味: 2 つの一覧を、見出し `key` ごとに比べる。見出しごとに、古い方と新しい方の項目を並べ、違う見出しだけを挙げる。 -/
def deltaBy {α κ : Type} [DecidableEq α] [DecidableEq κ] (key : α → κ) (old new : List α) :
    List (κ × List α × List α) :=
  ((old ++ new).map key).eraseDups.filterMap fun k =>
    let a := old.filter fun x => key x == k
    let b := new.filter fun x => key x == k
    if a = b then none else some (k, a, b)

/-- 題名: 違いとして挙がる見出しは、その見出しを持つ項目が 2 つの一覧で違うものだけであり、違うものはすべて挙がる

変数:
* `key` — 項目の見出しの求め方。例: テーブルの名前
* `old` — 古い方の一覧。例: 以前に宣言したテーブル
* `new` — 新しい方の一覧。例: 現在宣言しているテーブル
* `k` — 見出し。例: `flowtract-fixture.raw.orders`
* `a` — その見出しを持つ古い方の項目。例: 以前の列を持つテーブル
* `b` — その見出しを持つ新しい方の項目。例: 現在の列を持つテーブル -/
theorem deltaBy_iff {α κ : Type} [eqItem : DecidableEq α] [eqKey : DecidableEq κ] (key : α → κ)
    (old new : List α) (k : κ) (a b : List α) :
    (k, a, b) ∈ deltaBy key old new ↔
      a = old.filter (key · == k) ∧ b = new.filter (key · == k) ∧ a ≠ b := by
  simp only [deltaBy, List.mem_filterMap, List.mem_eraseDups, List.mem_map, List.mem_append]
  constructor
  · rintro ⟨k', _, h⟩
    split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hne⟩
  · rintro ⟨rfl, rfl, hne⟩
    refine ⟨k, ?_, by simp [hne]⟩
    cases ho : old.filter (key · == k) with
    | cons x xs =>
      have : x ∈ old.filter (key · == k) := by rw [ho]; simp
      simp only [List.mem_filter, beq_iff_eq] at this
      exact ⟨x, Or.inl this.1, this.2⟩
    | nil =>
      cases hn : new.filter (key · == k) with
      | nil => exact absurd (ho.trans hn.symm) hne
      | cons x xs =>
        have : x ∈ new.filter (key · == k) := by rw [hn]; simp
        simp only [List.mem_filter, beq_iff_eq] at this
        exact ⟨x, Or.inr this.1, this.2⟩

/-- What a project declares.

意味: プロジェクトが宣言した入力スキーマ。宣言が無い、読み取れない（理由つき）、テーブルの一覧、のいずれか。 -/
inductive Declared where
  | none
  | unread (why : String)
  | tables (ts : List Table)
  deriving DecidableEq, Repr

/-- One table that differs.

意味: 違いのあるテーブル 1 つ。名前、古い方の宣言、新しい方の宣言。片方が空なら、追加または削除である。 -/
structure TableChange where
  table : String
  old : List Table
  new : List Table
  deriving DecidableEq, Repr

/-- 意味: テーブル 1 つの列の違い。名前の同じ列ごとに、古い方と新しい方を並べる。 -/
def TableChange.columns (c : TableChange) : List (String × List Column × List Column) :=
  deltaBy (·.name) (c.old.flatMap (·.columns)) (c.new.flatMap (·.columns))

inductive Comparison where
  /-- 意味: 比べた結果。違いのあるテーブルの一覧。 -/
  | compared (tables : List TableChange)
  /-- 意味: 比べていない。古い方と新しい方の、読み取れなかった理由。 -/
  | notCompared (old new : Option String)
  deriving DecidableEq, Repr

def Declared.list : Declared → List Table
  | .tables ts => ts
  | _ => []

def Declared.why : Declared → Option String
  | .unread w => some w
  | _ => Option.none

/-- 意味: 宣言した入力スキーマの古い方と新しい方を、テーブルごとに比べる。どちらかが読み取れなければ、比べずに理由を挙げる。 -/
def compare (old new : Declared) : Comparison :=
  if old.why.isSome || new.why.isSome then .notCompared old.why new.why
  else .compared ((deltaBy (·.table) old.list new.list).map fun d => ⟨d.1, d.2.1, d.2.2⟩)

/-- 題名: 宣言した入力スキーマの比較に挙がるテーブルは、宣言が違うものだけであり、違うものはすべて挙がる

変数:
* `old` — 古い方の宣言。例: 以前に宣言したテーブルの一覧
* `new` — 新しい方の宣言。例: 現在宣言しているテーブルの一覧
* `ts` — 違いとして挙がるテーブル。例: `raw.orders` の 1 件
* `t` — テーブルの名前。例: `flowtract-fixture.raw.orders`
* `c` — 違いの 1 件。例: `raw.orders` の、列 `customer_id` の違い -/
theorem compare_tables (old new : Declared) (ts : List TableChange)
    (h : compare old new = .compared ts) (t : String) :
    (∃ c ∈ ts, c.table = t) ↔
      old.list.filter (·.table == t) ≠ new.list.filter (·.table == t) := by
  unfold compare at h
  split at h
  · cases h
  · cases h
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨⟨k, a, b⟩, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨rfl, rfl, hne⟩ := (deltaBy_iff _ _ _ _ _ _).1 hd
      exact hne
    · intro hne
      exact ⟨_, List.mem_map.2 ⟨(t, _, _), (deltaBy_iff _ _ _ _ _ _).2 ⟨rfl, rfl, hne⟩, rfl⟩, rfl⟩

/-- 題名: どちらかの宣言した入力スキーマが読み取れなければ、比べたとはせず、その理由を示す

変数:
* `old` — 古い方の宣言。例: 計算した値で書かれ、読み取れない宣言
* `new` — 新しい方の宣言。例: テーブルの一覧
* `w` — 読み取れなかった理由。例: 「リテラルでない」 -/
theorem compare_unread (old new : Declared) (w : String)
    (h : old = .unread w ∨ new = .unread w) :
    compare old new = .notCompared old.why new.why ∧ (old.why = some w ∨ new.why = some w) := by
  rcases h with rfl | rfl <;> simp [compare, Declared.why]

end Flowtract.Schema
