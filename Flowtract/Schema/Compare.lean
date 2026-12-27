import Flowtract.Schema

/-!
# Flowtract.Schema.Compare — the difference of two declarations of input schemas

The schemas a project declares for its external input tables are premises of every verification.
The comparison of two sets of requirements shows how they differ **once, per table and per
column**. Which final table reads which input table is not known to the catalog (it is made
without the SQL), so every requirement that has a target is marked for a changed premise
(`Catalog.targetChanges`); the page says so.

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

/-- A declared schema is a premise of every verification that reads the table. A table that was
declared and is not declared the same now, or that could not be compared, is a changed premise; a
table that is only new is not.

意味: 宣言した入力スキーマの違いを、前提の変更として知らせるか。前からあった宣言が変わったか無くなったとき、または比べられなかったとき。新しいテーブルが加わっただけなら、知らせない。 -/
def Comparison.premiseChanged : Comparison → Bool
  | .notCompared .. => true
  | .compared ts => ts.any fun c => !c.old.isEmpty

/-- 意味: 前からあった宣言が変わったか無くなったテーブルの名前。比べられなかったときは空である。 -/
def Comparison.premiseTables : Comparison → List String
  | .notCompared .. => []
  | .compared ts => (ts.filter fun c => !c.old.isEmpty).map (·.table)

/-- 題名: 入力スキーマについて前提の変更と知らせないのは、どちらの宣言も読み取れ、前に宣言していたどのテーブルの宣言も今と同じときに限る

**列が REQUIRED になった、型が変わった、列やテーブルが無くなったといった違いは、必ず前提の変更として
知らせる。** 比べられなかったときも知らせる。

変数:
* `old` — 古い方の宣言。例: 以前に宣言したテーブルの一覧
* `new` — 新しい方の宣言。例: 列 `amount` を REQUIRED に変えた一覧
* `t` — 以前に宣言していたテーブル。例: `raw.orders` -/
theorem premiseChanged_iff (old new : Declared) :
    (compare old new).premiseChanged = false ↔
      old.why = none ∧ new.why = none ∧
        ∀ t ∈ old.list, old.list.filter (·.table == t.table) = new.list.filter (·.table == t.table) := by
  unfold compare
  split
  · rename_i h
    simp only [Comparison.premiseChanged, Bool.true_eq_false, false_iff]
    rintro ⟨h1, h2, _⟩
    simp [h1, h2] at h
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Option.not_isSome_iff_eq_none] at h
    simp only [Comparison.premiseChanged, List.any_eq_false, List.forall_mem_map, h.1, h.2,
      true_and]
    constructor
    · intro ha t ht
      apply Decidable.byContradiction
      intro hne
      have := ha _ ((deltaBy_iff _ _ _ _ _ _).2 ⟨rfl, rfl, hne⟩)
      have hm : t ∈ old.list.filter (·.table == t.table) := List.mem_filter.2 ⟨ht, by simp⟩
      simp at this
      exact absurd rfl (this t ht)
    · rintro ha ⟨k, a, b⟩ hd
      obtain ⟨rfl, rfl, hne⟩ := (deltaBy_iff _ _ _ _ _ _).1 hd
      cases hf : old.list.filter (·.table == k) with
      | nil => simp
      | cons t xs =>
        have : t ∈ old.list.filter (·.table == k) := by rw [hf]; simp
        simp only [List.mem_filter, beq_iff_eq] at this
        obtain ⟨ht, rfl⟩ := this
        exact absurd (ha t ht) hne

/-- 意味: 変わったテーブルの列の位置が、前と同じ列を指さなくなったか。前の列がすべて同じ位置に残っていれば、偽である。命題は列を位置で指すので、真なら、書き換えていない命題の指す列も変わりうる。 -/
def TableChange.positionsMoved (c : TableChange) : Bool :=
  !c.old.isEmpty && !c.new.isEmpty &&
    !((c.old.flatMap (·.columns)).map (·.name)).isPrefixOf ((c.new.flatMap (·.columns)).map (·.name))

end Flowtract.Schema
