import Flowtract.Schema

/-!
# Flowtract.Reading.Columns — the names of columns in a reading

A row of the formal model is the list of its values, so a proposition speaks of "the value at
position 2". A person knows the column by its name. This file says when a position may be
shown by the name of its column, so that nothing is lost: the name leads back to the one
position it was made from, by the declared schema of the table alone.

* `modelNames t` — the names of the columns of the value model of a declared table, in order
  (the positions of a row: `Schema.Table.modelSchema`, `Schema.Table.kept`).
* `nameAt? names i` — the name shown for the position `i`: only if no other position has it.
* `posOf? names n` — the position a name stands for: only if exactly one has it.
* `columnsFor? decls table` — the names for a table, if every declaration of it known to the
  catalog gives the same ones.

Which table a row belongs to is decided from the rebuilt proposition by the generator
(`Generator/Reading/Columns.lean`), not here.
-/

namespace Flowtract.Reading

open Flowtract

/-- 意味: 宣言されたテーブルの、値のモデルの列の名前を、行の値の順に並べたもの。値のモデルに残らない列（いまは
INT64 と BOOL 以外）の名前は入らない。

例: 列が（`order_id` INT64、`ordered_at` TIMESTAMP、`amount_cents` INT64）なら、`order_id`、`amount_cents`。 -/
def modelNames (t : Schema.Table) : List String :=
  t.kept.map fun p => ((t.columns[p]?).map (·.name)).getD ""

/-- 意味: 名前が表す位置（0 始まり）。その名前の列がちょうど 1 つのときだけ答える。

例: 名前が（`order_id`、`amount_cents`）なら、`amount_cents` は 1。`price` には答えない。 -/
def posOf? (names : List String) (n : String) : Option Nat :=
  if names.count n = 1 then some (names.idxOf n) else none

/-- 意味: 位置の代わりに示す列の名前。その名前から同じ位置に戻れるときだけ答える。

例: 名前が（`order_id`、`amount_cents`）なら、位置 1 は `amount_cents`。位置 2 には答えない。 -/
def nameAt? (names : List String) (i : Nat) : Option String :=
  match names[i]? with
  | some n => if n.isEmpty || posOf? names n != some i then none else some n
  | none => none

/-- 意味: テーブルの列の名前。カタログが知っている宣言のうち、そのテーブルのものがどれも同じ名前の並びを与えるとき
だけ答える。宣言が無いか、食い違うときは答えない（位置のまま示す）。

例: 宣言が 1 つなら、その列の名前。2 つの宣言で列の順が違えば、答えない。 -/
def columnsFor? (decls : List Schema.Table) (table : String) : Option (List String) :=
  match decls.filter (·.table == table) with
  | [] => none
  | d :: ds => if ds.all fun e => modelNames e == modelNames d then some (modelNames d) else none

/-- 題名: 列の名前が位置を表すのは、その名前の列がその位置にあり、ほかに無いときだけである

**The position a name stands for has this name, and no other position has it.**

変数:
* `names` — 列の名前の並び。例: `order_id`、`customer_id`、`amount_cents`
* `n` — 列の名前。例: `amount_cents`
* `i` — その名前が表す位置。例: 2 -/
theorem posOf_unique {names : List String} {n : String} {i : Nat} (h : posOf? names n = some i) :
    names[i]? = some n ∧ ∀ j, names[j]? = some n → j = i := by
  unfold posOf? at h
  split at h
  next hc =>
    cases h
    have hm : n ∈ names := List.count_pos_iff.1 (by omega)
    have hl := List.idxOf_lt_length_of_mem hm
    have hg : names[names.idxOf n]? = some n := by
      rw [List.getElem?_eq_getElem hl]; simp [List.getElem_idxOf]
    refine ⟨hg, fun j hj => ?_⟩
    -- two positions with the name would make its count at least two
    obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.1 hj
    obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.1 hg
    have key : ∀ (l : List String) (a b : Nat) (ha : a < l.length) (hb : b < l.length),
        a < b → l[a] = n → l[b] = n → 2 ≤ l.count n := by
      intro l
      induction l with
      | nil => intro a _ ha; simp at ha
      | cons x xs ih =>
        intro a b ha hb hab h1 h2
        cases b with
        | zero => omega
        | succ b =>
          cases a with
          | zero =>
            simp only [List.getElem_cons_zero] at h1
            simp only [List.getElem_cons_succ] at h2
            subst h1
            have : 0 < xs.count x := List.count_pos_iff.2 (h2 ▸ List.getElem_mem _)
            simp only [List.count_cons_self]; omega
          | succ a =>
            simp only [List.getElem_cons_succ] at h1 h2
            have := ih a b (by simpa using ha) (by simpa using hb) (by omega) h1 h2
            exact Nat.le_trans this List.count_le_count_cons
    rcases Nat.lt_trichotomy j (names.idxOf n) with hlt | heq | hgt
    · have := key names _ _ hjl hil hlt hje hie; omega
    · exact heq
    · have := key names _ _ hil hjl hgt hie hje; omega
  next => cases h

/-- 題名: 位置の代わりに示した列の名前からは、元の位置に戻る

**A name shown for a position leads back to exactly this position.** Nothing is lost by
writing the name of a column instead of its position.

変数:
* `names` — 列の名前の並び。例: `order_id`、`customer_id`、`amount_cents`
* `i` — 命題に書かれた位置。例: 2
* `n` — その代わりに示した名前。例: `amount_cents` -/
theorem posOf_nameAt {names : List String} {i : Nat} {n : String} (h : nameAt? names i = some n) :
    posOf? names n = some i := by
  unfold nameAt? at h
  split at h
  · split at h
    · cases h
    next hc =>
      cases h
      simpa using (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 hc)).2
  · cases h

/-- 題名: 同じテーブルの違う位置は、違う列の名前で示される

**Two positions are never shown by the same name.**

変数:
* `names` — 列の名前の並び。例: `order_id`、`customer_id`、`amount_cents`
* `i`、`j` — 2 つの位置。例: 0 と 2
* `n` — どちらにも示された名前 -/
theorem nameAt_inj {names : List String} {i j : Nat} {n : String}
    (hi : nameAt? names i = some n) (hj : nameAt? names j = some n) : i = j := by
  have a := posOf_nameAt hi
  rw [posOf_nameAt hj] at a
  exact (Option.some.inj a).symm

/-- 題名: 示す列の名前は、行のその位置の値が属する、宣言された列の名前である

**The name shown for a position is the name of the declared column whose value stands there.**
The positions of a row are those of the kept columns (`Schema.Table.kept`), so the name is
taken from the declared column at `kept[i]`, not from the `i`-th declared column.

変数:
* `t` — テーブルの宣言。例: `raw.orders` の 6 列の宣言
* `i` — 行の位置。例: 3
* `n` — 示した名前。例: `is_cancelled` -/
theorem nameAt_declared {t : Schema.Table} {i : Nat} {n : String}
    (h : nameAt? (modelNames t) i = some n) :
    ∃ p c, t.kept[i]? = some p ∧ t.columns[p]? = some c ∧ c.name = n := by
  have hn := (posOf_unique (posOf_nameAt h)).1
  have hne : n ≠ "" := by
    unfold nameAt? at h
    rw [hn] at h
    intro e; subst e; simp at h
  simp only [modelNames, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨p, hp, hc⟩ := hn
  cases hcol : t.columns[p]? with
  | none => simp [hcol] at hc; exact absurd hc hne
  | some c => exact ⟨p, c, hp, hcol, by simpa [hcol] using hc⟩

/-- 題名: テーブルの列の名前を使うのは、そのテーブルの宣言があり、どの宣言も同じ名前の並びを与えるときだけである

**The names used for a table are those of every declaration of it.**

変数:
* `decls` — カタログが知っている宣言の一覧。例: 入力テーブルの宣言と、生成した対象テーブルの列
* `table` — テーブルの名前。例: `raw.orders`
* `names` — 使う名前の並び -/
theorem columnsFor_agree {decls : List Schema.Table} {table : String} {names : List String}
    (h : columnsFor? decls table = some names) :
    (∃ d ∈ decls, d.table = table) ∧ ∀ d ∈ decls, d.table = table → modelNames d = names := by
  unfold columnsFor? at h
  split at h
  · cases h
  next d ds hf =>
    split at h
    next hall =>
      cases h
      have mem : ∀ e, e ∈ d :: ds ↔ e ∈ decls ∧ e.table = table := fun e => by
        rw [← hf]; simp [List.mem_filter]
      refine ⟨⟨d, (mem d).1 (by simp)⟩, fun e he ht => ?_⟩
      rcases List.mem_cons.1 ((mem e).2 ⟨he, ht⟩) with rfl | hm
      · rfl
      · simpa using List.all_eq_true.1 hall e hm
    next => cases h

-- A declared table with a column the value model leaves out between two it keeps.
#guard
  let t : Schema.Table := { table := "d.raw.orders", columns := [{ name := "order_id", type := .int64 },
    { name := "ordered_at", type := .timestamp }, { name := "amount_cents", type := .int64 }] }
  modelNames t == ["order_id", "amount_cents"] && nameAt? (modelNames t) 1 == some "amount_cents" &&
    (nameAt? (modelNames t) 2).isNone && (nameAt? ["a", "a"] 0).isNone

end Flowtract.Reading
