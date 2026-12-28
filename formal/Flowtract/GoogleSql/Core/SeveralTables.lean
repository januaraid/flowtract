import Flowtract.GoogleSql.Core.Contract

/-!
# Flowtract.GoogleSql.Core.SeveralTables — the clauses of a contract about several tables

A table function with several tables gets their rows as one table (`Form.unite`). `Args.table` reads one of them back
(`Args.table_unite`), so that a clause can speak of "the query table" and "the base table".

**What the documentation says of VECTOR_SEARCH**, for a batch search: each result row has the selected columns of a row of the query
data (`query`), those of a row of the base table (`base`) and their distance; for a row of the query data there are as many result
rows as `top_k` says (10 without it); a negative `top_k` returns every row of the base table; the order of the
output is not guaranteed; the elements of the vectors must not be NULL and all vectors must have one dimension. With a vector index the
search is approximate: a nearer row of the base table can be missing. Not stated: what happens to a row whose vector
is NULL, whether fewer than `top_k` rows come back when an index is used, and which rows are returned at equal distances.
So `rowsPaired` and `atMostPerRow` have a ground in the documentation; "the nearest rows are returned" has one only for an exact
search (`use_brute_force`, or no index), and "exactly `top_k` rows" none that holds for every table.
-/

namespace Flowtract.GoogleSql.Core

/-- **The rows of one of the tables.** `widths`: the number of columns of every table that is handed over, in their order.

意味: 2 つ以上の表を受け取る表関数に渡された表のうち、`i` 番目（0 から）の表の行。`widths` は、渡す表のそれぞれの列の数。 -/
def Args.table (widths : List Nat) (i : Nat) (a : Args) : Table :=
  (a.rows.filter fun r => r.head? = some (Value.int i)).map fun r => (r.tail.drop (widths.take i).sum).take (widths.getD i 0)

private theorem heads : ∀ {tss : List (List SqlType)} {us : List Table} {i b : Nat}, ∀ r ∈ Form.unite i b tss us,
    ∃ n : Nat, i ≤ n ∧ r.head? = some (Value.int n)
  | [], us, _, _, r, hr => by cases us <;> cases hr
  | _ :: _, [], _, _, _, hr => by cases hr
  | ts :: tss, u :: us, i, b, r, hr => by
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
      exact ⟨i, Nat.le_refl i, rfl⟩
    · obtain ⟨n, hn, h2⟩ := heads r h
      exact ⟨n, by omega, h2⟩

theorem unite_table {j : Nat} : ∀ {tss : List (List SqlType)} {us : List Table} {i b : Nat} {t : Table},
    us.length = tss.length → (∀ (k : Nat) (u : Table) (ts : List SqlType), us[k]? = some u → tss[k]? = some ts → ∀ r ∈ u, r.length = ts.length) → us[j]? = some t →
    ((Form.unite i b tss us).filter fun r => r.head? = some (Value.int (i + j : Nat))).map
      (fun r => (r.tail.drop (b + ((tss.map (·.length)).take j).sum)).take ((tss.map (·.length)).getD j 0)) = t
  | _, [], _, _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | ts :: tss, u :: us, i, b, t, hl, hw, h => by
    have hw0 : ∀ r ∈ u, r.length = ts.length := hw 0 u ts rfl rfl
    rw [Form.unite, List.filter_append, List.map_append]
    cases j with
    | zero =>
      obtain rfl : u = t := by simpa using h
      have h2 : (Form.unite (i + 1) (b + ts.length) tss us).filter (fun r => r.head? = some (Value.int (i + 0 : Nat))) = [] := by
        refine List.filter_eq_nil_iff.2 fun r hr => ?_
        obtain ⟨n, hn, h3⟩ := heads r hr
        rw [h3]
        simp only [Value.int, Option.some.injEq, Datum.int.injEq, decide_eq_true_eq]; omega
      rw [h2, List.map_nil, List.append_nil, List.filter_map, List.map_map, List.filter_eq_self.2 (by simp [Value.int])]
      refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
      have e := hw0 r hr
      show (((List.replicate b none ++ (r ++ List.replicate tss.flatten.length none))).drop (b + 0)).take ts.length = r
      rw [Nat.add_zero, List.drop_left' (by simp), ← e, List.take_left]
    | succ j =>
      have h1 : (u.map (fun r => some (.int i) :: (List.replicate b none ++ (r ++ List.replicate tss.flatten.length none)))).filter
          (fun r => r.head? = some (Value.int (i + (j + 1) : Nat))) = [] := by
        refine List.filter_eq_nil_iff.2 fun r hr => ?_
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
        simp only [List.head?_cons, Value.int, Option.some.injEq, Datum.int.injEq, decide_eq_true_eq]; omega
      rw [h1, List.map_nil, List.nil_append]
      have ih := unite_table (j := j) (tss := tss) (us := us) (i := i + 1) (b := b + ts.length) (t := t)
        (by simpa using hl) (fun k u' ts' h5 h6 => hw (k + 1) u' ts' h5 h6) (by simpa using h)
      have e1 : i + 1 + j = i + (j + 1) := by omega
      rw [e1] at ih
      simpa [Nat.add_assoc] using ih

/-- 題名: 2 つ以上の表を受け取る表関数の引数からは、どの順序で渡されても、それぞれの表の行が過不足なく読み出せる

変数:
* `tss` — 表ごとの列の型
* `us` — 渡す表
* `t` — 読み出す表
* `j` — その番号
* `a` — 外部の処理が受け取る引数 -/
theorem Args.table_unite {tss : List (List SqlType)} {us : List Table} {t : Table} {j : Nat} {a : Args}
    (hl : us.length = tss.length) (hw : ∀ (k : Nat) (u : Table) (ts : List SqlType), us[k]? = some u → tss[k]? = some ts → ∀ r ∈ u, r.length = ts.length)
    (ha : a.rows.Perm (Form.unite 0 0 tss us)) (h : us[j]? = some t) : (a.table (tss.map (·.length)) j).Perm t := by
  refine ((ha.filter _).map _).trans (.of_eq ?_)
  simpa using unite_table (i := 0) (b := 0) hl hw h

/-- **Under `same`, two calls count as equal only if every table handed over has the same rows.** The arguments of outside processing stand in a table of their own with one row
(`Tree.call_hands`), so the calls count as equal only if the arguments are equal too, also when a table that is read has no row.

題名: 同じ引数に同じ結果を返すという約束が 2 つの呼び出しを同じとみなすのは、渡した表のどれもが、順序を除いて同じ行を持つときだけである

述べていないこと: 結果を決める列を選んだ約束（`Same.columns`）。選ばなかった列が結果を変えないことは、外部で確認する前提に入る。

変数:
* `c` — 契約
* `k` — 同じ引数に同じ結果を返すという約束
* `is` — 表ごとの列の型
* `o` — 結果の列
* `a`、`b` — 2 つの呼び出しの引数
* `us`、`vs` — それぞれの呼び出しに渡した表
* `t`、`u` — その同じ番号の表
* `j` — その番号 -/
theorem alike_tables {c : Contract} {k : Same} {is : List (List SqlType)} {o : List (String × SqlType)} {a b : Args} {us vs : List Table} (hf : c.form = .tables is o) (hk : k.columns = none)
    (hu : us.length = is.length) (hv : vs.length = is.length)
    (hw : ∀ (j : Nat) (t : Table) (ts : List SqlType), us[j]? = some t → is[j]? = some ts → ∀ r ∈ t, r.length = ts.length)
    (hw' : ∀ (j : Nat) (t : Table) (ts : List SqlType), vs[j]? = some t → is[j]? = some ts → ∀ r ∈ t, r.length = ts.length)
    (ha : a.rows.Perm (Form.unite 0 0 is us)) (hb : b.rows.Perm (Form.unite 0 0 is vs)) (h : c.Alike k a b) {j : Nat} {t u : Table}
    (ht : us[j]? = some t) (hu' : vs[j]? = some u) : t.Perm u := by
  have hr : a.rows.Perm b.rows := by
    have h := h.2
    have e : k.key = id := funext fun r => by simp [Same.key, hk]
    rw [hf, e] at h
    simpa [Form.ordered] using h
  exact ((Args.table_unite hu hw ha ht).symm.trans ((hr.filter _).map _)).trans (Args.table_unite hv hw' hb hu')

/-- 題名: 引数だけの 1 行の表を渡す 2 つの呼び出しを、約束が同じとみなすのは、引数の値がすべて同じときだけである

変数:
* `c` — 契約
* `k` — 同じ引数に同じ結果を返すという約束
* `is` — 表ごとの列の型
* `o` — 結果の列
* `a`、`b` — 2 つの呼び出しの引数
* `us`、`vs` — それぞれの呼び出しに渡した表
* `r`、`r'` — それぞれの引数の値の行
* `j` — 引数の表の番号 -/
theorem alike_arguments {c : Contract} {k : Same} {is : List (List SqlType)} {o : List (String × SqlType)} {a b : Args} {us vs : List Table} (hf : c.form = .tables is o) (hk : k.columns = none)
    (hu : us.length = is.length) (hv : vs.length = is.length)
    (hw : ∀ (j : Nat) (t : Table) (ts : List SqlType), us[j]? = some t → is[j]? = some ts → ∀ r ∈ t, r.length = ts.length)
    (hw' : ∀ (j : Nat) (t : Table) (ts : List SqlType), vs[j]? = some t → is[j]? = some ts → ∀ r ∈ t, r.length = ts.length)
    (ha : a.rows.Perm (Form.unite 0 0 is us)) (hb : b.rows.Perm (Form.unite 0 0 is vs)) (h : c.Alike k a b) {j : Nat} {r r' : Row}
    (ht : us[j]? = some [r]) (hu' : vs[j]? = some [r']) : r = r' := by
  simpa using alike_tables hf hk hu hv hw hw' ha hb h ht hu'

namespace Clause

/-- 意味: 結果のどの行も、`q` 番目の表の行 1 つの全体を最初の列に、`b` 番目の表の行 1 つの全体を次の列に、STRUCT として持つ。`widths` は、渡す表の
それぞれの列の数。VECTOR_SEARCH では、検索の表は 1 番目、探される表は 0 番目。 -/
def rowsPaired (widths : List Nat) (q b : Nat) : Args → Table → Prop := fun a t =>
  ∀ r ∈ t, ∃ x ∈ a.table widths q, ∃ y ∈ a.table widths b, r[0]? = some (some (.struct x)) ∧ r[1]? = some (some (.struct y))

/-- 意味: `q` 番目の表の 1 行に対する結果の行は、多くても `k` 行。同じ内容の行が表に `n` 行あれば、合わせて `n * k` 行まで。 -/
def atMostPerRow (widths : List Nat) (q k : Nat) : Args → Table → Prop := fun a t =>
  ∀ x ∈ a.table widths q, t.countP (fun r => r[0]? = some (some (.struct x))) ≤ (a.table widths q).count x * k

/-- 意味: 2 つの条項の両方。 -/
def both (p p' : Args → Table → Prop) : Args → Table → Prop := fun a t => p a t ∧ p' a t

end Clause

end Flowtract.GoogleSql.Core
