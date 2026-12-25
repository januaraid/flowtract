import Flowtract.GoogleSql.Core.Merge.Forms

/-!
# Flowtract.GoogleSql.Core.Merge.Snapshot — the conditions of a dbt snapshot

A snapshot stages the rows that are new or changed and the open records to end, and then runs a MERGE on the identifier of a record. The
conditions are the same in every snapshot; only the columns differ. With the strategy `check`, `Snapshot.changed` compares one column:

* `Snapshot.isNew_iff`, `isNew_absent` — which rows are staged to be inserted;
* `Snapshot.isChanged_iff` — which open records are staged to be ended;
* `Snapshot.noEnd_eval` — a new record has no end;
* `Merge.part_sublist` — a key that is unique among some of the rows only, as that of the open records.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `=` が、値のある 2 つの値を、同じ値かどうかだけで比べる組であるか。どちらも NULL でなく、型が同じで、`Value.plain` の型のとき。 -/
def Value.alike : Value → Value → Bool
  | some (.int _), some (.int _) | some (.str _), some (.str _) | some (.date _), some (.date _) | some (.timestamp _), some (.timestamp _)
  | some (.numeric _), some (.numeric _) | some (.bignumeric _), some (.bignumeric _) | some (.bytes _), some (.bytes _)
  | some (.bool _), some (.bool _) | some (.time _), some (.time _) | some (.datetime _), some (.datetime _) => true
  | _, _ => false

/-- `=` of two such values is never NULL and never fails. -/
theorem equal_alike {u v : Value} (h : u.alike v = true) : equal [u, v] = .ok (some (.bool (decide (u = v)))) := by
  unfold Value.alike at h
  split at h <;> first | (cases h; done) | simp [equal, cmp, strict2, eqD, Bool.beq_eq_decide_eq]

/-- 題名: 同じ型の、値のある 2 つの列の `=` は、値が同じかどうかである -/
theorem eq_alike {env : Env} {out : Cells} {i j : Nat} {r : Row} {u v : Value} (hi : r[i]? = some u) (hj : r[j]? = some v)
    (h : u.alike v = true) : (Expr.call .eq [.col i, .col j]).eval env out r.full = .pure (some (.bool (decide (u = v)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil,
    Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, show Fn.app env .eq [u, v] = equal [u, v] from rfl, equal_alike h]
  rfl

namespace Snapshot

/-- 意味: 列 `i` と `j` の値が違うという、dbt の書く条件。NULL も、1 つの値として比べる。

`(i != j OR ((i IS NULL AND NOT (j IS NULL)) OR (NOT (i IS NULL) AND j IS NULL)))` -/
def changed (i j : Nat) : Expr :=
  .conn true [.call .not [.call .eq [.col i, .col j]],
    .conn true [.conn false [.call .isNull [.col i], .call .not [.call .isNull [.col j]]],
      .conn false [.call .not [.call .isNull [.col i]], .call .isNull [.col j]]]]

variable {env : Env} {out : Cells} {r : Row} {a b c : Value} {i j k l u : Nat}

/-- 題名: 変わったかどうかの条件は失敗せず、値が違うときにだけ TRUE になる

Of two NULLs it is NULL, which keeps no row either. -/
theorem changed_eval (hi : r[i]? = some a) (hj : r[j]? = some b) (h : (a.isSome && b.isSome) = true → a.alike b = true) :
    ∃ v : Value, (changed i j).eval env out r.full = .pure v ∧ v.isBoolish = true ∧ (v.isTrue = true ↔ a ≠ b) := by
  have ei := cellAt_full hi
  have ej := cellAt_full hj
  rcases a with _ | a <;> rcases b with _ | b
  · exact ⟨none, by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; rfl, rfl, by simp [Value.isTrue]⟩
  · exact ⟨some (.bool true), by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; rfl, rfl, by simp [Value.isTrue]⟩
  · exact ⟨some (.bool true), by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; cases a <;> rfl, rfl, by simp [Value.isTrue]⟩
  · have k := eq_alike (env := env) (out := out) hi hj (h rfl)
    refine ⟨some (.bool (decide (some a ≠ some b))), ?_, rfl, by by_cases g : some a = some b <;> simp [g, Value.isTrue]⟩
    simp only [Expr.eval, Expr.evalList, ei, ej] at k
    simp only [changed, Expr.eval, Expr.evalList, ei, ej, k]
    by_cases g : some a = some b <;> simp only [g, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false] <;> rfl

/-- 意味: 記録に入れる行を選ぶ条件。列 `k` に開いた記録の鍵が無いか、列 `i` と `j` の値が違う。 -/
def isNew (k i j : Nat) : Expr :=
  .conn false [.conn true [.call .isNull [.col k], .conn false [.call .not [.call .isNull [.col k]], changed i j]]]

/-- 題名: 開いた記録の無い行は、いつも、新しく入れる行に選ばれる -/
theorem isNew_absent (hk : r[k]? = some none) (hi : r[i]? = some a) (hj : r[j]? = some b)
    (h : (a.isSome && b.isSome) = true → a.alike b = true) : ((isNew k i j).eval env out r.full).val.isTrue = true := by
  obtain ⟨v, e, hv, -⟩ := changed_eval (env := env) (out := out) hi hj h
  simp only [isNew, Expr.eval, Expr.evalList, cellAt_full hk, e]
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | rfl | cases hv

/-- 題名: 開いた記録のある行は、値が違うときにだけ、新しく入れる行に選ばれる -/
theorem isNew_iff (hk : r[k]? = some c) (hc : c ≠ none) (hi : r[i]? = some a) (hj : r[j]? = some b)
    (h : (a.isSome && b.isSome) = true → a.alike b = true) : ((isNew k i j).eval env out r.full).val.isTrue = true ↔ a ≠ b := by
  obtain ⟨v, e, hv, t⟩ := changed_eval (env := env) (out := out) hi hj h
  rw [← t]
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hc
  simp only [isNew, Expr.eval, Expr.evalList, cellAt_full hk, e]
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | (cases hv; done) | (constructor <;> intro x <;> first | rfl | cases x)

/-- 意味: 開いた記録と、変わった行とを結ぶ条件。鍵の列 `k` と `l` が等しく、列 `i` と `j` の値が違う。 -/
def isChanged (k l i j : Nat) : Expr := .conn false [.call .eq [.col k, .col l], changed i j]

/-- 題名: 開いた記録と行とは、鍵が同じで値が違うときにだけ結ばれる -/
theorem isChanged_iff {d : Value} (hk : r[k]? = some c) (hl : r[l]? = some d) (hc : c.alike d = true) (hi : r[i]? = some a)
    (hj : r[j]? = some b) (h : (a.isSome && b.isSome) = true → a.alike b = true) :
    ((isChanged k l i j).eval env out r.full).val.isTrue = true ↔ c = d ∧ a ≠ b := by
  obtain ⟨v, e, hv, t⟩ := changed_eval (env := env) (out := out) hi hj h
  rw [← t]
  have q := eq_alike (env := env) (out := out) hk hl hc
  rw [isChanged, Expr.eval]
  simp only [Expr.evalList, e, q]
  by_cases g : c = d <;> simp only [g, decide_true, decide_false] <;>
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | (cases hv; done) | (constructor <;> intro x <;>
    first | exact ⟨trivial, rfl⟩ | rfl | (cases x; done) | exact absurd x.2 (by decide) | exact x.1.elim)

/-- 意味: まだ終わっていない記録の `dbt_valid_to`。dbt は `NULLIF(t, t)` と書く。`u` は時刻の列。 -/
def noEnd (u : Nat) : Expr := .ifNull (.ite (.call .eq [.col u, .col u]) (.lit .timestamp none) (.col u)) (.lit .timestamp none)

/-- 題名: 新しい記録の終わりは、いつも NULL である -/
theorem noEnd_eval (h : r[u]? = some a) (ha : a.alike a = true) : (noEnd u).eval env out r.full = .pure none := by
  have q := eq_alike (env := env) (out := out) h h ha
  have e : ∀ x y z : Expr, (Expr.ite x y z).eval env out r.full = EDen.ite (x.eval env out r.full) (y.eval env out r.full) (z.eval env out r.full) :=
    fun _ _ _ => by rw [Expr.eval]
  rw [noEnd, Expr.eval, e, q, decide_eq_true rfl]
  simp only [Expr.eval, cellAt_full h]
  rfl

end Snapshot

/-- 題名: 行ごとに作った行のうち `p` を満たすものの鍵は、元の行のうち `g` を満たすものの鍵からなる

For a key that is unique only among some rows — the open records of a history, say. Together with `List.Sublist.nodup` it says that the key stays unique.

変数:
* `f` — 元の行 1 つから作る行。MERGE なら `Rules.fate` や `Rules.born` -/
theorem Merge.part_sublist {β : Type} {f : Row → List Row} {p g : Row → Bool} {k k' : Row → β} : ∀ {l : List Row},
    (∀ a ∈ l, (((f a).filter p).map k).Sublist (if g a then [k' a] else [])) → (((l.flatMap f).filter p).map k).Sublist ((l.filter g).map k')
  | [], _ => .slnil
  | a :: l, h => by
    have ih := part_sublist fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := h a List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.filter_cons]
    split <;> rename_i hg <;> simp only [hg, ↓reduceIte, Bool.false_eq_true] at h1 <;> exact h1.append ih

end Flowtract.GoogleSql.Core
