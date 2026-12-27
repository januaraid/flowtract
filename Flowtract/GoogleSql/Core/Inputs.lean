import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Inputs — an external table function with two input tables

`Rel.table` hands one table to an external function. Two tables are handed over as one: the
rows of both, a first column that says from which input a row comes, and NULL in the columns of
the other input (`Rel.both`). Nothing is lost and nothing is added: the function sees exactly
the rows of both inputs (`Rel.both_rows`), and `Args.first` and `Args.second` read them back, for
the clauses of a contract. So this needs no operator of its own, and everything proved about
`Rel.table` holds: a contract, its risks, a permitted failure, the early calls.

A third input is a pair with a pair. A function without an input table reads
`Rel.values [] []`.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 2 つの入力をまとめた表の列の型。先頭の列は、行がどちらの入力から来たか（0 か 1）。 -/
def bothTypes (ts us : List SqlType) : List SqlType := .int64 :: ts ++ us

/-- 意味: 2 つの入力テーブルを読む外部の表関数の、契約の形。 -/
def Form.table2 (first second : List SqlType) (out : List (String × SqlType)) : Form := .table (bothTypes first second) out

def nullsOf (ts : List SqlType) : List Expr := ts.map fun t => .lit t none

/-- 意味: 2 つの問い合わせの行を 1 つの表にまとめる問い合わせ。`ts` と `us` は、それぞれの列の型。 -/
def Rel.both (ts us : List SqlType) (l r : Rel) : Rel :=
  .union (.project (.lit .int64 (Value.int 0) :: (List.range ts.length).map .col ++ nullsOf us) l)
    (.project (.lit .int64 (Value.int 1) :: nullsOf ts ++ (List.range us.length).map .col) r)

/-- The rows of the first input among the argument rows. `n`: its number of columns. -/
def Args.first (n : Nat) (a : Args) : Table :=
  (a.rows.filter fun r => r.head? = some (Value.int 0)).map fun r => r.tail.take n
/-- The rows of the second input. `n`: the number of columns of the first. -/
def Args.second (n : Nat) (a : Args) : Table :=
  (a.rows.filter fun r => r.head? = some (Value.int 1)).map fun r => r.tail.drop n

section
variable {env : Env} {o : Cells}

theorem rowOf_cols {r : Row} : ∀ {n : Nat}, r.length = n →
    rowOf (exprsOf env o ((List.range n).map .col)) r = r := by
  intro n h
  subst h
  refine List.ext_getElem (by simp [rowOf, exprsOf]) fun i h1 h2 => ?_
  simp [rowOf, exprsOf, Expr.eval, cellAt, Row.full, h2, EDen.pure]

theorem rowOf_nulls {r : Row} : ∀ ts : List SqlType, rowOf (exprsOf env o (nullsOf ts)) r = nulls ts.length
  | [] => rfl
  | _ :: ts => by
    have := rowOf_nulls (r := r) ts
    simp only [rowOf, exprsOf, nullsOf, List.map_cons, nulls, List.length_cons, List.replicate_succ] at this ⊢
    rw [this]; rfl

theorem rowOf_append {es fs : List Expr} {r : Row} :
    rowOf (exprsOf env o (es ++ fs)) r = rowOf (exprsOf env o es) r ++ rowOf (exprsOf env o fs) r := by
  simp [rowOf, exprsOf]

end

/-- **The function sees exactly the rows of both inputs**, in whatever order it reads them.

**2 つの入力をまとめた表からは、どの順序で読んでも、それぞれの入力の行が過不足なく読み出せる。** -/
theorem Rel.both_rows {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {os ts us : List SqlType}
    {l r : Rel} (hw : w.Conforms D.contracts) (hdb : D.Fits db) (hl : l.type? D os = some ts) (hr : r.type? D os = some us)
    (ho : o.Typed os) (h : ((Rel.both ts us l r).den w db ch s o.full).errs = []) {a : Args}
    (ha : a.rows.Perm ((Rel.both ts us l r).den w db ch s o.full).rows) :
    (a.first ts.length).Perm (l.den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).rows ∧
      (a.second ts.length).Perm (r.den w db ((ch.kid 1).kid 0) ((s.at 1).at 0) o.full).rows := by
  have ho' : CellsTyped o.full os := cellsTyped_full.2 ho
  simp only [Rel.both, Rel.den, Den.union, List.append_eq_nil_iff] at h
  obtain ⟨-, h1⟩ := Rel.project_rows (w := w) (db := db) (ch := ch.kid 0) (s := s.at 0) h.1
  obtain ⟨-, h2⟩ := Rel.project_rows (w := w) (db := db) (ch := ch.kid 1) (s := s.at 1) h.2
  have t1 := (l.den_typed hw hdb hl ((ch.kid 0).kid 0) ((s.at 0).at 0) ho').rows
  have t2 := (r.den_typed hw hdb hr ((ch.kid 1).kid 0) ((s.at 1).at 0) ho').rows
  have e : ((Rel.both ts us l r).den w db ch s o.full).rows =
      (l.den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).rows.map (fun x => Value.int 0 :: x ++ nulls us.length) ++
      (r.den w db ((ch.kid 1).kid 0) ((s.at 1).at 0) o.full).rows.map (fun x => Value.int 1 :: nulls ts.length ++ x) := by
    refine congr (congrArg _ (h1.trans (List.map_congr_left fun x hx => ?_))) (h2.trans (List.map_congr_left fun x hx => ?_))
    · rw [← List.singleton_append, List.append_assoc, rowOf_append, rowOf_append, rowOf_cols (t1 x hx).length, rowOf_nulls]; rfl
    · rw [← List.singleton_append, List.append_assoc, rowOf_append, rowOf_append, rowOf_cols (t2 x hx).length, rowOf_nulls]; rfl
  rw [e] at ha
  have h01 : (some (Value.int 0) = some (Value.int 1)) = False := by simp [Value.int]
  have h10 : (some (Value.int 1) = some (Value.int 0)) = False := by simp [Value.int]
  constructor
  · refine ((ha.filter _).map _).trans (.of_eq ?_)
    simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
    rw [List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp [h10]), List.map_nil, List.append_nil]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    simp [← (t1 x hx).length]
  · refine ((ha.filter _).map _).trans (.of_eq ?_)
    simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
    rw [List.filter_eq_nil_iff.2 (by simp [h01]), List.filter_eq_self.2 (by simp), List.map_nil, List.nil_append]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    simp [nulls]

/-- The rows of an external table function, when no error is possible: its answer. -/
theorem Rel.table_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {f : Callee} {consts : Row} {q : Rel}
    (h : ((Rel.table f consts q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      w.ext ((s.at 1).at 0) f ⟨consts, (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) o.full).rows⟩ =
        .ok ((Rel.table f consts q).den w db ch s o.full).rows := by
  simp only [Rel.den, Den.table, List.append_eq_nil_iff] at h ⊢
  refine ⟨h.1.1, ?_⟩
  have hok := q.den_good w db (ch.kid 0) (s.at 0) o h.1.1
  have h2 := h.1.2
  simp only [hok, ↓reduceIte, tableRun, extRun] at h2 ⊢
  cases hu : w.ext ((s.at 1).at 0) f ⟨consts, (ch.here.order 0).run (q.den w db (ch.kid 0) (s.at 0) o.full).rows⟩ with
  | ok t => rfl
  | error e => rw [hu] at h2; cases h2

end Flowtract.GoogleSql.Core
