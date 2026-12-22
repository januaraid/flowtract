import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Examples — cases in which the meaning of the tree can be looked at

Small hand-written trees whose outcome the documentation states. They show that the rules concerned
have an outcome at all, and which one; they are no proof that the rules are the right ones.
-/

namespace Flowtract.GoogleSql.Tree.Examples

open Core (Value)

variable (M : Meaning)

private def c (i : Nat) (t : String) : Col := ⟨i, "t", "c", .simple t⟩
private def hd (cs : List Col) : Head := ⟨cs, false, false⟩

/-- A stored row of columns that all have values. -/
private def st (vs : List Value) : Stored := (vs[·]?)

/-- Two tables with one column: `a` = (10), (20); `b` = (FALSE), (NULL). -/
private def tables : Tables := .stored fun
  | "a" => some [st [Value.int 10], st [Value.int 20]]
  | "b" => some [st [Value.bool false], st [none]]
  | "e" => some []
  | _ => none

private def a := Scan.table (hd [c 1 "INT64"]) "a" "" [0]
private def b := Scan.table (hd [c 2 "BOOL"]) "b" "" [0]
private def e := Scan.table (hd [c 3 "INT64"]) "e" "" [0]

private theorem ev_a : Scan.Ev M (.mk tables []) .empty a
    (.ok [Asn.of [1] [Value.int 10], Asn.of [1] [Value.int 20]]) :=
  .table (t := [st [Value.int 10], st [Value.int 20]]) (rows := [[Value.int 10], [Value.int 20]]) ⟨_, rfl, rfl⟩ rfl (.refl _)

private theorem ev_b : Scan.Ev M (.mk tables []) .empty b
    (.ok [Asn.of [2] [Value.bool false], Asn.of [2] [none]]) :=
  .table (t := [st [Value.bool false], st [none]]) (rows := [[Value.bool false], [none]]) ⟨_, rfl, rfl⟩ rfl (.refl _)

/-- 題名: WHERE は、条件が FALSE の行も NULL の行も落とす

`SELECT … FROM b WHERE c`: a row on which the condition is FALSE or NULL is dropped.

**WHERE は、条件が FALSE の行も NULL の行も落とす。** -/
theorem where_drops_false_and_null :
    Scan.Ev M (.mk tables []) .empty (.filter (hd [c 2 "BOOL"]) b (.col (c 2 "BOOL") false)) (.ok []) :=
  .filter (ev_b M) (.no (v := Value.bool false) (.col rfl) (by decide)
    (.no (v := none) (.col rfl) (by decide) .nil)) (List.Perm.refl _)

/-- 題名: LEFT JOIN は、相手の無い左の行を、右の列を NULL にして 1 回だけ残す

`a LEFT JOIN b ON b.c`: no pair satisfies the condition, so both left rows are kept, each once,
with NULL in the column of `b`.

**LEFT JOIN は、相手の無い左の行を、右の列を NULL にして 1 回だけ残す。** -/
theorem left_join_keeps_rows :
    ∃ l, Scan.Ev M (.mk tables []) .empty
        (.join (hd [c 1 "INT64", c 2 "BOOL"]) "LEFT" a b (some (.col (c 2 "BOOL") false)) false) (.ok l) ∧
      l.mapM (Asn.vals · [1, 2]) = some [[Value.int 10, none], [Value.int 20, none]] := by
  have each (r : Asn) : OnEach.Ev M (.mk tables []) .empty (some (.col (c 2 "BOOL") false)) r
      [Asn.of [2] [Value.bool false], Asn.of [2] [none]] (.ok [false, false]) :=
    .cons (v := Value.bool false) (.col rfl) (.cons (v := none) (.col rfl) .nil)
  exact ⟨_, .join (by decide) (ev_a M) (ev_b M) (.cons (each _) (.cons (each _) .nil)) (List.Perm.refl _), rfl⟩

/-- 題名: グループ化のキーが無い集約は、入力が空でも 1 行を返す

`SELECT COUNT(*) FROM e` over an empty table: one row; `GROUP BY` over it: none.

**グループ化のキーが無い集約は、入力が空でも 1 行を返す。** -/
theorem aggregate_of_nothing (f : Fn) (t : Ty) (v : Value) (h : M.agg f t [] (.ok v)) :
    ∃ l, Scan.Ev M (.mk tables []) .empty
        (.aggregate (hd [c 4 "INT64"]) e [] [(c 4 "INT64", .mk f t [] false "" [] none)]) (.ok l) ∧
      l.mapM (Asn.vals · [4]) = some [[v]] :=
  ⟨_, .aggregate (kv := []) (ks := [[]]) (.table (t := []) (rows := []) ⟨_, rfl, rfl⟩ rfl (.refl _)) .nil rfl
    (.cons (.cons (.mk (rows' := []) (vs := []) (used := []) ⟨.refl _, .nil⟩ .nil ⟨[], rfl, rfl⟩ h) .nil) .nil)
    (List.Perm.refl _), rfl⟩

/-- 題名: グループ化のキーがある集約は、入力が空なら行を返さない

With a key there is no group, and no row. -/
theorem group_by_of_nothing :
    Scan.Ev M (.mk tables []) .empty
      (.aggregate (hd [c 4 "INT64"]) e [(c 4 "INT64", .col (c 3 "INT64") false)] []) (.ok []) :=
  .aggregate (kv := []) (ks := []) (g := []) (.table (t := []) (rows := []) ⟨_, rfl, rfl⟩ rfl (.refl _)) .nil
    ⟨.nil, by simp⟩ .nil (List.Perm.refl _)

end Flowtract.GoogleSql.Tree.Examples
