import Flowtract.GoogleSql.Tree.Script.Both

/-!
# Flowtract.GoogleSql.Tree.Script.OnlyTrue — every statement reads only tables

`Command.only_true`: a condition that every name meets is met by the names a statement reads.
-/

namespace Flowtract.GoogleSql.Tree

mutual
theorem Expr.only_true : ∀ a : Expr, Expr.only (fun _ => true) a = true
  | .lit .. | .col .. => by simp only [Expr.only]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.only, Expr.onlys_true as]
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.only, Expr.only_true a]
  | .withExpr _ vs a b => by simp only [Expr.only, Expr.columnsOnly_true vs, Expr.only_true a, Expr.only_true b, Bool.and_self]
  | .subquery _ _ _ none s => by simp only [Expr.only, Scan.only_true s]
  | .subquery _ _ _ (some a) s => by simp only [Expr.only, Expr.only_true a, Scan.only_true s, Bool.and_self]
theorem Expr.onlys_true : ∀ a : List Expr, Expr.onlys (fun _ => true) a = true
  | [] => by simp only [Expr.onlys]
  | a :: as => by simp only [Expr.onlys, Expr.only_true a, Expr.onlys_true as, Bool.and_self]
theorem Agg.only_true : ∀ a : Agg, Agg.only (fun _ => true) a = true
  | .mk _ _ as _ _ _ _ _ => by simp only [Agg.only, Expr.onlys_true as]
theorem Agg.onlys_true : ∀ a : List Agg, Agg.onlys (fun _ => true) a = true
  | [] => by simp only [Agg.onlys]
  | a :: as => by simp only [Agg.onlys, Agg.only_true a, Agg.onlys_true as, Bool.and_self]
theorem Win.only_true : ∀ a : Win, Win.only (fun _ => true) a = true
  | .mk _ _ as _ _ _ => by simp only [Win.only, Expr.onlys_true as]
theorem WinGroup.only_true : ∀ a : WinGroup, WinGroup.only (fun _ => true) a = true
  | .mk _ _ fs => by simp only [WinGroup.only, WinGroup.winsOnly_true fs]
theorem WinGroup.winsOnly_true : ∀ a : List (Col × Win), WinGroup.winsOnly (fun _ => true) a = true
  | [] => by simp only [WinGroup.winsOnly]
  | (_, w) :: ws => by simp only [WinGroup.winsOnly, Win.only_true w, WinGroup.winsOnly_true ws, Bool.and_self]
theorem WinGroup.onlys_true : ∀ a : List WinGroup, WinGroup.onlys (fun _ => true) a = true
  | [] => by simp only [WinGroup.onlys]
  | g :: gs => by simp only [WinGroup.onlys, WinGroup.only_true g, WinGroup.onlys_true gs, Bool.and_self]
theorem TvfArg.onlys_true : ∀ a : List TvfArg, TvfArg.onlys (fun _ => true) a = true
  | [] => by simp only [TvfArg.onlys]
  | .scalar a :: as => by simp only [TvfArg.onlys, Expr.only_true a, TvfArg.onlys_true as, Bool.and_self]
  | .relation a _ :: as => by simp only [TvfArg.onlys, Scan.only_true a, TvfArg.onlys_true as, Bool.and_self]
  | .model .. :: as => by simp only [TvfArg.onlys, TvfArg.onlys_true as]
theorem Scan.only_true : ∀ a : Scan, Scan.only (fun _ => true) a = true
  | .singleRow _ | .withRef .. | .recursiveRef _ | .table .. => by simp only [Scan.only]
  | .recursive _ b st => by simp only [Scan.only, Scan.sidesOnly_true b, Scan.sidesOnly_true st, Bool.and_self]
  | .filter _ i a => by simp only [Scan.only, Scan.only_true i, Expr.only_true a, Bool.and_self]
  | .project _ cs i => by simp only [Scan.only, Expr.columnsOnly_true cs, Scan.only_true i, Bool.and_self]
  | .join _ _ l r none _ => by simp only [Scan.only, Scan.only_true l, Scan.only_true r, Bool.and_self]
  | .join _ _ l r (some a) _ => by simp only [Scan.only, Scan.only_true l, Scan.only_true r, Expr.only_true a, Bool.and_self]
  | .aggregate _ i ks as => by simp only [Scan.only, Scan.only_true i, Expr.columnsOnly_true ks, Agg.columnsOnly_true as, Bool.and_self]
  | .grouping _ i ks as _ _ b => by simp only [Scan.only, Scan.only_true i, Expr.columnsOnly_true ks, Agg.columnsOnly_true as, Scan.only_true b, Bool.and_self]
  | .keyed _ s b => by simp only [Scan.only, Scan.only_true s, Scan.only_true b, Bool.and_self]
  | .analytic _ i gs => by simp only [Scan.only, Scan.only_true i, WinGroup.onlys_true gs, Bool.and_self]
  | .setOp _ _ is => by simp only [Scan.only, Scan.sidesOnly_true is]
  | .array _ none as _ _ none _ => by simp only [Scan.only, Expr.onlys_true as]
  | .array _ none as _ _ (some a) _ => by simp only [Scan.only, Expr.onlys_true as, Expr.only_true a, Bool.and_self]
  | .array _ (some i) as _ _ none _ => by simp only [Scan.only, Scan.only_true i, Expr.onlys_true as, Bool.and_self]
  | .array _ (some i) as _ _ (some a) _ => by simp only [Scan.only, Scan.only_true i, Expr.onlys_true as, Expr.only_true a, Bool.and_self]
  | .withs _ es q => by simp only [Scan.only, Scan.entriesOnly_true es, Scan.only_true q, Bool.and_self]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.only, TvfArg.onlys_true as]
  | .orderBy _ i _ | .limit _ i _ _ => by simp only [Scan.only, Scan.only_true i]
  | .pivot _ i ks as t vs _ => by simp only [Scan.only, Scan.only_true i, Expr.columnsOnly_true ks, Agg.onlys_true as, Expr.only_true t, Expr.onlys_true vs, Bool.and_self]
  | .unpivot _ i _ _ ls _ ps _ => by simp only [Scan.only, Scan.only_true i, Expr.onlys_true ls, Expr.columnsOnly_true ps, Bool.and_self]
  | .sample _ i _ z _ => by simp only [Scan.only, Scan.only_true i, Expr.only_true z, Bool.and_self]
theorem Expr.columnsOnly_true : ∀ a : List (Col × Expr), Expr.columnsOnly (fun _ => true) a = true
  | [] => by simp only [Expr.columnsOnly]
  | (_, a) :: as => by simp only [Expr.columnsOnly, Expr.only_true a, Expr.columnsOnly_true as, Bool.and_self]
theorem Agg.columnsOnly_true : ∀ a : List (Col × Agg), Agg.columnsOnly (fun _ => true) a = true
  | [] => by simp only [Agg.columnsOnly]
  | (_, a) :: as => by simp only [Agg.columnsOnly, Agg.only_true a, Agg.columnsOnly_true as, Bool.and_self]
theorem Scan.sidesOnly_true : ∀ a : List (Scan × List Col), Scan.sidesOnly (fun _ => true) a = true
  | [] => by simp only [Scan.sidesOnly]
  | (a, _) :: as => by simp only [Scan.sidesOnly, Scan.only_true a, Scan.sidesOnly_true as, Bool.and_self]
theorem Scan.entriesOnly_true : ∀ a : List (String × Scan), Scan.entriesOnly (fun _ => true) a = true
  | [] => by simp only [Scan.entriesOnly]
  | (_, a) :: as => by simp only [Scan.entriesOnly, Scan.only_true a, Scan.entriesOnly_true as, Bool.and_self]
end

/-- 題名: どの名前も満たす条件は、文の読むどの名前も満たす -/
theorem Command.only_true (c : Command) : c.only (fun _ => true) = true := by
  have dml : ∀ d : Dml, d.only (fun _ => true) = true := fun d => by
    cases d with
    | insert src => cases src <;> simp [Dml.only, Scan.only_true, Expr.onlys_true]
    | update c sets =>
      simp only [Dml.only, Expr.only_true, Bool.true_and, List.all_eq_true]
      intro e _; cases e <;> simp [Expr.only_true]
    | delete c => exact Expr.only_true c
    | truncate => rfl
    | merge s on cs => simp [Dml.only, Scan.only_true, Expr.only_true, Expr.onlys_true]
  induction c with
  | dml t d => simp only [Command.only, dml, Bool.and_self]
  | gated f c ih => simp [Command.only, ih]
  | create | set | assert | query => simp only [Command.only, Scan.only_true]
  | empty | drop => rfl

end Flowtract.GoogleSql.Tree
