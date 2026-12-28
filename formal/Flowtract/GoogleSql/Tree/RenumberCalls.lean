import Flowtract.GoogleSql.Tree.Calls
import Flowtract.GoogleSql.Tree.Renumber

/-!
# Flowtract.GoogleSql.Tree.RenumberCalls — new column numbers leave the functions called

`Expr.calls_renumber`: a property of the functions a body calls, whatever their arguments, holds of the body with new column numbers just where it holds of the body.
-/

namespace Flowtract.GoogleSql.Tree

variable (π : Renumber) (q : Fn → Bool)

mutual
theorem Expr.calls_renumber : ∀ a : Expr, (a.renumber π).calls (fun f _ => q f) = a.calls fun f _ => q f
  | .lit .. | .col .. => rfl
  | .call _ _ as => by simp only [Expr.renumber, Expr.calls, Expr.allCalls_renumber as]
  | .cast _ a _ => by simp only [Expr.renumber, Expr.calls, a.calls_renumber]
  | .makeStruct _ as => by simp only [Expr.renumber, Expr.calls, Expr.allCalls_renumber as]
  | .getField _ a _ => by simp only [Expr.renumber, Expr.calls, a.calls_renumber]
  | .withExpr _ vs a b => by simp only [Expr.renumber, Expr.calls, Expr.columnCalls_renumber vs, a.calls_renumber, b.calls_renumber]
  | .subquery _ _ _ none s => by simp only [Expr.renumber, Expr.calls, s.calls_renumber]
  | .subquery _ _ _ (some a) s => by simp only [Expr.renumber, Expr.calls, a.calls_renumber, s.calls_renumber]
theorem Expr.allCalls_renumber : ∀ as : List Expr, Expr.allCalls (fun f _ => q f) (Expr.renumbers π as) = Expr.allCalls (fun f _ => q f) as
  | [] => rfl
  | a :: as => by simp only [Expr.renumbers, Expr.allCalls, a.calls_renumber, Expr.allCalls_renumber as]
theorem Agg.calls_renumber : ∀ a : Agg, (a.renumber π).calls (fun f _ => q f) = a.calls fun f _ => q f
  | .mk _ _ as _ _ _ _ _ => by simp only [Agg.renumber, Agg.calls, Expr.allCalls_renumber as]
theorem Agg.allCalls_renumber : ∀ as : List Agg, Agg.allCalls (fun f _ => q f) (Agg.renumbers π as) = Agg.allCalls (fun f _ => q f) as
  | [] => rfl
  | a :: as => by simp only [Agg.renumbers, Agg.allCalls, a.calls_renumber, Agg.allCalls_renumber as]
theorem Win.calls_renumber : ∀ a : Win, (a.renumber π).calls (fun f _ => q f) = a.calls fun f _ => q f
  | .mk _ _ as _ _ _ => by simp only [Win.renumber, Win.calls, Expr.allCalls_renumber as]
theorem WinGroup.calls_renumber : ∀ g : WinGroup, (g.renumber π).calls (fun f _ => q f) = g.calls fun f _ => q f
  | .mk _ _ fs => by simp only [WinGroup.renumber, WinGroup.calls, WinGroup.winCalls_renumber fs]
theorem WinGroup.winCalls_renumber : ∀ ws : List (Col × Win), WinGroup.winCalls (fun f _ => q f) (WinGroup.renumberWins π ws) = WinGroup.winCalls (fun f _ => q f) ws
  | [] => rfl
  | (_, w) :: ws => by simp only [WinGroup.renumberWins, WinGroup.winCalls, w.calls_renumber, WinGroup.winCalls_renumber ws]
theorem WinGroup.allCalls_renumber : ∀ gs : List WinGroup, WinGroup.allCalls (fun f _ => q f) (WinGroup.renumbers π gs) = WinGroup.allCalls (fun f _ => q f) gs
  | [] => rfl
  | g :: gs => by simp only [WinGroup.renumbers, WinGroup.allCalls, g.calls_renumber, WinGroup.allCalls_renumber gs]
theorem TvfArg.allCalls_renumber : ∀ as : List TvfArg, TvfArg.allCalls (fun f _ => q f) (TvfArg.renumbers π as) = TvfArg.allCalls (fun f _ => q f) as
  | [] => rfl
  | .scalar e :: as => by simp only [TvfArg.renumbers, TvfArg.allCalls, TvfArg.calls, e.calls_renumber, TvfArg.allCalls_renumber as]
  | .relation s _ :: as => by simp only [TvfArg.renumbers, TvfArg.allCalls, TvfArg.calls, s.calls_renumber, TvfArg.allCalls_renumber as]
  | .model _ _ :: as => by simp only [TvfArg.renumbers, TvfArg.allCalls, TvfArg.calls, TvfArg.allCalls_renumber as]
theorem Scan.calls_renumber : ∀ s : Scan, (s.renumber π).calls (fun f _ => q f) = s.calls fun f _ => q f
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => rfl
  | .filter _ i p => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, p.calls_renumber]
  | .project _ cs i => by simp only [Scan.renumber, Scan.calls, Expr.columnCalls_renumber cs, i.calls_renumber]
  | .join _ _ l r none _ => by simp only [Scan.renumber, Scan.calls, l.calls_renumber, r.calls_renumber]
  | .join _ _ l r (some p) _ => by simp only [Scan.renumber, Scan.calls, l.calls_renumber, r.calls_renumber, p.calls_renumber]
  | .aggregate _ i ks as => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.columnCalls_renumber ks, Agg.columnCalls_renumber as]
  | .grouping _ i ks as _ _ b => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.columnCalls_renumber ks, Agg.columnCalls_renumber as, b.calls_renumber]
  | .keyed _ s b => by simp only [Scan.renumber, Scan.calls, s.calls_renumber, b.calls_renumber]
  | .analytic _ i gs => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, WinGroup.allCalls_renumber gs]
  | .setOp _ _ is => by simp only [Scan.renumber, Scan.calls, Scan.sideCalls_renumber is]
  | .array _ none as _ _ none _ => by simp only [Scan.renumber, Scan.calls, Expr.allCalls_renumber as]
  | .array _ none as _ _ (some p) _ => by simp only [Scan.renumber, Scan.calls, Expr.allCalls_renumber as, p.calls_renumber]
  | .array _ (some i) as _ _ none _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.allCalls_renumber as]
  | .array _ (some i) as _ _ (some p) _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.allCalls_renumber as, p.calls_renumber]
  | .withs _ es s => by simp only [Scan.renumber, Scan.calls, Scan.entryCalls_renumber es, s.calls_renumber]
  | .recursive _ b st => by simp only [Scan.renumber, Scan.calls, Scan.sideCalls_renumber b, Scan.sideCalls_renumber st]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.renumber, Scan.calls, TvfArg.allCalls_renumber as]
  | .orderBy _ i _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber]
  | .limit _ i _ _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber]
  | .pivot _ i ks as t vs _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.columnCalls_renumber ks, Agg.allCalls_renumber as, t.calls_renumber, Expr.allCalls_renumber vs]
  | .unpivot _ i _ _ ls _ ps _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, Expr.allCalls_renumber ls, Expr.columnCalls_renumber ps]
  | .sample _ i _ z _ => by simp only [Scan.renumber, Scan.calls, i.calls_renumber, z.calls_renumber]
theorem Expr.columnCalls_renumber : ∀ cs : List (Col × Expr), Expr.columnCalls (fun f _ => q f) (Expr.renumberColumns π cs) = Expr.columnCalls (fun f _ => q f) cs
  | [] => rfl
  | (_, e) :: cs => by simp only [Expr.renumberColumns, Expr.columnCalls, e.calls_renumber, Expr.columnCalls_renumber cs]
theorem Agg.columnCalls_renumber : ∀ cs : List (Col × Agg), Agg.columnCalls (fun f _ => q f) (Agg.renumberColumns π cs) = Agg.columnCalls (fun f _ => q f) cs
  | [] => rfl
  | (_, a) :: cs => by simp only [Agg.renumberColumns, Agg.columnCalls, a.calls_renumber, Agg.columnCalls_renumber cs]
theorem Scan.sideCalls_renumber : ∀ is : List (Scan × List Col), Scan.sideCalls (fun f _ => q f) (Scan.renumberSides π is) = Scan.sideCalls (fun f _ => q f) is
  | [] => rfl
  | (s, _) :: is => by simp only [Scan.renumberSides, Scan.sideCalls, s.calls_renumber, Scan.sideCalls_renumber is]
theorem Scan.entryCalls_renumber : ∀ es : List (String × Scan), Scan.entryCalls (fun f _ => q f) (Scan.renumberEntries π es) = Scan.entryCalls (fun f _ => q f) es
  | [] => rfl
  | (_, s) :: es => by simp only [Scan.renumberEntries, Scan.entryCalls, s.calls_renumber, Scan.entryCalls_renumber es]
end

end Flowtract.GoogleSql.Tree
