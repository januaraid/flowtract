import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Both — two facts about the names a statement reads are one

If every place of a statement satisfies `p`, and every place satisfies `q` after a renaming, every place satisfies both. It is proved by going through
the statement, as `Scan.rename_only` is.
-/

namespace Flowtract.GoogleSql.Tree

set_option linter.unusedSectionVars false

variable {p q r : String → Bool} {σ : String → String} (hq : ∀ n, p n = true → q (σ n) = true → r n = true)
include hq

mutual
theorem Expr.rename_both : ∀ a : Expr, Expr.only p a = true → Expr.only q (a.rename σ) = true → Expr.only r a = true
  | .lit .., _, _ | .col .., _, _ => by simp only [Expr.only]
  | .call _ _ as, h, k | .makeStruct _ as, h, k => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only] at k
    simp only [Expr.only, Expr.renames_both as (by grind) (by grind)]
  | .cast _ a _, h, k | .getField _ a _, h, k => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only] at k
    simp only [Expr.only, Expr.rename_both a (by grind) (by grind)]
  | .withExpr _ vs a b, h, k => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.only, Bool.and_eq_true] at k
    simp only [Expr.only, Bool.and_eq_true, Expr.columns_both vs (by grind) (by grind), Expr.rename_both a (by grind) (by grind), Expr.rename_both b (by grind) (by grind), and_self]
  | .subquery _ _ _ none s, h, k => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only] at k
    simp only [Expr.only, Scan.rename_both s (by grind) (by grind)]
  | .subquery _ _ _ (some a) s, h, k => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.only, Bool.and_eq_true] at k
    simp only [Expr.only, Bool.and_eq_true, Expr.rename_both a (by grind) (by grind), Scan.rename_both s (by grind) (by grind), and_self]
theorem Expr.renames_both : ∀ as : List Expr, Expr.onlys p as = true → Expr.onlys q (Expr.renames σ as) = true → Expr.onlys r as = true
  | [], _, _ => by simp only [Expr.onlys]
  | a :: as, h, k => by
    simp only [Expr.onlys, Bool.and_eq_true] at h
    simp only [Expr.renames, Expr.onlys, Bool.and_eq_true] at k
    simp only [Expr.onlys, Bool.and_eq_true, Expr.rename_both a (by grind) (by grind), Expr.renames_both as (by grind) (by grind), and_self]
theorem Agg.rename_both : ∀ a : Agg, Agg.only p a = true → Agg.only q (a.rename σ) = true → Agg.only r a = true
  | .mk _ _ as _ _ _ _ _, h, k => by
    simp only [Agg.only] at h
    simp only [Agg.rename, Agg.only] at k
    simp only [Agg.only, Expr.renames_both as (by grind) (by grind)]
theorem Agg.renames_both : ∀ as : List Agg, Agg.onlys p as = true → Agg.onlys q (Agg.renames σ as) = true → Agg.onlys r as = true
  | [], _, _ => by simp only [Agg.onlys]
  | a :: as, h, k => by
    simp only [Agg.onlys, Bool.and_eq_true] at h
    simp only [Agg.renames, Agg.onlys, Bool.and_eq_true] at k
    simp only [Agg.onlys, Bool.and_eq_true, Agg.rename_both a (by grind) (by grind), Agg.renames_both as (by grind) (by grind), and_self]
theorem Win.rename_both : ∀ a : Win, Win.only p a = true → Win.only q (a.rename σ) = true → Win.only r a = true
  | .mk _ _ as _ _ _, h, k => by
    simp only [Win.only] at h
    simp only [Win.rename, Win.only] at k
    simp only [Win.only, Expr.renames_both as (by grind) (by grind)]
theorem WinGroup.rename_both : ∀ a : WinGroup, WinGroup.only p a = true → WinGroup.only q (a.rename σ) = true → WinGroup.only r a = true
  | .mk _ _ fs, h, k => by
    simp only [WinGroup.only] at h
    simp only [WinGroup.rename, WinGroup.only] at k
    simp only [WinGroup.only, WinGroup.wins_both fs (by grind) (by grind)]
theorem WinGroup.wins_both : ∀ as : List (Col × Win), WinGroup.winsOnly p as = true → WinGroup.winsOnly q (WinGroup.wins σ as) = true → WinGroup.winsOnly r as = true
  | [], _, _ => by simp only [WinGroup.winsOnly]
  | (_, a) :: as, h, k => by
    simp only [WinGroup.winsOnly, Bool.and_eq_true] at h
    simp only [WinGroup.wins, WinGroup.winsOnly, Bool.and_eq_true] at k
    simp only [WinGroup.winsOnly, Bool.and_eq_true, Win.rename_both a (by grind) (by grind), WinGroup.wins_both as (by grind) (by grind), and_self]
theorem WinGroup.renames_both : ∀ as : List WinGroup, WinGroup.onlys p as = true → WinGroup.onlys q (WinGroup.renames σ as) = true → WinGroup.onlys r as = true
  | [], _, _ => by simp only [WinGroup.onlys]
  | a :: as, h, k => by
    simp only [WinGroup.onlys, Bool.and_eq_true] at h
    simp only [WinGroup.renames, WinGroup.onlys, Bool.and_eq_true] at k
    simp only [WinGroup.onlys, Bool.and_eq_true, WinGroup.rename_both a (by grind) (by grind), WinGroup.renames_both as (by grind) (by grind), and_self]
theorem TvfArg.renames_both : ∀ as : List TvfArg, TvfArg.onlys p as = true → TvfArg.onlys q (TvfArg.renames σ as) = true → TvfArg.onlys r as = true
  | [], _, _ => by simp only [TvfArg.onlys]
  | .scalar a :: as, h, k => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, TvfArg.onlys, Bool.and_eq_true] at k
    simp only [TvfArg.onlys, Bool.and_eq_true, Expr.rename_both a (by grind) (by grind), TvfArg.renames_both as (by grind) (by grind), and_self]
  | .relation a _ :: as, h, k => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, TvfArg.onlys, Bool.and_eq_true] at k
    simp only [TvfArg.onlys, Bool.and_eq_true, Scan.rename_both a (by grind) (by grind), TvfArg.renames_both as (by grind) (by grind), and_self]
  | .model .. :: as, h, k => by
    simp only [TvfArg.onlys] at h
    simp only [TvfArg.renames, TvfArg.onlys] at k
    simp only [TvfArg.onlys, TvfArg.renames_both as (by grind) (by grind)]
theorem Scan.rename_both : ∀ s : Scan, Scan.only p s = true → Scan.only q (s.rename σ) = true → Scan.only r s = true
  | .singleRow _, _, _ => by simp only [Scan.only]
  | .withRef .., _, _ | .recursiveRef _, _, _ => by simp only [Scan.only]
  | .recursive _ b st, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.sides_both b (by grind) (by grind), Scan.sides_both st (by grind) (by grind), and_self]
  | .table .., h, k => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Swap.names_scan, Scan.only] at k
    simp only [Scan.only, hq _ h k]
  | .filter _ i p, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.rename_both p (by grind) (by grind), and_self]
  | .project _ cs i, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.columns_both cs (by grind) (by grind), and_self]
  | .join _ _ l r none _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both l (by grind) (by grind), Scan.rename_both r (by grind) (by grind), and_self]
  | .join _ _ l r (some p) _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both l (by grind) (by grind), Scan.rename_both r (by grind) (by grind), Expr.rename_both p (by grind) (by grind), and_self]
  | .aggregate _ i ks as, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Swap.names_over, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.columns_both ks (by grind) (by grind), Agg.columns_both as (by grind) (by grind), and_self]
  | .grouping _ i ks as _ _ b, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.columns_both ks (by grind) (by grind), Agg.columns_both as (by grind) (by grind), Scan.rename_both b (by grind) (by grind), and_self]
  | .keyed _ s b, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both s (by grind) (by grind), Scan.rename_both b (by grind) (by grind), and_self]
  | .analytic _ i gs, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), WinGroup.renames_both gs (by grind) (by grind), and_self]
  | .setOp _ _ is, h, k => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only] at k
    simp only [Scan.only, Scan.sides_both is (by grind) (by grind)]
  | .array _ none as _ _ none _, h, k => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Swap.names_lone, Scan.only] at k
    simp only [Scan.only, Expr.renames_both as (by grind) (by grind)]
  | .array _ none as _ _ (some p) _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Swap.names_lone, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Expr.renames_both as (by grind) (by grind), Expr.rename_both p (by grind) (by grind), and_self]
  | .array _ (some i) as _ _ none _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.renames_both as (by grind) (by grind), and_self]
  | .array _ (some i) as _ _ (some p) _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.renames_both as (by grind) (by grind), Expr.rename_both p (by grind) (by grind), and_self]
  | .withs _ es q, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.entries_both es (by grind) (by grind), Scan.rename_both q (by grind) (by grind), and_self]
  | .tvf _ _ _ _ _ as _ _, h, k => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only] at k
    simp only [Scan.only, TvfArg.renames_both as (by grind) (by grind)]
  | .orderBy _ i _, h, k | .limit _ i _ _, h, k => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only] at k
    simp only [Scan.only, Scan.rename_both i (by grind) (by grind)]
  | .pivot _ i ks as t vs _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.columns_both ks (by grind) (by grind), Agg.renames_both as (by grind) (by grind), Expr.rename_both t (by grind) (by grind), Expr.renames_both vs (by grind) (by grind), and_self]
  | .unpivot _ i _ _ ls _ ps _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.renames_both ls (by grind) (by grind), Expr.columns_both ps (by grind) (by grind), and_self]
  | .sample _ i _ z _, h, k => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true] at k
    simp only [Scan.only, Bool.and_eq_true, Scan.rename_both i (by grind) (by grind), Expr.rename_both z (by grind) (by grind), and_self]
theorem Expr.columns_both : ∀ as : List (Col × Expr), Expr.columnsOnly p as = true → Expr.columnsOnly q (Expr.columns σ as) = true → Expr.columnsOnly r as = true
  | [], _, _ => by simp only [Expr.columnsOnly]
  | (_, a) :: as, h, k => by
    simp only [Expr.columnsOnly, Bool.and_eq_true] at h
    simp only [Expr.columns, Expr.columnsOnly, Bool.and_eq_true] at k
    simp only [Expr.columnsOnly, Bool.and_eq_true, Expr.rename_both a (by grind) (by grind), Expr.columns_both as (by grind) (by grind), and_self]
theorem Agg.columns_both : ∀ as : List (Col × Agg), Agg.columnsOnly p as = true → Agg.columnsOnly q (Agg.columns σ as) = true → Agg.columnsOnly r as = true
  | [], _, _ => by simp only [Agg.columnsOnly]
  | (_, a) :: as, h, k => by
    simp only [Agg.columnsOnly, Bool.and_eq_true] at h
    simp only [Agg.columns, Agg.columnsOnly, Bool.and_eq_true] at k
    simp only [Agg.columnsOnly, Bool.and_eq_true, Agg.rename_both a (by grind) (by grind), Agg.columns_both as (by grind) (by grind), and_self]
theorem Scan.sides_both : ∀ as : List (Scan × List Col), Scan.sidesOnly p as = true → Scan.sidesOnly q (Scan.sides σ as) = true → Scan.sidesOnly r as = true
  | [], _, _ => by simp only [Scan.sidesOnly]
  | (a, _) :: as, h, k => by
    simp only [Scan.sidesOnly, Bool.and_eq_true] at h
    simp only [Scan.sides, Scan.sidesOnly, Bool.and_eq_true] at k
    simp only [Scan.sidesOnly, Bool.and_eq_true, Scan.rename_both a (by grind) (by grind), Scan.sides_both as (by grind) (by grind), and_self]
theorem Scan.entries_both : ∀ as : List (String × Scan), Scan.entriesOnly p as = true → Scan.entriesOnly q (Scan.entries σ as) = true → Scan.entriesOnly r as = true
  | [], _, _ => by simp only [Scan.entriesOnly]
  | (_, a) :: as, h, k => by
    simp only [Scan.entriesOnly, Bool.and_eq_true] at h
    simp only [Scan.entries, Scan.entriesOnly, Bool.and_eq_true] at k
    simp only [Scan.entriesOnly, Bool.and_eq_true, Scan.rename_both a (by grind) (by grind), Scan.entries_both as (by grind) (by grind), and_self]
end

theorem Dml.rename_both {d : Dml} (h : d.only p = true) (k : (d.rename σ).only q = true) : d.only r = true := by
  cases d with
  | insert src =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at h
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true] at k
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true]
    exact fun s hs => ⟨Scan.rename_both hq _ (h s hs).1 (k s hs).1, Expr.renames_both hq _ (h s hs).2 (k s hs).2⟩
  | update c sets =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at h
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true] at k
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true]
    refine ⟨Expr.rename_both hq _ h.1 k.1, fun s hs => ?_⟩
    cases s with
    | none => rfl
    | some e => simpa using Expr.rename_both hq e (by simpa using h.2 _ hs) (by simpa using k.2 _ hs)
  | delete c => exact Expr.rename_both hq _ h k
  | truncate => rfl
  | merge s on cs =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at h
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true] at k
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true]
    refine ⟨⟨Scan.rename_both hq _ h.1.1 k.1.1, Expr.rename_both hq _ h.1.2 k.1.2⟩, fun c hc => ⟨Expr.rename_both hq _ (h.2 c hc).1 (k.2 c hc).1, ?_⟩⟩
    have := (k.2 c hc).2
    rw [Clause.values_rename, ← Expr.renames_eq] at this
    exact Expr.renames_both hq _ (h.2 c hc).2 this

theorem Command.rename_both {c : Command} (h : c.only p = true) (k : (c.rename σ).only q = true) : c.only r = true := by
  induction c with
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at h
    simp only [Command.rename, Command.only, Bool.and_eq_true] at k
    simp only [Command.only, Bool.and_eq_true]
    exact ⟨hq _ h.1 k.1, Dml.rename_both hq h.2 k.2⟩
  | create _ _ _ s | set _ s | assert s | query _ s => exact Scan.rename_both hq _ h k
  | empty | drop => rfl
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Command.rename, Command.only, Bool.and_eq_true, List.all_eq_true] at k
    simp only [Command.only, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hq _ h.1.1 k.1.1, ih h.1.2 k.1.2⟩, fun t ht => hq _ (h.2 t ht) (k.2 (t.rename σ) ?_)⟩
    rw [Command.rename_kept]
    cases hk : c.kept with
    | none => rw [hk] at ht; cases ht
    | some ts => rw [hk] at ht; exact List.mem_map_of_mem ht

end Flowtract.GoogleSql.Tree
