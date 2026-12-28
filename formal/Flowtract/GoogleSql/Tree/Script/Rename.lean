import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.Rename — the same query over tables with other names

In a script a name stands for different contents before and after a statement. The translation gives every version of a table its
own name, and writes these names into the later queries. `Scan.rename` does that; `Scan.Ev.rename` says that a query with other
names, where every new name holds what the old one held, has the same outcomes.

The same walk through a query puts any scan in the place of a scan of a table (`Swap`), not only one of another name: `Script.Lossy`
writes with it that a scan can lack rows, and `Script.Gate` that a scan gives no row where a statement is not run. The theorem that outcomes
stay is about any such replacement.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-- 意味: 走査の置き換え方。渡す列は変わらない。名前を付け替えるだけのものは `Swap.names`。

* `scan` — テーブルを読む走査のそれぞれの代わりに置く走査
* `over` — テーブルを読まずに行を作る走査（FROM の無い SELECT の 1 行と、集約）の代わりに置く走査。中の走査は、先に置き換えてある
* `lone` — 入力の無い UNNEST に与える入力。無ければ、入力の無いまま -/
structure Swap where
  scan : Head → String → String → List Nat → Scan
  head : ∀ h n a is, (scan h n a is).head = h
  over : Scan → Scan := fun s => s
  over_head : ∀ s, (over s).head = s.head := by intro; rfl
  lone : Option Scan := none

/-- 意味: テーブルの名前 `n` を `σ n` に付け替えて読むもの。 -/
def Swap.names (σ : String → String) : Swap := { scan := fun h n a is => .table h (σ n) a is, head := fun _ _ _ _ => rfl }

instance : Coe (String → String) Swap := ⟨Swap.names⟩

theorem Swap.names_scan (σ : String → String) (h : Head) (n a : String) (is : List Nat) : (Swap.names σ).scan h n a is = .table h (σ n) a is := rfl

theorem Swap.names_over (σ : String → String) (s : Scan) : (Swap.names σ).over s = s := rfl

theorem Swap.names_lone (σ : String → String) : (Swap.names σ).lone = none := rfl

variable (σ : Swap)

mutual
/-- 意味: 式の中の副問い合わせの、テーブルを読む走査を、`σ` で置き換えたもの。 -/
def Expr.rename : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col c k => .col c k
  | .call f t as => .call f t (Expr.renames as)
  | .cast t a s => .cast t a.rename s
  | .makeStruct t as => .makeStruct t (Expr.renames as)
  | .getField t a i => .getField t a.rename i
  | .withExpr t vs a b => .withExpr t (Expr.columns vs) a.rename b.rename
  | .subquery t k ps none s => .subquery t k ps none s.rename
  | .subquery t k ps (some a) s => .subquery t k ps (some a.rename) s.rename
def Expr.renames : List Expr → List Expr
  | [] => []
  | a :: as => a.rename :: Expr.renames as
/-- The limit of an aggregate has a meaning only as a constant; it is left as it is. -/
def Agg.rename : Agg → Agg
  | .mk f t as d n hv is l => .mk f t (Expr.renames as) d n hv is l
def Win.rename : Win → Win
  | .mk f t as d n fr => .mk f t (Expr.renames as) d n fr
def WinGroup.rename : WinGroup → WinGroup
  | .mk p is fs => .mk p is (WinGroup.wins fs)
def WinGroup.wins : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, w) :: ws => (c, w.rename) :: WinGroup.wins ws
def WinGroup.renames : List WinGroup → List WinGroup
  | [] => []
  | g :: gs => g.rename :: WinGroup.renames gs
def Agg.renames : List Agg → List Agg
  | [] => []
  | a :: as => a.rename :: Agg.renames as
def TvfArg.renames : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar e.rename :: TvfArg.renames as
  | .relation s cs :: as => .relation s.rename cs :: TvfArg.renames as
  | .model n i :: as => .model n i :: TvfArg.renames as
/-- 意味: 走査を `σ` で置き換えたもの。WITH の名前を読む走査は変えない。 -/
def Scan.rename : Scan → Scan
  | .singleRow h => σ.over (.singleRow h)
  | .table h n a is => σ.scan h n a is
  | .filter h i p => .filter h i.rename p.rename
  | .project h cs i => .project h (Expr.columns cs) i.rename
  | .join h k l r none u => .join h k l.rename r.rename none u
  | .join h k l r (some p) u => .join h k l.rename r.rename (some p.rename) u
  | .aggregate h i ks as => σ.over (.aggregate h i.rename (Expr.columns ks) (Agg.columns as))
  | .grouping h i ks as gs cs b => .grouping h i.rename (Expr.columns ks) (Agg.columns as) gs cs b.rename
  | .keyed h s b => .keyed h s.rename b.rename
  | .analytic h i gs => .analytic h i.rename (WinGroup.renames gs)
  | .setOp h k is => .setOp h k (Scan.sides is)
  | .array h none as es off none out => .array h σ.lone (Expr.renames as) es off none out
  | .array h none as es off (some p) out => .array h σ.lone (Expr.renames as) es off (some p.rename) out
  | .array h (some i) as es off none out => .array h (some i.rename) (Expr.renames as) es off none out
  | .array h (some i) as es off (some p) out => .array h (some i.rename) (Expr.renames as) es off (some p.rename) out
  | .withs h es q => .withs h (Scan.entries es) q.rename
  | .withRef h n => .withRef h n
  | .recursive h b st => .recursive h (Scan.sides b) (Scan.sides st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArg.renames as) is sig
  | .orderBy h i is => .orderBy h i.rename is
  | .limit h i c d => .limit h i.rename c d
  | .pivot h i ks as t vs cs => .pivot h i.rename (Expr.columns ks) (Agg.renames as) t.rename (Expr.renames vs) cs
  | .unpivot h i vs c ls as ps n => .unpivot h i.rename vs c (Expr.renames ls) as (Expr.columns ps) n
  | .sample h i m z u => .sample h i.rename m z.rename u
def Expr.columns : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, e) :: cs => (c, e.rename) :: Expr.columns cs
def Agg.columns : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, a) :: cs => (c, a.rename) :: Agg.columns cs
def Scan.sides : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.rename, cs) :: Scan.sides is
def Scan.entries : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.rename) :: Scan.entries es
end

variable {σ}

theorem Expr.renames_eq : ∀ as : List Expr, Expr.renames σ as = as.map (Expr.rename σ)
  | [] => by simp only [Expr.renames, List.map_nil]
  | a :: as => by simp only [Expr.renames, List.map_cons, Expr.renames_eq as]
theorem Agg.renames_eq : ∀ as : List Agg, Agg.renames σ as = as.map (Agg.rename σ)
  | [] => by simp only [Agg.renames, List.map_nil]
  | a :: as => by simp only [Agg.renames, List.map_cons, Agg.renames_eq as]
theorem Expr.columns_eq : ∀ cs : List (Col × Expr), Expr.columns σ cs = cs.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [Expr.columns, List.map_nil]
  | (c, a) :: as => by simp only [Expr.columns, List.map_cons, Expr.columns_eq as]
theorem Agg.columns_eq : ∀ cs : List (Col × Agg), Agg.columns σ cs = cs.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [Agg.columns, List.map_nil]
  | (c, a) :: as => by simp only [Agg.columns, List.map_cons, Agg.columns_eq as]
theorem Scan.sides_eq : ∀ is : List (Scan × List Col), Scan.sides σ is = is.map fun i => (i.1.rename σ, i.2)
  | [] => by simp only [Scan.sides, List.map_nil]
  | (c, a) :: as => by simp only [Scan.sides, List.map_cons, Scan.sides_eq as]
theorem WinGroup.wins_eq : ∀ ws : List (Col × Win), WinGroup.wins σ ws = ws.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [WinGroup.wins, List.map_nil]
  | (c, a) :: as => by simp only [WinGroup.wins, List.map_cons, WinGroup.wins_eq as]

theorem partOf_rename (a : Expr) : partOf (a.rename σ) = partOf a := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.rename, partOf]
  | _ => simp only [Expr.rename, partOf]

theorem type_rename (a : Expr) : (a.rename σ).type = a.type := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.rename, Expr.type]
  | _ => simp only [Expr.rename, Expr.type]

theorem head_rename (s : Scan) : (s.rename σ).head = s.head := by
  cases s with
  | join h k l r on u => cases on <;> simp only [Scan.rename, Scan.head]
  | array h i as es off on out => cases i <;> cases on <;> simp only [Scan.rename, Scan.head]
  | table h n a is => simp only [Scan.rename]; exact σ.head ..
  | singleRow | aggregate => simp only [Scan.rename]; exact σ.over_head _
  | _ => simp only [Scan.rename, Scan.head]

theorem renames_length (as : List Expr) : (Expr.renames σ as).length = as.length := by rw [Expr.renames_eq, List.length_map]

theorem valueArgs_renames (as : List Expr) : valueArgs (Expr.renames σ as) = Expr.renames σ (valueArgs as) := by
  simp only [valueArgs, Expr.renames_eq, List.filter_map, Function.comp_def, partOf_rename]

theorem parts_renames (as : List Expr) : (Expr.renames σ as).filterMap partOf = as.filterMap partOf := by
  simp only [Expr.renames_eq, List.filterMap_map, Function.comp_def, partOf_rename]

theorem columns_cols (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.1) = cs.map (·.1) := by
  simp only [Expr.columns_eq, List.map_map, Function.comp_def]

theorem columns_ids (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.1.id) = cs.map (·.1.id) := by
  simp only [Expr.columns_eq, List.map_map, Function.comp_def]

theorem columns_exprs (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.2) = Expr.renames σ (cs.map (·.2)) := by
  simp only [Expr.columns_eq, Expr.renames_eq, List.map_map, Function.comp_def]

theorem aggs_ids (cs : List (Col × Agg)) : (Agg.columns σ cs).map (·.1.id) = cs.map (·.1.id) := by
  simp only [Agg.columns_eq, List.map_map, Function.comp_def]

/-- One window function with its partition and order. -/
def flatRename (w : List (Col × Bool) × List OrderItem × Col × Win) : List (Col × Bool) × List OrderItem × Col × Win :=
  (w.1, w.2.1, w.2.2.1, w.2.2.2.rename σ)

theorem groups_flat : ∀ gs : List WinGroup, (WinGroup.renames σ gs).flatMap WinGroup.flat = (gs.flatMap WinGroup.flat).map (flatRename (σ := σ))
  | [] => by simp only [WinGroup.renames, List.flatMap_nil, List.map_nil]
  | .mk p is fs :: gs => by
    simp only [WinGroup.renames, WinGroup.rename, List.flatMap_cons, List.map_append, groups_flat gs, WinGroup.flat, WinGroup.wins_eq,
      List.map_map, Function.comp_def, flatRename]

theorem whereSame_rename (t v : Expr) : ∀ a : Agg, (a.rename σ).whereSame (t.rename σ) (v.rename σ) = (a.whereSame t v).map (Agg.rename σ)
  | .mk f ty as d n hv is l => by
    cases hv <;> simp only [Agg.rename, Agg.whereSame, Option.map_none, Option.map_some, Expr.renames_eq, List.map_append, List.map_cons, List.length_map,
      List.map_take, List.map_drop, List.map_nil, Expr.rename]

theorem pivotAggs_rename (calls : List Agg) (t : Expr) (vs : List Expr) : ∀ cs : List (Col × Int × Int),
    pivotAggs (Agg.renames σ calls) (t.rename σ) (Expr.renames σ vs) cs = (pivotAggs calls t vs cs).map (Agg.columns σ)
  | [] => by simp [pivotAggs, Agg.columns]
  | (c, i, j) :: cs => by
    have ih := pivotAggs_rename calls t vs cs
    simp only [pivotAggs, Agg.renames_eq, Expr.renames_eq, List.getElem?_map] at ih ⊢
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases calls[i.toNat]? <;> cases vs[j.toNat]? <;> try rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, whereSame_rename]
    rename_i a v
    cases a.whereSame t v <;> try rfl
    simp only [Option.map_some, Option.bind_some]
    generalize List.mapM (m := Option) _ cs = m
    cases m <;> simp [Agg.columns]

theorem litOf_rename : ∀ a : Expr, litOf? (a.rename σ) = litOf? a
  | .subquery _ _ _ none _ | .subquery _ _ _ (some _) _ => by simp only [Expr.rename, litOf?]
  | .lit .. | .col .. | .call .. | .cast .. | .makeStruct .. | .getField .. | .withExpr .. => by simp only [Expr.rename, litOf?]

theorem lits_rename (ls : List Expr) : (Expr.renames σ ls).mapM litOf? = ls.mapM litOf? := by
  simp only [Expr.renames_eq, List.mapM_map, Function.comp_def, litOf_rename]

theorem passedOn_rename (i : Scan) (ps : List (Col × Expr)) : (passedOn i ps).rename σ = passedOn (i.rename σ) (Expr.columns σ ps) := by
  simp only [passedOn, Scan.rename, columns_cols, head_rename]

theorem mem_inputs {s i : Scan} (h : i ∈ s.inputs) (ha : ∀ hd j ks as, s ≠ .aggregate hd j ks as) : i.rename σ ∈ (s.rename σ).inputs := by
  cases s with
  | table | singleRow => cases h
  | aggregate hd j ks as => exact absurd rfl (ha hd j ks as)
  | join hd k l r on u =>
    have e : ((Scan.join hd k l r on u).rename σ).inputs = (Scan.join hd k l r on u).inputs.map (Scan.rename σ) := by
      cases on <;> simp only [Scan.inputs, Scan.rename, List.map_cons, List.map_nil]
    exact e ▸ List.mem_map_of_mem h
  | array hd j as es off on out =>
    cases j with
    | none => cases h
    | some j =>
      have e : ((Scan.array hd (some j) as es off on out).rename σ).inputs = (Scan.array hd (some j) as es off on out).inputs.map (Scan.rename σ) := by
        cases on <;> simp only [Scan.inputs, Scan.rename, List.map_cons, List.map_nil]
      exact e ▸ List.mem_map_of_mem h
  | _ =>
    simp only [Scan.inputs, List.mem_singleton, List.not_mem_nil] at h <;> simp only [Scan.rename, Scan.inputs, List.mem_singleton, h]

/-! ## Which tables a query reads -/

section Only

variable (p : String → Bool)

mutual
/-- 意味: 式の中の副問い合わせが読むテーブルの名前が、どれも `p` を満たすこと。 -/
def Expr.only : Expr → Bool
  | .lit .. | .col .. => true
  | .call _ _ as | .makeStruct _ as => Expr.onlys as
  | .cast _ a _ | .getField _ a _ => a.only
  | .withExpr _ vs a b => Expr.columnsOnly vs && a.only && b.only
  | .subquery _ _ _ none s => s.only
  | .subquery _ _ _ (some a) s => a.only && s.only
def Expr.onlys : List Expr → Bool
  | [] => true
  | a :: as => a.only && Expr.onlys as
def Agg.only : Agg → Bool
  | .mk _ _ as _ _ _ _ _ => Expr.onlys as
def Agg.onlys : List Agg → Bool
  | [] => true
  | a :: as => a.only && Agg.onlys as
def Win.only : Win → Bool
  | .mk _ _ as _ _ _ => Expr.onlys as
def WinGroup.only : WinGroup → Bool
  | .mk _ _ fs => WinGroup.winsOnly fs
def WinGroup.winsOnly : List (Col × Win) → Bool
  | [] => true
  | (_, w) :: ws => w.only && WinGroup.winsOnly ws
def WinGroup.onlys : List WinGroup → Bool
  | [] => true
  | g :: gs => g.only && WinGroup.onlys gs
def TvfArg.onlys : List TvfArg → Bool
  | [] => true
  | .scalar e :: as => e.only && TvfArg.onlys as
  | .relation s _ :: as => s.only && TvfArg.onlys as
  | .model .. :: as => TvfArg.onlys as
/-- 意味: 走査が読むテーブルの名前が、どれも `p` を満たすこと。 -/
def Scan.only : Scan → Bool
  | .singleRow _ | .withRef .. | .recursiveRef _ => true
  | .recursive _ b st => Scan.sidesOnly b && Scan.sidesOnly st
  | .table _ n _ _ => p n
  | .filter _ i a => i.only && a.only
  | .project _ cs i => Expr.columnsOnly cs && i.only
  | .join _ _ l r none _ => l.only && r.only
  | .join _ _ l r (some a) _ => l.only && r.only && a.only
  | .aggregate _ i ks as => i.only && Expr.columnsOnly ks && Agg.columnsOnly as
  | .grouping _ i ks as _ _ b => i.only && Expr.columnsOnly ks && Agg.columnsOnly as && b.only
  | .keyed _ s b => s.only && b.only
  | .analytic _ i gs => i.only && WinGroup.onlys gs
  | .setOp _ _ is => Scan.sidesOnly is
  | .array _ none as _ _ none _ => Expr.onlys as
  | .array _ none as _ _ (some a) _ => Expr.onlys as && a.only
  | .array _ (some i) as _ _ none _ => i.only && Expr.onlys as
  | .array _ (some i) as _ _ (some a) _ => i.only && Expr.onlys as && a.only
  | .withs _ es q => Scan.entriesOnly es && q.only
  | .tvf _ _ _ _ _ as _ _ => TvfArg.onlys as
  | .orderBy _ i _ | .limit _ i _ _ => i.only
  | .pivot _ i ks as t vs _ => i.only && Expr.columnsOnly ks && Agg.onlys as && t.only && Expr.onlys vs
  | .unpivot _ i _ _ ls _ ps _ => i.only && Expr.onlys ls && Expr.columnsOnly ps
  | .sample _ i _ z _ => i.only && z.only
def Expr.columnsOnly : List (Col × Expr) → Bool
  | [] => true
  | (_, e) :: cs => e.only && Expr.columnsOnly cs
def Agg.columnsOnly : List (Col × Agg) → Bool
  | [] => true
  | (_, a) :: cs => a.only && Agg.columnsOnly cs
def Scan.sidesOnly : List (Scan × List Col) → Bool
  | [] => true
  | (s, _) :: is => s.only && Scan.sidesOnly is
def Scan.entriesOnly : List (String × Scan) → Bool
  | [] => true
  | (_, s) :: es => s.only && Scan.entriesOnly es
end

variable {p}

theorem Expr.onlys_iff : ∀ {as : List Expr}, Expr.onlys p as = true ↔ ∀ a ∈ as, a.only p = true
  | [] => by simp [Expr.onlys]
  | a :: as => by simp [Expr.onlys, Expr.onlys_iff (as := as)]
theorem Agg.onlys_iff : ∀ {as : List Agg}, Agg.onlys p as = true ↔ ∀ a ∈ as, a.only p = true
  | [] => by simp [Agg.onlys]
  | a :: as => by simp [Agg.onlys, Agg.onlys_iff (as := as)]
theorem Expr.columnsOnly_iff : ∀ {cs : List (Col × Expr)}, Expr.columnsOnly p cs = true ↔ Expr.onlys p (cs.map (·.2)) = true
  | [] => by simp [Expr.columnsOnly, Expr.onlys]
  | (_, a) :: as => by simp [Expr.columnsOnly, Expr.onlys, Expr.columnsOnly_iff (cs := as)]
theorem Agg.columnsOnly_iff : ∀ {cs : List (Col × Agg)}, Agg.columnsOnly p cs = true ↔ ∀ c ∈ cs, c.2.only p = true
  | [] => by simp [Agg.columnsOnly]
  | (_, a) :: as => by simp [Agg.columnsOnly, Agg.columnsOnly_iff (cs := as)]
theorem Scan.sidesOnly_iff : ∀ {cs : List (Scan × List Col)}, Scan.sidesOnly p cs = true ↔ ∀ c ∈ cs, c.1.only p = true
  | [] => by simp [Scan.sidesOnly]
  | (_, a) :: as => by simp [Scan.sidesOnly, Scan.sidesOnly_iff (cs := as)]
theorem WinGroup.winsOnly_iff : ∀ {cs : List (Col × Win)}, WinGroup.winsOnly p cs = true ↔ ∀ c ∈ cs, c.2.only p = true
  | [] => by simp [WinGroup.winsOnly]
  | (_, a) :: as => by simp [WinGroup.winsOnly, WinGroup.winsOnly_iff (cs := as)]
theorem WinGroup.onlys_iff : ∀ {gs : List WinGroup}, WinGroup.onlys p gs = true ↔ ∀ w ∈ gs.flatMap WinGroup.flat, w.2.2.2.only p = true
  | [] => by simp [WinGroup.onlys]
  | .mk _ _ fs :: as => by
    simp only [WinGroup.onlys, WinGroup.only, Bool.and_eq_true, WinGroup.winsOnly_iff, WinGroup.onlys_iff (gs := as), List.flatMap_cons, List.mem_append,
      WinGroup.flat, List.mem_map]
    exact ⟨fun h w hw => by rcases hw with ⟨f, hf, rfl⟩ | hw; exact h.1 f hf; exact h.2 w hw,
      fun h => ⟨fun f hf => h _ (.inl ⟨f, hf, rfl⟩), fun w hw => h w (.inr hw)⟩⟩
theorem TvfArg.only_scalar {e : Expr} : ∀ {as : List TvfArg}, TvfArg.onlys p as = true → .scalar e ∈ as → e.only p = true
  | a :: as, h, hm => by
    cases a <;> simp only [TvfArg.onlys, Bool.and_eq_true, List.mem_cons, TvfArg.scalar.injEq, reduceCtorEq, false_or] at h hm
    · rcases hm with rfl | hm; exact h.1; exact TvfArg.only_scalar h.2 hm
    · exact TvfArg.only_scalar h.2 hm
    · exact TvfArg.only_scalar h hm
theorem TvfArg.only_relation {s : Scan} {cs : List Col} : ∀ {as : List TvfArg}, TvfArg.onlys p as = true → .relation s cs ∈ as → s.only p = true
  | a :: as, h, hm => by
    cases a <;> simp only [TvfArg.onlys, Bool.and_eq_true, List.mem_cons, TvfArg.relation.injEq, reduceCtorEq, false_or] at h hm
    · exact TvfArg.only_relation h.2 hm
    · rcases hm with ⟨rfl, _⟩ | hm; exact h.1; exact TvfArg.only_relation h.2 hm
    · exact TvfArg.only_relation h hm
theorem valueArgs_only {as : List Expr} (h : Expr.onlys p as = true) : Expr.onlys p (valueArgs as) = true :=
  Expr.onlys_iff.2 fun a ha => Expr.onlys_iff.1 h a (List.mem_filter.1 ha).1
theorem inputs_only {s i : Scan} (h : s.only p = true) (hi : i ∈ s.inputs) : i.only p = true := by
  cases s with
  | join hd k l r on u => cases on <;> simp only [Scan.inputs, Scan.only, Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h hi <;> grind
  | array hd j as es off on out =>
    cases j <;> cases on <;> simp only [Scan.inputs, Scan.only, Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h hi <;> grind
  | _ => simp only [Scan.inputs, Scan.only, Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h hi <;> grind

theorem whereSame_only {t v : Expr} (ht : t.only p = true) (hv : v.only p = true) : ∀ {a b : Agg}, a.only p = true → a.whereSame t v = some b → b.only p = true
  | .mk f ty as d n w is l, b, h, e => by
    cases w <;> simp only [Agg.whereSame, reduceCtorEq, Option.some.injEq] at e
    subst e
    simp only [Agg.only, Expr.onlys_iff] at h ⊢
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h a (List.mem_of_mem_take ha)
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp only [Expr.only, Expr.onlys, ht, hv, Bool.and_self]
      · exact h a (List.mem_of_mem_drop ha)

theorem pivotAggs_only {calls : List Agg} {t : Expr} {vs : List Expr} (hc : Agg.onlys p calls = true) (ht : t.only p = true) (hv : Expr.onlys p vs = true) :
    ∀ {cs : List (Col × Int × Int)} {as}, pivotAggs calls t vs cs = some as → Agg.columnsOnly p as = true
  | [], as, h => by cases h; rfl
  | (c, i, j) :: cs, as, h => by
    simp only [pivotAggs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def] at h
    obtain ⟨b, ⟨a, h1, v, h2, b', h3, rfl⟩, bs, h4, rfl⟩ := h
    simp only [Agg.columnsOnly, Bool.and_eq_true]
    exact ⟨whereSame_only ht (Expr.onlys_iff.1 hv _ (List.mem_of_getElem? h2)) (Agg.onlys_iff.1 hc _ (List.mem_of_getElem? h1)) h3, pivotAggs_only hc ht hv h4⟩

theorem passedOn_only {i : Scan} {ps : List (Col × Expr)} (hi : i.only p = true) (hp : Expr.columnsOnly p ps = true) : (passedOn i ps).only p = true := by
  simp only [passedOn, Scan.only, hi, hp, Bool.and_self]

theorem Apart.only {M : Meaning} {a e : Expr} (h : Apart M a e) : a.only p = true → e.only p = true := by
  induction h with
  | sub | extern => exact id
  | operand _ _ ih => intro h; simp only [Expr.only, Bool.and_eq_true] at h; exact ih h.1
  | call hm _ ih => intro h; simp only [Expr.only] at h; exact ih (Expr.onlys_iff.1 h _ (List.mem_filter.1 hm).1)
  | inside _ =>
    intro h; simp only [insideCall, Expr.only] at h ⊢
    refine Expr.onlys_iff.2 fun a ha => ?_
    rcases insideArgs_mem ha with ⟨_, _, rfl⟩ | ha
    · simp [Expr.only]
    · exact Expr.onlys_iff.1 h _ (List.mem_filter.1 ha).1
  | makeStruct hm _ ih => intro h; simp only [Expr.only] at h; exact ih (Expr.onlys_iff.1 h _ hm)
  | cast _ ih | getField _ ih => intro h; simp only [Expr.only] at h; exact ih h
  | withExpr _ ih => intro h; simp only [Expr.only, Bool.and_eq_true] at h; exact ih h.2

end Only

variable {p : String → Bool}

variable {M : Meaning}

/-- 意味: 走査 `s` の結果の行が、`s` の渡す列のほかの列に値を持たないこと。 -/
def Tidy (s : Scan) (res : Except Err (List Asn)) : Prop := ∀ l, res = .ok l → ∀ r ∈ l, r.only s.head.ids = r

theorem only_twice (r : Asn) (is : List ColId) : (r.only is).only is = r.only is := by funext i; simp only [Asn.only]; split <;> rfl

theorem Delivered.tidy {h : Head} {k l' : List Asn} (hd : Delivered h k l') : ∀ r ∈ l', r.only h.ids = r := by
  have : ∀ r ∈ k.map (Asn.only h.ids), r.only h.ids = r := fun r hr => by obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr; exact only_twice q _
  unfold Delivered at hd
  split at hd
  · exact hd ▸ this
  · exact fun r hr => this r (hd.mem_iff.1 hr)

theorem tidy_err {s : Scan} {e : Err} : Tidy s (.error e) := fun _ h => nomatch h

/-- 意味: `rows` が在れば、`T` に、再帰の作業テーブルの内容として `rows` を加えたもの。無ければ `T` のまま。 -/
def Tables.working (T : Tables) : Option (List (List Value)) → Tables
  | none => T
  | some rows => fun n r => if n = Core.workName then r = .ok (rows.map fun v i => v[i]?) else T n r

theorem Tables.working_twice (T : Tables) (rows : List (List Value)) (b : Option (List (List Value))) :
    (T.working (some rows)).working b = T.working (some (b.getD rows)) := by
  cases b with
  | none => rfl
  | some rows' =>
    funext n r
    simp only [Tables.working, Option.getD_some]
    split <;> rfl

/-- Two places where a query is evaluated: the second has the content of a name under its new name.

意味: 1 つ目の場所でテーブル `n` を読む走査に許される結果が、どれも、2 つ目の場所で、代わりに置いた走査に許されること。`p` を満たす名前についてだけ求める。
再帰の中で、どちらの場所にも同じ作業テーブルが見えているときも、同じことを求める。作業テーブルの内容は、2 つ目の場所にも在る。WITH で見えている問い合わせも、
同じように対応する。2 つ目の場所では、`σ.over` が走査の結果を変えず、`σ.lone` が列の無い 1 行を渡す。 -/
inductive Ctx.Renamed (M : Meaning) (p : String → Bool) (σ : Swap) : Ctx → Ctx → Prop
  | mk {T T' w w'} (f : String → Ctx) : (∀ r, T Core.workName r → T' Core.workName r) →
      (∀ b h n a is, p n = true → ∀ v v' o r, Scan.Ev M (.mk (T.working b) v) o (.table h n a is) r →
        Scan.Ev M (.mk (T'.working b) v') o (σ.scan h n a is) r) →
      (∀ b v o s r, Tidy s r → Scan.Ev M (.mk (T'.working b) v) o s r → Scan.Ev M (.mk (T'.working b) v) o (σ.over s) r) →
      (∀ b v o, InputOf.Ev M (.mk (T'.working b) v) o σ.lone (.ok [.empty])) →
      (∀ n s o c, w.lookup n = some (s, o, c) → s.only p = true ∧ w'.lookup n = some (Scan.rename σ s, o, f n)) →
      (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Renamed M p σ c (f n)) → Ctx.Renamed M p σ (.mk T w) (.mk T' w')

theorem Ctx.Renamed.scan {x y : Ctx} (h : Ctx.Renamed M p σ x y) {hd : Head} {n a : String} {is : List Nat} {o r} (hp : p n = true)
    (hr : Scan.Ev M x o (.table hd n a is) r) : Scan.Ev M y o (σ.scan hd n a is) r := by
  obtain ⟨_, _, h, _, _, _, _⟩ := h; exact h none _ _ _ _ hp _ _ _ _ hr

theorem Ctx.Renamed.work {x y : Ctx} (h : Ctx.Renamed M p σ x y) {r} (hr : x.tables Core.workName r) : y.tables Core.workName r := by
  obtain ⟨_, h, _, _, _, _, _⟩ := h; exact h _ hr

theorem Ctx.Renamed.over {x y : Ctx} (h : Ctx.Renamed M p σ x y) {o s r} (ht : Tidy s r) (hr : Scan.Ev M y o s r) : Scan.Ev M y o (σ.over s) r := by
  obtain ⟨_, _, _, h, _, _, _⟩ := h; exact h none _ _ _ _ ht hr

theorem Ctx.Renamed.lone {x y : Ctx} (h : Ctx.Renamed M p σ x y) {o} : InputOf.Ev M y o σ.lone (.ok [.empty]) := by
  obtain ⟨_, _, _, _, h, _, _⟩ := h; exact h none _ _

/-- Inside a recursion both places see the same working table. -/
theorem Ctx.Renamed.bind {x y : Ctx} (h : Ctx.Renamed M p σ x y) (rows : List (List Value)) : Ctx.Renamed M p σ (x.bind rows) (y.bind rows) := by
  obtain ⟨f, _, h1, ho, hl, h2, h3⟩ := h
  rename_i T T' _ _ _
  refine .mk (T := T.working (some rows)) (T' := T'.working (some rows)) f (fun r hr => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) h2 h3
  · simpa only [Tables.working, ite_true] using hr
  · rw [Tables.working_twice, Tables.working_twice]; exact h1 _
  · rw [Tables.working_twice]; exact ho _
  · rw [Tables.working_twice]; exact hl _

theorem Ctx.Renamed.withs {x y : Ctx} (h : Ctx.Renamed M p σ x y) {n : String} {s o c} (hr : x.withs.lookup n = some (s, o, c)) :
    s.only p = true ∧ ∃ c', y.withs.lookup n = some (Scan.rename σ s, o, c') ∧ Ctx.Renamed M p σ c c' := by
  obtain ⟨f, _, _, _, _, h, h'⟩ := h; exact ⟨(h _ _ _ _ hr).1, f n, (h _ _ _ _ hr).2, h' _ _ _ _ hr⟩

theorem Ctx.Renamed.add {x y : Ctx} (h : Ctx.Renamed M p σ x y) (n : String) (s : Scan) (hs : s.only p = true) (o : Asn) :
    Ctx.Renamed M p σ (x.add n s o) (y.add n (s.rename σ) o) := by
  have h' := h
  obtain ⟨f, hw, h1, ho, hl, h2, h3⟩ := h
  rename_i T T' w w'
  refine .mk (fun m => if m = n then .mk T' w' else f m) hw h1 ho hl (fun m t p c hc => ?_) fun m t p c hc => ?_ <;>
    simp only [Ctx.withs, List.lookup_cons] at hc ⊢ <;> by_cases hm : m = n
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simp [hs]
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h2 _ _ _ _ hc
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using h'
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h3 _ _ _ _ hc

theorem Ctx.Renamed.addAll (o : Asn) : ∀ (es : List (String × Scan)) {x y : Ctx}, Ctx.Renamed M p σ x y → Scan.entriesOnly p es = true →
    Ctx.Renamed M p σ (x.addAll o es) (y.addAll o (Scan.entries σ es))
  | [], _, _, h, _ => by simpa only [Scan.entries, Ctx.addAll, List.foldl_nil] using h
  | (n, s) :: es, _, _, h, hn => by
    simp only [Scan.entriesOnly, Bool.and_eq_true] at hn
    simp only [Scan.entries]
    exact Ctx.Renamed.addAll o es (h.add n s hn.1 o) hn.2

/-- Closes "this part reads only such tables" from the same fact `hn` about the whole. -/
local macro "part" hn:ident : tactic => `(tactic| (
  first
  | exact $hn
  | exact valueArgs_only (by simpa only [Expr.only] using $hn)
  | (try simp only [Expr.only, Expr.onlys, Agg.only, Win.only, Agg.columnsOnly, Scan.sidesOnly, TvfArg.onlys, Scan.only, Bool.and_eq_true,
      List.mem_cons, forall_eq_or_imp, Expr.columnsOnly_iff] at ($hn)
     try simp only [Expr.columnsOnly_iff, Expr.onlys, Bool.and_eq_true]
     first
     | exact $hn
     | exact ($hn).1
     | exact ($hn).2
     | grind)))

theorem Apart.rename {a p : Expr} (h : Apart M a p) : Apart M (a.rename σ) (p.rename σ) := by
  induction h with
  | @sub t k ps i s => cases i <;> simp only [Expr.rename] <;> exact .sub
  | operand hk _ ih => simp only [Expr.rename]; exact .operand hk ih
  | extern hf => simp only [Expr.rename]; exact .extern hf
  | @inside f t as is hf =>
    have h : Expr.renames σ (insideArgs is as) = insideArgs is (Expr.renames σ as) := by
      have h1 : ∀ l : List Expr, List.map (Expr.rename σ) (is.filterMap fun i : Nat => l[i]?) = is.filterMap fun i : Nat => (l.map (Expr.rename σ))[i]? := fun l => by
        simp only [List.map_filterMap, List.getElem?_map]
      unfold insideArgs
      rw [valueArgs_renames, Expr.renames_eq, Expr.renames_eq, List.map_append, h1, List.map_map]
      rfl
    simp only [insideCall, Expr.rename, h]; exact .inside hf
  | call hm _ ih =>
    simp only [Expr.rename]
    exact .call (by rw [valueArgs_renames, Expr.renames_eq]; exact List.mem_map_of_mem hm) ih
  | cast _ ih => simp only [Expr.rename]; exact .cast ih
  | makeStruct hm _ ih => simp only [Expr.rename]; exact .makeStruct (by rw [Expr.renames_eq]; exact List.mem_map_of_mem hm) ih
  | getField _ ih => simp only [Expr.rename]; exact .getField ih
  | withExpr _ ih => simp only [Expr.rename]; exact .withExpr ih

theorem columns_nil {cs : List (Col × Expr)} : Expr.columns σ cs = [] ↔ cs = [] := by rw [Expr.columns_eq]; exact List.map_eq_nil_iff

theorem mem_scalar {e : Expr} : ∀ {as : List TvfArg}, .scalar e ∈ as → .scalar (e.rename σ) ∈ TvfArg.renames σ as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renames, List.mem_cons, TvfArg.scalar.injEq, reduceCtorEq, false_or] at h ⊢
    · exact h.imp (congrArg _) mem_scalar
    all_goals exact mem_scalar h

theorem mem_relation {s : Scan} {cs : List Col} : ∀ {as : List TvfArg}, .relation s cs ∈ as → .relation (s.rename σ) cs ∈ TvfArg.renames σ as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renames, List.mem_cons, TvfArg.relation.injEq, reduceCtorEq, false_or] at h ⊢
    · exact mem_relation h
    · exact h.imp (fun h => ⟨congrArg _ h.1, h.2⟩) mem_relation
    · exact mem_relation h

theorem nullHead (s : Scan) : nullRow (s.rename σ).head = nullRow s.head := by rw [head_rename]

set_option maxHeartbeats 1000000 in
mutual
/-- **A query over tables with other names has the same outcomes.** This half: every outcome stays one.

意味: テーブルの名前を付け替えても、新しい名前に元の内容が付いていれば、式に許される結果は、そのまま許される。 -/
theorem Expr.Ev.rename {x y : Ctx} {o r a res} (h : Expr.Ev M x o r a res) (hc : Ctx.Renamed M p σ x y)
    (hn : a.only p = true) : Expr.Ev M y o r (a.rename σ) res := by
  match h with
  | .lit hv => simp only [Expr.rename]; exact .lit hv
  | .col hv => simp only [Expr.rename]; exact .col hv
  | .outer hv => simp only [Expr.rename]; exact .outer hv
  | .call hz hs hm =>
    simp only [Expr.rename]
    exact .call hz (by rw [valueArgs_renames]; exact hs.rename hc (by part hn)) (by rw [parts_renames]; exact hm)
  | .callErr hz hs => simp only [Expr.rename]; exact .callErr hz (by rw [valueArgs_renames]; exact hs.rename hc (by part hn))
  | .callForm hz hs hm =>
    simp only [Expr.rename]
    exact .callForm hz (by rw [valueArgs_renames]; exact hs.rename hc (by part hn)) (by rw [parts_renames]; exact hm)
  | .conn hf hs hr => simp only [Expr.rename]; exact .conn hf (hs.rename hc (by part hn)) hr
  | .connBad hf hs hm hv => simp only [Expr.rename]; exact .connBad hf (hs.rename hc (by part hn)) hm hv
  | .ifTrue hf h1 h2 => simp only [Expr.rename, Expr.renames]; exact .ifTrue hf (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .ifElse hf h1 hv h2 => simp only [Expr.rename, Expr.renames]; exact .ifElse hf (h1.rename hc (by part hn)) hv (h2.rename hc (by part hn))
  | .ifErr hf h1 => simp only [Expr.rename, Expr.renames]; exact .ifErr hf (h1.rename hc (by part hn))
  | .ifBad hf h1 hv => simp only [Expr.rename, Expr.renames]; exact .ifBad hf (h1.rename hc (by part hn)) hv
  | .first hf h1 => simp only [Expr.rename]; exact .first hf (h1.rename hc (by part hn))
  | .caseNo hf h1 => simp only [Expr.rename]; exact .caseNo hf (h1.rename hc (by part hn))
  | .caseWith hf h1 h2 => simp only [Expr.rename, Expr.renames]; exact .caseWith hf (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .caseErr hf h1 => simp only [Expr.rename, Expr.renames]; exact .caseErr hf (h1.rename hc (by part hn))
  | .early hf hm hp h1 =>
    simp only [Expr.rename]
    exact .early hf (by rw [valueArgs_renames, Expr.renames_eq]; exact List.mem_map_of_mem hm) hp.rename
      (h1.rename hc (hp.only (Expr.onlys_iff.1 (by simpa only [Expr.only] using hn) _ (List.mem_filter.1 hm).1)))
  | .cast h1 hm => simp only [Expr.rename]; exact .cast (h1.rename hc (by part hn)) (by rw [type_rename]; exact hm)
  | .castErr h1 => simp only [Expr.rename]; exact .castErr (h1.rename hc (by part hn))
  | .makeStruct h1 => simp only [Expr.rename]; exact .makeStruct (h1.rename hc (by part hn))
  | .makeErr h1 => simp only [Expr.rename]; exact .makeErr (h1.rename hc (by part hn))
  | .getField h1 hi => simp only [Expr.rename]; exact .getField (h1.rename hc (by part hn)) hi
  | .withExpr h1 => simp only [Expr.rename]; exact .withExpr (h1.rename hc (by part hn))
  | .getNull h1 => simp only [Expr.rename]; exact .getNull (h1.rename hc (by part hn))
  | .getBad h1 hi => simp only [Expr.rename]; exact .getBad (h1.rename hc (by part hn)) hi
  | .getErr h1 => simp only [Expr.rename]; exact .getErr (h1.rename hc (by part hn))
  | .exists hp h1 => simp only [Expr.rename]; exact .exists hp (h1.rename hc (by part hn))
  | .scalarNone hp h1 => simp only [Expr.rename]; exact .scalarNone hp (h1.rename hc (by part hn))
  | .scalarOne hp h1 hv => simp only [Expr.rename]; exact .scalarOne hp (h1.rename hc (by part hn)) (by rw [head_rename]; exact hv)
  | .scalarMany hp h1 => simp only [Expr.rename]; exact .scalarMany hp (h1.rename hc (by part hn))
  | .array hp h1 hv => simp only [Expr.rename]; exact .array hp (h1.rename hc (by part hn)) (by rw [head_rename]; exact hv)
  | .arrayMany hp h1 hv => simp only [Expr.rename]; exact .arrayMany hp (h1.rename hc (by part hn)) hv
  | .in hk h1 hp h2 hv => simp only [Expr.rename]; exact .in hk (h1.rename hc (by part hn)) hp (h2.rename hc (by part hn)) (by rw [head_rename]; exact hv)
  | .inNone hk h1 hp h2 => simp only [Expr.rename]; exact .inNone hk (h1.rename hc (by part hn)) hp (h2.rename hc (by part hn))
  | .inErr hk h1 => simp only [Expr.rename]; exact .inErr hk (h1.rename hc (by part hn))
  | .subErr (i := none) hp h1 => simp only [Expr.rename]; exact .subErr hp (h1.rename hc (by part hn))
  | .subErr (i := some _) hp h1 => simp only [Expr.rename]; exact .subErr hp (h1.rename hc (by part hn))

theorem Exprs.Ev.rename {x y : Ctx} {o r as res} (h : Exprs.Ev M x o r as res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.onlys p as = true) :
    Exprs.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .cons h1 h2 => simp only [Expr.renames]; exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err (by rw [Expr.renames_eq]; exact List.mem_map_of_mem hm) (h1.rename hc (Expr.onlys_iff.1 hn _ hm))

theorem Operands.Ev.rename {x y : Ctx} {o r as res} (h : Operands.Ev M x o r as res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.onlys p as = true) :
    Operands.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .cons h1 h2 => simp only [Expr.renames]; exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))

theorem FirstNonNull.Ev.rename {x y : Ctx} {o r as res} (h : FirstNonNull.Ev M x o r as res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.onlys p as = true) :
    FirstNonNull.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .found h1 => simp only [Expr.renames]; exact .found (h1.rename hc (by part hn))
  | .next h1 h2 => simp only [Expr.renames]; exact .next (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err h1 => simp only [Expr.renames]; exact .err (h1.rename hc (by part hn))

theorem Case.Ev.rename {x y : Ctx} {o r v as res} (h : Case.Ev M x o r v as res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.onlys p as = true) :
    Case.Ev M y o r v (Expr.renames σ as) res := by
  match h with
  | .else h1 => simp only [Expr.renames]; exact .else (h1.rename hc (by part hn))
  | .hit h1 hv h2 => simp only [Expr.renames]; exact .hit (h1.rename hc (by part hn)) hv (h2.rename hc (by part hn))
  | .miss h1 hv h2 => simp only [Expr.renames]; exact .miss (h1.rename hc (by part hn)) hv (by simpa only [Expr.renames] using h2.rename hc (by part hn))
  | .err h1 => simp only [Expr.renames]; exact .err (h1.rename hc (by part hn))
  | .bad h1 hv => simp only [Expr.renames]; exact .bad (h1.rename hc (by part hn)) hv

theorem Computed.Ev.rename {x y : Ctx} {o cs l res} (h : Computed.Ev M x o cs l res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.columnsOnly p cs = true) :
    Computed.Ev M y o (Expr.columns σ cs) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => rw [← columns_ids (σ := σ) cs]; exact .cons (by rw [columns_exprs]; exact h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (by rw [columns_exprs]; exact h1.rename hc (by part hn))

theorem Keep.Ev.rename {x y : Ctx} {o q l res} (h : Keep.Ev M x o q l res) (hc : Ctx.Renamed M p σ x y)
    (hn : ∀ a, q = some a → a.only p = true) :
    Keep.Ev M y o (q.map (Expr.rename σ)) l res := by
  match h with
  | .all => exact .all
  | .nil => exact .nil
  | .yes h1 h2 => exact .yes (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .no h1 hv h2 => exact .no (h1.rename hc (by part hn)) hv (h2.rename hc (by part hn))
  | .err (r := r) hm h1 => exact .err (r := r) hm (h1.rename hc (by part hn))

theorem ArgRows.Ev.rename {x y : Ctx} {o as l res} (h : ArgRows.Ev M x o as l res) (hc : Ctx.Renamed M p σ x y)
    (hn : Expr.onlys p as = true) :
    ArgRows.Ev M y o (Expr.renames σ as) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))

theorem Agg.Ev.rename {x y : Ctx} {o a l res} (h : Agg.Ev M x o a l res) (hc : Ctx.Renamed M p σ x y)
    (hn : a.only p = true) : Agg.Ev M y o (a.rename σ) l res := by
  match h with
  | .mk h1 h2 => simp only [Agg.rename]; exact .mk (h1.rename hc (by part hn)) (by rw [renames_length]; exact h2)
  | .err h1 => simp only [Agg.rename]; exact .err (h1.rename hc (by part hn))

theorem Aggs.Ev.rename {x y : Ctx} {o as l res} (h : Aggs.Ev M x o as l res) (hc : Ctx.Renamed M p σ x y)
    (hn : Agg.columnsOnly p as = true) :
    Aggs.Ev M y o (Agg.columns σ as) l res := by
  match h with
  | .nil => simp only [Agg.columns]; exact .nil
  | .cons h1 h2 => simp only [Agg.columns]; exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err (c := c) hm h1 => exact .err (c := c) (by rw [Agg.columns_eq]; exact List.mem_map_of_mem hm) (h1.rename hc (Agg.columnsOnly_iff.1 hn _ hm))

theorem Groups.Ev.rename {x y : Ctx} {o ids as l ks res} (h : Groups.Ev M x o ids as l ks res) (hc : Ctx.Renamed M p σ x y)
    (hn : Agg.columnsOnly p as = true) :
    Groups.Ev M y o ids (Agg.columns σ as) l ks res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => rw [← aggs_ids (σ := σ) as]; exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))

theorem Win.Ev.rename {x y : Ctx} {o is w l res} (h : Win.Ev M x o is w l res) (hc : Ctx.Renamed M p σ x y)
    (hn : w.only p = true) : Win.Ev M y o is (w.rename σ) l res := by
  match h with
  | .whole h1 h2 => simp only [Win.rename]; exact .whole (h1.rename hc (by part hn)) h2
  | .place h1 h2 h3 h4 => simp only [Win.rename]; exact .place (h1.rename hc (by part hn)) h2 h3 h4
  | .placeErr h1 h2 h3 h4 h5 => simp only [Win.rename]; exact .placeErr (h1.rename hc (by part hn)) h2 h3 h4 h5
  | .frame h1 h2 h3 h4 => simp only [Win.rename]; exact .frame (h1.rename hc (by part hn)) h2 h3 h4
  | .frameErr h1 h2 h3 h4 h5 h6 => simp only [Win.rename]; exact .frameErr (h1.rename hc (by part hn)) h2 h3 h4 h5 h6
  | .err h1 => simp only [Win.rename]; exact .err (h1.rename hc (by part hn))

theorem Parts.Ev.rename {x y : Ctx} {o is w l res} (h : Parts.Ev M x o is w l res) (hc : Ctx.Renamed M p σ x y)
    (hn : w.2.only p = true) :
    Parts.Ev M y o is (w.1, w.2.rename σ) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))

theorem Wins.Ev.rename {x y : Ctx} {o ws l res} (h : Wins.Ev M x o ws l res) (hc : Ctx.Renamed M p σ x y)
    (hn : ∀ w ∈ ws, w.2.2.2.only p = true) :
    Wins.Ev M y o (ws.map (flatRename (σ := σ))) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 => exact .cons h1 (h2.rename hc (by part hn)) (h3.rename hc (by part hn))
  | .err h1 h2 => exact .err h1 (h2.rename hc (by part hn))

theorem Unnest.Ev.rename {x y : Ctx} {o a cs on out l res} (h : Unnest.Ev M x o a cs on out l res) (hc : Ctx.Renamed M p σ x y)
    (hn : a.only p = true ∧ ∀ b, on = some b → b.only p = true) :
    Unnest.Ev M y o (a.rename σ) cs (on.map (Expr.rename σ)) out l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 => exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) (h3.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))
  | .onErr hm h1 h2 => exact .onErr hm (h1.rename hc (by part hn)) (h2.rename hc (by part hn))

theorem Pairs.Ev.rename {x y : Ctx} {o on k n l rs res} (h : Pairs.Ev M x o on k n l rs res) (hc : Ctx.Renamed M p σ x y)
    (hn : ∀ a, on = some a → a.only p = true) :
    Pairs.Ev M y o (on.map (Expr.rename σ)) k n l rs res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))

theorem OnEach.Ev.rename {x y : Ctx} {o on a rs res} (h : OnEach.Ev M x o on a rs res) (hc : Ctx.Renamed M p σ x y)
    (hn : ∀ a, on = some a → a.only p = true) :
    OnEach.Ev M y o (on.map (Expr.rename σ)) a rs res := by
  match h with
  | .cross => exact .cross
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .err hm h1 => exact .err hm (h1.rename hc (by part hn))

theorem Inputs.Ev.rename {x y : Ctx} {o is res} (h : Inputs.Ev M x o is res) (hc : Ctx.Renamed M p σ x y)
    (hn : Scan.sidesOnly p is = true) :
    Inputs.Ev M y o (Scan.sides σ is) res := by
  match h with
  | .nil => simp only [Scan.sides]; exact .nil
  | .cons h1 h2 h3 => simp only [Scan.sides]; exact .cons (h1.rename hc (by part hn)) h2 (h3.rename hc (by part hn))
  | .err (cs := cs) hm h1 => exact .err (cs := cs) (by rw [Scan.sides_eq]; exact List.mem_map_of_mem hm) (h1.rename hc (Scan.sidesOnly_iff.1 hn _ hm))

theorem TvfArgs.Ev.rename {x y : Ctx} {o as res} (h : TvfArgs.Ev M x o as res) (hc : Ctx.Renamed M p σ x y)
    (hn : TvfArg.onlys p as = true) :
    TvfArgs.Ev M y o (TvfArg.renames σ as) res := by
  match h with
  | .nil => simp only [TvfArg.renames]; exact .nil
  | .scalar h1 h2 => simp only [TvfArg.renames]; exact .scalar (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .relation h1 h2 h3 h4 => simp only [TvfArg.renames]; exact .relation (h1.rename hc (by part hn)) h2 h3 (h4.rename hc (by part hn))
  | .model h1 => simp only [TvfArg.renames]; exact .model (h1.rename hc (by part hn))
  | .scalarErr hm h1 => exact .scalarErr (mem_scalar hm) (h1.rename hc (TvfArg.only_scalar hn hm))
  | .relationErr (cs := cs) hm h1 => exact .relationErr (cs := cs) (mem_relation hm) (h1.rename hc (TvfArg.only_relation hn hm))

/-- **A scan over tables with other names has the same outcomes**, in this direction; the other one is the same theorem with the
names put back (`Scan.rename_back`). It holds for any replacement of the scans of tables that keeps their outcomes.

意味: テーブルを読む走査を置き換えても、置き換えたそれぞれに元の結果が許されるなら、全体の走査に許される結果は、そのまま許される。 -/
theorem Scan.Ev.rename {x y : Ctx} {o s res} (h : Scan.Ev M x o s res) (hc : Ctx.Renamed M p σ x y)
    (hn : s.only p = true) : Scan.Ev M y o (s.rename σ) res := by
  match h with
  | .singleRow => simp only [Scan.rename]; exact hc.over (fun _ h r hr => by cases h; rw [List.mem_singleton.1 hr]; funext i; simp [Asn.only, Asn.empty]) .singleRow
  | .table h1 h2 h3 => simp only [Scan.rename]; exact hc.scan (by simpa only [Scan.only] using hn) (.table h1 h2 h3)
  | .tableErr h1 => simp only [Scan.rename]; exact hc.scan (by simpa only [Scan.only] using hn) (.tableErr h1)
  | .filter h1 h2 h3 => simp only [Scan.rename]; exact .filter (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) h3
  | .filterErr h1 h2 => simp only [Scan.rename]; exact .filterErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .project h1 h2 h3 => simp only [Scan.rename]; exact .project (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) h3
  | .projectErr h1 h2 => simp only [Scan.rename]; exact .projectErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .join (on := none) hk h1 h2 h3 h4 =>
    simp only [Scan.rename]
    exact .join hk (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) (by rw [head_rename]; exact h3.rename hc (by part hn)) (by rw [head_rename]; exact h4)
  | .join (on := some _) hk h1 h2 h3 h4 =>
    simp only [Scan.rename]
    exact .join hk (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) (by rw [head_rename]; exact h3.rename hc (by part hn)) (by rw [head_rename]; exact h4)
  | .joinErr (on := none) h1 h2 h3 =>
    simp only [Scan.rename]; exact .joinErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) (by rw [head_rename]; exact h3.rename hc (by part hn))
  | .joinErr (on := some _) h1 h2 h3 =>
    simp only [Scan.rename]; exact .joinErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) (by rw [head_rename]; exact h3.rename hc (by part hn))
  | .aggregate (keys := keys) h1 h2 h3 h4 h5 =>
    simp only [Scan.rename]
    refine hc.over (fun _ h => by cases h; exact h5.tidy) ?_
    exact .aggregate (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn)) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc (by part hn)) h5
  | .keyErr h1 h2 =>
    simp only [Scan.rename]
    exact hc.over tidy_err (.keyErr (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn)))
  | .aggErr h1 h2 h3 h4 =>
    simp only [Scan.rename]
    refine hc.over tidy_err ?_
    exact .aggErr (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn)) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc (by part hn))
  | .analytic h1 h2 h3 => simp only [Scan.rename]; exact .analytic (h1.rename hc (by part hn)) (by rw [groups_flat]; exact h2.rename hc (WinGroup.onlys_iff.1 (by part hn))) h3
  | .analyticErr h1 h2 => simp only [Scan.rename]; exact .analyticErr (h1.rename hc (by part hn)) (by rw [groups_flat]; exact h2.rename hc (WinGroup.onlys_iff.1 (by part hn)))
  | .unionAll h1 h2 => simp only [Scan.rename]; exact .unionAll (h1.rename hc (by part hn)) h2
  | .unionDistinct h1 h2 h3 => simp only [Scan.rename]; exact .unionDistinct (h1.rename hc (by part hn)) h2 h3
  | .setRows h1 h2 h3 =>
    simp only [Scan.rename]
    refine .setRows (by rw [h1, Scan.sides_eq, List.length_map]) (fun j i vs hi hv => ?_) h3
    rw [Scan.sides_eq, List.getElem?_map] at hi
    obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.1 hi
    simp only [Scan.only] at hn
    have h4 := (h2 j i' vs hi' hv).rename hc (by simp only [Scan.sidesOnly, Scan.sidesOnly_iff.1 hn _ (List.mem_of_getElem? hi'), Bool.and_self])
    simpa only [Scan.sides] using h4
  | .unionErr h1 => simp only [Scan.rename]; exact .unionErr (h1.rename hc (by part hn))
  | .array (i := none) (on := none) h1 h2 h3 =>
    simp only [Scan.rename, Expr.renames]
    have h4 := h2.rename hc (by part hn)
    cases h1
    exact .array hc.lone h4 h3
  | .array (i := none) (on := some _) h1 h2 h3 =>
    simp only [Scan.rename, Expr.renames]
    have h4 := h2.rename hc (by part hn)
    cases h1
    exact .array hc.lone h4 h3
  | .array (i := some _) (on := none) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) h3
  | .array (i := some _) (on := some _) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) h3
  | .arrayErr (i := none) (on := none) h1 h2 =>
    simp only [Scan.rename, Expr.renames]
    have h4 := h2.rename hc (by part hn)
    cases h1
    exact .arrayErr hc.lone h4
  | .arrayErr (i := none) (on := some _) h1 h2 =>
    simp only [Scan.rename, Expr.renames]
    have h4 := h2.rename hc (by part hn)
    cases h1
    exact .arrayErr hc.lone h4
  | .arrayErr (i := some _) (on := none) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .arrayErr (i := some _) (on := some _) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .withs h1 h2 => simp only [Scan.rename]; exact .withs (h1.rename (hc.addAll _ _ (by part hn)) (by part hn)) h2
  | .grouping h1 h2 => simp only [Scan.rename]; exact .grouping (h1.rename hc (by part hn)) h2
  | .groupingErr h1 => simp only [Scan.rename]; exact .groupingErr (h1.rename hc (by part hn))
  | .keyed h1 h2 => simp only [Scan.rename]; exact .keyed (h1.rename hc (by part hn)) h2
  | .keyedErr h1 => simp only [Scan.rename]; exact .keyedErr (h1.rename hc (by part hn))
  | .withsErr h1 => simp only [Scan.rename]; exact .withsErr (h1.rename (hc.addAll _ _ (by part hn)) (by part hn))
  | .withRef h1 h2 h3 h4 =>
    simp only [Scan.rename]
    obtain ⟨hs, c, e, hc'⟩ := hc.withs h1
    exact .withRef e (h2.rename hc' hs) (by rw [head_rename]; exact h3) h4
  | .recursive h1 h2 h3 => simp only [Scan.rename]; exact .recursive (h1.rename hc (by part hn)) (h2.rename hc (by part hn)) h3
  | .recursiveBaseErr h1 => simp only [Scan.rename]; exact .recursiveBaseErr (h1.rename hc (by part hn))
  | .recursiveErr h1 h2 => simp only [Scan.rename]; exact .recursiveErr (h1.rename hc (by part hn)) (h2.rename hc (by part hn))
  | .recursiveRef h1 =>
    simp only [Scan.rename]
    cases h1 with
    | table a b c => exact .recursiveRef (.table (hc.work a) b c)
    | tableErr a => exact .recursiveRef (.tableErr (hc.work a))
    | input hm _ => cases hm
  | .withErr h1 h2 => simp only [Scan.rename]; obtain ⟨hs, c, e, hc'⟩ := hc.withs h1; exact .withErr e (h2.rename hc' hs)
  | .tvf h1 h2 h3 h4 h5 => simp only [Scan.rename]; exact .tvf (h1.rename hc (by part hn)) h2 h3 h4 h5
  | .tvfErr h1 h2 => simp only [Scan.rename]; exact .tvfErr (h1.rename hc (by part hn)) h2
  | .tvfArgErr h1 => simp only [Scan.rename]; exact .tvfArgErr (h1.rename hc (by part hn))
  | .orderBy h1 h2 h3 => simp only [Scan.rename]; exact .orderBy (h1.rename hc (by part hn)) h2 h3
  | .limit h1 h2 h3 h4 => simp only [Scan.rename]; exact .limit (h1.rename hc (by part hn)) h2 h3 h4
  | .pivot h1 h2 =>
    have hn' := hn
    simp only [Scan.only, Bool.and_eq_true] at hn'
    have h3 := h2.aggregated hc (by
      simp only [Scan.only, Bool.and_eq_true]; exact ⟨hn'.1.1.1, pivotAggs_only hn'.1.1.2 hn'.1.2 hn'.2 h1⟩) rfl
    simp only [Scan.rename]
    exact .pivot (by rw [pivotAggs_rename, h1]; rfl) h3
  | .unpivot h1 h2 h3 h4 h5 h6 =>
    have hn' := hn
    simp only [Scan.only, Bool.and_eq_true] at hn'
    have h7 := h4.rename hc (passedOn_only hn'.1.1 hn'.2)
    rw [passedOn_rename] at h7
    simp only [Scan.rename]
    exact .unpivot (by rw [lits_rename]; exact h1) (by rw [renames_length]; exact h2) h3 h7 h5 h6
  | .unpivotErr h4 =>
    have hn' := hn
    simp only [Scan.only, Bool.and_eq_true] at hn'
    have h7 := h4.rename hc (passedOn_only hn'.1.1 hn'.2)
    rw [passedOn_rename] at h7
    simp only [Scan.rename]
    exact .unpivotErr h7
  | .sample h1 h2 h3 => simp only [Scan.rename]; exact .sample (h1.rename hc (by part hn)) h2 h3
  | .sampleErr h1 => simp only [Scan.rename]; exact .sampleErr (h1.rename hc (by part hn))
  | .input (s := s) hm h1 =>
    have h2 := h1.rename hc (inputs_only hn hm)
    by_cases ha : ∃ hd j ks as, s = .aggregate hd j ks as
    · obtain ⟨hd, j, ks, as, rfl⟩ := ha
      simp only [Scan.inputs, List.mem_singleton] at hm
      subst hm
      simp only [Scan.rename]
      exact hc.over tidy_err (.input (by simp only [Scan.inputs, List.mem_singleton]) h2)
    · exact .input (mem_inputs hm fun hd j ks as e => ha ⟨hd, j, ks, as, e⟩) h2

/-- The aggregation itself, without what stands in its place. -/
theorem Scan.Ev.aggregated {x y : Ctx} {o s res} (h : Scan.Ev M x o s res) (hc : Ctx.Renamed M p σ x y) (hn : s.only p = true) :
    ∀ {hd i ks as}, s = .aggregate hd i ks as → Scan.Ev M y o (.aggregate hd (i.rename σ) (Expr.columns σ ks) (Agg.columns σ as)) res := by
  match h with
  | .aggregate h1 h2 h3 h4 h5 =>
    have h6 := Scan.Ev.aggregate (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn)) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc (by part hn)) h5
    intro _ _ _ _ hs; cases hs; exact h6
  | .keyErr h1 h2 =>
    have h3 := fun h as => Scan.Ev.keyErr (h := h) (as := as) (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn))
    intro _ _ _ _ hs; cases hs; exact h3 _ _
  | .aggErr h1 h2 h3 h4 =>
    have h6 := fun h => Scan.Ev.aggErr (h := h) (h1.rename hc (by part hn)) (by rw [columns_exprs]; exact h2.rename hc (by part hn)) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc (by part hn))
    intro _ _ _ _ hs; cases hs; exact h6 _
  | .input hm h1 =>
    have h2 := h1.rename hc (inputs_only hn hm)
    intro _ _ _ _ hs; cases hs
    simp only [Scan.inputs, List.mem_singleton] at hm
    subst hm
    exact .input (by simp only [Scan.inputs, List.mem_singleton]) h2
  | .singleRow | .table .. | .tableErr _ | .filter .. | .filterErr .. | .project .. | .projectErr .. | .join .. | .joinErr .. | .analytic .. | .analyticErr ..
  | .unionAll .. | .unionDistinct .. | .setRows .. | .unionErr _ | .array .. | .arrayErr .. | .withs .. | .withsErr _ | .grouping .. | .groupingErr _ | .keyed ..
  | .keyedErr _ | .withRef .. | .withErr .. | .recursive .. | .recursiveBaseErr _ | .recursiveErr .. | .recursiveRef _ | .tvf .. | .tvfErr .. | .tvfArgErr _
  | .pivot .. | .unpivot .. | .unpivotErr _ | .sample .. | .sampleErr _ | .orderBy .. | .limit .. => intro _ _ _ _ hs; cases hs

theorem Rounds.Ev.rename {x y : Ctx} {o st f seen new res} (h : Rounds.Ev M x o st f seen new res) (hc : Ctx.Renamed M p σ x y)
    (hn : Scan.sidesOnly p st = true) :
    Rounds.Ev M y o (Scan.sides σ st) f seen new res := by
  match h with
  | .done => exact .done
  | .next h0 h1 h2 => exact .next h0 (h1.rename (hc.bind _) hn) (h2.rename hc hn)
  | .err h0 h1 => exact .err h0 (h1.rename (hc.bind _) hn)
  | .limit h0 h1 => exact .limit h0 h1

theorem InputOf.Ev.rename {x y : Ctx} {o i res} (h : InputOf.Ev M x o i res) (hc : Ctx.Renamed M p σ x y)
    (hn : ∀ s, i = some s → s.only p = true) :
    InputOf.Ev M y o (i.map (Scan.rename σ)) res := by
  match h with
  | .none => exact .none
  | .some h1 => exact .some (h1.rename hc (by part hn))
end

/-! ## One replacement after another -/

section Twice

set_option linter.unusedSectionVars false

variable {σ τ ρ : Swap} (hb : ∀ h n a is, p n = true → (σ.scan h n a is).rename τ = ρ.scan h n a is)
  (ho : ∀ s, σ.over s = s) (hl : σ.lone = none) (ho' : τ.over = ρ.over) (hl' : τ.lone = ρ.lone)
include hb ho hl ho' hl'

mutual
theorem Expr.rename_twice : ∀ a : Expr, Expr.only p a = true → (a.rename σ).rename τ = a.rename ρ
  | .lit .., _ | .col .., _ => by simp only [Expr.rename]
  | .call _ _ as, h | .makeStruct _ as, h => by simp only [Expr.only] at h; simp only [Expr.rename, Expr.renames_twice as (by grind)]
  | .cast _ a _, h | .getField _ a _, h => by simp only [Expr.only] at h; simp only [Expr.rename, Expr.rename_twice a (by grind)]
  | .withExpr _ vs a b, h => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.columns_twice vs (by grind), Expr.rename_twice a (by grind), Expr.rename_twice b (by grind)]
  | .subquery _ _ _ none s, h => by simp only [Expr.only] at h; simp only [Expr.rename, Scan.rename_twice s (by grind)]
  | .subquery _ _ _ (some a) s, h => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.rename_twice a (by grind), Scan.rename_twice s (by grind)]
theorem Expr.renames_twice : ∀ as : List Expr, Expr.onlys p as = true → Expr.renames τ (Expr.renames σ as) = Expr.renames ρ as
  | [], _ => by simp only [Expr.renames]
  | a :: as, h => by simp only [Expr.onlys, Bool.and_eq_true] at h; simp only [Expr.renames, Expr.rename_twice a (by grind), Expr.renames_twice as (by grind)]
theorem Agg.rename_twice : ∀ a : Agg, Agg.only p a = true → (a.rename σ).rename τ = a.rename ρ
  | .mk _ _ as _ _ _ _ _, h => by simp only [Agg.only] at h; simp only [Agg.rename, Expr.renames_twice as (by grind)]
theorem Agg.renames_twice : ∀ as : List Agg, Agg.onlys p as = true → Agg.renames τ (Agg.renames σ as) = Agg.renames ρ as
  | [], _ => by simp only [Agg.renames]
  | a :: as, h => by simp only [Agg.onlys, Bool.and_eq_true] at h; simp only [Agg.renames, Agg.rename_twice a (by grind), Agg.renames_twice as (by grind)]
theorem Win.rename_twice : ∀ a : Win, Win.only p a = true → (a.rename σ).rename τ = a.rename ρ
  | .mk _ _ as _ _ _, h => by simp only [Win.only] at h; simp only [Win.rename, Expr.renames_twice as (by grind)]
theorem WinGroup.rename_twice : ∀ a : WinGroup, WinGroup.only p a = true → (a.rename σ).rename τ = a.rename ρ
  | .mk _ _ fs, h => by simp only [WinGroup.only] at h; simp only [WinGroup.rename, WinGroup.wins_twice fs (by grind)]
theorem WinGroup.wins_twice : ∀ as : List (Col × Win), WinGroup.winsOnly p as = true → WinGroup.wins τ (WinGroup.wins σ as) = WinGroup.wins ρ as
  | [], _ => by simp only [WinGroup.wins]
  | (_, a) :: as, h => by
    simp only [WinGroup.winsOnly, Bool.and_eq_true] at h
    simp only [WinGroup.wins, Win.rename_twice a (by grind), WinGroup.wins_twice as (by grind)]
theorem WinGroup.renames_twice : ∀ as : List WinGroup, WinGroup.onlys p as = true → WinGroup.renames τ (WinGroup.renames σ as) = WinGroup.renames ρ as
  | [], _ => by simp only [WinGroup.renames]
  | a :: as, h => by
    simp only [WinGroup.onlys, Bool.and_eq_true] at h
    simp only [WinGroup.renames, WinGroup.rename_twice a (by grind), WinGroup.renames_twice as (by grind)]
theorem TvfArg.renames_twice : ∀ as : List TvfArg, TvfArg.onlys p as = true → TvfArg.renames τ (TvfArg.renames σ as) = TvfArg.renames ρ as
  | [], _ => by simp only [TvfArg.renames]
  | .scalar a :: as, h => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, Expr.rename_twice a (by grind), TvfArg.renames_twice as (by grind)]
  | .relation a _ :: as, h => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, Scan.rename_twice a (by grind), TvfArg.renames_twice as (by grind)]
  | .model .. :: as, h => by simp only [TvfArg.onlys] at h; simp only [TvfArg.renames, TvfArg.renames_twice as (by grind)]
theorem Scan.rename_twice : ∀ s : Scan, Scan.only p s = true → (s.rename σ).rename τ = s.rename ρ
  | .singleRow _, _ => by simp only [Scan.rename, ho, ho']
  | .withRef .., _ | .recursiveRef _, _ => by simp only [Scan.rename]
  | .recursive _ b st, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.sides_twice b (by grind), Scan.sides_twice st (by grind)]
  | .table .., h => by simp only [Scan.only] at h; simp only [Scan.rename, hb _ _ _ _ h]
  | .filter _ i p, h => by simp only [Scan.only, Bool.and_eq_true] at h; simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.rename_twice p (by grind)]
  | .project _ cs i, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.columns_twice cs (by grind)]
  | .join _ _ l r none _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice l (by grind), Scan.rename_twice r (by grind)]
  | .join _ _ l r (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice l (by grind), Scan.rename_twice r (by grind), Expr.rename_twice p (by grind)]
  | .aggregate _ i ks as, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.columns_twice ks (by grind), Agg.columns_twice as (by grind), ho, ho']
  | .grouping _ i ks as _ _ b, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.columns_twice ks (by grind), Agg.columns_twice as (by grind), Scan.rename_twice b (by grind)]
  | .keyed _ s b, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice s (by grind), Scan.rename_twice b (by grind)]
  | .analytic _ i gs, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), WinGroup.renames_twice gs (by grind)]
  | .setOp _ _ is, h => by simp only [Scan.only] at h; simp only [Scan.rename, Scan.sides_twice is (by grind)]
  | .array _ none as _ _ none _, h => by simp only [Scan.only] at h; simp only [Scan.rename, hl, hl', Expr.renames_twice as (by grind)]
  | .array _ none as _ _ (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, hl, hl', Expr.renames_twice as (by grind), Expr.rename_twice p (by grind)]
  | .array _ (some i) as _ _ none _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.renames_twice as (by grind)]
  | .array _ (some i) as _ _ (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.renames_twice as (by grind), Expr.rename_twice p (by grind)]
  | .withs _ es q, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.entries_twice es (by grind), Scan.rename_twice q (by grind)]
  | .tvf _ _ _ _ _ as _ _, h => by simp only [Scan.only] at h; simp only [Scan.rename, TvfArg.renames_twice as (by grind)]
  | .orderBy _ i _, h | .limit _ i _ _, h => by simp only [Scan.only] at h; simp only [Scan.rename, Scan.rename_twice i (by grind)]
  | .pivot _ i ks as t vs _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.columns_twice ks (by grind), Agg.renames_twice as (by grind), Expr.rename_twice t (by grind),
      Expr.renames_twice vs (by grind)]
  | .unpivot _ i _ _ ls _ ps _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.renames_twice ls (by grind), Expr.columns_twice ps (by grind)]
  | .sample _ i _ z _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.rename_twice i (by grind), Expr.rename_twice z (by grind)]
theorem Expr.columns_twice : ∀ as : List (Col × Expr), Expr.columnsOnly p as = true → Expr.columns τ (Expr.columns σ as) = Expr.columns ρ as
  | [], _ => by simp only [Expr.columns]
  | (_, a) :: as, h => by
    simp only [Expr.columnsOnly, Bool.and_eq_true] at h
    simp only [Expr.columns, Expr.rename_twice a (by grind), Expr.columns_twice as (by grind)]
theorem Agg.columns_twice : ∀ as : List (Col × Agg), Agg.columnsOnly p as = true → Agg.columns τ (Agg.columns σ as) = Agg.columns ρ as
  | [], _ => by simp only [Agg.columns]
  | (_, a) :: as, h => by
    simp only [Agg.columnsOnly, Bool.and_eq_true] at h
    simp only [Agg.columns, Agg.rename_twice a (by grind), Agg.columns_twice as (by grind)]
theorem Scan.sides_twice : ∀ as : List (Scan × List Col), Scan.sidesOnly p as = true → Scan.sides τ (Scan.sides σ as) = Scan.sides ρ as
  | [], _ => by simp only [Scan.sides]
  | (a, _) :: as, h => by
    simp only [Scan.sidesOnly, Bool.and_eq_true] at h
    simp only [Scan.sides, Scan.rename_twice a (by grind), Scan.sides_twice as (by grind)]
theorem Scan.entries_twice : ∀ as : List (String × Scan), Scan.entriesOnly p as = true → Scan.entries τ (Scan.entries σ as) = Scan.entries ρ as
  | [], _ => by simp only [Scan.entries]
  | (_, a) :: as, h => by
    simp only [Scan.entriesOnly, Bool.and_eq_true] at h
    simp only [Scan.entries, Scan.rename_twice a (by grind), Scan.entries_twice as (by grind)]
end

end Twice

mutual
theorem Expr.rename_id : ∀ a : Expr, a.rename (id : String → String) = a
  | .lit .. | .col .. => by simp only [Expr.rename]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.rename, Expr.renames_id as]
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.rename, Expr.rename_id a]
  | .withExpr _ vs a b => by simp only [Expr.rename, Expr.columns_id vs, Expr.rename_id a, Expr.rename_id b]
  | .subquery _ _ _ none s => by simp only [Expr.rename, Scan.rename_id s]
  | .subquery _ _ _ (some a) s => by
    simp only [Expr.rename, Expr.rename_id a, Scan.rename_id s]
theorem Expr.renames_id : ∀ as : List Expr, Expr.renames (id : String → String) as = as
  | [] => by simp only [Expr.renames]
  | a :: as => by simp only [Expr.renames, Expr.rename_id a, Expr.renames_id as]
theorem Agg.rename_id : ∀ a : Agg, a.rename (id : String → String) = a
  | .mk _ _ as _ _ _ _ _ => by simp only [Agg.rename, Expr.renames_id as]
theorem Agg.renames_id : ∀ as : List Agg, Agg.renames (id : String → String) as = as
  | [] => by simp only [Agg.renames]
  | a :: as => by simp only [Agg.renames, Agg.rename_id a, Agg.renames_id as]
theorem Win.rename_id : ∀ a : Win, a.rename (id : String → String) = a
  | .mk _ _ as _ _ _ => by simp only [Win.rename, Expr.renames_id as]
theorem WinGroup.rename_id : ∀ a : WinGroup, a.rename (id : String → String) = a
  | .mk _ _ fs => by simp only [WinGroup.rename, WinGroup.wins_id fs]
theorem WinGroup.wins_id : ∀ as : List (Col × Win), WinGroup.wins (id : String → String) as = as
  | [] => by simp only [WinGroup.wins]
  | (_, a) :: as => by
    simp only [WinGroup.wins, Win.rename_id a, WinGroup.wins_id as]
theorem WinGroup.renames_id : ∀ as : List WinGroup, WinGroup.renames (id : String → String) as = as
  | [] => by simp only [WinGroup.renames]
  | a :: as => by
    simp only [WinGroup.renames, WinGroup.rename_id a, WinGroup.renames_id as]
theorem TvfArg.renames_id : ∀ as : List TvfArg, TvfArg.renames (id : String → String) as = as
  | [] => by simp only [TvfArg.renames]
  | .scalar a :: as => by
    simp only [TvfArg.renames, Expr.rename_id a, TvfArg.renames_id as]
  | .relation a _ :: as => by
    simp only [TvfArg.renames, Scan.rename_id a, TvfArg.renames_id as]
  | .model .. :: as => by simp only [TvfArg.renames, TvfArg.renames_id as]
theorem Scan.rename_id : ∀ s : Scan, s.rename (id : String → String) = s
  | .singleRow _ => by simp only [Scan.rename, Swap.names_over]
  | .withRef .. | .recursiveRef _ => by simp only [Scan.rename]
  | .recursive _ b st => by simp only [Scan.rename, Scan.sides_id b, Scan.sides_id st]
  | .table .. => by simp only [Scan.rename, Swap.names_scan, id_eq]
  | .filter _ i p => by simp only [Scan.rename, Scan.rename_id i, Expr.rename_id p]
  | .project _ cs i => by
    simp only [Scan.rename, Scan.rename_id i, Expr.columns_id cs]
  | .join _ _ l r none _ => by
    simp only [Scan.rename, Scan.rename_id l, Scan.rename_id r]
  | .join _ _ l r (some p) _ => by
    simp only [Scan.rename, Scan.rename_id l, Scan.rename_id r, Expr.rename_id p]
  | .aggregate _ i ks as => by
    simp only [Scan.rename, Scan.rename_id i, Expr.columns_id ks, Agg.columns_id as, Swap.names_over]
  | .grouping _ i ks as _ _ b => by
    simp only [Scan.rename, Scan.rename_id i, Expr.columns_id ks, Agg.columns_id as, Scan.rename_id b]
  | .keyed _ s b => by
    simp only [Scan.rename, Scan.rename_id s, Scan.rename_id b]
  | .analytic _ i gs => by
    simp only [Scan.rename, Scan.rename_id i, WinGroup.renames_id gs]
  | .setOp _ _ is => by simp only [Scan.rename, Scan.sides_id is]
  | .array _ none as _ _ none _ => by simp only [Scan.rename, Swap.names_lone, Expr.renames_id as]
  | .array _ none as _ _ (some p) _ => by
    simp only [Scan.rename, Swap.names_lone, Expr.renames_id as, Expr.rename_id p]
  | .array _ (some i) as _ _ none _ => by
    simp only [Scan.rename, Scan.rename_id i, Expr.renames_id as]
  | .array _ (some i) as _ _ (some p) _ => by
    simp only [Scan.rename, Scan.rename_id i, Expr.renames_id as, Expr.rename_id p]
  | .withs _ es q => by
    simp only [Scan.rename, Scan.entries_id es, Scan.rename_id q]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.rename, TvfArg.renames_id as]
  | .orderBy _ i _ | .limit _ i _ _ => by simp only [Scan.rename, Scan.rename_id i]
  | .pivot _ i ks as t vs _ => by
    simp only [Scan.rename, Scan.rename_id i, Expr.columns_id ks, Agg.renames_id as, Expr.rename_id t, Expr.renames_id vs]
  | .unpivot _ i _ _ ls _ ps _ => by simp only [Scan.rename, Scan.rename_id i, Expr.renames_id ls, Expr.columns_id ps]
  | .sample _ i _ z _ => by simp only [Scan.rename, Scan.rename_id i, Expr.rename_id z]
theorem Expr.columns_id : ∀ as : List (Col × Expr), Expr.columns (id : String → String) as = as
  | [] => by simp only [Expr.columns]
  | (_, a) :: as => by
    simp only [Expr.columns, Expr.rename_id a, Expr.columns_id as]
theorem Agg.columns_id : ∀ as : List (Col × Agg), Agg.columns (id : String → String) as = as
  | [] => by simp only [Agg.columns]
  | (_, a) :: as => by
    simp only [Agg.columns, Agg.rename_id a, Agg.columns_id as]
theorem Scan.sides_id : ∀ as : List (Scan × List Col), Scan.sides (id : String → String) as = as
  | [] => by simp only [Scan.sides]
  | (a, _) :: as => by
    simp only [Scan.sides, Scan.rename_id a, Scan.sides_id as]
theorem Scan.entries_id : ∀ as : List (String × Scan), Scan.entries (id : String → String) as = as
  | [] => by simp only [Scan.entries]
  | (_, a) :: as => by
    simp only [Scan.entries, Scan.rename_id a, Scan.entries_id as]
end

/-! ## Back to the old names -/

section Back

variable {σ τ : String → String} (hb : ∀ n, p n = true → τ (σ n) = n)
include hb

private theorem back_scan (h : Head) (n a : String) (is : List Nat) (hn : p n = true) :
    ((Swap.names σ).scan h n a is).rename τ = (Swap.names id).scan h n a is := by
  simp only [Swap.names_scan, Scan.rename, hb n hn, id_eq]

theorem Expr.rename_back (a : Expr) (h : a.only p = true) : (a.rename σ).rename τ = a := (Expr.rename_twice (back_scan hb) (Swap.names_over σ) (Swap.names_lone σ) rfl rfl a h).trans (Expr.rename_id a)

theorem Expr.renames_back (as : List Expr) (h : Expr.onlys p as = true) : Expr.renames τ (Expr.renames σ as) = as :=
  (Expr.renames_twice (back_scan hb) (Swap.names_over σ) (Swap.names_lone σ) rfl rfl as h).trans (Expr.renames_id as)

theorem Scan.rename_back (s : Scan) (h : s.only p = true) : (s.rename σ).rename τ = s := (Scan.rename_twice (back_scan hb) (Swap.names_over σ) (Swap.names_lone σ) rfl rfl s h).trans (Scan.rename_id s)

end Back

/-! ## The names after a renaming -/

section Names

set_option linter.unusedSectionVars false

variable {σ : String → String} {q : String → Bool} (hq : ∀ n, p n = true → q (σ n) = true)
include hq

mutual
theorem Expr.rename_only : ∀ a : Expr, Expr.only p a = true → Expr.only q (a.rename σ) = true
  | .lit .., _ | .col .., _ => by simp only [Expr.rename, Expr.only]
  | .call _ _ as, h | .makeStruct _ as, h => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only, Expr.renames_only as (by grind)]
  | .cast _ a _, h | .getField _ a _, h => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only, Expr.rename_only a (by grind)]
  | .withExpr _ vs a b, h => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.only, Bool.and_eq_true, Expr.columns_only vs (by grind), Expr.rename_only a (by grind), Expr.rename_only b (by grind), and_self]
  | .subquery _ _ _ none s, h => by
    simp only [Expr.only] at h
    simp only [Expr.rename, Expr.only, Scan.rename_only s (by grind)]
  | .subquery _ _ _ (some a) s, h => by
    simp only [Expr.only, Bool.and_eq_true] at h
    simp only [Expr.rename, Expr.only, Bool.and_eq_true, Expr.rename_only a (by grind), Scan.rename_only s (by grind), and_self]
theorem Expr.renames_only : ∀ as : List Expr, Expr.onlys p as = true → Expr.onlys q (Expr.renames σ as) = true
  | [], _ => by simp only [Expr.renames, Expr.onlys]
  | a :: as, h => by
    simp only [Expr.onlys, Bool.and_eq_true] at h
    simp only [Expr.renames, Expr.onlys, Bool.and_eq_true, Expr.rename_only a (by grind), Expr.renames_only as (by grind), and_self]
theorem Agg.rename_only : ∀ a : Agg, Agg.only p a = true → Agg.only q (a.rename σ) = true
  | .mk _ _ as _ _ _ _ _, h => by
    simp only [Agg.only] at h
    simp only [Agg.rename, Agg.only, Expr.renames_only as (by grind)]
theorem Agg.renames_only : ∀ as : List Agg, Agg.onlys p as = true → Agg.onlys q (Agg.renames σ as) = true
  | [], _ => by simp only [Agg.renames, Agg.onlys]
  | a :: as, h => by
    simp only [Agg.onlys, Bool.and_eq_true] at h
    simp only [Agg.renames, Agg.onlys, Bool.and_eq_true, Agg.rename_only a (by grind), Agg.renames_only as (by grind), and_self]
theorem Win.rename_only : ∀ a : Win, Win.only p a = true → Win.only q (a.rename σ) = true
  | .mk _ _ as _ _ _, h => by
    simp only [Win.only] at h
    simp only [Win.rename, Win.only, Expr.renames_only as (by grind)]
theorem WinGroup.rename_only : ∀ a : WinGroup, WinGroup.only p a = true → WinGroup.only q (a.rename σ) = true
  | .mk _ _ fs, h => by
    simp only [WinGroup.only] at h
    simp only [WinGroup.rename, WinGroup.only, WinGroup.wins_only fs (by grind)]
theorem WinGroup.wins_only : ∀ as : List (Col × Win), WinGroup.winsOnly p as = true → WinGroup.winsOnly q (WinGroup.wins σ as) = true
  | [], _ => by simp only [WinGroup.wins, WinGroup.winsOnly]
  | (_, a) :: as, h => by
    simp only [WinGroup.winsOnly, Bool.and_eq_true] at h
    simp only [WinGroup.wins, WinGroup.winsOnly, Bool.and_eq_true, Win.rename_only a (by grind), WinGroup.wins_only as (by grind), and_self]
theorem WinGroup.renames_only : ∀ as : List WinGroup, WinGroup.onlys p as = true → WinGroup.onlys q (WinGroup.renames σ as) = true
  | [], _ => by simp only [WinGroup.renames, WinGroup.onlys]
  | a :: as, h => by
    simp only [WinGroup.onlys, Bool.and_eq_true] at h
    simp only [WinGroup.renames, WinGroup.onlys, Bool.and_eq_true, WinGroup.rename_only a (by grind), WinGroup.renames_only as (by grind), and_self]
theorem TvfArg.renames_only : ∀ as : List TvfArg, TvfArg.onlys p as = true → TvfArg.onlys q (TvfArg.renames σ as) = true
  | [], _ => by simp only [TvfArg.renames, TvfArg.onlys]
  | .scalar a :: as, h => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, TvfArg.onlys, Bool.and_eq_true, Expr.rename_only a (by grind), TvfArg.renames_only as (by grind), and_self]
  | .relation a _ :: as, h => by
    simp only [TvfArg.onlys, Bool.and_eq_true] at h
    simp only [TvfArg.renames, TvfArg.onlys, Bool.and_eq_true, Scan.rename_only a (by grind), TvfArg.renames_only as (by grind), and_self]
  | .model .. :: as, h => by
    simp only [TvfArg.onlys] at h
    simp only [TvfArg.renames, TvfArg.onlys, TvfArg.renames_only as (by grind)]
theorem Scan.rename_only : ∀ s : Scan, Scan.only p s = true → Scan.only q (s.rename σ) = true
  | .singleRow _, _ => by simp only [Scan.rename, Swap.names_over, Scan.only]
  | .withRef .., _ | .recursiveRef _, _ => by simp only [Scan.rename, Scan.only]
  | .recursive _ b st, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.sides_only b (by grind), Scan.sides_only st (by grind), and_self]
  | .table .., h => by simp only [Scan.only] at h; simp only [Scan.rename, Swap.names_scan, Scan.only, hq _ h]
  | .filter _ i p, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.rename_only p (by grind), and_self]
  | .project _ cs i, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.columns_only cs (by grind), and_self]
  | .join _ _ l r none _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only l (by grind), Scan.rename_only r (by grind), and_self]
  | .join _ _ l r (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only l (by grind), Scan.rename_only r (by grind), Expr.rename_only p (by grind), and_self]
  | .aggregate _ i ks as, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Swap.names_over, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.columns_only ks (by grind), Agg.columns_only as (by grind), and_self]
  | .grouping _ i ks as _ _ b, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.columns_only ks (by grind), Agg.columns_only as (by grind),
      Scan.rename_only b (by grind), and_self]
  | .keyed _ s b, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only s (by grind), Scan.rename_only b (by grind), and_self]
  | .analytic _ i gs, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), WinGroup.renames_only gs (by grind), and_self]
  | .setOp _ _ is, h => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only, Scan.sides_only is (by grind)]
  | .array _ none as _ _ none _, h => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Swap.names_lone, Scan.only, Expr.renames_only as (by grind)]
  | .array _ none as _ _ (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Swap.names_lone, Scan.only, Bool.and_eq_true, Expr.renames_only as (by grind), Expr.rename_only p (by grind), and_self]
  | .array _ (some i) as _ _ none _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.renames_only as (by grind), and_self]
  | .array _ (some i) as _ _ (some p) _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.renames_only as (by grind), Expr.rename_only p (by grind), and_self]
  | .withs _ es q, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.entries_only es (by grind), Scan.rename_only q (by grind), and_self]
  | .tvf _ _ _ _ _ as _ _, h => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only, TvfArg.renames_only as (by grind)]
  | .orderBy _ i _, h | .limit _ i _ _, h => by
    simp only [Scan.only] at h
    simp only [Scan.rename, Scan.only, Scan.rename_only i (by grind)]
  | .pivot _ i ks as t vs _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.columns_only ks (by grind), Agg.renames_only as (by grind),
      Expr.rename_only t (by grind), Expr.renames_only vs (by grind), and_self]
  | .unpivot _ i _ _ ls _ ps _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.renames_only ls (by grind), Expr.columns_only ps (by grind), and_self]
  | .sample _ i _ z _, h => by
    simp only [Scan.only, Bool.and_eq_true] at h
    simp only [Scan.rename, Scan.only, Bool.and_eq_true, Scan.rename_only i (by grind), Expr.rename_only z (by grind), and_self]
theorem Expr.columns_only : ∀ as : List (Col × Expr), Expr.columnsOnly p as = true → Expr.columnsOnly q (Expr.columns σ as) = true
  | [], _ => by simp only [Expr.columns, Expr.columnsOnly]
  | (_, a) :: as, h => by
    simp only [Expr.columnsOnly, Bool.and_eq_true] at h
    simp only [Expr.columns, Expr.columnsOnly, Bool.and_eq_true, Expr.rename_only a (by grind), Expr.columns_only as (by grind), and_self]
theorem Agg.columns_only : ∀ as : List (Col × Agg), Agg.columnsOnly p as = true → Agg.columnsOnly q (Agg.columns σ as) = true
  | [], _ => by simp only [Agg.columns, Agg.columnsOnly]
  | (_, a) :: as, h => by
    simp only [Agg.columnsOnly, Bool.and_eq_true] at h
    simp only [Agg.columns, Agg.columnsOnly, Bool.and_eq_true, Agg.rename_only a (by grind), Agg.columns_only as (by grind), and_self]
theorem Scan.sides_only : ∀ as : List (Scan × List Col), Scan.sidesOnly p as = true → Scan.sidesOnly q (Scan.sides σ as) = true
  | [], _ => by simp only [Scan.sides, Scan.sidesOnly]
  | (a, _) :: as, h => by
    simp only [Scan.sidesOnly, Bool.and_eq_true] at h
    simp only [Scan.sides, Scan.sidesOnly, Bool.and_eq_true, Scan.rename_only a (by grind), Scan.sides_only as (by grind), and_self]
theorem Scan.entries_only : ∀ as : List (String × Scan), Scan.entriesOnly p as = true → Scan.entriesOnly q (Scan.entries σ as) = true
  | [], _ => by simp only [Scan.entries, Scan.entriesOnly]
  | (_, a) :: as, h => by
    simp only [Scan.entriesOnly, Bool.and_eq_true] at h
    simp only [Scan.entries, Scan.entriesOnly, Bool.and_eq_true, Scan.rename_only a (by grind), Scan.entries_only as (by grind), and_self]
end

end Names

end Flowtract.GoogleSql.Tree
