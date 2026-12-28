import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Calls — a property of every call, and two meanings that agree on such calls

`Expr.calls` and `Scan.calls` look at every function call a statement contains: in nested queries, in WITH queries, also those nobody refers to, in the arguments of aggregates and
window functions, in join conditions and in recursion. `Expr.Ev.agree` and `Scan.Ev.agree`: if two meanings of functions give the same outcomes for the calls that have a property, they give
the same outcomes for every statement in which every call has it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

mutual
/-- 意味: 式の中の関数の呼び出しのどれもが、性質 `p` を持つこと。`p` は、関数と、引数の式の並びについて述べる。 -/
def Expr.calls (p : Fn → List Expr → Bool) : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => p f as && Expr.allCalls p as
  | .cast _ a _ => a.calls p
  | .makeStruct _ as => Expr.allCalls p as
  | .getField _ a _ => a.calls p
  | .withExpr _ vs a b => Expr.columnCalls p vs && a.calls p && b.calls p
  | .subquery _ _ _ none s => s.calls p
  | .subquery _ _ _ (some a) s => a.calls p && s.calls p
def Expr.allCalls (p : Fn → List Expr → Bool) : List Expr → Bool
  | [] => true
  | a :: as => a.calls p && Expr.allCalls p as
/-- 意味: 集約の引数の中の呼び出しのどれもが、性質 `p` を持つこと。 -/
def Agg.calls (p : Fn → List Expr → Bool) : Agg → Bool
  | .mk _ _ as _ _ _ _ _ => Expr.allCalls p as
/-- 意味: 窓関数の引数の中の呼び出しのどれもが、性質 `p` を持つこと。 -/
def Win.calls (p : Fn → List Expr → Bool) : Win → Bool
  | .mk _ _ as _ _ _ => Expr.allCalls p as
def WinGroup.calls (p : Fn → List Expr → Bool) : WinGroup → Bool
  | .mk _ _ fs => WinGroup.winCalls p fs
def WinGroup.winCalls (p : Fn → List Expr → Bool) : List (Col × Win) → Bool
  | [] => true
  | (_, w) :: ws => w.calls p && WinGroup.winCalls p ws
def WinGroup.allCalls (p : Fn → List Expr → Bool) : List WinGroup → Bool
  | [] => true
  | g :: gs => g.calls p && WinGroup.allCalls p gs
def Agg.allCalls (p : Fn → List Expr → Bool) : List Agg → Bool
  | [] => true
  | a :: as => a.calls p && Agg.allCalls p as
def TvfArg.calls (p : Fn → List Expr → Bool) : TvfArg → Bool
  | .scalar e => e.calls p
  | .relation s _ => s.calls p
  | .model _ _ => true
def TvfArg.allCalls (p : Fn → List Expr → Bool) : List TvfArg → Bool
  | [] => true
  | a :: as => a.calls p && TvfArg.allCalls p as
/-- 意味: 問い合わせの中の関数の呼び出しのどれもが、性質 `p` を持つこと。中の問い合わせと、どこからも参照されない WITH の中のものも含む。 -/
def Scan.calls (p : Fn → List Expr → Bool) : Scan → Bool
  | .singleRow _ | .withRef .. | .recursiveRef _ | .table .. => true
  | .recursive _ b st => Scan.sideCalls p b && Scan.sideCalls p st
  | .filter _ i c => i.calls p && c.calls p
  | .project _ cs i => Expr.columnCalls p cs && i.calls p
  | .join _ _ l r none _ => l.calls p && r.calls p
  | .join _ _ l r (some c) _ => l.calls p && r.calls p && c.calls p
  | .aggregate _ i ks as => i.calls p && Expr.columnCalls p ks && Agg.columnCalls p as
  | .grouping _ i ks as _ _ b => i.calls p && Expr.columnCalls p ks && Agg.columnCalls p as && b.calls p
  | .keyed _ s b => s.calls p && b.calls p
  | .analytic _ i gs => i.calls p && WinGroup.allCalls p gs
  | .setOp _ _ is => Scan.sideCalls p is
  | .array _ none as _ _ none _ => Expr.allCalls p as
  | .array _ none as _ _ (some c) _ => Expr.allCalls p as && c.calls p
  | .array _ (some i) as _ _ none _ => i.calls p && Expr.allCalls p as
  | .array _ (some i) as _ _ (some c) _ => i.calls p && Expr.allCalls p as && c.calls p
  | .withs _ es q => Scan.entryCalls p es && q.calls p
  | .tvf _ _ _ _ _ as _ _ => TvfArg.allCalls p as
  | .orderBy _ i _ => i.calls p
  | .limit _ i _ _ => i.calls p
  | .pivot _ i ks as t vs _ => i.calls p && Expr.columnCalls p ks && Agg.allCalls p as && t.calls p && Expr.allCalls p vs
  | .unpivot _ i _ _ ls _ ps _ => i.calls p && Expr.allCalls p ls && Expr.columnCalls p ps
  | .sample _ i _ z _ => i.calls p && z.calls p
def Expr.columnCalls (p : Fn → List Expr → Bool) : List (Col × Expr) → Bool
  | [] => true
  | (_, e) :: cs => e.calls p && Expr.columnCalls p cs
def Agg.columnCalls (p : Fn → List Expr → Bool) : List (Col × Agg) → Bool
  | [] => true
  | (_, a) :: cs => a.calls p && Agg.columnCalls p cs
def Scan.sideCalls (p : Fn → List Expr → Bool) : List (Scan × List Col) → Bool
  | [] => true
  | (s, _) :: is => s.calls p && Scan.sideCalls p is
def Scan.entryCalls (p : Fn → List Expr → Bool) : List (String × Scan) → Bool
  | [] => true
  | (_, s) :: es => s.calls p && Scan.entryCalls p es
end

variable {p : Fn → List Expr → Bool}

theorem Expr.allCalls_iff : ∀ {as : List Expr}, Expr.allCalls p as = true ↔ ∀ a ∈ as, a.calls p = true
  | [] => by simp [Expr.allCalls]
  | a :: as => by simp [Expr.allCalls, Expr.allCalls_iff (as := as)]
theorem Agg.allCalls_iff : ∀ {as : List Agg}, Agg.allCalls p as = true ↔ ∀ a ∈ as, a.calls p = true
  | [] => by simp [Agg.allCalls]
  | a :: as => by simp [Agg.allCalls, Agg.allCalls_iff (as := as)]
theorem TvfArg.allCalls_iff : ∀ {as : List TvfArg}, TvfArg.allCalls p as = true ↔ ∀ a ∈ as, a.calls p = true
  | [] => by simp [TvfArg.allCalls]
  | a :: as => by simp [TvfArg.allCalls, TvfArg.allCalls_iff (as := as)]
theorem Expr.columnCalls_iff : ∀ {cs : List (Col × Expr)}, Expr.columnCalls p cs = true ↔ ∀ a ∈ cs.map (·.2), a.calls p = true
  | [] => by simp [Expr.columnCalls]
  | (_, a) :: as => by simp only [Expr.columnCalls, Bool.and_eq_true, Expr.columnCalls_iff (cs := as), List.map_cons, List.forall_mem_cons]
theorem Agg.columnCalls_iff : ∀ {cs : List (Col × Agg)}, Agg.columnCalls p cs = true ↔ ∀ c ∈ cs, c.2.calls p = true
  | [] => by simp [Agg.columnCalls]
  | (_, a) :: as => by simp only [Agg.columnCalls, Bool.and_eq_true, Agg.columnCalls_iff (cs := as), List.forall_mem_cons]
theorem Scan.sideCalls_iff : ∀ {is : List (Scan × List Col)}, Scan.sideCalls p is = true ↔ ∀ i ∈ is, i.1.calls p = true
  | [] => by simp [Scan.sideCalls]
  | (_, a) :: as => by simp only [Scan.sideCalls, Bool.and_eq_true, Scan.sideCalls_iff (is := as), List.forall_mem_cons]
theorem Scan.entryCalls_iff : ∀ {es : List (String × Scan)}, Scan.entryCalls p es = true ↔ ∀ e ∈ es, e.2.calls p = true
  | [] => by simp [Scan.entryCalls]
  | (_, a) :: as => by simp only [Scan.entryCalls, Bool.and_eq_true, Scan.entryCalls_iff (es := as), List.forall_mem_cons]
theorem WinGroup.winCalls_iff : ∀ {ws : List (Col × Win)}, WinGroup.winCalls p ws = true ↔ ∀ w ∈ ws, w.2.calls p = true
  | [] => by simp [WinGroup.winCalls]
  | (_, a) :: as => by simp only [WinGroup.winCalls, Bool.and_eq_true, WinGroup.winCalls_iff (ws := as), List.forall_mem_cons]
theorem WinGroup.allCalls_flat : ∀ {gs : List WinGroup}, WinGroup.allCalls p gs = true → ∀ q ∈ gs.flatMap WinGroup.flat, q.2.2.2.calls p = true
  | [], _, _, h => by cases h
  | .mk a b fs :: gs, h, q, hq => by
    simp only [WinGroup.allCalls, WinGroup.calls, Bool.and_eq_true] at h
    rcases List.mem_append.1 (List.flatMap_cons .. ▸ hq) with hq | hq
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq; exact WinGroup.winCalls_iff.1 h.1 w hw
    · exact WinGroup.allCalls_flat h.2 q hq

/-- 意味: 問い合わせの見る `WITH` の問い合わせのどれもで、中の呼び出しのどれもが、性質 `p` を持つこと。 -/
inductive Ctx.Calls (p : Fn → List Expr → Bool) : Ctx → Prop
  | mk {T w} : (∀ n s o c, w.lookup n = some (s, o, c) → s.calls p = true) → (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Calls p c) → Ctx.Calls p (.mk T w)

theorem Ctx.Calls.nil {T : Tables} : (Ctx.mk T []).Calls p := .mk nofun nofun

theorem Ctx.Calls.query {x : Ctx} (h : x.Calls p) {n s o c} (hr : x.withs.lookup n = some (s, o, c)) : s.calls p = true ∧ c.Calls p := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1 _ _ _ _ hr, h2 _ _ _ _ hr⟩

theorem Ctx.Calls.bind {x : Ctx} (h : x.Calls p) (rows : List (List Value)) : (x.bind rows).Calls p := by
  obtain ⟨h1, h2⟩ := h; exact .mk h1 h2

theorem Ctx.Calls.addAll (o : Asn) : ∀ (es : List (String × Scan)) {x : Ctx}, (∀ e ∈ es, e.2.calls p = true) → x.Calls p → (x.addAll o es).Calls p
  | [], _, _, h => h
  | e :: es, x, he, h => by
    refine Ctx.Calls.addAll o es (fun e' h' => he e' (List.mem_cons_of_mem _ h')) ?_
    have h' := h
    obtain ⟨h1, h2⟩ := h
    refine .mk (fun m s q c hc => ?_) fun m s q c hc => ?_ <;> simp only [Ctx.withs, List.lookup_cons] at hc <;> split at hc
    · cases hc; exact he e List.mem_cons_self
    · exact h1 _ _ _ _ hc
    · cases hc; exact h'
    · exact h2 _ _ _ _ hc

theorem whereSame_calls (hs : ∀ as, p sameFn as = true) {a b : Agg} {t v : Expr} (ha : a.calls p = true) (ht : t.calls p = true) (hv : v.calls p = true)
    (h : a.whereSame t v = some b) : b.calls p = true := by
  obtain ⟨f, ty, as, d, n, hav, is, l⟩ := a
  cases hav with
  | some _ => cases h
  | none =>
    cases h
    simp only [Agg.calls, Expr.allCalls_iff] at ha ⊢
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact ha e (List.mem_of_mem_take he)
    rcases List.mem_cons.1 he with rfl | he
    · simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls, ht, hv, and_true, and_self]; exact hs _
    · exact ha e (List.mem_of_mem_drop he)

theorem pivotAggs_calls (hs : ∀ as, p sameFn as = true) {calls : List Agg} {t : Expr} {vs : List Expr} (hc : ∀ a ∈ calls, a.calls p = true) (ht : t.calls p = true)
    (hv : ∀ v ∈ vs, v.calls p = true) : ∀ {cs : List (Col × Int × Int)} {as : List (Col × Agg)}, pivotAggs calls t vs cs = some as →
    ∀ c ∈ as, c.2.calls p = true
  | [], as, h, c, hm => by cases h; cases hm
  | (d, i, j) :: cs, as, h, c, hm => by
    simp only [pivotAggs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨a0, h1, v0, h2, b, h3, rfl⟩, bs, h4, rfl⟩ := h
    rcases List.mem_cons.1 hm with hm | hm
    · subst hm; exact whereSame_calls hs (hc _ (List.mem_of_getElem? h1)) ht (hv _ (List.mem_of_getElem? h2)) h3
    · exact pivotAggs_calls hs hc ht hv h4 c hm

/-- 意味: `M'` で許される結果が、性質 `p` を持つ呼び出しでは、どれも `M` でも許され、関数の呼び出しのほかの意味が同じであること。引数の値は、同じ引数の式に許される、別の値で
あってもよい。 -/
structure Meaning.Agree (p : Fn → List Expr → Bool) (M' M : Meaning) : Prop where
  scalar : ∀ {f as x o r t vs res}, p f as = true → Exprs.Ev M x o r (valueArgs as) (.ok vs) → M'.scalar f (as.filterMap partOf) t vs res →
    ∃ us, Exprs.Ev M x o r (valueArgs as) (.ok us) ∧ M.scalar f (as.filterMap partOf) t us res
  same : ∀ as, p sameFn as = true
  form : M'.form = M.form
  cast : M'.cast = M.cast
  agg : M'.agg = M.agg
  win : M'.win = M.win
  pos : M'.pos = M.pos
  tvf : M'.tvf = M.tvf
  apart : M'.apart = M.apart
  inside : ∀ {f as is}, M'.inside f is → p f as = true → M.inside f is ∧ p f.inside (insideArgs is as) = true

variable {M' M : Meaning}

/-- What an expression computes on its own is part of it. -/
theorem Apart.calls {a q : Expr} (hi : ∀ {f as is}, M.inside f is → p f as = true → p f.inside (insideArgs is as) = true) (h : Apart M a q) (ha : a.calls p = true) :
    q.calls p = true := by
  induction h with
  | sub | extern => exact ha
  | operand _ _ ih => simp only [Expr.calls, Bool.and_eq_true] at ha; exact ih ha.1
  | call hm _ ih => simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at ha; exact ih (ha.2 _ (List.mem_filter.1 hm).1)
  | makeStruct hm _ ih => simp only [Expr.calls, Expr.allCalls_iff] at ha; exact ih (ha _ hm)
  | cast _ ih | getField _ ih => simp only [Expr.calls] at ha; exact ih ha
  | withExpr _ ih => simp only [Expr.calls, Bool.and_eq_true] at ha; exact ih ha.2
  | inside h =>
    simp only [insideCall, Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at ha ⊢
    refine ⟨hi h ha.1, fun b hb => ?_⟩
    rcases insideArgs_mem hb with ⟨_, _, rfl⟩ | hb
    · rfl
    · exact ha.2 _ (List.mem_filter.1 hb).1

theorem Apart.agree (hM : Meaning.Agree p M' M) {a q : Expr} (h : Apart M' a q) (ha : a.calls p = true) : Apart M a q := by
  induction h with
  | sub => exact .sub
  | operand hk _ ih => simp only [Expr.calls, Bool.and_eq_true] at ha; exact .operand hk (ih ha.1)
  | extern h => exact .extern (hM.apart ▸ h)
  | call hm _ ih => simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at ha; exact .call hm (ih (ha.2 _ (List.mem_filter.1 hm).1))
  | cast _ ih => simp only [Expr.calls] at ha; exact .cast (ih ha)
  | makeStruct hm _ ih => simp only [Expr.calls, Expr.allCalls_iff] at ha; exact .makeStruct hm (ih (ha _ hm))
  | getField _ ih => simp only [Expr.calls] at ha; exact .getField (ih ha)
  | withExpr _ ih => simp only [Expr.calls, Bool.and_eq_true] at ha; exact .withExpr (ih ha.2)
  | inside h => simp only [Expr.calls, Bool.and_eq_true] at ha; exact .inside (hM.inside h ha.1).1

theorem valueArgs_calls {as : List Expr} (h : ∀ a ∈ as, a.calls p = true) : ∀ a ∈ valueArgs as, a.calls p = true := fun a ha => h a (List.mem_filter.1 ha).1

theorem some_calls {a : Expr} (h : a.calls p = true) : ∀ b, some a = some b → b.calls p = true := fun _ e => Option.some.inj e ▸ h

theorem agg_calls {as : List (Col × Agg)} (h : ∀ c ∈ as, c.2.calls p = true) {c a} (hm : (c, a) ∈ as) : a.calls p = true := h _ hm

theorem side_calls {is : List (Scan × List Col)} (h : ∀ i ∈ is, i.1.calls p = true) {s cs} (hm : (s, cs) ∈ is) : s.calls p = true := h _ hm

theorem head_calls {s : Scan} (h : s.calls p = true) : ∀ i, some s = some i → i.calls p = true := fun _ e => Option.some.inj e ▸ h

theorem Scan.calls_join {h : Head} {k : String} {l r : Scan} {on : Option Expr} {u} :
    (Scan.join h k l r on u).calls p = true ↔ l.calls p = true ∧ r.calls p = true ∧ ∀ a, on = some a → a.calls p = true := by
  cases on <;> simp [Scan.calls, and_assoc]

theorem Scan.calls_array {h : Head} {i : Option Scan} {as cs off on out} :
    (Scan.array h i as cs off on out).calls p = true ↔ (∀ s, i = some s → s.calls p = true) ∧ (∀ a ∈ as, a.calls p = true) ∧ ∀ a, on = some a → a.calls p = true := by
  cases i <;> cases on <;> simp [Scan.calls, Expr.allCalls_iff, and_assoc]

theorem inputs_calls {s i : Scan} (hs : s.calls p = true) (hi : i ∈ s.inputs) : i.calls p = true := by
  unfold Scan.inputs at hi
  split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals first
    | (rcases hi with rfl | rfl <;> first | exact (Scan.calls_join.1 hs).1 | exact (Scan.calls_join.1 hs).2.1)
    | (subst hi; first
        | exact (Scan.calls_array.1 hs).1 _ rfl
        | (simp only [Scan.calls, Bool.and_eq_true] at hs; first | exact hs | exact hs.1 | exact hs.2 | exact hs.1.1))

theorem sub_calls {t k ps i} {s : Scan} (h : (Expr.subquery t k ps i s).calls p = true) : s.calls p = true := by
  cases i <;> simp only [Expr.calls, Bool.and_eq_true] at h
  · exact h
  · exact h.2

theorem passedOn_calls {h i vs c ls as ps n} (ha : (Scan.unpivot h i vs c ls as ps n).calls p = true) : (passedOn i ps).calls p = true := by
  simp only [Scan.calls, Bool.and_eq_true, passedOn] at ha ⊢; exact ⟨ha.2, ha.1.1⟩

/-- The first of the rules whose premises are among the hypotheses. -/
local macro "by_rule" "[" cs:ident,* "]" : tactic => `(tactic| first $[| (apply $cs <;> solve_by_elim (maxDepth := 6) [some_calls, agg_calls, side_calls, valueArgs_calls, Ctx.Calls.bind, WinGroup.allCalls_flat, head_calls])]*)

/-- Every relation of the meaning, by induction over all of them. `r`: the recursor of the one that is wanted. -/
local macro "in_calls" r:ident p:ident M':ident M:ident hM:ident : tactic => `(tactic| (
  apply @$r $M'
    (fun x o r a res _ => a.calls $p = true → Ctx.Calls $p x → Expr.Ev $M x o r a res)
    (fun x o r as res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → Exprs.Ev $M x o r as res)
    (fun x o r as res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → Operands.Ev $M x o r as res)
    (fun x o r as res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → FirstNonNull.Ev $M x o r as res)
    (fun x o r v as res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → Case.Ev $M x o r v as res)
    (fun x o cs l res _ => (∀ a ∈ cs.map (·.2), a.calls $p = true) → Ctx.Calls $p x → Computed.Ev $M x o cs l res)
    (fun x o c l res _ => (∀ a, c = some a → a.calls $p = true) → Ctx.Calls $p x → Keep.Ev $M x o c l res)
    (fun x o as l res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → ArgRows.Ev $M x o as l res)
    (fun x o a l res _ => a.calls $p = true → Ctx.Calls $p x → Agg.Ev $M x o a l res)
    (fun x o as l res _ => (∀ c ∈ as, c.2.calls $p = true) → Ctx.Calls $p x → Aggs.Ev $M x o as l res)
    (fun x o i as l k res _ => (∀ c ∈ as, c.2.calls $p = true) → Ctx.Calls $p x → Groups.Ev $M x o i as l k res)
    (fun x o i w l res _ => w.calls $p = true → Ctx.Calls $p x → Win.Ev $M x o i w l res)
    (fun x o i w l res _ => w.2.calls $p = true → Ctx.Calls $p x → Parts.Ev $M x o i w l res)
    (fun x o ws l res _ => (∀ w ∈ ws, w.2.2.2.calls $p = true) → Ctx.Calls $p x → Wins.Ev $M x o ws l res)
    (fun x o a i c b l res _ => a.calls $p = true → (∀ a, c = some a → a.calls $p = true) → Ctx.Calls $p x → Unnest.Ev $M x o a i c b l res)
    (fun x o c k n l r res _ => (∀ a, c = some a → a.calls $p = true) → Ctx.Calls $p x → Pairs.Ev $M x o c k n l r res)
    (fun x o c a l res _ => (∀ a, c = some a → a.calls $p = true) → Ctx.Calls $p x → OnEach.Ev $M x o c a l res)
    (fun x o is res _ => (∀ i ∈ is, i.1.calls $p = true) → Ctx.Calls $p x → Inputs.Ev $M x o is res)
    (fun x o is n l r res _ => (∀ i ∈ is, i.1.calls $p = true) → Ctx.Calls $p x → Rounds.Ev $M x o is n l r res)
    (fun x o as res _ => (∀ a ∈ as, a.calls $p = true) → Ctx.Calls $p x → TvfArgs.Ev $M x o as res)
    (fun x o s res _ => s.calls $p = true → Ctx.Calls $p x → Scan.Ev $M x o s res)
    (fun x o s res _ => (∀ i, s = some i → i.calls $p = true) → Ctx.Calls $p x → InputOf.Ev $M x o s res)
  case t => assumption
  case call =>
    intro x o r f t as vs res hn _ hm ih ha hx
    simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at ha
    obtain ⟨us, h1, h2⟩ := ($hM).scalar ha.1 (ih (valueArgs_calls ha.2) hx) hm
    exact .call hn h1 h2
  case early =>
    intro x o r f t as a q e hf hm hp _ ih ha hx
    simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at ha
    exact .early hf hm (hp.agree $hM (valueArgs_calls ha.2 _ hm)) (ih (hp.calls (fun h h' => (($hM).inside h h').2) (valueArgs_calls ha.2 _ hm)) hx)
  case mk =>
    intro x o f t as d n hv is l rows vs res _ h ih ha hx
    simp only [Agg.calls, Expr.allCalls_iff] at ha
    refine .mk (ih ha hx) ?_
    unfold Called at h ⊢; rwa [($hM).agg] at h
  case withRef => exact fun h _ h2 h3 ih _ hx => .withRef h (ih (hx.query h).1 (hx.query h).2) h2 h3
  case withErr => exact fun h _ ih _ hx => .withErr h (ih (hx.query h).1 (hx.query h).2)
  case withs =>
    intro x o h es q l l' _ h2 ih ha hx
    simp only [Scan.calls, Bool.and_eq_true, Scan.entryCalls_iff] at ha
    exact .withs (ih ha.2 (hx.addAll o es ha.1)) h2
  case withsErr =>
    intro x o h es q e _ ih ha hx
    simp only [Scan.calls, Bool.and_eq_true, Scan.entryCalls_iff] at ha
    exact .withsErr (ih ha.2 (hx.addAll o es ha.1))
  case pivot =>
    intro x o h i ks calls t vs cs as res hp _ ih ha hx
    simp only [Scan.calls, Bool.and_eq_true, Expr.allCalls_iff, Agg.allCalls_iff] at ha
    refine .pivot hp (ih ?_ hx)
    simp only [Scan.calls, Bool.and_eq_true, Agg.columnCalls_iff]
    exact ⟨⟨ha.1.1.1.1, ha.1.1.1.2⟩, pivotAggs_calls ($hM).same ha.1.1.2 ha.1.2 ha.2 hp⟩
  case setRows =>
    intro x o h k is vss ds h1 _ h2 ih ha hx
    simp only [Scan.calls, Scan.sideCalls_iff] at ha
    refine .setRows h1 (fun j i vs h h' => ih j i vs h h' (fun s hm => ?_) hx) h2
    cases List.mem_singleton.1 hm; exact ha _ (List.mem_of_getElem? h)
  case input =>
    intro x o s i e hm _ ih ha hx
    exact .input hm (ih (inputs_calls ha hm) hx)
  case subErr => exact fun hp _ ih ha hx => .subErr hp (ih (sub_calls ha) hx)
  case scalarErr => exact fun hm _ ih ha hx => .scalarErr hm (ih (by simpa only [TvfArg.calls] using ha _ hm) hx)
  case relationErr => exact fun hm _ ih ha hx => .relationErr hm (ih (by simpa only [TvfArg.calls] using ha _ hm) hx)
  case table => exact fun h1 h2 h3 _ _ => .table h1 h2 h3
  case tableErr => exact fun h1 _ _ => .tableErr h1
  case unpivot => exact fun h1 h2 h3 _ h4 h5 ih ha hx => .unpivot h1 h2 h3 (ih (passedOn_calls ha) hx) h4 h5
  case unpivotErr => exact fun _ ih ha hx => .unpivotErr (ih (passedOn_calls ha) hx)
  all_goals
    obtain ⟨_, _, h2, h3, h4, h5, h6, h7, h8⟩ := $hM
    intros
    rename_i ha hx
    simp only [h2, h3, h4, h5, h6, h7] at *
    try simp only [Expr.calls, Expr.allCalls_iff, Expr.columnCalls_iff, Agg.columnCalls_iff, Agg.calls, Win.calls, Scan.calls_join, Scan.calls_array, Scan.calls, Scan.sideCalls_iff,
      TvfArg.calls, TvfArg.allCalls_iff, Bool.and_eq_true, List.forall_mem_cons, and_assoc] at ha
    iterate 5 (try (have hb := ha.1; replace ha := ha.2))
    by_rule [
      Expr.Ev.lit, Expr.Ev.col, Expr.Ev.outer, Expr.Ev.callErr, Expr.Ev.callForm, Expr.Ev.conn, Expr.Ev.connBad, Expr.Ev.ifTrue, Expr.Ev.ifElse,
      Expr.Ev.ifErr, Expr.Ev.ifBad, Expr.Ev.first, Expr.Ev.caseNo, Expr.Ev.caseWith, Expr.Ev.caseErr, Expr.Ev.cast, Expr.Ev.castErr,
      Expr.Ev.makeStruct, Expr.Ev.makeErr, Expr.Ev.getField, Expr.Ev.getNull, Expr.Ev.getBad, Expr.Ev.getErr, Expr.Ev.withExpr, Expr.Ev.exists,
      Expr.Ev.scalarNone, Expr.Ev.scalarOne, Expr.Ev.scalarMany, Expr.Ev.array, Expr.Ev.arrayMany, Expr.Ev.in, Expr.Ev.inNone, Expr.Ev.inErr,
      Expr.Ev.subErr, Exprs.Ev.nil, Exprs.Ev.cons, Exprs.Ev.err, Operands.Ev.nil, Operands.Ev.cons, FirstNonNull.Ev.nil, FirstNonNull.Ev.found,
      FirstNonNull.Ev.next, FirstNonNull.Ev.err, Case.Ev.else, Case.Ev.hit, Case.Ev.miss, Case.Ev.err, Case.Ev.bad, Computed.Ev.nil, Computed.Ev.cons,
      Computed.Ev.err, Keep.Ev.all, Keep.Ev.nil, Keep.Ev.yes, Keep.Ev.no, Keep.Ev.err, ArgRows.Ev.nil, ArgRows.Ev.cons, ArgRows.Ev.err, Agg.Ev.err,
      Aggs.Ev.nil, Aggs.Ev.cons, Aggs.Ev.err, Groups.Ev.nil, Groups.Ev.cons, Groups.Ev.err, Win.Ev.whole, Win.Ev.place, Win.Ev.placeErr, Win.Ev.frame,
      Win.Ev.frameErr, Win.Ev.err, Parts.Ev.nil, Parts.Ev.cons, Parts.Ev.err, Wins.Ev.nil, Wins.Ev.cons, Wins.Ev.err, Unnest.Ev.nil, Unnest.Ev.cons,
      Unnest.Ev.err, Unnest.Ev.onErr, Pairs.Ev.nil, Pairs.Ev.cons, Pairs.Ev.err, OnEach.Ev.cross, OnEach.Ev.nil, OnEach.Ev.cons, OnEach.Ev.err,
      Inputs.Ev.nil, Inputs.Ev.cons, Inputs.Ev.err, Rounds.Ev.done, Rounds.Ev.next, Rounds.Ev.err, Rounds.Ev.limit, TvfArgs.Ev.nil, TvfArgs.Ev.scalar,
      TvfArgs.Ev.relation, TvfArgs.Ev.model, TvfArgs.Ev.scalarErr, TvfArgs.Ev.relationErr, Scan.Ev.singleRow, Scan.Ev.filter, Scan.Ev.filterErr,
      Scan.Ev.project, Scan.Ev.projectErr, Scan.Ev.join, Scan.Ev.joinErr, Scan.Ev.aggregate, Scan.Ev.keyErr, Scan.Ev.aggErr, Scan.Ev.analytic,
      Scan.Ev.analyticErr, Scan.Ev.unionAll, Scan.Ev.unionDistinct, Scan.Ev.setRows, Scan.Ev.unionErr, Scan.Ev.array, Scan.Ev.arrayErr, Scan.Ev.withs,
      Scan.Ev.grouping, Scan.Ev.groupingErr, Scan.Ev.keyed, Scan.Ev.keyedErr, Scan.Ev.withsErr, Scan.Ev.recursive, Scan.Ev.recursiveBaseErr,
      Scan.Ev.recursiveErr, Scan.Ev.recursiveRef, Scan.Ev.tvf, Scan.Ev.tvfErr, Scan.Ev.tvfArgErr, Scan.Ev.pivot, Scan.Ev.unpivot, Scan.Ev.unpivotErr,
      Scan.Ev.sample, Scan.Ev.sampleErr, Scan.Ev.orderBy, Scan.Ev.limit, Scan.Ev.input, InputOf.Ev.none, InputOf.Ev.some, Expr.Ev.call]))

/-- 題名: 呼び出しのどれでも同じ結果を許す 2 つの関数の意味は、式全体でも同じ結果を許す（1 つの向き）

変数:
* `p` — 呼び出しの性質
* `M'` — 許される結果の多い、関数の意味
* `M` — 性質を持つ呼び出しでは、`M'` で許される結果をどれも許す、関数の意味
* `x` — 式を評価する場所
* `o` — 外側の行
* `r` — いまの行
* `a` — 式
* `res` — 結果 -/
theorem Expr.Ev.agree (hM : Meaning.Agree p M' M) {x : Ctx} {o r a res} (h : Expr.Ev M' x o r a res) (ha : a.calls p = true) (hx : x.Calls p) : Expr.Ev M x o r a res := by
  revert ha hx; in_calls Expr.Ev.rec p M' M hM

/-- 題名: 呼び出しのどれでも同じ結果を許す 2 つの関数の意味は、中の問い合わせも含めて、問い合わせ全体でも同じ結果を許す（1 つの向き）

変数:
* `p` — 呼び出しの性質
* `M'` — 許される結果の多い、関数の意味
* `M` — 性質を持つ呼び出しでは、`M'` で許される結果をどれも許す、関数の意味
* `x` — テーブルの内容と、`WITH` で名付けた問い合わせ
* `o` — 外側の行
* `s` — 問い合わせ
* `res` — 結果 -/
theorem Scan.Ev.agree (hM : Meaning.Agree p M' M) {x : Ctx} {o s res} (h : Scan.Ev M' x o s res) (hs : s.calls p = true) (hx : x.Calls p) : Scan.Ev M x o s res := by
  revert hs hx; in_calls Scan.Ev.rec p M' M hM

theorem Stmt.Ev.agree (hM : Meaning.Agree p M' M) {T : Tables} {q : Stmt} {res} (h : Stmt.Ev M' T q res) (hq : q.scan.calls p = true) : Stmt.Ev M T q res := by
  cases h with
  | rows h1 h2 h3 => exact .rows (h1.agree hM hq .nil) h2 h3
  | err h => exact .err (h.agree hM hq .nil)

end Flowtract.GoogleSql.Tree
