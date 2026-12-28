import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceTime — whether the time matters to a statement is seen from the functions it calls

`World.Timeless` asks of a statement that what it can do at any time it can do under one meaning. `Expr.Ev.still` derives this: if two meanings agree on every function but those of a list `p`
(CURRENT_DATE and the like), an expression that calls none of `p` has the same outcomes under both. It holds for every query inside the expression.

* `Expr.Avoids p`, `Scan.Avoids p` — the expression calls no function of `p`, at any depth; PIVOT and UNPIVOT are looked into, too.
* `Command.Avoids p` — the same for a statement on tables.
* `Meaning.Agrees p`, `World.Agrees p` — the meanings differ only on `p`. For a world it is a premise: that the other functions do not depend on the time is a fact about their meaning.
* `timeless_eval`, `timeless_given`, `timeless_step` — for a condition, an assigned value and a statement on tables: the premises of `straight_sim`.

A body of a function that the script defines counts too: a function whose body calls one of `p` has to be in `p` (`DefsAvoid`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- The function PIVOT compares with (`Agg.whereSame`). -/
def sameFn : Fn := ⟨"GoogleSQL:$is_not_distinct_from", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

mutual
/-- 意味: 式の中のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def Expr.Avoids (p : Fn → Prop) : Expr → Prop
  | .lit .. | .col .. => True
  | .call f _ as => ¬ p f ∧ Exprs.Avoids p as
  | .makeStruct _ as => Exprs.Avoids p as
  | .cast _ a _ | .getField _ a _ => a.Avoids p
  | .withExpr _ _ _ b => b.Avoids p
  | .subquery _ _ _ i s => Expr.Avoids? p i ∧ s.Avoids p
def Exprs.Avoids (p : Fn → Prop) : List Expr → Prop
  | [] => True
  | a :: as => a.Avoids p ∧ Exprs.Avoids p as
def Expr.Avoids? (p : Fn → Prop) : Option Expr → Prop
  | none => True
  | some a => a.Avoids p
def Computed.Avoids (p : Fn → Prop) : List (Col × Expr) → Prop
  | [] => True
  | (_, a) :: as => a.Avoids p ∧ Computed.Avoids p as
def Agg.Avoids (p : Fn → Prop) : Agg → Prop
  | .mk _ _ as _ _ _ _ _ => Exprs.Avoids p as
def Aggs.Avoids (p : Fn → Prop) : List (Col × Agg) → Prop
  | [] => True
  | (_, a) :: rest => a.Avoids p ∧ Aggs.Avoids p rest
def Calls.Avoids (p : Fn → Prop) : List Agg → Prop
  | [] => True
  | a :: rest => a.Avoids p ∧ Calls.Avoids p rest
def Win.Avoids (p : Fn → Prop) : Win → Prop
  | .mk _ _ as _ _ _ => Exprs.Avoids p as
def Wins.Avoids (p : Fn → Prop) : List (Col × Win) → Prop
  | [] => True
  | (_, w) :: rest => w.Avoids p ∧ Wins.Avoids p rest
def Groups.Avoids (p : Fn → Prop) : List WinGroup → Prop
  | [] => True
  | .mk _ _ fs :: rest => Wins.Avoids p fs ∧ Groups.Avoids p rest
def Args.Avoids (p : Fn → Prop) : List TvfArg → Prop
  | [] => True
  | .scalar a :: rest => a.Avoids p ∧ Args.Avoids p rest
  | .relation s _ :: rest => s.Avoids p ∧ Args.Avoids p rest
  | .model .. :: rest => Args.Avoids p rest
def Entries.Avoids (p : Fn → Prop) : List (String × Scan) → Prop
  | [] => True
  | (_, s) :: rest => s.Avoids p ∧ Entries.Avoids p rest
def Inputs.Avoids (p : Fn → Prop) : List (Scan × List Col) → Prop
  | [] => True
  | (s, _) :: rest => s.Avoids p ∧ Inputs.Avoids p rest
def Scan.Avoids? (p : Fn → Prop) : Option Scan → Prop
  | none => True
  | some s => s.Avoids p
/-- 意味: 走査の中のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def Scan.Avoids (p : Fn → Prop) : Scan → Prop
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => True
  | .filter _ i c => i.Avoids p ∧ c.Avoids p
  | .project _ cs i => Computed.Avoids p cs ∧ i.Avoids p
  | .join _ _ l r on _ => l.Avoids p ∧ r.Avoids p ∧ Expr.Avoids? p on
  | .aggregate _ i ks as => i.Avoids p ∧ Computed.Avoids p ks ∧ Aggs.Avoids p as
  | .analytic _ i gs => i.Avoids p ∧ Groups.Avoids p gs
  | .setOp _ _ is => Inputs.Avoids p is
  | .recursive _ b st => Inputs.Avoids p b ∧ Inputs.Avoids p st
  | .array _ i as _ _ on _ => Scan.Avoids? p i ∧ Exprs.Avoids p as ∧ Expr.Avoids? p on
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.Avoids p
  | .pivot _ i ks calls t vs _ => ¬ p sameFn ∧ i.Avoids p ∧ Computed.Avoids p ks ∧ Calls.Avoids p calls ∧ t.Avoids p ∧ Exprs.Avoids p vs
  | .unpivot _ i _ _ _ _ ps _ => i.Avoids p ∧ Computed.Avoids p ps
  | .sample _ i .. => i.Avoids p
  | .withs _ es q => Entries.Avoids p es ∧ q.Avoids p
  | .tvf _ _ _ _ _ as _ _ => Args.Avoids p as
  | .orderBy _ i _ => i.Avoids p
  | .limit _ i _ _ => i.Avoids p
end

variable {p : Fn → Prop}

/-! ### The lists, element by element -/

theorem exprs_avoid : ∀ {as : List Expr}, Exprs.Avoids p as ↔ ∀ a ∈ as, a.Avoids p
  | [] => by simp [Exprs.Avoids]
  | _ :: as => by simp [Exprs.Avoids, exprs_avoid (as := as)]

theorem option_avoids : ∀ {a : Option Expr}, Expr.Avoids? p a ↔ ∀ b ∈ a, b.Avoids p
  | none => by simp [Expr.Avoids?]
  | some a => by simp [Expr.Avoids?]

theorem computed_avoid : ∀ {cs : List (Col × Expr)}, Computed.Avoids p cs ↔ ∀ a ∈ cs.map (·.2), a.Avoids p
  | [] => by simp [Computed.Avoids]
  | _ :: cs => by simp only [Computed.Avoids, computed_avoid (cs := cs), List.map_cons, List.forall_mem_cons]

theorem aggs_avoid : ∀ {as : List (Col × Agg)}, Aggs.Avoids p as ↔ ∀ a ∈ as, a.2.Avoids p
  | [] => by simp [Aggs.Avoids]
  | _ :: as => by simp only [Aggs.Avoids, aggs_avoid (as := as), List.forall_mem_cons]

theorem calls_avoid : ∀ {as : List Agg}, Calls.Avoids p as ↔ ∀ a ∈ as, a.Avoids p
  | [] => by simp [Calls.Avoids]
  | _ :: as => by simp only [Calls.Avoids, calls_avoid (as := as), List.forall_mem_cons]

theorem wins_avoid : ∀ {as : List (Col × Win)}, Wins.Avoids p as ↔ ∀ a ∈ as, a.2.Avoids p
  | [] => by simp [Wins.Avoids]
  | _ :: as => by simp only [Wins.Avoids, wins_avoid (as := as), List.forall_mem_cons]

theorem groups_avoid : ∀ {gs : List WinGroup}, Groups.Avoids p gs ↔ ∀ w ∈ gs.flatMap WinGroup.flat, w.2.2.2.Avoids p
  | [] => by simp [Groups.Avoids]
  | .mk a b fs :: gs => by
    simp only [Groups.Avoids, groups_avoid (gs := gs), wins_avoid, List.flatMap_cons, List.forall_mem_append, WinGroup.flat, List.forall_mem_map]

theorem args_avoid : ∀ {as : List TvfArg}, Args.Avoids p as ↔ (∀ e, .scalar e ∈ as → e.Avoids p) ∧ ∀ s cs, .relation s cs ∈ as → s.Avoids p
  | [] => by simp [Args.Avoids]
  | .scalar a :: as => by simp [Args.Avoids, args_avoid (as := as)]; grind
  | .relation s cs :: as => by simp [Args.Avoids, args_avoid (as := as)]; grind
  | .model n i :: as => by simp [Args.Avoids, args_avoid (as := as)]

theorem entries_avoid : ∀ {es : List (String × Scan)}, Entries.Avoids p es ↔ ∀ e ∈ es, e.2.Avoids p
  | [] => by simp [Entries.Avoids]
  | _ :: es => by simp only [Entries.Avoids, entries_avoid (es := es), List.forall_mem_cons]

theorem inputs_avoid : ∀ {is : List (Scan × List Col)}, Inputs.Avoids p is ↔ ∀ i ∈ is, i.1.Avoids p
  | [] => by simp [Inputs.Avoids]
  | _ :: is => by simp only [Inputs.Avoids, inputs_avoid (is := is), List.forall_mem_cons]

theorem scan_avoids : ∀ {s : Option Scan}, Scan.Avoids? p s ↔ ∀ i ∈ s, i.Avoids p
  | none => by simp [Scan.Avoids?]
  | some a => by simp [Scan.Avoids?]

theorem scan_inputs {s i : Scan} (h : s.Avoids p) (hi : i ∈ s.inputs) : i.Avoids p := by
  cases s
  all_goals simp only [Scan.inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals simp only [Scan.Avoids, scan_avoids] at h
  all_goals grind

theorem mem_mapM {β γ : Type} {f : β → Option γ} : ∀ {l : List β} {m : List γ}, l.mapM f = some m → ∀ y ∈ m, ∃ x ∈ l, f x = some y
  | [], m, h, y, hy => by cases h; cases hy
  | x :: l, m, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨z, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, h1⟩
    · obtain ⟨x', h3, h4⟩ := mem_mapM h2 y hy
      exact ⟨x', List.mem_cons_of_mem _ h3, h4⟩

theorem pivot_avoids {calls : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} {as : List (Col × Agg)} (hs : ¬ p sameFn) (h1 : Calls.Avoids p calls)
    (h2 : t.Avoids p) (h3 : Exprs.Avoids p vs) (h : pivotAggs calls t vs cs = some as) : Aggs.Avoids p as := by
  rw [aggs_avoid]
  intro a ha
  obtain ⟨⟨c, i, j⟩, _, hc⟩ := mem_mapM h a ha
  obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨e, he, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have h4 := calls_avoid.1 h1 b (List.mem_of_getElem? hb)
  have h5 := exprs_avoid.1 h3 e (List.mem_of_getElem? he)
  match b, h4, hd with
  | .mk f u as d n none is l, h4, hd =>
    cases hd
    simp only [Agg.Avoids, exprs_avoid, List.mem_append, List.mem_cons] at h4 ⊢
    rintro x (hx | rfl | hx)
    · exact h4 x (List.mem_of_mem_take hx)
    · exact ⟨hs, h2, h5, trivial⟩
    · exact h4 x (List.mem_of_mem_drop hx)

theorem passed_avoids {i : Scan} {ps : List (Col × Expr)} (h1 : i.Avoids p) (h2 : Computed.Avoids p ps) : (passedOn i ps).Avoids p := ⟨h2, h1⟩

theorem value_args {as : List Expr} (h : Exprs.Avoids p as) : Exprs.Avoids p (valueArgs as) := exprs_avoid.2 fun a ha => exprs_avoid.1 h a (List.mem_filter.1 ha).1

/-! ### Two meanings that differ on some functions -/

/-- 意味: `M` で許される関数の結果が、`p` に当たらない関数では、どれも `M'` でも許され、関数のほかの意味が同じであること。 -/
structure Meaning.Agrees (p : Fn → Prop) (M M' : Meaning) : Prop where
  scalar : ∀ f ps t vs r, ¬ p f → M.scalar f ps t vs r → M'.scalar f ps t vs r
  form : M'.form = M.form
  cast : M'.cast = M.cast
  agg : M'.agg = M.agg
  win : M'.win = M.win
  pos : M'.pos = M.pos
  tvf : M'.tvf = M.tvf
  apart : M'.apart = M.apart

/-- 意味: WITH で見えている問い合わせのどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
inductive Ctx.Avoids (p : Fn → Prop) : Ctx → Prop
  | mk {T w} : (∀ n s o c, w.lookup n = some (s, o, c) → s.Avoids p) → (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Avoids p c) → Ctx.Avoids p (.mk T w)

theorem Ctx.Avoids.plain (T : Tables) : Ctx.Avoids p (.mk T []) := .mk nofun nofun

theorem Ctx.Avoids.withs {x : Ctx} (h : x.Avoids p) {n s o c} (hr : x.withs.lookup n = some (s, o, c)) : s.Avoids p ∧ c.Avoids p := by
  cases h with | mk h1 h2 => exact ⟨h1 _ _ _ _ hr, h2 _ _ _ _ hr⟩

theorem Ctx.Avoids.bind {x : Ctx} (h : x.Avoids p) (rows : List (List Value)) : (x.bind rows).Avoids p := .mk (fun _ _ _ _ hr => (h.withs hr).1) fun _ _ _ _ hr => (h.withs hr).2

theorem Ctx.Avoids.add {x : Ctx} (h : x.Avoids p) {n : String} {s : Scan} {o : Asn} (hs : s.Avoids p) : (x.add n s o).Avoids p := by
  have key : ∀ m s' o' c, ((n, s, o, x) :: x.withs).lookup m = some (s', o', c) → s'.Avoids p ∧ c.Avoids p := by
    intro m s' o' c hm
    rw [List.lookup_cons] at hm
    split at hm
    · cases hm; exact ⟨hs, h⟩
    · exact h.withs hm
  exact .mk (fun _ _ _ _ hr => (key _ _ _ _ hr).1) fun _ _ _ _ hr => (key _ _ _ _ hr).2

theorem Ctx.Avoids.addAll (o : Asn) : ∀ {l : List (String × Scan)} {x : Ctx}, x.Avoids p → Entries.Avoids p l → (x.addAll o l).Avoids p
  | [], _, h, _ => h
  | e :: _, x, h, hs => Ctx.Avoids.addAll (x := x.add e.1 e.2 o) o (h.add hs.1) hs.2

variable {M M' : Meaning} {x : Ctx}

theorem Apart.still (hM : M.Agrees p M') {a s : Expr} (h : Apart M a s) (ha : a.Avoids p) : Apart M' a s ∧ s.Avoids p := by
  induction h with
  | sub => exact ⟨.sub, ha⟩
  | operand hk _ ih => exact (ih ha.1).imp_left (.operand hk)
  | extern h => exact ⟨.extern (hM.apart ▸ h), ha⟩
  | call hm _ ih => exact (ih (exprs_avoid.1 (value_args ha.2) _ hm)).imp_left (.call hm)
  | cast _ ih => exact (ih ha).imp_left .cast
  | makeStruct hm _ ih => exact (ih (exprs_avoid.1 ha _ hm)).imp_left (.makeStruct hm)
  | getField _ ih => exact (ih ha).imp_left .getField
  | withExpr _ ih => exact (ih ha).imp_left .withExpr

theorem Called.still (hM : M.Agrees p M') {f t k d n hv is l rows res} (h : Called M f t k d n hv is l rows res) : Called M' f t k d n hv is l rows res := by
  unfold Called at h ⊢; rw [hM.agg]; exact h

/-- The first of the rules whose premises are among the hypotheses. -/
local macro "still_by" "[" cs:ident,* "]" : tactic => `(tactic| first $[| (apply $cs <;> solve_by_elim (maxDepth := 5))]*)

/-- Every relation of the meaning, by induction over all of them, as in `Expr.Ev.wider`. -/
local macro "in_still" r:ident M:ident M':ident p:ident hM:ident : tactic => `(tactic| (
  apply @$r $M
    (fun x o r a res _ => x.Avoids $p → a.Avoids $p → Expr.Ev $M' x o r a res)
    (fun x o r a res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → Exprs.Ev $M' x o r a res)
    (fun x o r a res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → Operands.Ev $M' x o r a res)
    (fun x o r a res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → FirstNonNull.Ev $M' x o r a res)
    (fun x o r v a res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → Case.Ev $M' x o r v a res)
    (fun x o a l res _ => x.Avoids $p → (∀ b ∈ a.map (·.2), b.Avoids $p) → Computed.Ev $M' x o a l res)
    (fun x o a l res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → Keep.Ev $M' x o a l res)
    (fun x o a l res _ => x.Avoids $p → (∀ b ∈ a, b.Avoids $p) → ArgRows.Ev $M' x o a l res)
    (fun x o a l res _ => x.Avoids $p → a.Avoids $p → Agg.Ev $M' x o a l res)
    (fun x o a l res _ => x.Avoids $p → (∀ b ∈ a, b.2.Avoids $p) → Aggs.Ev $M' x o a l res)
    (fun x o i a l k res _ => x.Avoids $p → (∀ b ∈ a, b.2.Avoids $p) → Groups.Ev $M' x o i a l k res)
    (fun x o i a l res _ => x.Avoids $p → a.Avoids $p → Win.Ev $M' x o i a l res)
    (fun x o i a l res _ => x.Avoids $p → a.2.Avoids $p → Parts.Ev $M' x o i a l res)
    (fun x o a l res _ => x.Avoids $p → (∀ w ∈ a, w.2.2.2.Avoids $p) → Wins.Ev $M' x o a l res)
    (fun x o a i q b l res _ => x.Avoids $p → a.Avoids $p → (∀ b ∈ q, b.Avoids $p) → Unnest.Ev $M' x o a i q b l res)
    (fun x o q k n l r res _ => x.Avoids $p → (∀ b ∈ q, b.Avoids $p) → Pairs.Ev $M' x o q k n l r res)
    (fun x o q a l res _ => x.Avoids $p → (∀ b ∈ q, b.Avoids $p) → OnEach.Ev $M' x o q a l res)
    (fun x o a res _ => x.Avoids $p → (∀ i ∈ a, i.1.Avoids $p) → Inputs.Ev $M' x o a res)
    (fun x o a n l r res _ => x.Avoids $p → (∀ i ∈ a, i.1.Avoids $p) → Rounds.Ev $M' x o a n l r res)
    (fun x o a res _ => x.Avoids $p → ((∀ e, .scalar e ∈ a → e.Avoids $p) ∧ ∀ s cs, .relation s cs ∈ a → s.Avoids $p) → TvfArgs.Ev $M' x o a res)
    (fun x o a res _ => x.Avoids $p → a.Avoids $p → Scan.Ev $M' x o a res)
    (fun x o a res _ => x.Avoids $p → (∀ i ∈ a, i.Avoids $p) → InputOf.Ev $M' x o a res)
  case t => assumption
  case early => exact fun hf hm hp _ ih hx h =>
    let h2 := hp.still $hM (exprs_avoid.1 (value_args h.2) _ hm); .early hf hm h2.1 (ih hx h2.2)
  case call => exact fun hn _ hm ih hx h => .call hn (ih hx (exprs_avoid.1 (value_args h.2))) (($hM).scalar _ _ _ _ _ h.1 hm)
  case callErr => exact fun hn _ ih hx h => .callErr hn (ih hx (exprs_avoid.1 (value_args h.2)))
  case callForm => exact fun hn _ hm ih hx h => .callForm hn (ih hx (exprs_avoid.1 (value_args h.2))) (($hM).form ▸ hm)
  case mk => exact fun _ h ih hx ha => .mk (ih hx (exprs_avoid.1 ha)) (h.still $hM)
  case withRef => exact fun h _ h2 h3 ih hx _ => .withRef h (ih (hx.withs h).2 (hx.withs h).1) h2 h3
  case withErr => exact fun h _ ih hx _ => .withErr h (ih (hx.withs h).2 (hx.withs h).1)
  case setRows => exact fun h1 _ h2 ih hx h => .setRows h1 (fun j i vs h3 h4 => ih j i vs h3 h4 hx fun k hk =>
    List.mem_singleton.1 hk ▸ inputs_avoid.1 h _ (List.mem_of_getElem? h3)) h2
  case withs => exact fun _ h2 ih hx h => .withs (ih (hx.addAll _ h.1) h.2) h2
  case withsErr => exact fun _ ih hx h => .withsErr (ih (hx.addAll _ h.1) h.2)
  case pivot => exact fun h1 _ ih hx h => .pivot h1 (ih hx ⟨h.2.1, h.2.2.1, pivot_avoids h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h1⟩)
  case unpivot => exact fun h1 h2 h3 _ h4 h5 ih hx h => .unpivot h1 h2 h3 (ih hx (passed_avoids h.1 h.2)) h4 h5
  case unpivotErr => exact fun _ ih hx h => .unpivotErr (ih hx (passed_avoids h.1 h.2))
  case input => exact fun hi _ ih hx h => .input hi (ih hx (scan_inputs h hi))
  case join => exact fun hk _ _ _ hd h1 h2 h3 hx h => .join hk (h1 hx h.1) (h2 hx h.2.1) (h3 hx (option_avoids.1 h.2.2)) hd
  case table => exact fun h1 h2 h3 _ _ => .table h1 h2 h3
  case tableErr => exact fun h1 _ _ => .tableErr h1
  case tvf => exact fun _ h1 h2 h3 h4 ih hx h => .tvf (ih hx (args_avoid.1 h)) (($hM).tvf ▸ h1) h2 h3 h4
  case tvfErr => exact fun _ h1 ih hx h => .tvfErr (ih hx (args_avoid.1 h)) (($hM).tvf ▸ h1)
  case tvfArgErr => exact fun _ ih hx h => .tvfArgErr (ih hx (args_avoid.1 h))
  case recursiveRef => exact fun _ ih hx _ => .recursiveRef (ih hx trivial)
  all_goals first
  | exact fun _ _ i1 i2 hx h => Aggs.Ev.cons (i1 hx (h _ List.mem_cons_self)) (i2 hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hm _ ih hx h => Aggs.Ev.err hm (ih hx (h _ hm))
  | exact fun hp _ _ i1 i2 hx h => Wins.Ev.cons hp (i1 hx (h _ List.mem_cons_self)) (i2 hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hp _ ih hx h => Wins.Ev.err hp (ih hx (h _ List.mem_cons_self))
  | exact fun _ h1 _ i1 i2 hx h => Inputs.Ev.cons (i1 hx (h _ List.mem_cons_self)) h1 (i2 hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hm _ ih hx h => Inputs.Ev.err hm (ih hx (h _ hm))
  | exact fun _ _ i1 i2 hx h => TvfArgs.Ev.scalar (i1 hx (h.1 _ List.mem_cons_self)) (i2 hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun _ h1 h2 _ i1 i2 hx h =>
      TvfArgs.Ev.relation (i1 hx (h.2 _ _ List.mem_cons_self)) h1 h2 (i2 hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun _ ih hx h => TvfArgs.Ev.model (ih hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun hm _ ih hx h => TvfArgs.Ev.scalarErr hm (ih hx (h.1 _ hm))
  | exact fun hm _ ih hx h => TvfArgs.Ev.relationErr hm (ih hx (h.2 _ _ hm))
  | skip
  all_goals
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := $hM
    intros
    simp only [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7] at *
    try simp only [Expr.Avoids, Scan.Avoids, Agg.Avoids, Win.Avoids, exprs_avoid, option_avoids, computed_avoid, aggs_avoid, groups_avoid, inputs_avoid, args_avoid, scan_avoids] at *
    try simp_all only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_false_eq_true, true_and, and_true, and_self, true_implies, forall_const,
      List.map_cons, List.map_nil, Option.mem_def, Option.some.injEq, reduceCtorEq, false_implies, implies_true, forall_eq', and_imp, Ctx.Avoids.bind, TvfArg.scalar.injEq,
      TvfArg.relation.injEq, TvfArg.model.injEq, or_true, true_or, List.mem_map, forall_exists_index, forall_apply_eq_imp_iff₂]
    still_by [
      Expr.Ev.lit, Expr.Ev.col, Expr.Ev.outer, Expr.Ev.callErr, Expr.Ev.callForm, Expr.Ev.conn, Expr.Ev.connBad, Expr.Ev.ifTrue, Expr.Ev.ifElse, Expr.Ev.ifErr, Expr.Ev.ifBad, Expr.Ev.first, Expr.Ev.caseNo, Expr.Ev.caseWith, Expr.Ev.caseErr, Expr.Ev.cast, Expr.Ev.castErr, Expr.Ev.makeStruct, Expr.Ev.makeErr, Expr.Ev.getField, Expr.Ev.getNull, Expr.Ev.getBad, Expr.Ev.getErr, Expr.Ev.withExpr, Expr.Ev.exists, Expr.Ev.scalarNone, Expr.Ev.scalarOne, Expr.Ev.scalarMany, Expr.Ev.array, Expr.Ev.arrayMany, Expr.Ev.in, Expr.Ev.inNone, Expr.Ev.inErr, Expr.Ev.subErr, Exprs.Ev.nil, Exprs.Ev.cons, Exprs.Ev.err, Operands.Ev.nil, Operands.Ev.cons, FirstNonNull.Ev.nil, FirstNonNull.Ev.found, FirstNonNull.Ev.next, FirstNonNull.Ev.err, Case.Ev.else, Case.Ev.hit, Case.Ev.miss, Case.Ev.err, Case.Ev.bad, Computed.Ev.nil, Computed.Ev.cons, Computed.Ev.err, Keep.Ev.all, Keep.Ev.nil, Keep.Ev.yes, Keep.Ev.no, Keep.Ev.err, ArgRows.Ev.nil, ArgRows.Ev.cons, ArgRows.Ev.err, Agg.Ev.err, Aggs.Ev.nil, Aggs.Ev.cons, Aggs.Ev.err, Groups.Ev.nil, Groups.Ev.cons, Groups.Ev.err, Win.Ev.whole, Win.Ev.place, Win.Ev.placeErr, Win.Ev.frame, Win.Ev.frameErr, Win.Ev.err, Parts.Ev.nil, Parts.Ev.cons, Parts.Ev.err, Wins.Ev.nil, Wins.Ev.cons, Wins.Ev.err, Unnest.Ev.nil, Unnest.Ev.cons, Unnest.Ev.err, Unnest.Ev.onErr, Pairs.Ev.nil, Pairs.Ev.cons, Pairs.Ev.err, OnEach.Ev.cross, OnEach.Ev.nil, OnEach.Ev.cons, OnEach.Ev.err, Inputs.Ev.nil, Inputs.Ev.cons, Inputs.Ev.err, Rounds.Ev.done, Rounds.Ev.next, Rounds.Ev.err, Rounds.Ev.limit, TvfArgs.Ev.nil, TvfArgs.Ev.scalar, TvfArgs.Ev.relation, TvfArgs.Ev.model, TvfArgs.Ev.scalarErr, TvfArgs.Ev.relationErr, Scan.Ev.singleRow, Scan.Ev.filter, Scan.Ev.filterErr, Scan.Ev.project, Scan.Ev.projectErr, Scan.Ev.join, Scan.Ev.joinErr, Scan.Ev.aggregate, Scan.Ev.keyErr, Scan.Ev.aggErr, Scan.Ev.analytic, Scan.Ev.analyticErr, Scan.Ev.unionAll, Scan.Ev.unionDistinct, Scan.Ev.setRows, Scan.Ev.unionErr, Scan.Ev.array, Scan.Ev.arrayErr, Scan.Ev.withs, Scan.Ev.grouping, Scan.Ev.groupingErr, Scan.Ev.keyed, Scan.Ev.keyedErr, Scan.Ev.withsErr, Scan.Ev.recursive, Scan.Ev.recursiveBaseErr, Scan.Ev.recursiveErr, Scan.Ev.recursiveRef, Scan.Ev.tvf, Scan.Ev.tvfErr, Scan.Ev.tvfArgErr, Scan.Ev.pivot, Scan.Ev.unpivot, Scan.Ev.unpivotErr, Scan.Ev.sample, Scan.Ev.sampleErr, Scan.Ev.orderBy, Scan.Ev.limit, Scan.Ev.input, InputOf.Ev.none, InputOf.Ev.some]))

/-- **An expression that calls no function whose meaning differs has the same outcomes.**

題名: 2 つの意味が、ある関数だけで違うとき、その関数をどこでも呼ばない式に許される結果は、どちらの意味でも許される

変数:
* `p` — 意味の違う関数であること
* `M` — 関数の意味
* `M'` — ほかの、関数の意味
* `x` — 式を評価する場所
* `o` — 外側の行
* `r` — いまの行
* `a` — 式
* `res` — 結果 -/
theorem Expr.Ev.still (hM : M.Agrees p M') {o r a res} (h : Expr.Ev M x o r a res) : x.Avoids p → a.Avoids p → Expr.Ev M' x o r a res := by
  in_still Expr.Ev.rec M M' p hM

theorem Exprs.Ev.still (hM : M.Agrees p M') {o r a res} (h : Exprs.Ev M x o r a res) : x.Avoids p → (∀ b ∈ a, b.Avoids p) → Exprs.Ev M' x o r a res := by
  in_still Exprs.Ev.rec M M' p hM

theorem OnEach.Ev.still (hM : M.Agrees p M') {o q a l res} (h : OnEach.Ev M x o q a l res) : x.Avoids p → (∀ b ∈ q, b.Avoids p) → OnEach.Ev M' x o q a l res := by
  in_still OnEach.Ev.rec M M' p hM

/-- 題名: 2 つの意味が、ある関数だけで違うとき、その関数をどこでも呼ばない走査に許される結果は、どちらの意味でも許される

変数:
* `p` — 意味の違う関数であること
* `M` — 関数の意味
* `M'` — ほかの、関数の意味
* `x` — 走査を評価する場所
* `o` — 外側の行
* `s` — 走査
* `res` — 結果 -/
theorem Scan.Ev.still (hM : M.Agrees p M') {o s res} (h : Scan.Ev M x o s res) : x.Avoids p → s.Avoids p → Scan.Ev M' x o s res := by
  in_still Scan.Ev.rec M M' p hM

/-! ### Statements -/

/-- 意味: MERGE の句の、条件と値の式のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def Clause.Avoids (p : Fn → Prop) (c : Clause) : Prop := c.cond.Avoids p ∧ ∀ a ∈ c.values, a.Avoids p

/-- 意味: 行を変える文のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def Dml.Avoids (p : Fn → Prop) : Dml → Prop
  | .insert src => ∀ s ∈ src, s.1.Avoids p ∧ ∀ e ∈ s.2, e.Avoids p
  | .update c sets => c.Avoids p ∧ ∀ e, some e ∈ sets → e.Avoids p
  | .delete c => c.Avoids p
  | .truncate => True
  | .merge s on cs => s.Avoids p ∧ on.Avoids p ∧ ∀ c ∈ cs, c.Avoids p

/-- 意味: 文のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def Command.Avoids (p : Fn → Prop) : Command → Prop
  | .dml _ d => d.Avoids p
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.scan.Avoids p
  | .empty .. | .drop .. => True
  | .gated _ c => c.Avoids p

theorem Stmt.Ev.still (hM : M.Agrees p M') {T : Tables} {q : Stmt} {res} (h : Stmt.Ev M T q res) (hq : q.scan.Avoids p) : Stmt.Ev M' T q res := by
  cases h with
  | rows h1 h2 h3 => exact .rows (h1.still hM (.plain T) hq) h2 h3
  | err h => exact .err (h.still hM (.plain T) hq)

theorem Added.Ev.still (hM : M.Agrees p M') (hx : x.Avoids p) {as res} (h : Added.Ev M x as res) (ha : ∀ s ∈ as, s.1.Avoids p ∧ ∀ e ∈ s.2, e.Avoids p) : Added.Ev M' x as res := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih =>
    have h3 := ha _ List.mem_cons_self
    exact .cons (h1.still hM hx h3.1) (Each.mono (fun _ _ h => h.still hM hx h3.2) h2) (ih fun s hs => ha s (List.mem_cons_of_mem _ hs))
  | scanErr hm h => exact .scanErr hm (h.still hM hx (ha _ hm).1)
  | err hm h1 hr h2 => exact .err hm (h1.still hM hx (ha _ hm).1) hr (h2.still hM hx (ha _ hm).2)

theorem Chosen.Ev.still (hM : M.Agrees p M') (hx : x.Avoids p) {r cs res} (h : Chosen.Ev M x r cs res) (hc : ∀ c ∈ cs, c.2.cond.Avoids p) : Chosen.Ev M' x r cs res := by
  induction h with
  | nil => exact .nil
  | hit h => exact .hit (h.still hM hx (hc _ List.mem_cons_self))
  | miss h hv _ ih => exact .miss (h.still hM hx (hc _ List.mem_cons_self)) hv (ih fun c h => hc c (List.mem_cons_of_mem _ h))
  | err h => exact .err (h.still hM hx (hc _ List.mem_cons_self))
  | bad h hv => exact .bad (h.still hM hx (hc _ List.mem_cons_self)) hv

theorem clause_mem {cs : List Clause} {c : Nat × Clause} (h : c ∈ numbered cs) : c.2 ∈ cs := by
  obtain ⟨d, h1, rfl⟩ := List.mem_map.1 h
  exact List.fst_mem_of_mem_zipIdx h1

theorem written_avoid {cs : List Clause} {n : Nat} {es : List Expr} (hc : ∀ c ∈ cs, c.Avoids p) (h : written cs n = some es) : ∀ e ∈ es, e.Avoids p := by
  obtain ⟨c, h1, h2⟩ := numbered_mem h
  simpa only [Clause.values, h2, Option.getD_some] using (hc c h1).2

theorem Dml.Ev.still (hM : M.Agrees p M') (hx : x.Avoids p) {t : Target} {d : Dml} {res} (h : Dml.Ev M x t d res) (hd : d.Avoids p) : Dml.Ev M' x t d res := by
  have ex : ∀ {c : Expr} {ts vs}, c.Avoids p → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs → Each (fun r v => Expr.Ev M' x .empty r c (.ok v)) ts vs :=
    fun hc => Each.mono fun _ _ h => h.still hM hx hc
  have nv : ∀ {cs : List (Col × Option Expr)} {ps new}, (∀ c ∈ cs, ∀ e, c.2 = some e → e.Avoids p) → Each (fun (p : Asn × Value) r => Each (NewValue M x p.1 p.2) cs r) ps new →
      Each (fun p r => Each (NewValue M' x p.1 p.2) cs r) ps new := by
    refine fun ha => Each.mono fun _ _ h => ?_
    refine Each.mono (fun c _ h => ?_) (Each.with_mem_left h)
    obtain ⟨h, hm⟩ := h
    unfold NewValue at h ⊢
    cases hc2 : c.2 with
    | none => rw [hc2] at h; exact h
    | some e =>
      rw [hc2] at h
      dsimp only at h ⊢
      split at h
      · rename_i hv; rw [ite_eq_left hv]; exact h.still hM hx (ha c hm e hc2)
      · rename_i hv; rw [ite_eq_right hv]; exact h
  have src : ∀ {s ss}, s.Avoids p → Source M x s ss → Source M' x s ss := fun hs ⟨l, h1, h2⟩ => ⟨l, h1.still hM hx hs, h2⟩
  have on : ∀ {q : Expr} {ss ts hits}, q.Avoids p → Each (fun r bs => OnEach.Ev M x .empty (some q) r ss (.ok bs)) ts hits → Each (fun r bs => OnEach.Ev M' x .empty (some q) r ss (.ok bs)) ts hits :=
    fun hq => Each.mono fun _ _ h => h.still hM hx (by rintro _ ⟨⟩; exact hq)
  have ch : ∀ {cs : List Clause} {js : List (Joined Nat)} {ns}, (∀ c ∈ cs, c.Avoids p) → Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun j n => Chosen.Ev M' x j.row (clausesFor j.side cs) (.ok n)) js ns :=
    fun hc => Each.mono fun _ _ h => h.still hM hx fun c h => (hc _ (clause_mem (List.mem_filter.1 h).1)).1
  have wr : ∀ {cs : List Clause} {ps : List (Joined Nat × Nat)} {ws}, (∀ c ∈ cs, c.Avoids p) → Each (fun p v => Wrote M x cs p.1.row p.2 v) ps ws → Each (fun p v => Wrote M' x cs p.1.row p.2 v) ps ws := by
    refine fun hc => Each.mono fun p _ h => ?_
    unfold Wrote at h ⊢
    split at h
    · rename_i hw; obtain ⟨vs, h1, h2⟩ := h; exact ⟨vs, h1, h2.still hM hx (written_avoid hc hw)⟩
    · exact h
  have tb : ∀ {res}, Scan.Ev M x .empty t.scan res → Scan.Ev M' x .empty t.scan res := fun h => h.still hM hx trivial
  have se : ∀ {sets : List (Option Expr)}, (∀ e, some e ∈ sets → e.Avoids p) → ∀ c ∈ t.cols.zip sets, ∀ e, c.2 = some e → e.Avoids p := fun h c hc e he =>
    h e (he ▸ (List.of_mem_zip hc).2)
  have sm : ∀ {sets : List (Option Expr)} {a}, (∀ e, some e ∈ sets → e.Avoids p) → some a ∈ (t.cols.zip sets).map (·.2) → a.Avoids p := fun h ha => by
    obtain ⟨c, h1, h2⟩ := List.mem_map.1 ha; exact se h c h1 _ h2
  have cl : ∀ {cs : List Clause} {side}, (∀ c ∈ cs, c.Avoids p) → ∀ c ∈ clausesFor side cs, c.2.cond.Avoids p := fun hc c h => (hc _ (clause_mem (List.mem_filter.1 h).1)).1
  cases h with
  | insert h1 h2 h3 h4 h5 => exact .insert (tb h1) h2 (h3.still hM hx hd) h4 h5
  | insertErr h => exact .insertErr (h.still hM hx hd)
  | insertUnfit h h1 h2 => exact .insertUnfit (h.still hM hx hd) h1 h2
  | update h1 h2 h3 h4 h5 => exact .update (tb h1) (ex hd.1 h2) (nv (se hd.2) h3) h4 h5
  | updateCond h1 h2 h3 => exact .updateCond (tb h1) h2 (h3.still hM hx hd.1)
  | updateErr h1 h2 h3 h4 h5 => exact .updateErr (tb h1) (ex hd.1 h2) h3 h4 (h5.still hM hx (sm hd.2 h4))
  | updateEarly h1 h2 h3 h4 h5 h6 => have h7 := h5.still hM (sm hd.2 h4); exact .updateEarly (tb h1) (ex hd.1 h2) h3 h4 h7.1 (h6.still hM hx h7.2)
  | updateBad h1 h2 h3 h4 => exact .updateBad (tb h1) (ex hd.1 h2) h3 h4
  | updateUnfit h1 h2 h3 h4 h5 => exact .updateUnfit (tb h1) (ex hd.1 h2) (nv (se hd.2) h3) h4 h5
  | delete h1 h2 h3 h4 => exact .delete (tb h1) (ex hd h2) h3 h4
  | deleteCond h1 h2 h3 => exact .deleteCond (tb h1) h2 (h3.still hM hx hd)
  | deleteBad h1 h2 h3 h4 => exact .deleteBad (tb h1) (ex hd h2) h3 h4
  | truncate => exact .truncate
  | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .merge (tb h1) h2 (src hd.1 h3) (on hd.2.1 h4) h5 (ch hd.2.2 h6) (wr hd.2.2 h7) h8 h9 h10 h11
  | mergeMany h1 h2 => exact .mergeMany (tb h1) h2
  | mergeSource h1 h2 => exact .mergeSource (tb h1) (h2.still hM hx hd.1)
  | mergeOn h1 h2 h3 h4 => exact .mergeOn (tb h1) (src hd.1 h2) h3 (h4.still hM hx (by rintro _ ⟨⟩; exact hd.2.1))
  | mergeCond h1 h2 h3 h4 h5 => exact .mergeCond (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (h5.still hM hx (cl hd.2.2))
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
    have h8 := h6.still hM (hd.2.2 _ h5).1; exact .mergeCondEarly (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 h5 h8.1 (h7.still hM hx h8.2)
  | mergeErr h1 h2 h3 h4 h5 h6 h7 h8 => exact .mergeErr (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) h6 h7 (h8.still hM hx (written_avoid hd.2.2 h7))
  | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have h11 := h9.still hM ((hd.2.2 _ h7).2 _ h8); exact .mergeEarly (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) h6 h7 h8 h11.1 (h10.still hM hx h11.2)
  | mergeUnfit h1 h2 h3 h4 h5 h6 h7 => exact .mergeUnfit (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) (wr hd.2.2 h6) h7
  | scanErr h1 h2 => exact .scanErr h1 (tb h2)

theorem Command.Ev.still (hM : M.Agrees p M') {T : Tables} {c : Command} {res} (h : Command.Ev M T c res) (hc : c.Avoids p) : Command.Ev M' T c res := by
  have q : ∀ {ts q r}, q.scan.Avoids p → Put ts (Stmt.Ev M T q) r → Put ts (Stmt.Ev M' T q) r := fun hq => Put.mono fun _ h => h.still hM hq
  have d : ∀ {t d r}, d.Avoids p → Dml.Put M (.mk T []) t d r → Dml.Put M' (.mk T []) t d r := fun hd => Put.mono fun _ h => h.still hM (.plain T) hd
  induction h with
  | dml h => exact .dml (d hc h)
  | dmlErr h => exact .dmlErr (d hc h)
  | create h => exact .create (q hc h)
  | createErr h => exact .createErr (q hc h)
  | empty => exact .empty
  | set h => exact .set (q hc h)
  | setErr h => exact .setErr (q hc h)
  | assert h => exact .assert (h.still hM hc)
  | assertFails h hv => exact .assertFails (h.still hM hc) hv
  | assertErr h => exact .assertErr (h.still hM hc)
  | query h => exact .query (q hc h)
  | queryErr h => exact .queryErr (q hc h)
  | taken h1 h2 _ ih => exact .taken h1 h2 (ih hc)
  | shut h1 h2 h3 h4 =>
    refine .shut h1 h2 h3 ?_
    clear h3
    induction h4 with
    | nil => exact .nil
    | cons h _ ih => exact .cons (q (q := Target.all _) trivial h) ih
    | err h => exact .err (q (q := Target.all _) trivial h)
    | later h _ ih => exact .later (q (q := Target.all _) trivial h) ih
  | flagErr h => exact .flagErr h

/-! ### Variables and functions of the script -/

/-- 意味: スクリプトが定義した関数のうち、`p` に当たらないものの本体のどこにも、`p` に当たる関数の呼び出しが無いこと。 -/
def DefsAvoid (p : Fn → Prop) (ds : List (String × FunDef)) : Prop := ∀ f d, definition ds f = some d → ¬ p f → d.body.Avoids p

theorem Meaning.Agrees.reading (h : M.Agrees p M') {V : Values} (hd : DefsAvoid p V.defs) : (M.reading V).Agrees p (M'.reading V) where
  scalar f ps t vs r hf := by
    simp only [Meaning.reading]
    split
    · exact id
    · split
      · rename_i d hd1
        exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.still h (.plain _) (hd f d hd1 hf)⟩
      · exact h.scalar f ps t vs r hf
  form := by simp only [Meaning.reading, h.form]
  cast := h.cast
  agg := h.agg
  win := h.win
  pos := h.pos
  tvf := h.tvf
  apart := by simp only [Meaning.reading, h.apart]

namespace Reference

variable {W : World} {F : List (String × FunDef)}

/-- **The premise on the world**: what is there before the script, and all functions but those of `p`, do not depend on the time. That is a fact about them; the statement itself is looked at by `Avoids`.

意味: 既定の時間帯を設定していないどの状態の、どの時刻でも、関数の意味が `M` と違うのは `p` に当たる関数だけで、前からあるものの内容が、`M` のときの内容であること。 -/
def World.Agrees (W : World) (p : Fn → Prop) (M : Meaning) : Prop := ∀ m N, m.zone = none → W.At m N → N.Agrees p M ∧ ∀ st n r, W.before st N n r → W.before st M n r

theorem wider_self (M : Meaning) : M.Wider M := ⟨fun _ _ _ _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem before_wider {N : Meaning} {m : Memory} (h : ∀ st n r, W.before st N n r → W.before st M n r) : ∀ n r, m.tables.tables (W.before m.tables N) n r → m.tables.tables (W.before m.tables M) n r := by
  intro n r hr
  unfold State.tables at hr ⊢
  split <;> simp_all

/-- 題名: 時刻で変わる関数を呼ばない式の値は、時刻によらない

変数:
* `W` — スクリプトの周り
* `p` — 時刻で変わる関数であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `e` — 式 -/
theorem timeless_eval (h : W.Agrees p M) (hF : DefsAvoid p F) {e : Expr} (he : e.Avoids p) : W.Timeless F M fun N m => W.Eval N m e := by
  intro m N hz hf hN r hr
  obtain ⟨h1, h2⟩ := h m N hz hN
  have h3 := hr.still (h1.reading (V := m.values) (by rw [show m.values.defs = F from hf]; exact hF)) (.plain _) he
  exact h3.wider (wider_self _) (.mk (fun _ => .mk (fun _ _ => False) []) (before_wider h2) nofun nofun)

/-- 題名: 時刻で変わる関数を呼ばない式の値を、変数に入れた結果は、時刻によらない

変数:
* `W` — スクリプトの周り
* `p` — 時刻で変わる関数であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `u` — 変数の型
* `l` — 変数の制限
* `e` — 式 -/
theorem timeless_given (h : W.Agrees p M) (hF : DefsAvoid p F) {u : Ty} {l : Core.Conv} {e : Expr} (he : e.Avoids p) : W.Timeless F M fun N m r => W.Given N m u l e (some r) := by
  intro m N hz hf hN r ⟨x, h1, h2⟩
  have hc := (h m N hz hN).1.cast
  match x, h1, h2 with
  | some x, h1, h2 =>
    refine ⟨some x, timeless_eval h hF he m N hz hf hN x h1, ?_⟩
    cases x with
    | error => exact h2
    | ok v =>
      have h2 : Converts N (e.coercion u) e.type u l v (some r) := h2
      show Converts M (e.coercion u) e.type u l v (some r)
      simp only [Converts, Answer.next, Coerced, ← hc] at h2 ⊢
      exact h2
  | none, _, h2 => cases h2

/-- 題名: 時刻で変わる関数を呼ばない、テーブルについての文の結果は、時刻によらない

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `p` — 時刻で変わる関数であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `c` — 文 -/
theorem timeless_step {S : Meaning → Tables} (h : W.Agrees p M) (hS : W.Still S) (hF : DefsAvoid p F) {c : Command} (hc : c.Avoids p) :
    W.Timeless F M fun N m => Step.Ev (N.reading m.values) W.there (S N) m.tables c := by
  intro m N hz hf hN r hr
  obtain ⟨h1, h2⟩ := h m N hz hN
  have hM := h1.reading (V := m.values) (by rw [show m.values.defs = F from hf]; exact hF)
  have hT := before_wider (m := m) h2
  rw [hS] at hT
  cases hr with
  | run h3 h4 => exact .run h3 ((h4.still hM hc).wider (wider_self _) hT)
  | fail h3 h4 => exact .fail h3 ((h4.still hM hc).wider (wider_self _) hT)
  | there h3 h4 => exact .there h3 h4
  | keep h3 h4 => exact .keep h3 h4
  | drop h3 => exact .drop h3
  | dropErr h3 => exact .dropErr h3

end Reference

end Flowtract.GoogleSql.Tree
