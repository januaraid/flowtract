import Flowtract.GoogleSql.Tree.Script.Asks
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceParts — what an expression or a statement depends on

`Asks` (`Script.Asks`) is a question about the functions a tree calls and the tables it reads. `Expr.Meets ask`, `Scan.Meets ask`, `Command.Meets ask` say that every one of them satisfies it, at any depth; PIVOT and UNPIVOT are
looked into, too.

`Expr.Ev.still`, `Scan.Ev.still`, `Command.Ev.still`: if a second meaning permits what the first permits wherever `ask` holds (`Meaning.Follows`), and so do the contents of the tables, then a tree that meets `ask`
has all its outcomes under the second, too. Three uses:

* **the time** — `ask` excludes the functions that depend on it (`Script.ReferenceTime`);
* **the tables** — `ask` names the tables that may be read; what the others hold does not matter (`Script.ReferenceTables`);
* **functions without a meaning** — `ask` demands an outcome for all arguments and all tables (`Asks.answered`). Then no outcome is missing because a function or a table has none (`Command.Ev.answered`). This does not say that the tree has
  an outcome: a column nobody passes on, a name of WITH that is not there, a LIMIT that is no constant, a frame without a meaning leave a query without one as well, and `Meets` does not look at them. `Scan.Fits` names all of these, and a query that
  meets both has an outcome (`Stmt.outcome`, `Script.ReferenceWhole`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {ask : Asks}

/-! ### The lists, element by element -/

theorem exprs_meet : ∀ {as : List Expr}, Exprs.Meets ask as ↔ ∀ a ∈ as, a.Meets ask
  | [] => by simp [Exprs.Meets]
  | _ :: as => by simp [Exprs.Meets, exprs_meet (as := as)]

theorem option_meets : ∀ {a : Option Expr}, Expr.Meets? ask a ↔ ∀ b ∈ a, b.Meets ask
  | none => by simp [Expr.Meets?]
  | some a => by simp [Expr.Meets?]

theorem computed_meet : ∀ {cs : List (Col × Expr)}, Computed.Meets ask cs ↔ ∀ a ∈ cs.map (·.2), a.Meets ask
  | [] => by simp [Computed.Meets]
  | _ :: cs => by simp only [Computed.Meets, computed_meet (cs := cs), List.map_cons, List.forall_mem_cons]

theorem aggs_meet : ∀ {as : List (Col × Agg)}, Aggs.Meets ask as ↔ ∀ a ∈ as, a.2.Meets ask
  | [] => by simp [Aggs.Meets]
  | _ :: as => by simp only [Aggs.Meets, aggs_meet (as := as), List.forall_mem_cons]

theorem calls_meet : ∀ {as : List Agg}, Calls.Meets ask as ↔ ∀ a ∈ as, a.Meets ask
  | [] => by simp [Calls.Meets]
  | _ :: as => by simp only [Calls.Meets, calls_meet (as := as), List.forall_mem_cons]

theorem wins_meet : ∀ {as : List (Col × Win)}, Wins.Meets ask as ↔ ∀ a ∈ as, a.2.Meets ask
  | [] => by simp [Wins.Meets]
  | _ :: as => by simp only [Wins.Meets, wins_meet (as := as), List.forall_mem_cons]

theorem groups_meet : ∀ {gs : List WinGroup}, Groups.Meets ask gs ↔ ∀ w ∈ gs.flatMap WinGroup.flat, w.2.2.2.Meets ask
  | [] => by simp [Groups.Meets]
  | .mk a b fs :: gs => by
    simp only [Groups.Meets, groups_meet (gs := gs), wins_meet, List.flatMap_cons, List.forall_mem_append, WinGroup.flat, List.forall_mem_map]

theorem args_meet : ∀ {as : List TvfArg}, Args.Meets ask as ↔ (∀ e, .scalar e ∈ as → e.Meets ask) ∧ ∀ s cs, .relation s cs ∈ as → s.Meets ask
  | [] => by simp [Args.Meets]
  | .scalar a :: as => by simp [Args.Meets, args_meet (as := as)]; grind
  | .relation s cs :: as => by simp [Args.Meets, args_meet (as := as)]; grind
  | .model n i :: as => by simp [Args.Meets, args_meet (as := as)]

theorem entries_meet : ∀ {es : List (String × Scan)}, Entries.Meets ask es ↔ ∀ e ∈ es, e.2.Meets ask
  | [] => by simp [Entries.Meets]
  | _ :: es => by simp only [Entries.Meets, entries_meet (es := es), List.forall_mem_cons]

theorem inputs_meet : ∀ {is : List (Scan × List Col)}, Inputs.Meets ask is ↔ ∀ i ∈ is, i.1.Meets ask
  | [] => by simp [Inputs.Meets]
  | _ :: is => by simp only [Inputs.Meets, inputs_meet (is := is), List.forall_mem_cons]

theorem scan_meets : ∀ {s : Option Scan}, Scan.Meets? ask s ↔ ∀ i ∈ s, i.Meets ask
  | none => by simp [Scan.Meets?]
  | some a => by simp [Scan.Meets?]

theorem scan_inputs {s i : Scan} (h : s.Meets ask) (hi : i ∈ s.inputs) : i.Meets ask := by
  cases s
  all_goals simp only [Scan.inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals simp only [Scan.Meets, scan_meets] at h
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

theorem pivot_meets {calls : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} {as : List (Col × Agg)} (hs : ∀ v ∈ vs, ask.call sameFn (.simple "BOOL") [t, v]) (h1 : Calls.Meets ask calls)
    (h2 : t.Meets ask) (h3 : Exprs.Meets ask vs) (h : pivotAggs calls t vs cs = some as) : Aggs.Meets ask as := by
  rw [aggs_meet]
  intro a ha
  obtain ⟨⟨c, i, j⟩, _, hc⟩ := mem_mapM h a ha
  obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨e, he, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have h4 := calls_meet.1 h1 b (List.mem_of_getElem? hb)
  have h5 := exprs_meet.1 h3 e (List.mem_of_getElem? he)
  match b, h4, hd with
  | .mk f u as d n none is l, h4, hd =>
    cases hd
    simp only [Agg.Meets, exprs_meet, List.mem_append, List.mem_cons] at h4 ⊢
    refine ⟨h4.1, ?_⟩
    replace h4 := h4.2
    rintro x (hx | rfl | hx)
    · exact h4 x (List.mem_of_mem_take hx)
    · exact ⟨hs _ (List.mem_of_getElem? he), h2, h5, trivial⟩
    · exact h4 x (List.mem_of_mem_drop hx)

theorem passed_meets {i : Scan} {ps : List (Col × Expr)} (h1 : i.Meets ask) (h2 : Computed.Meets ask ps) : (passedOn i ps).Meets ask := ⟨h2, h1⟩

theorem value_args {as : List Expr} (h : Exprs.Meets ask as) : Exprs.Meets ask (valueArgs as) := exprs_meet.2 fun a ha => exprs_meet.1 h a (List.mem_filter.1 ha).1

/-! ### Two meanings that differ on some functions -/

mutual
/-- A constant has one value. -/
theorem const_only {M : Meaning} {x : Ctx} {o r : Asn} : ∀ {e : Expr} {v w : Value}, constOf e = some w → Expr.Ev M x o r e (.ok v) → v = w
  | .lit .., _, _, h, he => by cases he with | lit h1 => exact Option.some.inj (h1.symm.trans h)
  | .makeStruct _ as, _, _, h, he => by
    simp only [constOf, Option.map_eq_some_iff] at h
    obtain ⟨ws, h, rfl⟩ := h
    cases he with | makeStruct h1 => rw [consts_only h h1]
  | .col .., _, _, h, _ | .call .., _, _, h, _ | .cast .., _, _, h, _ | .getField .., _, _, h, _ | .subquery .., _, _, h, _ | .withExpr .., _, _, h, _ => by simp [constOf] at h
theorem consts_only {M : Meaning} {x : Ctx} {o r : Asn} : ∀ {as : List Expr} {vs ws : List Value}, constsOf as = some ws → Exprs.Ev M x o r as (.ok vs) → vs = ws
  | [], _, _, h, he => by cases h; cases he; rfl
  | _ :: _, _, _, h, he => by
    simp only [constsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨w, h1, ws, h2, rfl⟩ := h
    cases he with | cons h3 h4 => rw [const_only h1 h3, consts_only h2 h4]
end

/-- A constant argument has its own value only: a list with another one is not of the call. That matters for an argument the call leaves out, which stands in the answer as the constant `omitted`.

意味: 値の並びが、書かれた引数の並びに合うこと。種類が順に同じで、定数の引数ではその値であり、表の行の長さが、渡す列の数であること。 -/
def ArgVal.Of : TvfArg → ArgVal → Prop
  | .scalar e, .scalar v => ∀ w, constOf e = some w → v = w
  | .relation _ cs, .relation rows => ∀ r ∈ rows, r.length = cs.length
  | .model n i, .model m j => n = m ∧ i = j
  | _, _ => False

theorem TvfArgs.Ev.of {M : Meaning} {x : Ctx} {o : Asn} : ∀ {as : List TvfArg} {vs : List ArgVal}, TvfArgs.Ev M x o as (.ok vs) → Each ArgVal.Of as vs
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by
    cases h with
    | scalar he h => exact ⟨fun _ hc => const_only hc he, h.of⟩
    | model h => exact ⟨⟨rfl, rfl⟩, h.of⟩
    | relation _ h1 h2 h =>
      refine ⟨fun r hr => ?_, h.of⟩
      obtain ⟨a, _, h3⟩ := mem_mapM h1 r (h2.mem_iff.1 hr)
      rw [vals_length h3, List.length_map]

/-- 意味: `M` で許される関数の結果が、`ask` の求めることを満たす使い方では、どれも `M'` でも許されること。 -/
structure Meaning.Follows (ask : Asks) (M M' : Meaning) : Prop where
  scalar : ∀ f t as vs r, ask.call f t as → vs.length = (valueArgs as).length → M.scalar f (as.filterMap partOf) t vs r → M'.scalar f (as.filterMap partOf) t vs r
  form : ∀ f t as rs r, ask.call f t as → M.form f (as.filterMap partOf) rs r → M'.form f (as.filterMap partOf) rs r
  apart : ∀ f t as, ask.call f t as → M.apart f → M'.apart f
  inside : ∀ f t as is, ask.call f t as → M.inside f is → M'.inside f is ∧ ask.call f.inside t (insideArgs is as)
  cast : ∀ t u s v r, ask.cast t u s → M.cast t u s v r → M'.cast t u s v r
  agg : ∀ f t rows r, ask.agg f t → M.agg f t rows r → M'.agg f t rows r
  win : ∀ f t n k rows r, ask.win f t n false k → M.win f t rows r → M'.win f t rows r
  pos : ∀ f t n b k s r, ask.win f t n b k → (∀ r ∈ s.rows, RowOf k r) → M.pos f t n s r → M'.pos f t n s r
  framed : ∀ f t n k rows r, ask.win f t n true k → M.agg f t rows r → M'.agg f t rows r
  tvf : ∀ n sig rs as vs r, ask.tvf n sig rs as → Each ArgVal.Of as vs → M.tvf n sig rs vs r → M'.tvf n sig rs vs r

/-- 意味: `ask` の求める名前では、`x` で読める表の内容が、どれも `y` でも読め、WITH で見えている問い合わせが同じで、`ask` の求めることを満たすこと。 -/
inductive Ctx.Follows (ask : Asks) : Ctx → Ctx → Prop
  | mk {T T' w w'} (f : String → Ctx) : (∀ n r, ask.table n → T n r → T' n r) → (∀ n s o c, w.lookup n = some (s, o, c) → w'.lookup n = some (s, o, f n) ∧ s.Meets ask) →
      (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Follows ask c (f n)) → Ctx.Follows ask (.mk T w) (.mk T' w')

namespace Ctx.Follows
variable {x y : Ctx}

theorem plain {T T' : Tables} (h : ∀ n r, ask.table n → T n r → T' n r) : Ctx.Follows ask (.mk T []) (.mk T' []) := .mk (fun _ => .mk T []) h nofun nofun

theorem tables (h : x.Follows ask y) {n r} (hn : ask.table n) (hr : x.tables n r) : y.tables n r := by obtain ⟨_, h, _, _⟩ := h; exact h _ _ hn hr

theorem withs (h : x.Follows ask y) {n s o c} (hr : x.withs.lookup n = some (s, o, c)) : ∃ c', y.withs.lookup n = some (s, o, c') ∧ s.Meets ask ∧ c.Follows ask c' := by
  obtain ⟨f, _, h1, h2⟩ := h; exact ⟨f n, (h1 _ _ _ _ hr).1, (h1 _ _ _ _ hr).2, h2 _ _ _ _ hr⟩

theorem bind (h : x.Follows ask y) (rows : List (List Value)) : (x.bind rows).Follows ask (y.bind rows) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine .mk f (fun n r ha hr => ?_) h2 h3
  by_cases hn : n = Core.workName
  · subst hn; simpa only [ite_true] using hr
  · rw [ite_eq_right hn] at hr ⊢; exact h1 n r ha hr

theorem add (h : x.Follows ask y) (n : String) {s : Scan} (o : Asn) (hs : s.Meets ask) : (x.add n s o).Follows ask (y.add n s o) := by
  have h' := h
  obtain ⟨f, h1, h2, h3⟩ := h
  rename_i T T' w w'
  refine .mk (fun m => if m = n then .mk T' w' else f m) h1 (fun m t p c hc => ?_) fun m t p c hc => ?_ <;>
    simp only [Ctx.withs, List.lookup_cons] at hc ⊢ <;> by_cases hm : m = n
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using hs
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h2 _ _ _ _ hc
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using h'
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h3 _ _ _ _ hc

theorem addAll (o : Asn) : ∀ (es : List (String × Scan)) {x y : Ctx}, x.Follows ask y → Entries.Meets ask es → (x.addAll o es).Follows ask (y.addAll o es)
  | [], _, _, h, _ => h
  | e :: es, _, _, h, hs => addAll o es (h.add e.1 o hs.1) hs.2

end Ctx.Follows

variable {M M' : Meaning} {x y : Ctx}

theorem Apart.still (hM : M.Follows ask M') {a s : Expr} (h : Apart M a s) (ha : a.Meets ask) : Apart M' a s ∧ s.Meets ask := by
  induction h with
  | sub => exact ⟨.sub, ha⟩
  | operand hk _ ih => exact (ih ha.1).imp_left (.operand hk)
  | extern h => exact ⟨.extern (hM.apart _ _ _ ha.1 h), ha⟩
  | inside h =>
    have h1 := hM.inside _ _ _ _ ha.1 h
    refine ⟨.inside h1.1, h1.2, exprs_meet.2 fun b hb => ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; trivial
    · obtain ⟨i, _, h2⟩ := List.mem_filterMap.1 hb; exact exprs_meet.1 (value_args ha.2) _ (List.mem_of_getElem? h2)
  | call hm _ ih => exact (ih (exprs_meet.1 (value_args ha.2) _ hm)).imp_left (.call hm)
  | cast _ ih => exact (ih ha.2).imp_left .cast
  | makeStruct hm _ ih => exact (ih (exprs_meet.1 ha _ hm)).imp_left (.makeStruct hm)
  | getField _ ih => exact (ih ha).imp_left .getField
  | withExpr _ ih => exact (ih ha).imp_left .withExpr

theorem Called.still (hM : M.Follows ask M') {f t k d n hv is l rows res} (hf : ask.agg f t) (h : Called M f t k d n hv is l rows res) : Called M' f t k d n hv is l rows res := by
  exact h.imp (fun ⟨u, h1, h2⟩ => ⟨u, h1, hM.agg _ _ _ _ hf h2⟩) fun ⟨u, e, h0, h1, h2⟩ => ⟨u, e, h0, h1, hM.agg _ _ _ _ hf h2⟩

theorem Exprs.ev_written {x : Ctx} {o r : Asn} : ∀ {as : List Expr} {vs}, Exprs.Ev M x o r as (.ok vs) → RowOf as vs
  | [], _, h, i => by cases h; exact .inl rfl
  | a :: as, _, h, i => by
    cases h with | cons h1 h2 =>
    cases i with
    | zero =>
      simp only [writtenRow, List.map_cons, List.getElem?_cons_zero]
      cases hc : constOf a with
      | none => exact .inr rfl
      | some w => exact .inl (congrArg some (const_only hc h1))
    | succ i => simpa only [writtenRow, List.map_cons, List.getElem?_cons_succ] using Exprs.ev_written h2 i

/-- Every row of the arguments is one the written arguments can give. -/
theorem ArgRows.ev_written {x : Ctx} {o : Asn} : ∀ {l : List Asn} {as : List Expr} {vs}, ArgRows.Ev M x o as l (.ok vs) → ∀ v ∈ vs, RowOf as v
  | [], _, _, h, v, hv => by cases h; cases hv
  | _ :: _, _, _, h, v, hv => by
    cases h with | cons h1 h2 =>
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Exprs.ev_written h1
    · exact ArgRows.ev_written h2 v hv

/-- The first of the rules whose premises are among the hypotheses. -/
local macro "still_by" "[" cs:ident,* "]" : tactic => `(tactic| first $[| (apply $cs <;> solve_by_elim (maxDepth := 5))]*)

/-- Every relation of the meaning, by induction over all of them, as in `Expr.Ev.wider`. -/
local macro "in_still" r:ident M:ident M':ident p:ident hM:ident : tactic => `(tactic| (
  apply @$r $M
    (fun x o r a res _ => ∀ y, Ctx.Follows $p x y → a.Meets $p → Expr.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → Exprs.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → Operands.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → FirstNonNull.Ev $M' y o r a res)
    (fun x o r v a res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → Case.Ev $M' y o r v a res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a.map (·.2), b.Meets $p) → Computed.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → Keep.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.Meets $p) → ArgRows.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → a.Meets $p → Agg.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.2.Meets $p) → Aggs.Ev $M' y o a l res)
    (fun x o i a l k res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ a, b.2.Meets $p) → Groups.Ev $M' y o i a l k res)
    (fun x o i a l res _ => ∀ y, Ctx.Follows $p x y → a.Meets $p → Win.Ev $M' y o i a l res)
    (fun x o i a l res _ => ∀ y, Ctx.Follows $p x y → a.2.Meets $p → Parts.Ev $M' y o i a l res)
    (fun x o a l res _ => ∀ y, Ctx.Follows $p x y → (∀ w ∈ a, w.2.2.2.Meets $p) → Wins.Ev $M' y o a l res)
    (fun x o a i q b l res _ => ∀ y, Ctx.Follows $p x y → a.Meets $p → (∀ b ∈ q, b.Meets $p) → Unnest.Ev $M' y o a i q b l res)
    (fun x o q k n l r res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ q, b.Meets $p) → Pairs.Ev $M' y o q k n l r res)
    (fun x o q a l res _ => ∀ y, Ctx.Follows $p x y → (∀ b ∈ q, b.Meets $p) → OnEach.Ev $M' y o q a l res)
    (fun x o a res _ => ∀ y, Ctx.Follows $p x y → (∀ i ∈ a, i.1.Meets $p) → Inputs.Ev $M' y o a res)
    (fun x o a n l r res _ => ∀ y, Ctx.Follows $p x y → (∀ i ∈ a, i.1.Meets $p) → Rounds.Ev $M' y o a n l r res)
    (fun x o a res _ => ∀ y, Ctx.Follows $p x y → ((∀ e, .scalar e ∈ a → e.Meets $p) ∧ ∀ s cs, .relation s cs ∈ a → s.Meets $p) → TvfArgs.Ev $M' y o a res)
    (fun x o a res _ => ∀ y, Ctx.Follows $p x y → a.Meets $p → Scan.Ev $M' y o a res)
    (fun x o a res _ => ∀ y, Ctx.Follows $p x y → (∀ i ∈ a, i.Meets $p) → InputOf.Ev $M' y o a res)
  case t => assumption
  case early => exact fun hf hm hp _ ih y hx h =>
    let h2 := hp.still $hM (exprs_meet.1 (value_args h.2) _ hm); .early hf hm h2.1 (ih _ hx h2.2)
  case call => exact fun hn h0 hm ih y hx h => .call hn (ih _ hx (exprs_meet.1 (value_args h.2))) (($hM).scalar _ _ _ _ _ h.1 (Exprs.ev_length h0) hm)
  case callErr => exact fun hn _ ih y hx h => .callErr hn (ih _ hx (exprs_meet.1 (value_args h.2)))
  case callForm => exact fun hn _ hm ih y hx h => .callForm hn (ih _ hx (exprs_meet.1 (value_args h.2))) (($hM).form _ _ _ _ _ h.1 hm)
  case mk => exact fun _ h ih y hx ha => .mk (ih _ hx (exprs_meet.1 ha.2)) (h.still $hM ha.1)
  case cast => exact fun _ hm ih y hx h => .cast (ih _ hx h.2) (($hM).cast _ _ _ _ _ h.1 hm)
  case castErr => exact fun _ ih y hx h => .castErr (ih _ hx h.2)
  case whole => exact fun _ hm ih y hx h => .whole (ih _ hx (exprs_meet.1 h.2)) (($hM).win _ _ _ _ _ _ h.1 hm)
  case place => exact fun h0 h1 h2 h3 ih y hx h => .place (ih _ hx (exprs_meet.1 h.2)) h1 h2 fun i v hi => let ⟨s, h4, h5⟩ := h3 i v hi; ⟨s, h4, ($hM).pos _ _ _ _ _ _ _ h.1 (h4.1 ▸ ArgRows.ev_written h0) h5⟩
  case placeErr => exact fun h0 h1 h2 h3 h4 ih y hx h => .placeErr (ih _ hx (exprs_meet.1 h.2)) h1 h2 h3 (($hM).pos _ _ _ _ _ _ _ h.1 (h3.1 ▸ ArgRows.ev_written h0) h4)
  case frame => exact fun _ h1 h2 h3 ih y hx h => .frame (ih _ hx (exprs_meet.1 h.2)) h1 h2 fun i v hi => let ⟨a, b, h4, h5, h6⟩ := h3 i v hi; ⟨a, b, h4, h5, ($hM).framed _ _ _ _ _ _ h.1 h6⟩
  case frameErr => exact fun _ h1 h2 h3 h4 h5 ih y hx h => .frameErr (ih _ hx (exprs_meet.1 h.2)) h1 h2 h3 h4 (($hM).framed _ _ _ _ _ _ h.1 h5)
  case withRef => exact fun h _ h2 h3 ih y hx _ => let ⟨_, h4, h5, h6⟩ := hx.withs h; .withRef h4 (ih _ h6 h5) h2 h3
  case withErr => exact fun h _ ih y hx _ => let ⟨_, h4, h5, h6⟩ := hx.withs h; .withErr h4 (ih _ h6 h5)
  case setRows => exact fun h1 _ h2 ih y hx h => .setRows h1 (fun j i vs h3 h4 => ih j i vs h3 h4 _ hx fun k hk =>
    List.mem_singleton.1 hk ▸ inputs_meet.1 h _ (List.mem_of_getElem? h3)) h2
  case withs => exact fun _ h2 ih y hx h => .withs (ih _ (hx.addAll _ _ h.1) h.2) h2
  case withsErr => exact fun _ ih y hx h => .withsErr (ih _ (hx.addAll _ _ h.1) h.2)
  case pivot => exact fun h1 _ ih y hx h => .pivot h1 (ih _ hx ⟨h.2.1, h.2.2.1, pivot_meets h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h1⟩)
  case unpivot => exact fun h1 h2 h3 _ h4 h5 ih y hx h => .unpivot h1 h2 h3 (ih _ hx (passed_meets h.1 h.2)) h4 h5
  case unpivotErr => exact fun _ ih y hx h => .unpivotErr (ih _ hx (passed_meets h.1 h.2))
  case input => exact fun hi _ ih y hx h => .input hi (ih _ hx (scan_inputs h hi))
  case join => exact fun hk _ _ _ hd h1 h2 h3 y hx h => .join hk (h1 _ hx h.1) (h2 _ hx h.2.1) (h3 _ hx (option_meets.1 h.2.2)) hd
  case table => exact fun h1 h2 h3 y hx h => .table (hx.tables h h1) h2 h3
  case tableErr => exact fun h1 y hx h => .tableErr (hx.tables h h1)
  case tvf => exact fun h0 h1 h2 h3 h4 ih y hx h => .tvf (ih _ hx (args_meet.1 h.2)) (($hM).tvf _ _ _ _ _ _ h.1 h0.of h1) h2 h3 h4
  case tvfErr => exact fun h0 h1 ih y hx h => .tvfErr (ih _ hx (args_meet.1 h.2)) (($hM).tvf _ _ _ _ _ _ h.1 h0.of h1)
  case tvfArgErr => exact fun _ ih y hx h => .tvfArgErr (ih _ hx (args_meet.1 h.2))
  case recursiveRef => exact fun _ ih y hx h => .recursiveRef (ih _ hx h)
  all_goals first
  | exact fun _ _ i1 i2 y hx h => Aggs.Ev.cons (i1 _ hx (h _ List.mem_cons_self)) (i2 _ hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hm _ ih y hx h => Aggs.Ev.err hm (ih _ hx (h _ hm))
  | exact fun hp _ _ i1 i2 y hx h => Wins.Ev.cons hp (i1 _ hx (h _ List.mem_cons_self)) (i2 _ hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hp _ ih y hx h => Wins.Ev.err hp (ih _ hx (h _ List.mem_cons_self))
  | exact fun _ h1 _ i1 i2 y hx h => Inputs.Ev.cons (i1 _ hx (h _ List.mem_cons_self)) h1 (i2 _ hx fun b hb => h b (List.mem_cons_of_mem _ hb))
  | exact fun hm _ ih y hx h => Inputs.Ev.err hm (ih _ hx (h _ hm))
  | exact fun _ _ i1 i2 y hx h => TvfArgs.Ev.scalar (i1 _ hx (h.1 _ List.mem_cons_self)) (i2 _ hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun _ h1 h2 _ i1 i2 y hx h =>
      TvfArgs.Ev.relation (i1 _ hx (h.2 _ _ List.mem_cons_self)) h1 h2 (i2 _ hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun _ ih y hx h => TvfArgs.Ev.model (ih _ hx ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun s cs hs => h.2 s cs (List.mem_cons_of_mem _ hs)⟩)
  | exact fun hn _ _ i1 i2 y hx h => Rounds.Ev.next hn (i1 _ (hx.bind _) h) (i2 _ hx h)
  | exact fun hn _ ih y hx h => Rounds.Ev.err hn (ih _ (hx.bind _) h)
  | exact fun hm _ ih y hx h => TvfArgs.Ev.scalarErr hm (ih _ hx (h.1 _ hm))
  | exact fun hm _ ih y hx h => TvfArgs.Ev.relationErr hm (ih _ hx (h.2 _ _ hm))
  | skip
  all_goals
    intros
    try simp only [Expr.Meets, Scan.Meets, Agg.Meets, Win.Meets, exprs_meet, option_meets, computed_meet, aggs_meet, groups_meet, inputs_meet, args_meet, scan_meets] at *
    try simp_all only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_false_eq_true, true_and, and_true, and_self, true_implies, forall_const,
      List.map_cons, List.map_nil, Option.mem_def, Option.some.injEq, reduceCtorEq, false_implies, implies_true, forall_eq', and_imp, Ctx.Follows.bind, TvfArg.scalar.injEq,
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
theorem Expr.Ev.still (hM : M.Follows ask M') {o r a res} (h : Expr.Ev M x o r a res) : ∀ y, Ctx.Follows ask x y → a.Meets ask → Expr.Ev M' y o r a res := by
  in_still Expr.Ev.rec M M' ask hM

theorem Exprs.Ev.still (hM : M.Follows ask M') {o r a res} (h : Exprs.Ev M x o r a res) : ∀ y, Ctx.Follows ask x y → (∀ b ∈ a, b.Meets ask) → Exprs.Ev M' y o r a res := by
  in_still Exprs.Ev.rec M M' ask hM

theorem OnEach.Ev.still (hM : M.Follows ask M') {o q a l res} (h : OnEach.Ev M x o q a l res) : ∀ y, Ctx.Follows ask x y → (∀ b ∈ q, b.Meets ask) → OnEach.Ev M' y o q a l res := by
  in_still OnEach.Ev.rec M M' ask hM

/-- 題名: 2 つの意味が、ある関数だけで違うとき、その関数をどこでも呼ばない走査に許される結果は、どちらの意味でも許される

変数:
* `p` — 意味の違う関数であること
* `M` — 関数の意味
* `M'` — ほかの、関数の意味
* `x` — 走査を評価する場所
* `o` — 外側の行
* `s` — 走査
* `res` — 結果 -/
theorem Scan.Ev.still (hM : M.Follows ask M') {o s res} (h : Scan.Ev M x o s res) : ∀ y, Ctx.Follows ask x y → s.Meets ask → Scan.Ev M' y o s res := by
  in_still Scan.Ev.rec M M' ask hM

/-! ### Functions of the script that call no other -/

/-- 意味: `p` に当たる関数か、そのような関数の中の、別に計算される部分（`Fn.inside`）。 -/
inductive OrInside (p : Fn → Prop) : Fn → Prop
  | self {f : Fn} : p f → OrInside p f
  | inside {f : Fn} : OrInside p f → OrInside p f.inside

/-- 意味: 変数の読み取りでも、`F` にある関数の呼び出しでもないこと。 -/
def Outside (F : List (String × FunDef)) (f : Fn) : Prop := f.variable? = none ∧ definition F f = none

/-- 意味: 変数も、`F` にある関数も使わないこと。 -/
def Asks.outside (F : List (String × FunDef)) : Asks where
  call f _ _ := OrInside (Outside F) f
  cast _ _ _ := True
  agg _ _ := True
  win _ _ _ _ _ := True
  tvf _ _ _ _ := True
  table _ := True

/-- 意味: `F` にあるどの関数の本体も、`F` にある関数を呼ばず、変数を読まないこと。 -/
def Flat (F : List (String × FunDef)) : Prop := ∀ f d, definition F f = some d → d.body.Meets (.outside F)

theorem definition_first (x : String × FunDef) (F : List (String × FunDef)) (f : Fn) : definition (x :: F) f = (definition [x] f).or (definition F f) := by
  unfold definition
  split
  · rw [List.find?_cons, List.find?_cons]; cases answersTo x.1 f.name <;> rfl
  · rfl

theorem definition_cons {x : String × FunDef} {F : List (String × FunDef)} {f : Fn} (h : definition (x :: F) f = none) : definition [x] f = none ∧ definition F f = none := by
  rwa [definition_first, Option.or_eq_none_iff] at h

theorem definition_mem : ∀ {F : List (String × FunDef)} {f : Fn} {d : FunDef}, definition F f = some d → ∃ x ∈ F, definition [x] f = some d
  | [], f, d, h => by unfold definition at h; split at h <;> cases h
  | x :: F, f, d, h => by
    rw [definition_first, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, h1, h2⟩ := definition_mem h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem definition_inside {F : List (String × FunDef)} {f : Fn} : definition F f.inside = none := definition_variable (Fn.inside_variable f).choose_spec

theorem OrInside.undefined {F : List (String × FunDef)} {f : Fn} (h : OrInside (Outside F) f) : definition F f = none := by
  cases h with
  | self h => exact h.2
  | inside _ => exact definition_inside

theorem define_scalar {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn}, Outside F f → ∀ {ps t vs r}, (M.define F).scalar f ps t vs r ↔ M.scalar f ps t vs r
  | [], _, _, _, _, _, _ => .rfl
  | x :: F, f, h, ps, t, vs, r => by
    obtain ⟨h1, h2⟩ := definition_cons h.2
    simp only [Meaning.define, Meaning.reading, h.1, h1]
    exact define_scalar ⟨h.1, h2⟩

theorem define_form {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn} {ps rs r}, (M.define F).form f ps rs r → M.form f ps rs r
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, _, h => define_form h.2.2

theorem define_apart {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn}, (M.define F).apart f → M.apart f
  | [], _, h => h
  | _ :: _, _, h => define_apart h.2.2

theorem form_define {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn} {ps rs r}, Outside F f → M.form f ps rs r → (M.define F).form f ps rs r
  | [], _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, h, hr => have h1 := definition_cons h.2; ⟨h.1, h1.1, form_define ⟨h.1, h1.2⟩ hr⟩

theorem apart_define {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn}, Outside F f → M.apart f → (M.define F).apart f
  | [], _, _, h => h
  | _ :: _, _, h, hr => have h1 := definition_cons h.2; ⟨h.1, h1.1, apart_define ⟨h.1, h1.2⟩ hr⟩

/-- 題名: スクリプトの関数でない関数の、中の一部だけの失敗は、スクリプトの関数の意味を加えても、加える前からあるものだけである

変数:
* `M` — 関数の意味
* `F` — スクリプトの関数
* `f` — 関数
* `is` — その部分が使う引数の位置 -/
theorem define_inside {M : Meaning} : ∀ {F : List (String × FunDef)} {f : Fn} {is}, definition F f = none → (M.define F).inside f is →
    M.inside f is ∧ ∀ {ps t vs r}, (M.define F).scalar f.inside ps t vs r → M.scalar f.inside ps t vs r
  | [], _, _, _, h => ⟨h, fun h => h⟩
  | x :: F, f, is, h, hi => by
    obtain ⟨h1, h2⟩ := definition_cons h
    simp only [Meaning.define, Meaning.reading, h1] at hi
    obtain ⟨h3, h4⟩ := define_inside h2 hi
    refine ⟨h3, fun {ps t vs r} hr => ?_⟩
    obtain ⟨n, hn⟩ := Fn.inside_variable f
    simp only [Meaning.define, Meaning.reading, hn] at hr
    rcases hr with ⟨_, _, hr, _⟩ | ⟨g, js, h5, _, hr⟩
    · cases hr
    · obtain rfl := Fn.inside_inj h5
      rw [h1] at hr
      exact h4 hr.2

theorem define_rest {M : Meaning} : ∀ {F : List (String × FunDef)}, (M.define F).cast = M.cast ∧ (M.define F).agg = M.agg ∧ (M.define F).win = M.win ∧ (M.define F).pos = M.pos ∧ (M.define F).tvf = M.tvf
  | [] => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ :: F => define_rest (F := F)

/-- **A body that calls no function of the script means the same without their definitions.**

題名: 変数もスクリプトの関数も使わない所では、スクリプトの関数の意味を加えた意味で許される結果は、加える前の意味でも許される

変数:
* `M` — 関数の意味
* `F` — スクリプトの関数 -/
theorem define_follows (M : Meaning) (F : List (String × FunDef)) : (M.define F).Follows (.outside F) M where
  scalar f t as vs r hf hl hr := by
    cases hf with
    | self h => exact (define_scalar h).1 hr
    | inside h => exact scalar_part h hr
  form _ _ _ _ _ _ h := define_form h
  apart _ _ _ _ h := define_apart h
  inside _ _ _ _ hf h := ⟨(define_inside hf.undefined h).1, .inside hf⟩
  cast _ _ _ _ _ _ h := define_rest.1 ▸ h
  agg _ _ _ _ _ h := define_rest.2.1 ▸ h
  win _ _ _ _ _ _ _ h := define_rest.2.2.1 ▸ h
  pos _ _ _ _ _ _ _ _ _ h := define_rest.2.2.2.1 ▸ h
  framed _ _ _ _ _ _ _ h := define_rest.2.1 ▸ h
  tvf _ _ _ _ _ _ _ _ h := define_rest.2.2.2.2 ▸ h
where
  scalar_part {f : Fn} : ∀ {F : List (String × FunDef)} {ps t vs r}, OrInside (Outside F) f → (M.define F).scalar f.inside ps t vs r → M.scalar f.inside ps t vs r
  | [], _, _, _, _, _, h => h
  | x :: F, ps, t, vs, r, h, hr => by
    obtain ⟨n, hn⟩ := Fn.inside_variable f
    have h1 := definition_cons h.undefined
    simp only [Meaning.define, Meaning.reading, hn] at hr
    rcases hr with ⟨_, _, hr, _⟩ | ⟨g, js, h5, _, hr⟩
    · cases hr
    · obtain rfl := Fn.inside_inj h5
      rw [h1.1] at hr
      exact (define_inside h1.2 hr.1).2 hr.2

/-- 題名: どの関数も、スクリプトのほかの関数を呼ばないなら、関数の本体に許される結果は、ほかの関数の意味を加えても加えなくても同じだけ許される

変数:
* `M` — 関数の意味
* `F` — スクリプトの関数
* `V` — 変数の値 -/
theorem define_wider {F : List (String × FunDef)} (hF : Flat F) (M : Meaning) (V : String → Option (Ty × Value)) : ((M.define F).reading ⟨V, F⟩).Wider (M.reading ⟨V, F⟩) where
  scalar f ps t vs r h := by
    simp only [Meaning.reading] at h ⊢
    split at h
    · refine h.imp_right fun ⟨g, is, h1, h2, h3⟩ => ⟨g, is, h1, h2, ?_⟩
      split at h3
      · rename_i d hd
        obtain ⟨e, h4, q, h5, h6, h7, h8⟩ := h3
        have h9 := h5.still (define_follows M F) (hF _ _ hd)
        exact ⟨e, h4, q, h9.1, h6, h7, h8.still (define_follows M F) _ (.plain fun _ _ _ h => h) h9.2⟩
      · rename_i hd
        have h4 := define_inside hd h3.1
        exact ⟨h4.1, h1 ▸ h4.2 (h1 ▸ h3.2)⟩
    · split at h
      · rename_i hd; exact ⟨h.1, h.2.1, h.2.2.still (define_follows M F) _ (.plain fun _ _ _ h => h) (hF _ _ hd)⟩
      · rename_i hv _ hd; exact (define_scalar ⟨hv, hd⟩).1 h
  form := by
    funext f ps rs r
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, form_define ⟨h1, h2⟩ h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, define_form h3⟩⟩
  apart := by
    funext f
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, apart_define ⟨h1, h2⟩ h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, define_apart h3⟩⟩
  inside f is h := by
    simp only [Meaning.reading] at h ⊢
    split at h
    · rename_i hd; obtain ⟨q, h1, h2⟩ := h; exact ⟨q, (h1.still (define_follows M F) (hF _ _ hd)).1, h2⟩
    · rename_i hd; exact (define_inside hd h).1
  cast := (define_rest (M := M) (F := F)).1.symm
  agg := (define_rest (M := M) (F := F)).2.1.symm
  win := (define_rest (M := M) (F := F)).2.2.1.symm
  pos := (define_rest (M := M) (F := F)).2.2.2.1.symm
  tvf := (define_rest (M := M) (F := F)).2.2.2.2.symm

/-! ### Statements -/

/-- 意味: MERGE の句の、条件と値の式のどこで使っているものが、`ask` の求めることを満たすこと。 -/
def Clause.Meets (ask : Asks) (c : Clause) : Prop := c.cond.Meets ask ∧ ∀ a ∈ c.values, a.Meets ask

/-- 意味: 行を変える文のどこで使っているものが、`ask` の求めることを満たすこと。 -/
def Dml.Meets (ask : Asks) : Dml → Prop
  | .insert src => ∀ s ∈ src, s.1.Meets ask ∧ ∀ e ∈ s.2, e.Meets ask
  | .update c sets => c.Meets ask ∧ ∀ e, some e ∈ sets → e.Meets ask
  | .delete c => c.Meets ask
  | .truncate => True
  | .merge s on cs => s.Meets ask ∧ on.Meets ask ∧ ∀ c ∈ cs, c.Meets ask

/-- 意味: 文のどこで使っているものが、`ask` の求めることを満たすこと。 -/
def Command.Meets (ask : Asks) : Command → Prop
  | .dml t d => t.scan.Meets ask ∧ d.Meets ask
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.scan.Meets ask
  | .empty .. | .drop .. => True
  | .gated f c => ask.table f ∧ (∀ ts, c.kept = some ts → ∀ t ∈ ts, t.scan.Meets ask) ∧ c.Meets ask

theorem Stmt.Ev.still (hM : M.Follows ask M') {T T' : Tables} (hT : ∀ n r, ask.table n → T n r → T' n r) {q : Stmt} {res} (h : Stmt.Ev M T q res) (hq : q.scan.Meets ask) : Stmt.Ev M' T' q res := by
  cases h with
  | rows h1 h2 h3 => exact .rows (h1.still hM _ (.plain hT) hq) h2 h3
  | err h => exact .err (h.still hM _ (.plain hT) hq)

theorem Added.Ev.still (hM : M.Follows ask M') (hx : x.Follows ask y) {as res} (h : Added.Ev M x as res) (ha : ∀ s ∈ as, s.1.Meets ask ∧ ∀ e ∈ s.2, e.Meets ask) : Added.Ev M' y as res := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih =>
    have h3 := ha _ List.mem_cons_self
    exact .cons (h1.still hM _ hx h3.1) (Each.mono (fun _ _ h => h.still hM _ hx h3.2) h2) (ih fun s hs => ha s (List.mem_cons_of_mem _ hs))
  | scanErr hm h => exact .scanErr hm (h.still hM _ hx (ha _ hm).1)
  | err hm h1 hr h2 => exact .err hm (h1.still hM _ hx (ha _ hm).1) hr (h2.still hM _ hx (ha _ hm).2)

theorem Chosen.Ev.still (hM : M.Follows ask M') (hx : x.Follows ask y) {r cs res} (h : Chosen.Ev M x r cs res) (hc : ∀ c ∈ cs, c.2.cond.Meets ask) : Chosen.Ev M' y r cs res := by
  induction h with
  | nil => exact .nil
  | hit h => exact .hit (h.still hM _ hx (hc _ List.mem_cons_self))
  | miss h hv _ ih => exact .miss (h.still hM _ hx (hc _ List.mem_cons_self)) hv (ih fun c h => hc c (List.mem_cons_of_mem _ h))
  | err h => exact .err (h.still hM _ hx (hc _ List.mem_cons_self))
  | bad h hv => exact .bad (h.still hM _ hx (hc _ List.mem_cons_self)) hv

theorem clause_mem {cs : List Clause} {c : Nat × Clause} (h : c ∈ numbered cs) : c.2 ∈ cs := by
  obtain ⟨d, h1, rfl⟩ := List.mem_map.1 h
  exact List.fst_mem_of_mem_zipIdx h1

theorem written_meet {cs : List Clause} {n : Nat} {es : List Expr} (hc : ∀ c ∈ cs, c.Meets ask) (h : written cs n = some es) : ∀ e ∈ es, e.Meets ask := by
  obtain ⟨c, h1, h2⟩ := numbered_mem h
  simpa only [Clause.values, h2, Option.getD_some] using (hc c h1).2

theorem Dml.Ev.still (hM : M.Follows ask M') (hx : x.Follows ask y) {t : Target} {d : Dml} {res} (h : Dml.Ev M x t d res) (ht : t.scan.Meets ask) (hd : d.Meets ask) : Dml.Ev M' y t d res := by
  have ex : ∀ {c : Expr} {ts vs}, c.Meets ask → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs → Each (fun r v => Expr.Ev M' y .empty r c (.ok v)) ts vs :=
    fun hc => Each.mono fun _ _ h => h.still hM _ hx hc
  have nv : ∀ {cs : List (Col × Option Expr)} {ps new}, (∀ c ∈ cs, ∀ e, c.2 = some e → e.Meets ask) → Each (fun (p : Asn × Value) r => Each (NewValue M x p.1 p.2) cs r) ps new →
      Each (fun p r => Each (NewValue M' y p.1 p.2) cs r) ps new := by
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
      · rename_i hv; rw [ite_eq_left hv]; exact h.still hM _ hx (ha c hm e hc2)
      · rename_i hv; rw [ite_eq_right hv]; exact h
  have src : ∀ {s ss}, s.Meets ask → Source M x s ss → Source M' y s ss := fun hs ⟨l, h1, h2⟩ => ⟨l, h1.still hM _ hx hs, h2⟩
  have on : ∀ {q : Expr} {ss ts hits}, q.Meets ask → Each (fun r bs => OnEach.Ev M x .empty (some q) r ss (.ok bs)) ts hits → Each (fun r bs => OnEach.Ev M' y .empty (some q) r ss (.ok bs)) ts hits :=
    fun hq => Each.mono fun _ _ h => h.still hM _ hx (by rintro _ ⟨⟩; exact hq)
  have ch : ∀ {cs : List Clause} {js : List (Joined Nat)} {ns}, (∀ c ∈ cs, c.Meets ask) → Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun j n => Chosen.Ev M' y j.row (clausesFor j.side cs) (.ok n)) js ns :=
    fun hc => Each.mono fun _ _ h => h.still hM hx fun c h => (hc _ (clause_mem (List.mem_filter.1 h).1)).1
  have wr : ∀ {cs : List Clause} {ps : List (Joined Nat × Nat)} {ws}, (∀ c ∈ cs, c.Meets ask) → Each (fun p v => Wrote M x cs p.1.row p.2 v) ps ws → Each (fun p v => Wrote M' y cs p.1.row p.2 v) ps ws := by
    refine fun hc => Each.mono fun p _ h => ?_
    unfold Wrote at h ⊢
    split at h
    · rename_i hw; obtain ⟨vs, h1, h2⟩ := h; exact ⟨vs, h1, h2.still hM _ hx (written_meet hc hw)⟩
    · exact h
  have tb : ∀ {res}, Scan.Ev M x .empty t.scan res → Scan.Ev M' y .empty t.scan res := fun h => h.still hM _ hx ht
  have se : ∀ {sets : List (Option Expr)}, (∀ e, some e ∈ sets → e.Meets ask) → ∀ c ∈ t.cols.zip sets, ∀ e, c.2 = some e → e.Meets ask := fun h c hc e he =>
    h e (he ▸ (List.of_mem_zip hc).2)
  have sm : ∀ {sets : List (Option Expr)} {a}, (∀ e, some e ∈ sets → e.Meets ask) → some a ∈ (t.cols.zip sets).map (·.2) → a.Meets ask := fun h ha => by
    obtain ⟨c, h1, h2⟩ := List.mem_map.1 ha; exact se h c h1 _ h2
  have cl : ∀ {cs : List Clause} {side}, (∀ c ∈ cs, c.Meets ask) → ∀ c ∈ clausesFor side cs, c.2.cond.Meets ask := fun hc c h => (hc _ (clause_mem (List.mem_filter.1 h).1)).1
  cases h with
  | insert h1 h2 h3 h4 h5 => exact .insert (tb h1) h2 (h3.still hM hx hd) h4 h5
  | insertErr h => exact .insertErr (h.still hM hx hd)
  | insertUnfit h h1 h2 => exact .insertUnfit (h.still hM hx hd) h1 h2
  | update h1 h2 h3 h4 h5 => exact .update (tb h1) (ex hd.1 h2) (nv (se hd.2) h3) h4 h5
  | updateCond h1 h2 h3 => exact .updateCond (tb h1) h2 (h3.still hM _ hx hd.1)
  | updateErr h1 h2 h3 h4 h5 => exact .updateErr (tb h1) (ex hd.1 h2) h3 h4 (h5.still hM _ hx (sm hd.2 h4))
  | updateEarly h1 h2 h3 h4 h5 h6 => have h7 := h5.still hM (sm hd.2 h4); exact .updateEarly (tb h1) (ex hd.1 h2) h3 h4 h7.1 (h6.still hM _ hx h7.2)
  | updateBad h1 h2 h3 h4 => exact .updateBad (tb h1) (ex hd.1 h2) h3 h4
  | updateUnfit h1 h2 h3 h4 h5 => exact .updateUnfit (tb h1) (ex hd.1 h2) (nv (se hd.2) h3) h4 h5
  | delete h1 h2 h3 h4 => exact .delete (tb h1) (ex hd h2) h3 h4
  | deleteCond h1 h2 h3 => exact .deleteCond (tb h1) h2 (h3.still hM _ hx hd)
  | deleteBad h1 h2 h3 h4 => exact .deleteBad (tb h1) (ex hd h2) h3 h4
  | truncate => exact .truncate
  | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .merge (tb h1) h2 (src hd.1 h3) (on hd.2.1 h4) h5 (ch hd.2.2 h6) (wr hd.2.2 h7) h8 h9 h10 h11
  | mergeMany h1 h2 => exact .mergeMany (tb h1) h2
  | mergeSource h1 h2 => exact .mergeSource (tb h1) (h2.still hM _ hx hd.1)
  | mergeOn h1 h2 h3 h4 => exact .mergeOn (tb h1) (src hd.1 h2) h3 (h4.still hM _ hx (by rintro _ ⟨⟩; exact hd.2.1))
  | mergeCond h1 h2 h3 h4 h5 => exact .mergeCond (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (h5.still hM hx (cl hd.2.2))
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
    have h8 := h6.still hM (hd.2.2 _ h5).1; exact .mergeCondEarly (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 h5 h8.1 (h7.still hM _ hx h8.2)
  | mergeErr h1 h2 h3 h4 h5 h6 h7 h8 => exact .mergeErr (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) h6 h7 (h8.still hM _ hx (written_meet hd.2.2 h7))
  | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have h11 := h9.still hM ((hd.2.2 _ h7).2 _ h8); exact .mergeEarly (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) h6 h7 h8 h11.1 (h10.still hM _ hx h11.2)
  | mergeUnfit h1 h2 h3 h4 h5 h6 h7 => exact .mergeUnfit (tb h1) (src hd.1 h2) (on hd.2.1 h3) h4 (ch hd.2.2 h5) (wr hd.2.2 h6) h7
  | scanErr h1 h2 => exact .scanErr h1 (tb h2)

theorem Command.Ev.still (hM : M.Follows ask M') {T T' : Tables} (hT : ∀ n r, ask.table n → T n r → T' n r) {c : Command} {res} (h : Command.Ev M T c res) (hc : c.Meets ask) : Command.Ev M' T' c res := by
  have q : ∀ {ts q r}, q.scan.Meets ask → Put ts (Stmt.Ev M T q) r → Put ts (Stmt.Ev M' T' q) r := fun hq => Put.mono fun _ h => h.still hM hT hq
  have d : ∀ {t d r}, t.scan.Meets ask ∧ d.Meets ask → Dml.Put M (.mk T []) t d r → Dml.Put M' (.mk T' []) t d r := fun hd => Put.mono fun _ h => h.still hM (.plain hT) hd.1 hd.2
  induction h with
  | dml h => exact .dml (d hc h)
  | dmlErr h => exact .dmlErr (d hc h)
  | create h => exact .create (q hc h)
  | createErr h => exact .createErr (q hc h)
  | empty => exact .empty
  | set h => exact .set (q hc h)
  | setErr h => exact .setErr (q hc h)
  | assert h => exact .assert (h.still hM hT hc)
  | assertFails h hv => exact .assertFails (h.still hM hT hc) hv
  | assertErr h => exact .assertErr (h.still hM hT hc)
  | query h => exact .query (q hc h)
  | queryErr h => exact .queryErr (q hc h)
  | taken h1 h2 _ ih => exact .taken (hT _ _ hc.1 h1) h2 (ih hc.2.2)
  | shut h1 h2 h3 h4 =>
    refine .shut (hT _ _ hc.1 h1) h2 h3 ?_
    have hk := hc.2.1 _ h3
    clear h3
    induction h4 with
    | nil => exact .nil
    | cons h _ ih => exact .cons (q (q := Target.all _) (hk _ List.mem_cons_self) h) (ih fun t ht => hk t (List.mem_cons_of_mem _ ht))
    | err h => exact .err (q (q := Target.all _) (hk _ List.mem_cons_self) h)
    | later h _ ih => exact .later (q (q := Target.all _) (hk _ List.mem_cons_self) h) (ih fun t ht => hk t (List.mem_cons_of_mem _ ht))
  | flagErr h => exact .flagErr (hT _ _ hc.1 h)

/-! ## One question from others -/

/-- 意味: 質問 `B` の求めることが、どれも、質問 `A i` のすべてが求めることから従うこと。 -/
structure Asks.From {ι : Type} (A : ι → Asks) (B : Asks) : Prop where
  call : ∀ f t as, (∀ i, (A i).call f t as) → B.call f t as
  cast : ∀ t u s, (∀ i, (A i).cast t u s) → B.cast t u s
  agg : ∀ f t, (∀ i, (A i).agg f t) → B.agg f t
  win : ∀ f t n b k, (∀ i, (A i).win f t n b k) → B.win f t n b k
  tvf : ∀ n sig rs as, (∀ i, (A i).tvf n sig rs as) → B.tvf n sig rs as
  table : ∀ n, (∀ i, (A i).table n) → B.table n

section
variable {ι : Type} {A : ι → Asks} {B : Asks}

mutual
/-- 題名: 式がいくつかの質問の求めることをすべて満たすなら、そこから従う質問の求めることも満たす

変数:
* `A` — 質問の集まり
* `B` — そこから従う質問 -/
theorem Expr.Meets.of (hB : Asks.From A B) : ∀ (a : Expr), (∀ i, a.Meets (A i)) → a.Meets B
  | .lit .., _ | .col .., _ => trivial
  | .call _ _ as, h => ⟨hB.call _ _ _ fun i => (h i).1, Exprs.Meets.of hB as fun i => (h i).2⟩
  | .makeStruct _ as, h => Exprs.Meets.of hB as h
  | .cast _ a _, h => ⟨hB.cast _ _ _ fun i => (h i).1, Expr.Meets.of hB a fun i => (h i).2⟩
  | .getField _ a _, h => Expr.Meets.of hB a h
  | .withExpr _ _ _ b, h => Expr.Meets.of hB b h
  | .subquery _ _ _ i s, h => ⟨Expr.Meets?.of hB i fun j => (h j).1, Scan.Meets.of hB s fun j => (h j).2⟩
theorem Exprs.Meets.of (hB : Asks.From A B) : ∀ (as : List Expr), (∀ i, Exprs.Meets (A i) as) → Exprs.Meets B as
  | [], _ => trivial
  | a :: as, h => ⟨Expr.Meets.of hB a fun i => (h i).1, Exprs.Meets.of hB as fun i => (h i).2⟩
theorem Expr.Meets?.of (hB : Asks.From A B) : ∀ (a : Option Expr), (∀ i, Expr.Meets? (A i) a) → Expr.Meets? B a
  | none, _ => trivial
  | some a, h => Expr.Meets.of hB a h
theorem Computed.Meets.of (hB : Asks.From A B) : ∀ (as : List (Col × Expr)), (∀ i, Computed.Meets (A i) as) → Computed.Meets B as
  | [], _ => trivial
  | (_, a) :: as, h => ⟨Expr.Meets.of hB a fun i => (h i).1, Computed.Meets.of hB as fun i => (h i).2⟩
theorem Agg.Meets.of (hB : Asks.From A B) : ∀ (a : Agg), (∀ i, a.Meets (A i)) → a.Meets B
  | .mk _ _ as _ _ _ _ _, h => ⟨hB.agg _ _ fun i => (h i).1, Exprs.Meets.of hB as fun i => (h i).2⟩
theorem Aggs.Meets.of (hB : Asks.From A B) : ∀ (as : List (Col × Agg)), (∀ i, Aggs.Meets (A i) as) → Aggs.Meets B as
  | [], _ => trivial
  | (_, a) :: as, h => ⟨Agg.Meets.of hB a fun i => (h i).1, Aggs.Meets.of hB as fun i => (h i).2⟩
theorem Calls.Meets.of (hB : Asks.From A B) : ∀ (as : List Agg), (∀ i, Calls.Meets (A i) as) → Calls.Meets B as
  | [], _ => trivial
  | a :: as, h => ⟨Agg.Meets.of hB a fun i => (h i).1, Calls.Meets.of hB as fun i => (h i).2⟩
theorem Win.Meets.of (hB : Asks.From A B) : ∀ (a : Win), (∀ i, a.Meets (A i)) → a.Meets B
  | .mk _ _ as _ _ _, h => ⟨hB.win _ _ _ _ _ fun i => (h i).1, Exprs.Meets.of hB as fun i => (h i).2⟩
theorem Wins.Meets.of (hB : Asks.From A B) : ∀ (as : List (Col × Win)), (∀ i, Wins.Meets (A i) as) → Wins.Meets B as
  | [], _ => trivial
  | (_, a) :: as, h => ⟨Win.Meets.of hB a fun i => (h i).1, Wins.Meets.of hB as fun i => (h i).2⟩
theorem Groups.Meets.of (hB : Asks.From A B) : ∀ (as : List WinGroup), (∀ i, Groups.Meets (A i) as) → Groups.Meets B as
  | [], _ => trivial
  | .mk _ _ fs :: as, h => ⟨Wins.Meets.of hB fs fun i => (h i).1, Groups.Meets.of hB as fun i => (h i).2⟩
theorem Args.Meets.of (hB : Asks.From A B) : ∀ (as : List TvfArg), (∀ i, Args.Meets (A i) as) → Args.Meets B as
  | [], _ => trivial
  | .scalar a :: as, h => ⟨Expr.Meets.of hB a fun i => (h i).1, Args.Meets.of hB as fun i => (h i).2⟩
  | .relation s _ :: as, h => ⟨Scan.Meets.of hB s fun i => (h i).1, Args.Meets.of hB as fun i => (h i).2⟩
  | .model .. :: as, h => Args.Meets.of hB as h
theorem Entries.Meets.of (hB : Asks.From A B) : ∀ (as : List (String × Scan)), (∀ i, Entries.Meets (A i) as) → Entries.Meets B as
  | [], _ => trivial
  | (_, s) :: as, h => ⟨Scan.Meets.of hB s fun i => (h i).1, Entries.Meets.of hB as fun i => (h i).2⟩
theorem Inputs.Meets.of (hB : Asks.From A B) : ∀ (as : List (Scan × List Col)), (∀ i, Inputs.Meets (A i) as) → Inputs.Meets B as
  | [], _ => trivial
  | (s, _) :: as, h => ⟨Scan.Meets.of hB s fun i => (h i).1, Inputs.Meets.of hB as fun i => (h i).2⟩
theorem Scan.Meets?.of (hB : Asks.From A B) : ∀ (a : Option Scan), (∀ i, Scan.Meets? (A i) a) → Scan.Meets? B a
  | none, _ => trivial
  | some a, h => Scan.Meets.of hB a h
theorem Scan.Meets.of (hB : Asks.From A B) : ∀ (s : Scan), (∀ i, s.Meets (A i)) → s.Meets B
  | .singleRow _, _ | .withRef .., _ => trivial
  | .table .., h | .recursiveRef _, h => hB.table _ h
  | .filter _ i c, h => ⟨Scan.Meets.of hB i fun j => (h j).1, Expr.Meets.of hB c fun j => (h j).2⟩
  | .project _ cs i, h => ⟨Computed.Meets.of hB cs fun j => (h j).1, Scan.Meets.of hB i fun j => (h j).2⟩
  | .join _ _ l r on _, h => ⟨Scan.Meets.of hB l fun j => (h j).1, Scan.Meets.of hB r fun j => (h j).2.1, Expr.Meets?.of hB on fun j => (h j).2.2⟩
  | .aggregate _ i ks as, h => ⟨Scan.Meets.of hB i fun j => (h j).1, Computed.Meets.of hB ks fun j => (h j).2.1, Aggs.Meets.of hB as fun j => (h j).2.2⟩
  | .analytic _ i gs, h => ⟨Scan.Meets.of hB i fun j => (h j).1, Groups.Meets.of hB gs fun j => (h j).2⟩
  | .setOp _ _ is, h => Inputs.Meets.of hB is h
  | .recursive _ b st, h => ⟨Inputs.Meets.of hB b fun j => (h j).1, Inputs.Meets.of hB st fun j => (h j).2⟩
  | .array _ i as _ _ on _, h => ⟨Scan.Meets?.of hB i fun j => (h j).1, Exprs.Meets.of hB as fun j => (h j).2.1, Expr.Meets?.of hB on fun j => (h j).2.2⟩
  | .grouping _ _ _ _ _ _ b, h | .keyed _ _ b, h => Scan.Meets.of hB b h
  | .pivot _ i ks calls t vs _, h => ⟨fun v hv => hB.call _ _ _ fun j => (h j).1 v hv, Scan.Meets.of hB i fun j => (h j).2.1, Computed.Meets.of hB ks fun j => (h j).2.2.1,
      Calls.Meets.of hB calls fun j => (h j).2.2.2.1, Expr.Meets.of hB t fun j => (h j).2.2.2.2.1, Exprs.Meets.of hB vs fun j => (h j).2.2.2.2.2⟩
  | .unpivot _ i _ _ _ _ ps _, h => ⟨Scan.Meets.of hB i fun j => (h j).1, Computed.Meets.of hB ps fun j => (h j).2⟩
  | .sample _ i .., h => Scan.Meets.of hB i h
  | .withs _ es q, h => ⟨Entries.Meets.of hB es fun j => (h j).1, Scan.Meets.of hB q fun j => (h j).2⟩
  | .tvf _ _ _ _ _ as _ _, h => ⟨hB.tvf _ _ _ _ fun j => (h j).1, Args.Meets.of hB as fun j => (h j).2⟩
  | .orderBy _ i _, h => Scan.Meets.of hB i h
  | .limit _ i _ _, h => Scan.Meets.of hB i h
end

end

/-! ## Every value of the parts leads to an outcome -/

/-- 意味: 窓関数の呼び出しに、どの行の並びでも、許される結果があること。外部の窓関数、番号付けや前後の行の窓関数、枠の上の集約関数の、どれかとして。`b` は、枠が書かれているか。 -/
def Meaning.Windowed (M : Meaning) (f : Fn) (t : Ty) (n : String) (b : Bool) : Prop :=
  (b = false ∧ ∀ rows, ∃ r, M.win f t rows r) ∨ (∀ s, ∃ r, M.pos f t n s r) ∨ (b = true ∧ ∀ rows, ∃ r, M.agg f t rows r)

/-- **Every value of the parts leads to an outcome.** A tree that meets this calls no function that could be left without one, whatever its arguments are: not for the values that occur, but for every list of values
as long as the arguments. So the function that is not reached for one value of a condition counts, too: `IF(RAND() < 0.5, 1, g())` does not meet it where `g` has no meaning. AND, OR, IF, CASE and the like have rules of
their own, and only their operands are asked. The values are not asked to be of the types of the arguments, so more is demanded than an outcome for well-typed values. What is done with the value afterwards, such as the
conversion of an assignment (`Reference.Converts`), is not in the tree and has to be asked apart; the read expression has it as a CAST.

A call of a table function (`tvf`) that hands over an argument that is no constant can hardly meet this: among the values it may have is the text that stands for an argument left out (`omitted`), and an external contract
has no outcome for the call without that argument. So `Expr.outcome` and `Stmt.outcome` say nothing of such a call. It is no mistake of the condition: a computed argument with exactly that text as its value is read as left out by `meaning`,
too (`Decls.tvf?`), and has no outcome there.

The name under which a recursive query reads itself (`Core.workName`) is answered by the query and not by `T`, so nothing is asked of it. That it is read inside such a query only is a matter of `Scan.Fits`.

意味: `M` で、関数、型変換、集約関数、窓関数、テーブル関数に、どの引数の値でも、許される結果があり、`T` で、読むテーブルに内容かエラーがあること。再帰する問い合わせが読む自分自身は、`T` に無くてよい。 -/
def Asks.answered (M : Meaning) (T : Tables) : Asks where
  call f t as := f.name ∈ lazyNames ∨ (∃ g : Fn, f = g.inside) ∨ ∀ vs, vs.length = (valueArgs as).length → ∃ r, M.scalar f (as.filterMap partOf) t vs r
  cast t u s := ∀ v, ∃ r, M.cast t u s v r
  agg f t := ∀ rows, ∃ r, M.agg f t rows r
  win f t n b _ := M.Windowed f t n b
  tvf n sig rs as := ∀ vs, Each ArgVal.Of as vs → ∃ r, M.tvf n sig rs vs r
  table n := n = Core.workName ∨ ∃ r, T n r

/-- 意味: 関係 `R` に結果が無ければ、失敗とみなしたもの。 -/
def OrFails {β : Type} (R : Except Err β → Prop) (r : Except Err β) : Prop := R r ∨ ((¬ ∃ r, R r) ∧ ∃ e, r = .error e)

theorem OrFails.of {β : Type} {R : Except Err β → Prop} {r : Except Err β} (h : ∃ r, R r) (hr : OrFails R r) : R r := hr.resolve_right fun h1 => h1.1 h

/-- 意味: `M` で結果の無い関数を、失敗するものとみなした意味。窓関数と、枠の上の集約関数は、どの形の呼び出しにも結果があるとは言えないときに、失敗するものとみなす。 -/
def Meaning.filled (M : Meaning) : Meaning where
  scalar f ps t vs r := M.scalar f ps t vs r ∨ (f.name ∉ lazyNames ∧ (∀ g : Fn, f ≠ g.inside) ∧ (¬ ∃ r, M.scalar f ps t vs r) ∧ ∃ e, r = .error e)
  form := M.form
  apart := M.apart
  inside := M.inside
  cast t u s v := OrFails (M.cast t u s v)
  agg f t rows r := M.agg f t rows r ∨ ((¬ ∃ r, M.agg f t rows r) ∧ (∀ n, ¬ M.Windowed f t n true) ∧ ∃ e, r = .error e)
  win f t rows r := M.win f t rows r ∨ ((∀ n, ¬ M.Windowed f t n false) ∧ ∃ e, r = .error e)
  pos f t n s r := M.pos f t n s r ∨ ((∀ b, ¬ M.Windowed f t n b) ∧ ∃ e, r = .error e)
  tvf n sig rs vs := OrFails (M.tvf n sig rs vs)

/-- 意味: 内容の無い名前を読むことを、失敗とみなしたもの。再帰する問い合わせが自分自身を読む名前は、そのままにする。 -/
def Tables.filled (T : Tables) : Tables := fun n r => T n r ∨ (n ≠ Core.workName ∧ (¬ ∃ r, T n r) ∧ ∃ e, r = .error e)

theorem Tables.filled_of {T : Tables} {n : String} {r} (h : n = Core.workName ∨ ∃ r, T n r) (hr : T.filled n r) : T n r := hr.resolve_right fun h1 => h.elim h1.1 h1.2.1

theorem Meaning.filled_follows (M : Meaning) (T : Tables) : M.filled.Follows (.answered M T) M where
  scalar _ _ _ vs _ h hl hr := hr.resolve_right fun h1 => h.elim h1.1 fun h => h.elim (fun ⟨g, h2⟩ => h1.2.1 g h2) fun h2 => h1.2.2.1 (h2 vs hl)
  form _ _ _ _ _ _ h := h
  apart _ _ _ _ h := h
  inside _ _ _ _ _ h := ⟨h, .inr (.inl ⟨_, rfl⟩)⟩
  cast _ _ _ v _ h hr := hr.of (h v)
  agg _ _ rows _ h hr := hr.resolve_right fun h1 => h1.1 (h rows)
  win _ _ n _ _ _ h hr := hr.resolve_right fun h1 => h1.1 n h
  pos _ _ _ b _ _ _ h _ hr := hr.resolve_right fun h1 => h1.1 b h
  framed _ _ n _ _ _ h hr := hr.resolve_right fun h1 => h1.2.1 n h
  tvf _ _ _ _ vs _ h ho hr := hr.of (h vs ho)

theorem Meaning.follows_filled (M : Meaning) (T : Tables) : M.Follows (.answered M T) M.filled where
  scalar _ _ _ _ _ _ _ h := .inl h
  form _ _ _ _ _ _ h := h
  apart _ _ _ _ h := h
  inside _ _ _ _ _ h := ⟨h, .inr (.inl ⟨_, rfl⟩)⟩
  cast _ _ _ _ _ _ h := .inl h
  agg _ _ _ _ _ h := .inl h
  win _ _ _ _ _ _ _ h := .inl h
  pos _ _ _ _ _ _ _ _ _ h := .inl h
  framed _ _ _ _ _ _ _ h := .inl h
  tvf _ _ _ _ _ _ _ _ h := .inl h

/-- **What the question is for.** If every value of the parts leads to an outcome, no outcome of the statement is missing because something in it has no meaning: whoever counts such a thing as a failure permits nothing
new. So where the statement has no failure, none was passed over in silence.

題名: 文が使うどの関数にも、どの引数の値でも結果があり、読むどのテーブルにも内容かエラーがあるなら、結果の無いものを失敗とみなしても、文に許される結果は変わらない

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `c` — 文
* `res` — 結果 -/
theorem Command.Ev.answered {M : Meaning} {T : Tables} {c : Command} (hc : c.Meets (.answered M T)) {res} : Command.Ev M.filled T.filled c res ↔ Command.Ev M T c res :=
  ⟨fun h => h.still (M.filled_follows T) (fun _ _ hn h => Tables.filled_of hn h) hc, fun h => h.still (M.follows_filled _) (fun _ _ _ h => .inl h) hc⟩

/-- 題名: 式が使うどの関数にも、どの引数の値でも結果があり、読むどのテーブルにも内容かエラーがあるなら、結果の無いものを失敗とみなしても、式に許される結果は変わらない

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `o` — 外側の行
* `r` — いまの行
* `a` — 式
* `res` — 結果 -/
theorem Expr.Ev.answered {M : Meaning} {T : Tables} {a : Expr} (ha : a.Meets (.answered M T)) {o r res} : Expr.Ev M.filled (.mk T.filled []) o r a res ↔ Expr.Ev M (.mk T []) o r a res :=
  ⟨fun h => h.still (M.filled_follows T) _ (.plain fun _ _ hn h => Tables.filled_of hn h) ha, fun h => h.still (M.follows_filled _) _ (.plain fun _ _ _ h => .inl h) ha⟩

/-- 題名: 問い合わせが使うどの関数にも、どの引数の値でも結果があり、読むどのテーブルにも内容かエラーがあるなら、結果の無いものを失敗とみなしても、問い合わせに許される結果は変わらない

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `q` — 問い合わせ
* `res` — 結果 -/
theorem Stmt.Ev.answered {M : Meaning} {T : Tables} {q : Stmt} (hq : q.scan.Meets (.answered M T)) {res} : Stmt.Ev M.filled T.filled q res ↔ Stmt.Ev M T q res :=
  ⟨fun h => h.still (M.filled_follows T) (fun _ _ hn h => Tables.filled_of hn h) hq, fun h => h.still (M.follows_filled _) (fun _ _ _ h => .inl h) hq⟩

theorem Scan.Ev.answered {M : Meaning} {T : Tables} {s : Scan} (hs : s.Meets (.answered M T)) {o res} : Scan.Ev M.filled (.mk T.filled []) o s res ↔ Scan.Ev M (.mk T []) o s res :=
  ⟨fun h => h.still (M.filled_follows T) _ (.plain fun _ _ hn h => Tables.filled_of hn h) hs, fun h => h.still (M.follows_filled _) _ (.plain fun _ _ _ h => .inl h) hs⟩

/-- 題名: 結果の無い呼び出しを引数に持つ関数の呼び出しは、その引数の値が要らない実行があっても、「どの値でも結果がある」という条件を満たさない

`IF(RAND() < 0.5, 1, g())` で、`g` に意味が無いときがそうである。

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `f` — 外側の関数
* `t` — その型
* `as` — その引数
* `g` — 意味の無い関数。変数の読み取りでも、関数の中の一部を表す名前（`Fn.inside`）でもない
* `u` — その型 -/
theorem unanswered {M : Meaning} {T : Tables} {f g : Fn} {t u : Ty} {as : List Expr} (hg : g.name ∉ lazyNames) (hi : g.variable? = none) (h : ∀ ps vs r, ¬ M.scalar g ps u vs r) (ha : .call g u [] ∈ as) :
    ¬ (Expr.call f t as).Meets (.answered M T) := fun ⟨_, h1⟩ =>
  (((exprs_meet.1 h1 _ ha).1.resolve_left hg).resolve_left (fun ⟨k, hk⟩ => by obtain ⟨_, h2⟩ := Fn.inside_variable k; rw [← hk, hi] at h2; cases h2) [] rfl).elim fun r h2 => h _ _ r h2

end Flowtract.GoogleSql.Tree
