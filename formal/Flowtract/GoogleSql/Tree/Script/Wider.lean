import Flowtract.GoogleSql.Tree.Script.Local

/-!
# Flowtract.GoogleSql.Tree.Script.Wider — a statement permits no less where more names have a meaning

The translation of a script adds variables: the flags of its branches. A statement that was written before knows nothing of them. `Expr.Ev.wider` says that
whatever an expression permits, it still permits where calls have more outcomes (reading a variable that was not there) and where more tables have a content
(the table of that variable). It holds for every expression and every query, because no rule of the meaning asks that an outcome be impossible.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-- 意味: `x` で読める表の内容が、どれも `y` でも読め、WITH で見えている問い合わせが同じであること。 -/
inductive Ctx.Wider : Ctx → Ctx → Prop
  | mk {T T' w w'} (f : String → Ctx) : (∀ n r, T n r → T' n r) → (∀ n s o c, w.lookup n = some (s, o, c) → w'.lookup n = some (s, o, f n)) →
      (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Wider c (f n)) → Ctx.Wider (.mk T w) (.mk T' w')

variable {x y : Ctx}

theorem Ctx.Wider.tables (h : x.Wider y) {n r} (hr : x.tables n r) : y.tables n r := by obtain ⟨_, h, _, _⟩ := h; exact h _ _ hr

theorem Ctx.Wider.withs (h : x.Wider y) {n s o c} (hr : x.withs.lookup n = some (s, o, c)) : ∃ c', y.withs.lookup n = some (s, o, c') ∧ c.Wider c' := by
  obtain ⟨f, _, h1, h2⟩ := h; exact ⟨f n, h1 _ _ _ _ hr, h2 _ _ _ _ hr⟩

theorem Ctx.Wider.bind (h : x.Wider y) (rows : List (List Value)) : (x.bind rows).Wider (y.bind rows) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine .mk f (fun n r hr => ?_) h2 h3
  by_cases hn : n = Core.workName
  · subst hn; simpa only [ite_true] using hr
  · rw [ite_eq_right hn] at hr ⊢; exact h1 n r hr

theorem Ctx.Wider.add (h : x.Wider y) (n : String) (s : Scan) (o : Asn) : (x.add n s o).Wider (y.add n s o) := by
  have h' := h
  obtain ⟨f, h1, h2, h3⟩ := h
  rename_i T T' w w'
  refine .mk (fun m => if m = n then .mk T' w' else f m) h1 (fun m t p c hc => ?_) fun m t p c hc => ?_ <;>
    simp only [Ctx.withs, List.lookup_cons] at hc ⊢ <;> by_cases hm : m = n
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h2 _ _ _ _ hc
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using h'
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h3 _ _ _ _ hc

theorem Ctx.Wider.addAll (o : Asn) : ∀ (es : List (String × Scan)) {x y : Ctx}, x.Wider y → (x.addAll o es).Wider (y.addAll o es)
  | [], _, _, h => h
  | e :: es, _, _, h => Ctx.Wider.addAll o es (h.add e.1 e.2 o)

/-- 意味: `M` で許される関数の結果が、どれも `M'` でも許され、関数のほかの意味が同じであること。 -/
structure Meaning.Wider (M M' : Meaning) : Prop where
  scalar : ∀ f ps t vs r, M.scalar f ps t vs r → M'.scalar f ps t vs r
  form : M'.form = M.form
  cast : M'.cast = M.cast
  agg : M'.agg = M.agg
  win : M'.win = M.win
  pos : M'.pos = M.pos
  tvf : M'.tvf = M.tvf
  apart : M'.apart = M.apart
  inside : ∀ f is, M.inside f is → M'.inside f is

variable {M M' : Meaning}

theorem Meaning.Wider.trans {M'' : Meaning} (h : M.Wider M') (h' : M'.Wider M'') : M.Wider M'' :=
  ⟨fun _ _ _ _ _ hr => h'.scalar _ _ _ _ _ (h.scalar _ _ _ _ _ hr), h'.form.trans h.form, h'.cast.trans h.cast, h'.agg.trans h.agg, h'.win.trans h.win, h'.pos.trans h.pos, h'.tvf.trans h.tvf,
    h'.apart.trans h.apart, fun _ _ hr => h'.inside _ _ (h.inside _ _ hr)⟩

/-- No evaluation reads the moment of a meaning: with another one, exactly the same is permitted. -/
theorem Meaning.Wider.moment (M : Meaning) (i : Nat) : M.Wider { M with moment := i } ∧ Meaning.Wider { M with moment := i } M :=
  ⟨⟨fun _ _ _ _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩, ⟨fun _ _ _ _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩⟩

theorem Apart.wider (hM : M.Wider M') {a p : Expr} (h : Apart M a p) : Apart M' a p := by
  induction h with
  | sub => exact .sub
  | operand hk _ ih => exact .operand hk ih
  | extern h => exact .extern (hM.apart ▸ h)
  | inside h => exact .inside (hM.inside _ _ h)
  | call hm _ ih => exact .call hm ih
  | cast _ ih => exact .cast ih
  | makeStruct hm _ ih => exact .makeStruct hm ih
  | getField _ ih => exact .getField ih
  | withExpr _ ih => exact .withExpr ih

theorem Called.wider (hM : M.Wider M') {f t k d n hv is l rows res} (h : Called M f t k d n hv is l rows res) : Called M' f t k d n hv is l rows res := by
  unfold Called at h ⊢; rw [hM.agg]; exact h

/-- The first of the rules whose premises are among the hypotheses. -/
local macro "by_rule" "[" cs:ident,* "]" : tactic => `(tactic| first $[| (apply $cs <;> solve_by_elim (maxDepth := 5) [Ctx.Wider.bind, Ctx.Wider.addAll])]*)

/-- Every relation of the meaning, by induction over all of them. `r`: the recursor of the one that is wanted. -/
local macro "in_wider" r:ident M:ident M':ident hM:ident : tactic => `(tactic| (
  apply @$r $M
    (fun x o r a res _ => ∀ y, Ctx.Wider x y → Expr.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Wider x y → Exprs.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Wider x y → Operands.Ev $M' y o r a res)
    (fun x o r a res _ => ∀ y, Ctx.Wider x y → FirstNonNull.Ev $M' y o r a res)
    (fun x o r v a res _ => ∀ y, Ctx.Wider x y → Case.Ev $M' y o r v a res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → Computed.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → Keep.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → ArgRows.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → Agg.Ev $M' y o a l res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → Aggs.Ev $M' y o a l res)
    (fun x o i a l k res _ => ∀ y, Ctx.Wider x y → Groups.Ev $M' y o i a l k res)
    (fun x o i a l res _ => ∀ y, Ctx.Wider x y → Win.Ev $M' y o i a l res)
    (fun x o i a l res _ => ∀ y, Ctx.Wider x y → Parts.Ev $M' y o i a l res)
    (fun x o a l res _ => ∀ y, Ctx.Wider x y → Wins.Ev $M' y o a l res)
    (fun x o a i p b l res _ => ∀ y, Ctx.Wider x y → Unnest.Ev $M' y o a i p b l res)
    (fun x o p k n l r res _ => ∀ y, Ctx.Wider x y → Pairs.Ev $M' y o p k n l r res)
    (fun x o p a l res _ => ∀ y, Ctx.Wider x y → OnEach.Ev $M' y o p a l res)
    (fun x o a res _ => ∀ y, Ctx.Wider x y → Inputs.Ev $M' y o a res)
    (fun x o a n l r res _ => ∀ y, Ctx.Wider x y → Rounds.Ev $M' y o a n l r res)
    (fun x o a res _ => ∀ y, Ctx.Wider x y → TvfArgs.Ev $M' y o a res)
    (fun x o a res _ => ∀ y, Ctx.Wider x y → Scan.Ev $M' y o a res)
    (fun x o a res _ => ∀ y, Ctx.Wider x y → InputOf.Ev $M' y o a res)
  case early => exact fun hf hm hp _ ih y hy => .early hf hm (hp.wider $hM) (ih y hy)
  case call => exact fun hn _ hm ih y hy => .call hn (ih y hy) (($hM).scalar _ _ _ _ _ hm)
  case mk => exact fun _ h ih y hy => .mk (ih y hy) (h.wider $hM)
  case table => exact fun h h2 h3 y hy => .table (hy.tables h) h2 h3
  case tableErr => exact fun h y hy => .tableErr (hy.tables h)
  case withRef => exact fun h _ h2 h3 ih y hy => let ⟨_, h4, h5⟩ := hy.withs h; .withRef h4 (ih _ h5) h2 h3
  case withErr => exact fun h _ ih y hy => let ⟨_, h4, h5⟩ := hy.withs h; .withErr h4 (ih _ h5)
  case setRows => exact fun h1 _ h2 ih y hy => .setRows h1 (fun j i vs h h' => ih j i vs h h' y hy) h2
  case t => assumption
  all_goals
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := $hM
    intros
    simp only [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7] at *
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
      Scan.Ev.sample, Scan.Ev.sampleErr, Scan.Ev.orderBy, Scan.Ev.limit, Scan.Ev.input, InputOf.Ev.none, InputOf.Ev.some]))

/-- 題名: 式に許される結果は、読める表と関数の結果が増えても、許されたままである

変数:
* `M` — 関数の意味
* `M'` — 許される結果が増えた、関数の意味
* `x` — 式を評価する場所
* `y` — 読める表が増えた場所
* `o` — 外側の行
* `r` — いまの行
* `a` — 式
* `res` — 結果 -/
theorem Expr.Ev.wider (hM : M.Wider M') {o r a res} (h : Expr.Ev M x o r a res) (hc : x.Wider y) : Expr.Ev M' y o r a res := by
  revert y; in_wider Expr.Ev.rec M M' hM

theorem Exprs.Ev.wider (hM : M.Wider M') {o r a res} (h : Exprs.Ev M x o r a res) (hc : x.Wider y) : Exprs.Ev M' y o r a res := by
  revert y; in_wider Exprs.Ev.rec M M' hM

theorem OnEach.Ev.wider (hM : M.Wider M') {o p a l res} (h : OnEach.Ev M x o p a l res) (hc : x.Wider y) : OnEach.Ev M' y o p a l res := by
  revert y; in_wider OnEach.Ev.rec M M' hM

/-- 題名: 走査に許される結果は、読める表と関数の結果が増えても、許されたままである

変数:
* `M` — 関数の意味
* `M'` — 許される結果が増えた、関数の意味
* `x` — 走査を評価する場所
* `y` — 読める表が増えた場所
* `o` — 外側の行
* `s` — 走査
* `res` — 結果 -/
theorem Scan.Ev.wider (hM : M.Wider M') {o s res} (h : Scan.Ev M x o s res) (hc : x.Wider y) : Scan.Ev M' y o s res := by
  revert y; in_wider Scan.Ev.rec M M' hM

end Flowtract.GoogleSql.Tree
