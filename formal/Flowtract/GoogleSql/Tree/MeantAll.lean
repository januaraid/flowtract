import Flowtract.GoogleSql.Tree.MeantApt

/-!
# The scans the reader wrote lose no result of a query

`Scan.Ev.of_meant`: every result the meaning without the written bodies (`Meant.Scan.Ev`) permits of a query is permitted of the tree the reader made (`Scan.Ev`), with rewritten scans at any depth. The converse is not claimed: a written body may permit more.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Each)

/-- 意味: パイプラインの意味 `D` が、書き直した走査の使う関数に、読み取りの定めた意味を与えていること。 -/
structure Decls.Bodies (D : Decls) : Prop where
  keys : D.KeysOwn
  flags : D.FlagsOwn
  totals : D.TotalsOwn
  alike : Extern.leaves D.externs (builtin "$is_not_distinct_from") = true

theorem some_apt {a : Expr} (h : a.Apt) : ∀ b, some a = some b → b.Apt := fun _ e => Option.some.inj e ▸ h
theorem head_apt {s : Scan} (h : s.Apt) : ∀ i, some s = some i → i.Apt := fun _ e => Option.some.inj e ▸ h
theorem agg_apt {as : List (Col × Agg)} (h : ∀ c ∈ as, c.2.Apt) {c a} (hm : (c, a) ∈ as) : a.Apt := h _ hm
theorem side_apt {is : List (Scan × List Col)} (h : ∀ i ∈ is, i.1.Apt) {s cs} (hm : (s, cs) ∈ is) : s.Apt := h _ hm
theorem valueArgs_apt {as : List Expr} (h : ∀ a ∈ as, a.Apt) : ∀ a ∈ valueArgs as, a.Apt := fun a ha => h a (List.mem_filter.1 ha).1

theorem sets_ne {i ks as gs cs} (h : ¬(gs = [] ∧ cs = [])) (hg : groupingReasons i ks as gs cs = []) : gs ≠ [] := by
  rintro rfl
  cases cs with
  | nil => exact h ⟨rfl, rfl⟩
  | cons => simp [groupingReasons] at hg
theorem one_apt {is : List (Scan × List Col)} (h : ∀ i ∈ is, i.1.Apt) {j : Nat} {i} (hj : is[j]? = some i) : ∀ i' ∈ [i], i'.1.Apt :=
  fun _ hm => List.mem_singleton.1 hm ▸ h _ (List.mem_of_getElem? hj)
theorem pivot_apt {h i ks calls t vs cs} (ha : (Scan.pivot h i ks calls t vs cs).Apt) : i.Apt ∧ (∀ k ∈ ks.map (·.2), k.Apt) ∧ ∀ {as}, pivotAggs calls t vs cs = some as → ∀ c ∈ as, c.2.Apt := by
  cases ha with | pivot h1 h2 h3 h4 h5 => exact ⟨h1, h2, pivotAggs_apt h3 h4 h5⟩
theorem analytic_apt {h i gs} (ha : (Scan.analytic h i gs).Apt) : i.Apt ∧ ∀ q ∈ gs.flatMap WinGroup.flat, q.2.2.2.Apt := by
  cases ha with | analytic h1 h2 => exact ⟨h1, h2⟩
theorem scalar_apt {e : Expr} (h : (TvfArg.scalar e).Apt) : e.Apt := by cases h; assumption
theorem relation_apt {s : Scan} {cs : List Col} (h : (TvfArg.relation s cs).Apt) : s.Apt := by cases h; assumption
theorem kept_apt {keys : List (Col × Expr)} (h : ∀ k ∈ keys.map (·.2), k.Apt) (p : Col × Expr → Bool) : ∀ k ∈ (keys.filter p).map (·.2), k.Apt := fun k hk => by
  obtain ⟨q, h1, rfl⟩ := List.mem_map.1 hk
  exact h _ (List.mem_map.2 ⟨q, (List.mem_filter.1 h1).1, rfl⟩)
theorem any_ne {α : Type} {l : List α} {p : α → Bool} (h : l.any p = true) : l ≠ [] := by rintro rfl; cases h

section
variable {M : Meaning} {x : Ctx} {o : Asn}

/-- The scan the reader delivers with its body permits what the body permits. -/
theorem Scan.Ev.of_body {h : Head} {s b : Scan} {res : Except Err (List Asn)} (hb : Scan.Ev M x o b res) : Scan.Ev M x o (.keyed h s b) res := by
  cases res with
  | ok l => refine .keyed hb ?_; split <;> first | rfl | exact .refl _
  | error e => exact .keyedErr hb

theorem Scan.Ev.of_delivered {h : Head} {s b : Scan} {g l' : List Asn} (hb : Scan.Passes M x o h b (.ok g)) (hd : Delivered h g l') : Scan.Ev M x o (.keyed h s b) (.ok l') :=
  .of_body (hb _ hd)

theorem withExpr_all {r : Asn} {t : Ty} {vs : List (Col × Expr)} {e : Expr} (hc : withCheck t vs e = .ok ()) (hr : ReadsValued o r vs e) {res} (hv : With.Ev M x o r vs e res) :
    Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  rcases withCheck_ok hc with ⟨b, h2, h3⟩ | ⟨_, hk, ht, hn⟩
  · exact withExpr_direct h2 h3 hv
  · exact withExpr_sound hk ht hn (fun c h => (hr c h).1) (fun c h => (hr c h).2) hv

end

theorem readSetOp_keyed {h : Head} {k : String} {is : List (Scan × List Col)} {b : Scan} (ha : setApart h k is = true) (he : readSetOp h k is = .keyed h (.setOp h k is) b) :
    k ∈ setKinds ∧ h.all.any Col.inexact = true ∧ setFits h is = true := by
  have hk : k ∈ setKinds ∧ h.all.any Col.inexact = true := by
    unfold readSetOp at he
    split at he
    · next c => exact ⟨by simp [setKinds, c.1], c.2⟩
    · split at he
      · next c => exact ⟨by rcases c.1 with c | c <;> simp [setKinds, c], c.2.1⟩
      · cases he
  refine ⟨hk.1, hk.2, ?_⟩
  simp only [setApart, hk.2, List.contains_iff_mem.2 hk.1, Bool.and_self, Bool.not_true, Bool.false_or] at ha
  exact ha

theorem readPivot_keyed {h : Head} {i : Scan} {ks calls t vs cs} {b : Scan} (he : readPivot h i ks calls t vs cs = .keyed h (.pivot h i ks calls t vs cs) b) : ks.any (·.1.inexact) = true := by
  unfold readPivot at he
  split at he
  · split at he
    · assumption
    · cases he
  · cases he

theorem readAnalytic_keyed {h : Head} {i : Scan} {gs : List WinGroup} {b : Scan} (he : readAnalytic h i gs = .keyed h (.analytic h i gs) b) : gs.any (!·.inexact.isEmpty) = true := by
  unfold readAnalytic at he
  split at he
  · assumption
  · cases he

/-- The first of the rules whose premises are among the hypotheses. -/
local macro "by_rule" "[" cs:ident,* "]" : tactic =>
  `(tactic| first $[| (apply $cs <;> solve_by_elim (maxDepth := 6) [some_apt, agg_apt, side_apt, valueArgs_apt, Ctx.Apt.bind, head_apt, kept_apt, scalar_apt, relation_apt,  Scan.Apt.table, Scan.Apt.aggregate])]*)

/-- 題名: 読み取りが添えた本体を使わずに述べた意味で許される結果は、読み取った木の意味でも、すべて許される

`Meant.Scan.Ev` は、書き直した走査と WITH 式のどれもに、本体を使わずに述べた意味（値の等しさによる GROUP BY、集合演算、PIVOT、窓関数、GROUPING SETS、条件の付いた UNNEST）を与えた、
問い合わせ全体の意味である。ほかの規則は、`Scan.Ev` の規則の写しである。書き直した走査は、どこにいくつ重なっていてもよい。

変数:
* `D` — パイプラインの宣言
* `w` — 実行の環境
* `node` — ノードの名前
* `x` — テーブルの内容と、`WITH` で名付けた問い合わせ
* `o` — 外側の行
* `s` — 問い合わせ
* `res` — 結果 -/
theorem Scan.Ev.of_meant {D : Decls} {w : Core.World} {node : String} (hB : D.Bodies) {x : Ctx} {o : Asn} {s : Scan} {res : Except Err (List Asn)}
    (h : Meant.Scan.Ev (meaning D w node) x o s res) (hs : s.Apt) (hx : x.Apt) : Scan.Ev (meaning D w node) x o s res := by
  revert hs hx
  generalize hM : meaning D w node = M at h ⊢
  apply @Meant.Scan.Ev.rec M
    (fun x o r a res _ => a.Apt → x.Apt → Expr.Ev M x o r a res)
    (fun x o s res _ => s.Apt → x.Apt → Scan.Ev M x o s res)
    (fun x o ks as l res _ => (∀ k ∈ ks.map (·.2), k.Apt) → (∀ a ∈ as, a.2.Apt) → x.Apt → KeyGroups.Ev M x o ks as l res)
    (fun x o h k is res _ => (∀ i ∈ is, i.1.Apt) → x.Apt → SetGroups.Ev M x o h k is res)
    (fun x o h i ks as gs cs res _ => i.Apt → (∀ k ∈ ks.map (·.2), k.Apt) → (∀ a ∈ as, a.2.Apt) → x.Apt → GroupingSets.Ev M x o h i ks as gs cs res)
    (fun x o r as res _ => (∀ a ∈ as, a.Apt) → x.Apt → Exprs.Ev M x o r as res)
    (fun x o r as res _ => (∀ a ∈ as, a.Apt) → x.Apt → Operands.Ev M x o r as res)
    (fun x o r as res _ => (∀ a ∈ as, a.Apt) → x.Apt → FirstNonNull.Ev M x o r as res)
    (fun x o r v as res _ => (∀ a ∈ as, a.Apt) → x.Apt → Case.Ev M x o r v as res)
    (fun x o cs l res _ => (∀ a ∈ cs.map (·.2), a.Apt) → x.Apt → Computed.Ev M x o cs l res)
    (fun x o c l res _ => (∀ a, c = some a → a.Apt) → x.Apt → Keep.Ev M x o c l res)
    (fun x o as l res _ => (∀ a ∈ as, a.Apt) → x.Apt → ArgRows.Ev M x o as l res)
    (fun x o a l res _ => a.Apt → x.Apt → Agg.Ev M x o a l res)
    (fun x o as l res _ => (∀ c ∈ as, c.2.Apt) → x.Apt → Aggs.Ev M x o as l res)
    (fun x o i as l k res _ => (∀ c ∈ as, c.2.Apt) → x.Apt → Groups.Ev M x o i as l k res)
    (fun x o i w' l res _ => w'.Apt → x.Apt → Win.Ev M x o i w' l res)
    (fun x o i w' l res _ => w'.2.Apt → x.Apt → Parts.Ev M x o i w' l res)
    (fun x o ws l res _ => (∀ w' ∈ ws, w'.2.2.2.Apt) → x.Apt → Wins.Ev M x o ws l res)
    (fun x o a i c b l res _ => a.Apt → (∀ a, c = some a → a.Apt) → x.Apt → Unnest.Ev M x o a i c b l res)
    (fun x o c k n l r res _ => (∀ a, c = some a → a.Apt) → x.Apt → Pairs.Ev M x o c k n l r res)
    (fun x o c a l res _ => (∀ a, c = some a → a.Apt) → x.Apt → OnEach.Ev M x o c a l res)
    (fun x o is res _ => (∀ i ∈ is, i.1.Apt) → x.Apt → Inputs.Ev M x o is res)
    (fun x o is n l r res _ => (∀ i ∈ is, i.1.Apt) → x.Apt → Rounds.Ev M x o is n l r res)
    (fun x o as res _ => (∀ a ∈ as, a.Apt) → x.Apt → TvfArgs.Ev M x o as res)
    (fun x o s res _ => (∀ i, s = some i → i.Apt) → x.Apt → InputOf.Ev M x o s res)
    (fun x o h ks as cs s l res _ => (∀ k ∈ ks.map (·.2), k.Apt) → (∀ a ∈ as, a.2.Apt) → x.Apt → OneSet.Ev M x o h ks as cs s l res)
    (fun x o h i ks as t vs cs res _ => (Scan.pivot h i ks as t vs cs).Apt → x.Apt → PivotGroups.Ev M x o h i ks as t vs cs res)
    (fun x o ws l res _ => (∀ w' ∈ ws, w'.2.2.2.Apt) → x.Apt → WindowsOf.Ev M x o ws l res)
    (fun x o h i gs res _ => (Scan.analytic h i gs).Apt → x.Apt → Windows.Ev M x o h i gs res)
    (fun x o r vs e res _ => e.Apt → (∀ a ∈ vs.map (·.2), a.Apt) → x.Apt → With.Ev M x o r vs e res)
  case t => exact h
  all_goals clear h
  case earlyOwn => exact fun hf hm hp _ ih ha hx => by cases ha with | call ha => exact .early hf hm hp.apart (ih (hp.apt (valueArgs_apt ha _ hm)) hx)
  case withVars => exact fun hc hr _ ih ha hx => by cases ha with | withExpr h1 h2 hb => subst hb; exact withExpr_all hc hr (ih h2 h1 hx)
  case withRef => exact fun h _ h2 h3 ih _ hx => .withRef h (ih (hx.query h).1 (hx.query h).2) h2 h3
  case withErr => exact fun h _ ih _ hx => .withErr h (ih (hx.query h).1 (hx.query h).2)
  case withs => exact fun _ h2 ih ha hx => by cases ha with | withs h1 h3 => exact .withs (ih h3 (hx.addAll _ _ h1)) h2
  case withsErr => exact fun _ ih ha hx => by cases ha with | withs h1 h3 => exact .withsErr (ih h3 (hx.addAll _ _ h1))
  case pivot => exact fun hp _ ih ha hx => by cases ha with | pivot h1 h2 h3 h4 h5 => exact .pivot hp (ih (.aggregate h1 h2 (pivotAggs_apt h3 h4 h5 hp)) hx)
  case setRows =>
    intro x o h k is vss ds h1 _ h2 ih ha hx
    cases ha with | setOp ha =>
    exact .setRows h1 (fun j i vs h h' => ih j i vs h h' (one_apt ha h) hx) h2
  case input => exact fun hm _ ih ha hx => .input hm (ih (inputs_apt ha hm) hx)
  case table => exact fun h1 h2 h3 _ _ => .table h1 h2 h3
  case tableErr => exact fun h1 _ _ => .tableErr h1
  case unpivot => exact fun h1 h2 h3 _ h4 h5 ih ha hx => .unpivot h1 h2 h3 (ih (passedOn_apt ha) hx) h4 h5
  case unpivotErr => exact fun _ ih ha hx => .unpivotErr (ih (passedOn_apt ha) hx)
  case keyedAggregate =>
    intro x o h i ks as b l g l' _ _ hd ih1 ih2 ha hx
    subst hM
    cases ha with | keyedAggregate ha hk hi hb =>
    cases ha with | aggregate h1 h2 h3 =>
    subst hb
    exact .of_delivered (keyedAggregate_all hB.keys (any_ne hi) hk (ih1 h1 hx) (ih2 h2 h3 hx)) hd
  case keyedAggregateErr =>
    intro x o h i ks as b l e _ _ ih1 ih2 ha hx
    subst hM
    cases ha with | keyedAggregate ha hk hi hb =>
    cases ha with | aggregate h1 h2 h3 =>
    subst hb
    exact .of_body (keyedAggregate_all (h := h) hB.keys (any_ne hi) hk (ih1 h1 hx) (ih2 h2 h3 hx))
  case keyedInputErr =>
    intro x o h i ks as b e _ ih ha hx
    subst hM
    cases ha with | keyedAggregate ha hk hi hb =>
    cases ha with | aggregate h1 h2 h3 =>
    subst hb
    exact .of_body (keyedAggregate_input (ih h1 hx))
  case keyedSet =>
    intro x o h k is b res _ ih ha hx
    subst hM
    cases ha with | keyedSet ha hs hb =>
    cases ha with | setOp ha =>
    obtain ⟨h1, h2, h3⟩ := readSetOp_keyed hs hb
    exact hb ▸ keyedSet_all hB.keys hB.flags h1 h2 h3 (ih ha hx)
  case keyedPivot =>
    intro x o h i ks calls t vs cs b res _ ih ha hx
    subst hM
    cases ha with | keyedPivot ha hp hb => exact hb ▸ keyedPivot_all hB.keys hB.alike (readPivot_keyed hb) hp (ih ha hx)
  case keyedWindows =>
    intro x o h i gs b res _ ih ha hx
    subst hM
    cases ha with | keyedWindows ha hp hb => exact hb ▸ keyedWindows_all hB.keys (readAnalytic_keyed hb) hp (ih ha hx)
  case keyedArray =>
    intro x o h i a c off p out b l k l' _ hq _ hd ih1 ih2 ha hx
    cases ha with | keyedArray ha hf hb =>
    cases ha with | array h1 h2 h3 =>
    subst hb
    exact .of_body (UnnestOn.arrayOn_from hf (ih1 h1 hx) hq (ih2 (h2 _ List.mem_cons_self) h3 hx) hd)
  case keyedArrayErr =>
    intro x o h i a c off p out b l e _ hq _ ih1 ih2 ha hx
    cases ha with | keyedArray ha hf hb =>
    cases ha with | array h1 h2 h3 =>
    subst hb
    exact .of_body (UnnestOn.arrayOn_fails hf (ih1 h1 hx) hq (ih2 (h2 _ List.mem_cons_self) h3 hx))
  case keyedArrayInputErr =>
    intro x o h i as cs off on out b e _ ih ha hx
    cases ha with | keyedArray ha hf hb =>
    cases ha with | array h1 h2 h3 =>
    subst hb
    exact .of_body (.input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (ih (h1 _ rfl) hx)))
  case groupingSets =>
    intro x o h i ks as gs cs b res _ ih ha hx
    subst hM
    cases ha with | grouping h1 h2 h3 h4 h5 h6 =>
    subst h6
    exact grouping_all hB.totals hB.keys h5 (sets_ne h4 h5) (ih h1 h2 h3 hx)
  case keyedVersion => exact fun _ hd ih ha hx => by cases ha with | keyedVersion hb => exact .keyed (ih hb hx) hd
  case keyedVersionErr => exact fun _ ih ha hx => by cases ha with | keyedVersion hb => exact .keyedErr (ih hb hx)
  case mk =>
    intro x o f t as d n hv is l rows vs res _ h ih ha hx
    cases ha with | mk ha => exact .mk (ih ha hx) h
  case placeErr => exact fun _ h1 h2 h3 h4 ih ha hx => by cases ha with | mk ha => exact .placeErr (ih ha hx) h1 h2 h3 h4
  case groups => exact fun hn _ ih h1 h2 hx => .groups hn (ih (kept_apt h1 _) h2 hx)
  case groupsErr => exact fun hn _ ih h1 h2 hx => .groupsErr hn (ih (kept_apt h1 _) h2 hx)
  all_goals first
  | exact fun _ h1 h2 h3 h4 _ h5 ih1 ih2 ha hb hx => keyRule_iff.1 (.rows (ih1 ha hx) h1 h2 h3 h4 (fun j k vs h h' => ih2 j k vs h h' hb hx) h5)
  | exact fun _ ih1 ha _ hx => keyRule_iff.1 (.keyErr (ih1 ha hx))
  | exact fun _ h1 _ ih1 ih2 ha hb hx => keyRule_iff.1 (.aggErr (ih1 ha hx) h1 (ih2 hb hx))
  | exact fun h1 _ h2 ih ha hx => setRule_iff.1 (.rows h1 (fun j i vs h h' => ih j i vs h h' (one_apt ha h) hx) h2)
  | exact fun _ ih ha hx => setRule_iff.1 (.err (ih ha hx))
  | exact fun _ h1 _ h2 h3 ih1 ih2 hi ha hb hx => setsRule_iff.1 (.rows (ih1 hi hx) h1 (fun j s out h h' => ih2 j s out h h' ha hb hx) h2 h3)
  | exact fun _ ih hi _ _ hx => .inputErr (ih hi hx)
  | exact fun _ h1 _ ih1 ih2 hi ha hb hx => .setErr (ih1 hi hx) h1 (ih2 ha hb hx)
  | exact fun h1 _ _ h2 ih1 ih2 ha hx => have hp := pivot_apt ha; .rows h1 (ih1 hp.1 hx) (ih2 hp.2.1 (hp.2.2 h1) hx) h2
  | exact fun h1 _ _ ih1 ih2 ha hx => have hp := pivot_apt ha; .groupErr h1 (ih1 hp.1 hx) (ih2 hp.2.1 (hp.2.2 h1) hx)
  | exact fun h1 _ ih1 ha hx => have hp := pivot_apt ha; .inputErr h1 (ih1 hp.1 hx)
  | exact fun _ h1 _ h2 ih1 ih2 ha hx => have hp := analytic_apt ha; .rows (ih1 hp.1 hx) h1 (ih2 hp.2 hx) h2
  | exact fun _ h1 _ ih1 ih2 ha hx => have hp := analytic_apt ha; .winErr (ih1 hp.1 hx) h1 (ih2 hp.2 hx)
  | exact fun _ ih1 ha hx => have hp := analytic_apt ha; .inputErr (ih1 hp.1 hx)
  | skip
  all_goals try (
    intros
    rename_i ha hx
    try cases ha
    try simp only [List.map_cons, List.forall_mem_cons] at *
    repeat cases ‹_ ∧ _›
    by_rule [
      Expr.Ev.lit, Expr.Ev.col, Expr.Ev.outer, Expr.Ev.callErr, Expr.Ev.callForm, Expr.Ev.conn, Expr.Ev.connBad, Expr.Ev.ifTrue, Expr.Ev.ifElse,
      Expr.Ev.ifErr, Expr.Ev.ifBad, Expr.Ev.first, Expr.Ev.caseNo, Expr.Ev.caseWith, Expr.Ev.caseErr, Expr.Ev.cast, Expr.Ev.castErr,
      Expr.Ev.makeStruct, Expr.Ev.makeErr, Expr.Ev.getField, Expr.Ev.getNull, Expr.Ev.getBad, Expr.Ev.getErr, Expr.Ev.exists,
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
      Scan.Ev.withsErr, Scan.Ev.recursive, Scan.Ev.recursiveBaseErr,
      Scan.Ev.recursiveErr, Scan.Ev.recursiveRef, Scan.Ev.tvf, Scan.Ev.tvfErr, Scan.Ev.tvfArgErr, Scan.Ev.pivot, Scan.Ev.unpivot, Scan.Ev.unpivotErr,
      Scan.Ev.sample, Scan.Ev.sampleErr, Scan.Ev.orderBy, Scan.Ev.limit, Scan.Ev.input, InputOf.Ev.none, InputOf.Ev.some, Expr.Ev.call, WindowsOf.Ev.nil, WindowsOf.Ev.cons, WindowsOf.Ev.err, With.Ev.result, With.Ev.var, With.Ev.err,
      OneSet.Ev.total, OneSet.Ev.totalErr])

end Flowtract.GoogleSql.Tree
