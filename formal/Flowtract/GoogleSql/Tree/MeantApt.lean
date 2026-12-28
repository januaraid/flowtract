import Flowtract.GoogleSql.Tree.Meant

/-!
# The conditions under which the scans the reader wrote lose nothing, at every depth of a query

`Scan.Apt`: every scan, expression and query inside whose body the reader wrote has the body the definition of the reader gives, and passed the checks the reader makes for it. A tree that was read is so (`Say.Meant`). It is weaker than
`Scan.Written`, so that it holds of the parts a rule of the meaning makes on its own as well: the grouping a PIVOT stands for, the arguments of a function that are computed apart from the call.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Each)

mutual
/-- 意味: 式の中の、読み取りが本体を添えたものが、どれも、読み取りの定義の作る本体を持ち、そのための検査を通っていること。 -/
inductive Expr.Apt : Expr → Prop
  | lit {t l e f} : Expr.Apt (.lit t l e f)
  | col {c b} : Expr.Apt (.col c b)
  | call {f t as} : (∀ a ∈ as, Expr.Apt a) → Expr.Apt (.call f t as)
  | cast {t a s} : Expr.Apt a → Expr.Apt (.cast t a s)
  | makeStruct {t as} : (∀ a ∈ as, Expr.Apt a) → Expr.Apt (.makeStruct t as)
  | getField {t a i} : Expr.Apt a → Expr.Apt (.getField t a i)
  | withExpr {t : Ty} {vs : List (Col × Expr)} {a b : Expr} : (∀ v ∈ vs.map (·.2), Expr.Apt v) → Expr.Apt a → b = withBody t vs a → Expr.Apt (.withExpr t vs a b)
  | subquery {t k ps} {i : Option Expr} {s} : (∀ x, i = some x → Expr.Apt x) → Scan.Apt s → Expr.Apt (.subquery t k ps i s)
inductive Agg.Apt : Agg → Prop
  | mk {f t as d n h o l} : (∀ a ∈ as, Expr.Apt a) → Agg.Apt (.mk f t as d n h o l)
inductive Win.Apt : Win → Prop
  | mk {f t as d n w} : (∀ a ∈ as, Expr.Apt a) → Win.Apt (.mk f t as d n w)
inductive TvfArg.Apt : TvfArg → Prop
  | scalar {e} : Expr.Apt e → TvfArg.Apt (.scalar e)
  | relation {s cs} : Scan.Apt s → TvfArg.Apt (.relation s cs)
  | model {n i} : TvfArg.Apt (.model n i)
/-- 意味: 走査についての、同じこと。 -/
inductive Scan.Apt : Scan → Prop
  | singleRow {h} : Scan.Apt (.singleRow h)
  | table {h n a is} : Scan.Apt (.table h n a is)
  | withRef {h n} : Scan.Apt (.withRef h n)
  | recursiveRef {h} : Scan.Apt (.recursiveRef h)
  | recursive {h} {b st : List (Scan × List Col)} : (∀ i ∈ b, Scan.Apt i.1) → (∀ i ∈ st, Scan.Apt i.1) → Scan.Apt (.recursive h b st)
  | filter {h i c} : Scan.Apt i → Expr.Apt c → Scan.Apt (.filter h i c)
  | project {h} {cs : List (Col × Expr)} {i} : (∀ c ∈ cs.map (·.2), Expr.Apt c) → Scan.Apt i → Scan.Apt (.project h cs i)
  | join {h k l r} {on : Option Expr} {u} : Scan.Apt l → Scan.Apt r → (∀ a, on = some a → Expr.Apt a) → Scan.Apt (.join h k l r on u)
  | aggregate {h i} {ks : List (Col × Expr)} {as : List (Col × Agg)} : Scan.Apt i → (∀ k ∈ ks.map (·.2), Expr.Apt k) → (∀ a ∈ as, Agg.Apt a.2) → Scan.Apt (.aggregate h i ks as)
  | grouping {h i} {ks : List (Col × Expr)} {as : List (Col × Agg)} {gs cs b} : Scan.Apt i → (∀ k ∈ ks.map (·.2), Expr.Apt k) → (∀ a ∈ as, Agg.Apt a.2) → ¬(gs = [] ∧ cs = []) →
      groupingReasons i.head ks as gs cs = [] → b = groupingBody h i ks as gs cs → Scan.Apt (.grouping h i ks as gs cs b)
  | analytic {h i gs} : Scan.Apt i → (∀ q ∈ gs.flatMap WinGroup.flat, Win.Apt q.2.2.2) → Scan.Apt (.analytic h i gs)
  | setOp {h k} {is : List (Scan × List Col)} : (∀ i ∈ is, Scan.Apt i.1) → Scan.Apt (.setOp h k is)
  | array {h} {i : Option Scan} {as : List Expr} {cs off} {on : Option Expr} {out} : (∀ s, i = some s → Scan.Apt s) → (∀ a ∈ as, Expr.Apt a) → (∀ a, on = some a → Expr.Apt a) →
      Scan.Apt (.array h i as cs off on out)
  | withs {h} {es : List (String × Scan)} {q} : (∀ e ∈ es, Scan.Apt e.2) → Scan.Apt q → Scan.Apt (.withs h es q)
  | tvf {h n a rs o} {as : List TvfArg} {is g} : (∀ a ∈ as, TvfArg.Apt a) → Scan.Apt (.tvf h n a rs o as is g)
  | orderBy {h i is} : Scan.Apt i → Scan.Apt (.orderBy h i is)
  | limit {h i l o} : Scan.Apt i → Scan.Apt (.limit h i l o)
  | pivot {h i} {ks : List (Col × Expr)} {as : List Agg} {t} {vs : List Expr} {cs} : Scan.Apt i → (∀ k ∈ ks.map (·.2), Expr.Apt k) → (∀ a ∈ as, Agg.Apt a) → Expr.Apt t → (∀ v ∈ vs, Expr.Apt v) →
      Scan.Apt (.pivot h i ks as t vs cs)
  | unpivot {h i vs c} {ls : List Expr} {as} {ps : List (Col × Expr)} {n} : Scan.Apt i → (∀ p ∈ ps.map (·.2), Expr.Apt p) → Scan.Apt (.unpivot h i vs c ls as ps n)
  | sample {h i m z u} : Scan.Apt i → Scan.Apt (.sample h i m z u)
  | keyedAggregate {h i ks as b} : Scan.Apt (.aggregate h i ks as) → keysApart i.head ks as = true → ks.any (·.1.inexact) = true → b = keyedAggregate h i ks as → Scan.Apt (.keyed h (.aggregate h i ks as) b)
  | keyedSet {h k is b} : Scan.Apt (.setOp h k is) → setApart h k is = true → readSetOp h k is = .keyed h (.setOp h k is) b → Scan.Apt (.keyed h (.setOp h k is) b)
  | keyedPivot {h i ks as t vs cs b} : Scan.Apt (.pivot h i ks as t vs cs) → pivotApart i.head ks as t vs cs = true → readPivot h i ks as t vs cs = .keyed h (.pivot h i ks as t vs cs) b →
      Scan.Apt (.keyed h (.pivot h i ks as t vs cs) b)
  | keyedWindows {h i gs b} : Scan.Apt (.analytic h i gs) → windowsApart h i.head gs = true → readAnalytic h i gs = .keyed h (.analytic h i gs) b → Scan.Apt (.keyed h (.analytic h i gs) b)
  | keyedArray {h i a c off p out b} : Scan.Apt (.array h i [a] [c] off (some p) out) → arrayFits h i a c off p out = true → b = arrayOn h i a c off p out →
      Scan.Apt (.keyed h (.array h i [a] [c] off (some p) out) b)
  | keyedVersion {h h' h2 n a is b' b} : Scan.Apt b → Scan.Apt (.keyed h (.keyed h' (.table h2 n a is) b') b)
end

/-- 意味: 問い合わせの見る `WITH` の問い合わせのどれもについて、`Scan.Apt` が成り立つこと。 -/
inductive Ctx.Apt : Ctx → Prop
  | mk {T w} : (∀ n s o c, w.lookup n = some (s, o, c) → s.Apt) → (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Apt c) → Ctx.Apt (.mk T w)

theorem Ctx.Apt.nil {T : Tables} : (Ctx.mk T []).Apt := .mk nofun nofun

theorem Ctx.Apt.query {x : Ctx} (h : x.Apt) {n s o c} (hr : x.withs.lookup n = some (s, o, c)) : s.Apt ∧ c.Apt := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1 _ _ _ _ hr, h2 _ _ _ _ hr⟩

theorem Ctx.Apt.bind {x : Ctx} (h : x.Apt) (rows : List (List Value)) : (x.bind rows).Apt := by
  obtain ⟨h1, h2⟩ := h; exact .mk h1 h2

theorem Ctx.Apt.addAll (o : Asn) : ∀ (es : List (String × Scan)) {x : Ctx}, (∀ e ∈ es, e.2.Apt) → x.Apt → (x.addAll o es).Apt
  | [], _, _, h => h
  | e :: es, x, he, h => by
    refine Ctx.Apt.addAll o es (fun e' h' => he e' (List.mem_cons_of_mem _ h')) ?_
    have h' := h
    obtain ⟨h1, h2⟩ := h
    refine .mk (fun m s q c hc => ?_) fun m s q c hc => ?_ <;> simp only [Ctx.withs, List.lookup_cons] at hc <;> split at hc
    · cases hc; exact he e List.mem_cons_self
    · exact h1 _ _ _ _ hc
    · cases hc; exact h'
    · exact h2 _ _ _ _ hc

theorem whereSame_apt {a b : Agg} {t v : Expr} (ha : a.Apt) (ht : t.Apt) (hv : v.Apt) (h : a.whereSame t v = some b) : b.Apt := by
  obtain ⟨f, ty, as, d, n, hav, is, l⟩ := a
  cases hav with
  | some _ => cases h
  | none =>
    cases h
    cases ha with | mk ha =>
    refine .mk fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact ha e (List.mem_of_mem_take he)
    rcases List.mem_cons.1 he with rfl | he
    · refine .call fun a h => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
    · exact ha e (List.mem_of_mem_drop he)

theorem pivotAggs_apt {calls : List Agg} {t : Expr} {vs : List Expr} (hc : ∀ a ∈ calls, a.Apt) (ht : t.Apt) (hv : ∀ v ∈ vs, v.Apt) :
    ∀ {cs : List (Col × Int × Int)} {as : List (Col × Agg)}, pivotAggs calls t vs cs = some as → ∀ c ∈ as, c.2.Apt
  | [], as, h, c, hm => by cases h; cases hm
  | (d, i, j) :: cs, as, h, c, hm => by
    simp only [pivotAggs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨a0, h1, v0, h2, b, h3, rfl⟩, bs, h4, rfl⟩ := h
    rcases List.mem_cons.1 hm with hm | hm
    · subst hm; exact whereSame_apt (hc _ (List.mem_of_getElem? h1)) ht (hv _ (List.mem_of_getElem? h2)) h3
    · exact pivotAggs_apt hc ht hv h4 c hm

/-- What an expression computes apart from itself is part of it, or a call with its arguments. -/
theorem OwnPart.apt {M : Meaning} {a q : Expr} (h : OwnPart M a q) (ha : a.Apt) : q.Apt := by
  induction h with
  | sub | extern => exact ha
  | operand _ _ ih => cases ha with | subquery h _ => exact ih (h _ rfl)
  | call hm _ ih => cases ha with | call ha => exact ih (ha _ (List.mem_filter.1 hm).1)
  | makeStruct hm _ ih => cases ha with | makeStruct ha => exact ih (ha _ hm)
  | cast _ ih => cases ha with | cast ha => exact ih ha
  | getField _ ih => cases ha with | getField ha => exact ih ha
  | inside h =>
    cases ha with | call ha =>
    refine .call fun b hb => ?_
    rcases insideArgs_mem hb with ⟨_, _, rfl⟩ | hb
    · exact .lit
    · exact ha _ (List.mem_filter.1 hb).1

theorem inputs_apt {s i : Scan} (hs : s.Apt) (hi : i ∈ s.inputs) : i.Apt := by
  unfold Scan.inputs at hi
  split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals first
    | (rcases hi with rfl | rfl <;> cases hs <;> assumption)
    | (subst hi; cases hs; first | assumption | (rename_i h _ _; exact h _ rfl))

theorem passedOn_apt {h i vs c ls as ps n} (ha : (Scan.unpivot h i vs c ls as ps n).Apt) : (passedOn i ps).Apt := by cases ha with | unpivot h1 h2 => exact .project h2 h1

end Flowtract.GoogleSql.Tree
