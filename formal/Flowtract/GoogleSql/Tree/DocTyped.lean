import Flowtract.GoogleSql.Tree.Doc
import Flowtract.GoogleSql.Tree.Sim
import Flowtract.GoogleSql.Tree.View
import Flowtract.GoogleSql.Core.ViewTypes

/-!
# Flowtract.GoogleSql.Tree.DocTyped — the rows a plan may give have the types of the plan

`Rel.den_typed` says this of the runs of a plan, `Rel.doc_typed` of the tables it may give as it is written (`Rel.Doc`). Nothing is assumed about errors.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {node : String}

/-! ## An outer row nothing is read of -/

mutual
/-- What has a type without an outer row does not depend on it. -/
theorem Expr.eval_outerless {env : Env} {ts : List SqlType} {o c : Cells} : ∀ {e : Expr} {t : SqlType}, e.type? [] ts = some t → e.eval env o c = e.eval env [] c
  | .col _, _, _ | .lit _ _, _, _ => rfl
  | .outer _, _, h => by simp [Expr.type?] at h
  | .call _ as, _, h | .safe _ as, _, h => by
    simp only [Expr.type?] at h
    obtain ⟨us, h1, -⟩ := Option.bind_eq_some_iff.1 h
    simp only [Expr.eval, Expr.evals_outerless h1]
  | .conn _ as, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i us h1; simp only [Expr.eval, Expr.evals_outerless h1]
    · cases h
  | .ite c a b, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i t u h1 h2 h3; simp only [Expr.eval, Expr.eval_outerless h1, Expr.eval_outerless h2, Expr.eval_outerless h3]
    · cases h
  | .ifNull a b, _, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i t u h1 h2; simp only [Expr.eval, Expr.eval_outerless h1, Expr.eval_outerless h2]
    · cases h
theorem Expr.evals_outerless {env : Env} {ts : List SqlType} {o c : Cells} : ∀ {es : List Expr} {us : List SqlType}, Expr.types? [] ts es = some us → Expr.evalList env o c es = Expr.evalList env [] c es
  | [], _, _ => rfl
  | e :: es, _, h => by
    simp only [Expr.types?] at h
    split at h
    · rename_i t us h1 h2; simp only [Expr.evalList, Expr.eval_outerless h1, Expr.evals_outerless h2]
    · cases h
end

/-- 意味: 外側の行 `o` が型 `os` に合うか、外側の列が 1 つも述べられていないこと。後者では、`o` は何でもよい。 -/
def OuterFits (o : Cells) (os : List SqlType) : Prop := CellsTyped o os ∨ os = []

private theorem OuterFits.eval {env : Env} {os ts : List SqlType} {o c : Cells} (ho : OuterFits o os) (hc : CellsTyped c ts) (e : Expr) {t : SqlType} (h : e.type? os ts = some t) : (e.eval env o c).Typed t := by
  rcases ho with ho | rfl
  · exact e.eval_typed env ho hc h
  · rw [Expr.eval_outerless h]; exact e.eval_typed env (os := []) (o := []) (by simp [CellsTyped]) hc h

private theorem OuterFits.row {env : Env} {os ts : List SqlType} {o : Cells} {r : Row} (ho : OuterFits o os) (hc : r.Typed ts) {es : List Expr} {us : List SqlType} (h : Expr.types? os ts es = some us) :
    (rowOf (exprsOf env o es) r).Typed us := by
  rcases ho with ho | rfl
  · exact rowOf_typed ho hc h
  · have e : rowOf (exprsOf env o es) r = rowOf (exprsOf env [] es) r := by
      have := Expr.evals_outerless (env := env) (o := o) (c := r.full) h
      simp only [Expr.evalList_eq] at this
      have := congrArg (·.map EDen.val) this
      simp only [List.map_map] at this
      simp only [rowOf, exprsOf, List.map_map]
      exact this
    rw [e]; exact rowOf_typed (os := []) (by simp [CellsTyped]) hc h

/-! ## The rows of a plan -/

/-- 意味: 名前から読む表の行が、どの外側の行の下でも、宣言 `D` の型を持つこと。 -/
def Source.Given (S : Source) (D : Decls) : Prop := ∀ n ts, D.tables n = some ts → ∀ (o : Row) (t : Table), S.gives n o t → ∀ r ∈ t, r.Typed ts

theorem Source.Given.of_fits {D : Decls} {db : Database} (h : D.Fits db) : Source.Given db D := fun n ts hn _ t ht r hr => by
  obtain ⟨u, h1, h2⟩ := h.given n ts hn
  cases h1.symm.trans ht
  exact h2 r hr

theorem Source.Given.bind {S : Source} {D : Decls} {ts : List SqlType} {x : Table} (h : S.Given D) (hx : ∀ r ∈ x, r.Typed ts) : (S.bind x).Given (D.set workName ts) := by
  intro n us hn o t ht r hr
  simp only [Decls.set] at hn
  simp only [Source.bind] at ht
  split at hn
  · rename_i e; subst e; cases hn
    rw [ite_eq_left rfl] at ht; exact hx r (ht.mem_iff.2 hr)
  · rename_i e
    rw [ite_eq_right e] at ht; exact h n us hn o t ht r hr

private theorem gives_typed {D : Decls} (hw : w.Conforms D.contracts) {os ts : List SqlType} {o : Cells} (ho : OuterFits o os) {g : List Row} (hg : ∀ r ∈ g, r.Typed ts) :
    ∀ {aggs : List AggCall} {us : List SqlType} {vs : List Value}, aggTypes? D os ts aggs = some us →
    Each (fun (a : AggCall) v => a.fn.Gives w node (g.map (rowOf (exprsOf w.env o a.args))) v) aggs vs → Row.Typed vs us
  | [], us, vs, h, he => by cases h; cases vs <;> first | trivial | exact he.elim
  | a :: aggs, us, [], h, he => he.elim
  | a :: aggs, us, v :: vs, h, he => by
    simp only [aggTypes?] at h
    split at h
    · rename_i t us' ha hr
      cases h
      obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨⟨s, sh, -, rfl⟩, he⟩ := he
      refine ⟨Datum.optHasType_iff.2 (a.fn.run_typed hw hat _ _ fun r hr => ?_).val, gives_typed hw ho hg hr he⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact ho.row (hg x hx) has
    · cases h

/-- 題名: 書かれたとおりの計画が返しうるどの行も、計画の列の型の値を持つ

変数:
* `D`、`w`、`node` — 宣言、世界、ノードの名前
* `q` — 計画
* `S` — 計画の読む表。`hS`: 宣言の型の行を持つ
* `os`、`o` — 外側の行の型と、その行。`os` が空なら、`o` は何でもよい
* `ts`、`t` — 計画の列の型と、計画の返しうる表 -/
theorem Rel.doc_typed {w : World} {node : String} : ∀ (q : Rel) {D : Decls} (_ : w.Conforms D.contracts) {S : Source} (_ : S.Given D) {os ts : List SqlType}, q.type? D os = some ts → ∀ {o : Row}, OuterFits o.full os →
    ∀ {t : Table}, q.Doc w S node o t → ∀ r ∈ t, r.Typed ts
  | .scan n, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, h2⟩, r, hr => hS n ts h o u h1 r (h2.mem_iff.2 hr)
  | .values us rows, D, hw, S, hS, os, ts, h, o, ho, t, hp, r, hr => by
    simp only [Rel.type?] at h
    split at h <;> cases h
    exact ‹∀ r ∈ rows, r.Typed us› r (List.Perm.mem_iff hp |>.2 hr)
  | .filter p q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, h2⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact q.doc_typed hw hS hq ho h1 r (List.mem_filter.1 (h2.mem_iff.2 hr)).1
    · cases h
  | .project es q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, h2⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h2.mem_iff.2 hr)
      exact ho.row (q.doc_typed hw hS hq ho h1 x hx) h
    · cases h
  | .join k wl wr on l r, D, hw, S, hS, os, ts, h, o, ho, t, ⟨a, b, h1, h2, h3⟩, x, hx => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr
      split at h <;> cases h
      rename_i hc
      obtain ⟨rfl, rfl, -⟩ := hc
      have ha := l.doc_typed hw hS hl ho h1
      have hb := r.doc_typed hw hS hr ho h2
      rcases List.mem_append.1 (h3.mem_iff.2 hx) with hx | hx
      · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
        exact Den.leftRows_typed (ha y hy) (fun z hz => hb z (List.mem_filter.1 hz).1) x hx
      · split at hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact (nulls_typed _).append (hb y (List.mem_filter.1 hy).1)
        · cases hx
    · cases h
  | .agg keys aggs q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, out, h2, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us hk ha
        split at h <;> cases h
        have hu := q.doc_typed hw hS hq ho h1
        obtain ⟨g, hg, vs, rfl, hv⟩ := Tree.Each.of_mem h2 r (h3.mem_iff.2 hr)
        unfold Den.keptGroups at hg
        split at hg
        · rename_i hn
          rw [List.mem_singleton.1 hg] at hv ⊢
          obtain rfl : keys = [] := by simpa [exprsOf] using hn
          cases hk
          exact gives_typed hw ho hu ha hv
        · obtain ⟨⟨z, hz, he⟩, -⟩ := Den.mem_groups hg
          rw [← he]
          exact (ho.row (hu z hz) hk).append (gives_typed hw ho (fun r hr => hu r ((Den.groups_sublist hg).subset hr)) ha hv)
      · cases h
    · cases h
  | .window part order f args q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, out, h2, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us t' hk hu hf
        split at h <;> cases h
        obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 hf
        have hu := q.doc_typed hw hS hq ho h1
        obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.1 (h3.mem_iff.2 hr)
        obtain ⟨g, hg, p, vs, hp, -, ⟨s, sh, -, rfl⟩, rfl⟩ := Tree.Each.of_mem h2 rs hrs
        have hp : ∀ r ∈ p, r.Typed _ := fun r hr => hu r ((Den.groups_sublist hg).subset (hp.mem_iff.1 hr))
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
        rw [List.getElem?_zipWith] at hi
        split at hi
        · rename_i a v e1 e2
          cases hi
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e2)
          refine (hp a (List.mem_of_getElem? e1)).append ⟨Datum.optHasType_iff.2 (f.run_typed hw hat _ _ (fun r hr => ?_) j).val, trivial⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
          exact ho.row (hp x hx) has
        · cases hi
      · cases h
    · cases h
  | .unnest e outer q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, h2⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      rename_i he
      obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 (h2.mem_iff.2 hr)
      have hx := q.doc_typed hw hS hq ho h1 x hx
      exact Den.leftRows_typed (us := [_, .int64]) hx (Den.elems_typed (ho.eval (cellsTyped_full.2 hx) e he).val) r hr
    · cases h
  | .union l r, D, hw, S, hS, os, ts, h, o, ho, t, ⟨a, b, h1, h2, h3⟩, x, hx => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr
      split at h <;> cases h
      rename_i he; subst he
      exact (List.mem_append.1 (h3.mem_iff.2 hx)).elim (l.doc_typed hw hS hl ho h1 x) (r.doc_typed hw hS hr ho h2 x)
    · cases h
  | .distinct q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, h2⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact q.doc_typed hw hS hq ho h1 r (List.mem_eraseDups.1 (h2.mem_iff.2 hr))
    · cases h
  | .limit order n q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, p, h2, _, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · split at h <;> cases h
        exact q.doc_typed hw hS hq ho h1 r (h2.mem_iff.1 (Span.mem_cut (h3.mem_iff.2 hr)))
      · cases h
    · cases h
  | .apply k n sub q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, out, h2, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · obtain ⟨x, hx, s, hs, rfl⟩ := Tree.Each.of_mem h2 r (h3.mem_iff.2 hr)
        have hx := q.doc_typed hw hS hq ho h1 x hx
        have key : ∀ {vs : List SqlType} {t : SqlType}, sub.type? D us = some vs → ((k = .exists ∧ t = .bool) ∨ (k = .scalar ∧ vs = [t])) →
            Row.Typed (x ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]) (us ++ [t]) := fun hv hk =>
          hx.append ⟨Datum.optHasType_iff.2 (Den.Typed.subVal (Den.typed_iff.2 ⟨sub.doc_typed hw hS hv (.inl (cellsTyped_full.2 hx)) hs, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩) hk).val, trivial⟩
        split at h <;> cases h
        · exact key ‹_› (.inl ⟨rfl, rfl⟩)
        · exact key ‹_› (.inr ⟨rfl, rfl⟩)
      · cases h
    · cases h
  | .call f consts args q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, out, h2, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          obtain ⟨x, hx, v, ⟨s, -, hs⟩, rfl⟩ := Tree.Each.of_mem h2 r (h3.mem_iff.2 hr)
          have hx := q.doc_typed hw hS hq ho h1 x hx
          have := D.answer hw hc s ⟨consts, [rowOf (exprsOf w.env o.full args) x]⟩ ⟨‹consts.Typed _›, by rw [hform]; simpa [Form.input] using ho.row hx ha, fun _ => rfl⟩
          rw [hs] at this
          have hs := this.1
          simp only [Contract.Shape, hform, Form.output] at hs
          exact hx.append (hs.1 _ (List.mem_singleton_self _))
        · cases h
      · cases h
    · cases h
  | .rowwise f consts is n q, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, out, h2, h3⟩, r, hr => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.1 (h3.mem_iff.2 hr)
          obtain ⟨x, hx, a, ⟨s, -, ha'⟩, rfl⟩ := Tree.Each.of_mem h2 rs hrs
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
          have hx := q.doc_typed hw hS hq ho h1 x hx
          have := D.answer hw hc s ⟨consts, [Den.argRow is x]⟩ ⟨‹consts.Typed _›, by rw [hform]; simpa [Form.input] using Den.argRow_typed hx ha.1, fun _ => rfl⟩
          rw [ha'] at this
          have hs := this.1.1 y hy
          rw [hform] at hs
          exact hx.append hs
        · cases h
      · cases h
    · cases h
  | .table f consts q, D, hw, S, hS, os, ts, h, o, ho, t, hd, r, hr => by
    obtain ⟨u, h1, a, ⟨s, -, he⟩, h3⟩ := hd
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          subst ha
          obtain ⟨e1, e2, e3⟩ := Form.whole_spec hform
          have := D.answer hw hc s ⟨consts, u⟩ ⟨‹consts.Typed _›, by rw [e1]; exact q.doc_typed hw hS hq ho h1, by simp [e3]⟩
          rw [he] at this
          have hs := this.1.1 r (h3.mem_iff.2 hr)
          rwa [e2] at hs
        · cases h
      · cases h
    · cases h
  | .recur d b st, D, hw, S, hS, os, ts, h, o, ho, t, ⟨u, h1, v, h2, h3⟩, r, hr => by
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    have fr : ∀ (seen : List Row) {new : List Row}, (∀ r ∈ new, r.Typed ts) → ∀ r ∈ Den.fresh d seen new, r.Typed ts := fun seen _ hn r hr => by
      unfold Den.fresh at hr
      split at hr
      · exact hn r (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
      · exact hn r hr
    have step : ∀ x y, (∀ r ∈ x, r.Typed ts) → st.Doc w (S.bind x) node o y → ∀ r ∈ y, r.Typed ts := fun x y hx hy =>
      st.doc_typed (D := D.set workName ts) hw (hS.bind hx) hs ho hy
    have loop : ∀ {f seen new t}, Den.Loop d (fun x y => st.Doc w (S.bind x) node o y) f seen new t → (∀ r ∈ seen, r.Typed ts) → (∀ r ∈ new, r.Typed ts) → ∀ r ∈ t, r.Typed ts := by
      intro f seen new t hl
      induction hl with
      | done => exact fun h _ => h
      | next _ hy _ ih =>
        intro a b
        exact ih (fun r hr => (List.mem_append.1 hr).elim (a r) (fr _ (step _ _ b hy) r)) (fr _ (step _ _ b hy))
    have h0 := fr [] (b.doc_typed hw hS hb ho h1)
    exact loop h2 h0 h0 r (h3.mem_iff.2 hr)

end Flowtract.GoogleSql.Core
