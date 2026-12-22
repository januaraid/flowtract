import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Tree.Clean — no error where the query is written

The core places conditions as early as an engine may, and collects every error that is possible
then. The meaning of a tree speaks of the query as it is written. `Rel.clean` connects the two: if
no error is possible in the placed plan, then nothing the query computes as written — an expression
on a row that reaches it, an aggregate, a subquery, an external call — has a possible error.
-/

namespace Flowtract.GoogleSql.Tree

open Core

variable {w : World} {db : Database}

/-- 意味: 書かれたとおりの問い合わせが計算するものに、エラーの可能性が無いこと。`ch` はエンジンの選択、`s` は場所、`o` は
外側の行。条件で落ちた行を早く計算したときのエラーは含まない。 -/
def _root_.Flowtract.GoogleSql.Core.Rel.Clean (w : World) (db : Database) : Rel → Choice → Site → Row → Prop
  | .scan n, _, _, _ => ∃ t, db n = some t
  | .values _ _, _, _, _ => True
  | .filter p q, ch, s, o => q.Clean w db (ch.kid 0) s o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) s o.full).rows, Sound w.env o.full r.full p
  | .project es q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = []
  | .join _ _ _ on l r, ch, s, o => l.Clean w db (ch.kid 0) (s.at 0) o ∧ r.Clean w db (ch.kid 1) (s.at 1) o ∧
      ∀ a ∈ (l.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ b ∈ (r.den w db (ch.kid 1) (s.at 1) o.full).rows,
        (on.eval w.env o.full (Row.full (a ++ b))).errs = []
  | .agg keys aggs q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      (∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ keys ++ aggs.flatMap (·.args),
        (e.eval w.env o.full r.full).errs = []) ∧
      ∀ x ∈ (Den.keptGroups (exprsOf w.env o.full keys) (q.den w db (ch.kid 0) (s.at 0) o.full).rows).zipIdx,
        ∀ d ∈ (aggSpec w aggs ch s o.full).kept x.2 x.1.2, d.errs = []
  | .window part order f args q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      (∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ part ++ order.map (·.1) ++ args,
        (e.eval w.env o.full r.full).errs = []) ∧
      ∀ x ∈ Den.windowOf (rowOf (exprsOf w.env o.full part)) (rowOf (exprsOf w.env o.full (order.map (·.1))))
        (order.map (·.2)) (fun j => ch.here.order (2 * j))
        (fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env o.full args))) i) id
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows, x.2.errs = []
  | .unnest e _ q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, (e.eval w.env o.full r.full).errs = []
  | .union l r, ch, s, o => l.Clean w db (ch.kid 0) (s.at 0) o ∧ r.Clean w db (ch.kid 1) (s.at 1) o
  | .distinct q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o
  | .limit order _ q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ order.map (·.1), (e.eval w.env o.full r.full).errs = []
  | .apply k _ sub q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx,
        sub.Clean w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1 ∧
          (Den.subVal k { sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full with errs := [] }).errs = []
  | .call f consts args q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      (∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ args, (e.eval w.env o.full r.full).errs = []) ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx,
        (oneValue (extRun w f consts s x.2 [rowOf (exprsOf w.env o.full args) x.1])).errs = []
  | .rowwise f consts is _ q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, ∃ t, extRun w f consts s x.2 [Den.argRow is x.1] = .ok t
  | .table f consts q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∃ t, tableRun w f consts ch s 0 (q.den w db (ch.kid 0) (s.at 0) o.full).rows = .ok t

theorem where_errs {p : Rel} {s : Site} {o : Row} : ∀ {cs : List Expr},
    (∀ ch, ((Rel.where cs p).den w db ch s o.full).errs = []) → ∀ ch, (p.den w db ch s o.full).errs = []
  | [], h => h
  | c :: cs, h => fun ch => by
    have := h (.node {} fun _ => ch)
    simp only [Rel.where, Rel.den, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at this
    exact this.1

/-- The input of an operator whose placed plan has no possible error. -/
theorem input_errs {F p : Rel} {i : Nat} {s s' : Site} {o : Row} (hin : (p, i, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (ch : Choice) : (p.den w db ch s' o.full).errs = [] :=
  Classical.byContradiction fun hn => Rel.errs_input (ch := .node {} fun _ => ch) hin hn (he _)

/-- What the operator reads has no error on the rows of the written input. -/
theorem reads_errs {F q p : Rel} {s s' : Site} {o : Row} (hin : (p, 0, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (h : Placed w db q p [] s' o) (ch' : Choice) :
    ∀ r ∈ (q.den w db ch' s' o.full).rows, ∀ e ∈ F.reads, (e.eval w.env o.full r.full).errs = [] := by
  intro r hr e hm
  obtain ⟨ch, m⟩ := (h (input_errs hin he)).1 ch'
  exact Classical.byContradiction fun hn =>
    Rel.errs_reads (ch := .node {} fun _ => ch) hin hm (m.sound r hr).1 hn (he _)

/-- The same rows from the placed input, with the choices of the operator kept. -/
theorem placed_rows {F q p : Rel} {s s' : Site} {o : Row} (hin : (p, 0, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (h : Placed w db q p [] s' o) (ch' : Choice) :
    ∃ ch, (q.den w db (ch'.kid 0) s' o.full).rows = (p.den w db ch s' o.full).rows ∧
      (p.den w db ch s' o.full).ok = true := by
  obtain ⟨ch, m⟩ := (h (input_errs hin he)).1 (ch'.kid 0)
  exact ⟨ch, (Prod.mk.inj m.core).1, m.ok'⟩

theorem ready_true {q : Rel} {ch : Choice} {s : Site} {o : Row} {es : List Expr}
    (he : (q.den w db ch s o.full).errs = [])
    (h : ∀ r ∈ (q.den w db ch s o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = []) :
    (q.den w db ch s o.full).ready (exprsOf w.env o.full es) = true := by
  simp only [Den.ready, q.den_good w db ch s o he, Bool.true_and, List.all_eq_true, rowOk]
  intro r hr f hf
  exact exprsOf_good w.env o es f hf r (h r hr |> fun k => by
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hf; exact k e hm)

theorem mem_exprsOf {env : Env} {o : Cells} {es : List Expr} {f : CellFn} (h : f ∈ exprsOf env o es) :
    ∃ e ∈ es, f = fun c => e.eval env o c := by
  obtain ⟨e, hm, rfl⟩ := List.mem_map.1 h; exact ⟨e, hm, rfl⟩

theorem subVal_free {k : SubKind} {d : Den} (h : (Den.subVal k d).errs = []) :
    (Den.subVal k { d with errs := [] }).errs = [] := by
  have hd := subVal_errs h
  have : { d with errs := [] } = d := by cases d; simp_all
  rw [this]; exact h

theorem subVal_core_errs (k : SubKind) {d d' : Den} (h : d.core = d'.core) :
    (Den.subVal k { d with errs := [] }).errs = (Den.subVal k { d' with errs := [] }).errs := by
  simp only [Den.core, Prod.mk.injEq] at h
  unfold Den.subVal
  simp only [h.1, h.2]

theorem fullRow_cellsOf {fs : List CellFn} {r : Row} (h : ∀ g ∈ fs, (g r.full).ok = true) :
    fullRow? (cellsOf fs r.full) = some (rowOf fs r) := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    have h1 := h g List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cellsOf, rowOf, List.map_cons, EDen.cell, h1, ↓reduceIte, fullRow?] at h2 ⊢
    simp only [h2]; rfl

theorem ext_ok {r : Except Err Table} (h : Den.extErrs r = []) : ∃ t, r = .ok t := by
  cases r with
  | ok t => exact ⟨t, rfl⟩
  | error => simp [Den.extErrs] at h

/-- **If no error is possible in the placed plan, the query as written meets none.**

意味: 条件を置き直した実行計画に、起こりうるエラーが無ければ、書かれたとおりの問い合わせの計算は、どのエンジンの選択でも、
エラーの可能性を持たない。 -/
theorem _root_.Flowtract.GoogleSql.Core.Rel.clean {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) :
    ∀ (q : Rel) (cs : List Expr) {os ts : List SqlType}, q.type? D os = some ts → ∀ (s : Site) {o : Row}, o.Typed os →
      (∀ ch, ((q.push cs).den w db ch s o.full).errs = []) → ∀ ch, q.Clean w db ch s o
  | .scan n, cs, _, _, h, _, _, _, _, _ => by
    simp only [Rel.type?] at h
    obtain ⟨t, ht, _⟩ := hdb n _ h
    exact ⟨t, ht⟩
  | .values _ _, _, _, _, _, _, _, _, _, _ => trivial
  | .filter p q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    refine ⟨q.clean hw hdb _ ‹_› s ho he _, fun r hr => ?_⟩
    obtain ⟨_, m⟩ := (q.push_placed hw hdb _ ‹_› s ho he).1 (ch.kid 0)
    exact (p.conjs_spec _ _ _ fun x hx => (m.sound r hr).2 x (List.mem_append_left _ hx)).1
  | .project es q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.project es (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _,
      reads_errs hin he (q.push_placed hw hdb _ ‹_› _ ho) _⟩
  | .unnest e outer q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.unnest e outer (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, fun r hr =>
      reads_errs hin he (q.push_placed hw hdb _ ‹_› _ ho) _ r hr e (by simp [Rel.reads])⟩
  | .limit order n q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.limit order n (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _,
      reads_errs hin he (q.push_placed hw hdb _ ‹_› _ ho) _⟩
  | .distinct q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    exact q.clean hw hdb [] ‹_› _ ho (input_errs (F := .distinct (q.push [])) (i := 0) (by simp [Rel.inputs]) (where_errs he)) _
  | .union l r, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    unfold Rel.push at he
    have he := where_errs he
    exact ⟨l.clean hw hdb [] hl _ ho (input_errs (F := .union (l.push []) (r.push [])) (i := 0) (by simp [Rel.inputs]) he) _,
      r.clean hw hdb [] hr _ ho (input_errs (F := .union (l.push []) (r.push [])) (i := 1) (by simp [Rel.inputs]) he) _⟩
  | .agg keys aggs q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.agg keys aggs (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] ‹_› (s.at 0) ho
    have hr := reads_errs hin he hp (ch.kid 0)
    refine ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, hr, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.agg_rows (he (.node ch.here fun _ => c))).2.1
  | .window part order f args q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.window part order f args (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] ‹_› (s.at 0) ho
    refine ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, reads_errs hin he hp _, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.window_rows (he (.node ch.here fun _ => c))).2.1
  | .join k wl wr on l r, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    split at h; rotate_left; · contradiction
    rename_i hc
    cases k with
    | left | full =>
      unfold Rel.push at he
      have he := where_errs he
      have h1 := input_errs (F := .join _ wl wr on (l.push []) (r.push [])) (i := 0) (p := l.push []) (s' := s.at 0) (by simp [Rel.inputs]) he
      have h2 := input_errs (F := .join _ wl wr on (l.push []) (r.push [])) (i := 1) (p := r.push []) (s' := s.at 1) (by simp [Rel.inputs]) he
      refine ⟨l.clean hw hdb _ hl _ ho h1 _, r.clean hw hdb _ hr _ ho h2 _, fun a ha b hb => ?_⟩
      obtain ⟨c, m⟩ := (l.push_placed hw hdb [] hl _ ho h1).1 (ch.kid 0)
      obtain ⟨c', m'⟩ := (r.push_placed hw hdb [] hr _ ho h2).1 (ch.kid 1)
      refine Classical.byContradiction fun hn => ?_
      refine Den.join_errs (on := on.eval w.env o.full) (c := Row.full (a ++ b)) ?_ hn (he (.node {} fun i => if i = 0 then c else c'))
      rw [show Row.full (a ++ b) = a.full ++ b.full by simp [Row.full]]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨_, (m.sound a ha).1, List.mem_map_of_mem (m'.sound b hb).1⟩))
    | inner =>
      -- the plan is the one of a join of all pairs with the condition above it
      have hsame : (Rel.join .inner wl wr on l r).push cs =
          (Rel.join .inner wl wr (.lit .bool (some (.bool true))) l r).push (on.conjs ++ cs) := by
        simp only [Rel.push, Expr.conjs, List.nil_append]
      have ht : (Rel.join .inner wl wr (.lit .bool (some (.bool true))) l r).type? D os = some (us ++ vs) := by
        simp only [Rel.type?, hl, hr, hc.1, hc.2.1, Expr.type?]
        simp [Value.HasType, Datum.HasType]
      have hpl := he; have hpr := he
      unfold Rel.push at hpl hpr
      refine ⟨l.clean hw hdb (onLeft wl (on.conjs ++ cs)) hl _ ho (input_errs (i := 0) (by simp [Rel.inputs]) hpl) _,
        r.clean hw hdb (onRight wl (on.conjs ++ cs)) hr _ ho (input_errs (i := 1) (by simp [Rel.inputs]) hpr) _, fun a ha b hb => ?_⟩
      rw [hsame] at he
      obtain ⟨c, m⟩ := (Rel.push_placed hw hdb _ (on.conjs ++ cs) ht s ho he).1 ch
      have hm : a ++ b ∈ ((Rel.join .inner wl wr (.lit .bool (some (.bool true))) l r).den w db ch s o.full).rows := by
        have hk := m.ok
        simp only [Rel.den, Den.join] at hk ⊢
        simp only [Den.settle_rows, hk, ↓reduceIte]
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
        simp only [Den.leftRows, JoinKind.outerLeft, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨hb, rfl⟩)
      exact (on.conjs_spec _ _ _ fun x hx => (m.sound _ hm).2 x (List.mem_append_left _ hx)).1.1
  | .apply k n sub q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us hq
    split at h; rotate_left; · contradiction
    obtain ⟨vs, hv⟩ : ∃ vs, sub.type? D us = some vs := by
      split at h
      · exact ⟨_, ‹_›⟩
      · exact ⟨_, ‹_›⟩
      · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.apply k n (sub.push []) (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] hq (s.at 0) ho
    refine ⟨q.clean hw hdb _ hq _ ho (input_errs hin he) _, fun x hx => ?_⟩
    have ht : x.1.Typed us :=
      (q.den_typed hw hdb hq (ch.kid 0) (s.at 0) (cellsTyped_full.2 ho)).rows _ (List.fst_mem_of_mem_zipIdx hx)
    obtain ⟨a, e, _⟩ := placed_rows hin he hp ch
    rw [e] at hx
    have hs : ∀ c, (Den.subVal k ((sub.push []).den w db c ((s.at 1).at (x.2 + 1)) x.1.full)).errs = [] := by
      intro c
      have := he (.node {} fun j => if j = 0 then a else c)
      simp only [Rel.den, Den.apply, Den.append, Den.settle_errs, List.append_eq_nil_iff] at this
      exact List.flatMap_eq_nil_iff.1 this.1.1.2 x hx
    have hs' := fun c => subVal_errs (hs c)
    refine ⟨sub.clean hw hdb [] hv _ ht hs' _, ?_⟩
    obtain ⟨c, m⟩ := (sub.push_placed hw hdb [] hv _ ht hs').1 (ch.kid (x.2 + 1 + 1))
    rw [subVal_core_errs k m.core]
    exact subVal_free (hs c)
  | .call f consts args q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.call f consts args (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] ‹_› (s.at 0) ho
    have hr := reads_errs hin he hp (ch.kid 0)
    refine ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, hr, fun x hx => ?_⟩
    have ha : ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true := fun g hg => by
      obtain ⟨e, hm, rfl⟩ := mem_exprsOf hg
      exact e.eval_good w.env o x.1 (hr _ (List.fst_mem_of_mem_zipIdx hx) e hm)
    obtain ⟨a, e, _⟩ := placed_rows hin he hp ch
    rw [e] at hx
    have := he (.node {} fun _ => a)
    simp only [Rel.den, Den.call, Den.append, Den.settle_errs, List.append_eq_nil_iff] at this
    have := List.flatMap_eq_nil_iff.1 this.1.1.2 x hx
    simpa only [fullRow_cellsOf ha] using this
  | .rowwise f consts is n q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.rowwise f consts is n (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] ‹_› (s.at 0) ho
    refine ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.rowwise_rows (he (.node ch.here fun _ => c))).2.1
  | .table f consts q, cs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs he
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.table f consts (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed hw hdb [] ‹_› (s.at 0) ho
    refine ⟨q.clean hw hdb _ ‹_› _ ho (input_errs hin he) _, ?_⟩
    obtain ⟨c, e, hk⟩ := placed_rows hin he hp ch
    rw [e]
    have := he (.node ch.here fun _ => c)
    simp only [Rel.den, Den.table, List.append_eq_nil_iff] at this
    have := this.1.2
    rw [show (q.push []).den w db ((Choice.node ch.here fun _ => c).kid 0) (s.at 0) o.full =
      (q.push []).den w db c (s.at 0) o.full from rfl, ite_eq_left hk] at this
    exact ext_ok this

end Flowtract.GoogleSql.Tree
