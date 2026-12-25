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
  | .filter p q, ch, s, o => q.Clean w db (ch.kid 0) (s.under p.drops) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.under p.drops) o.full).rows, Sound w.env o.full r.full p
  | .project es q, ch, s, o => q.Clean w db (ch.kid 0) (s.at 0) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, ∀ e ∈ es, (e.eval w.env o.full r.full).errs = []
  | .join k _ _ on l r, ch, s, o => l.Clean w db (ch.kid 0) (s.left k) o ∧ r.Clean w db (ch.kid 1) (s.right k) o ∧
      ∀ a ∈ (l.den w db (ch.kid 0) (s.left k) o.full).rows, ∀ b ∈ (r.den w db (ch.kid 1) (s.right k) o.full).rows,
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
  | .unnest e outer q, ch, s, o => q.Clean w db (ch.kid 0) ((s.at 0).under (!outer)) o ∧
      ∀ r ∈ (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).rows, (e.eval w.env o.full r.full).errs = []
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
  | .recur d b st, ch, s, o => b.Clean w db (ch.kid 0) (s.at 0) o ∧ ∀ i seen new, Rel.Turns w db d b st ch s o.full i seen new → new ≠ [] →
      i + 2 < iterationLimit ∧ st.Clean w (db.set workName new) (ch.kid (i + 1)) ((s.at 1).at i) o

theorem where_errs {p : Rel} {s : Site} {o : Row} : ∀ {cs : List Expr}, (∀ c ∈ cs, c.drops = true) →
    (∀ ch, ((Rel.where cs p).den w db ch s o.full).errs = []) → ∀ ch, (p.den w db ch (s.under !cs.isEmpty) o.full).errs = []
  | [], _, h => h
  | c :: cs, hc, h => fun ch => by
    have hd : (Expr.conn false (c :: cs)).drops = !(c :: cs).isEmpty := by
      simp only [Expr.drops, Expr.conjs, Expr.conjsAll_empty hc]
    have := h (.node {} fun _ => ch)
    simp only [Rel.where, Rel.den, hd, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at this
    exact this.1

/-- The input of an operator whose placed plan has no possible error. -/
theorem input_errs {F p : Rel} {i : Nat} {s s' : Site} {o : Row} (hin : (p, i, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (ch : Choice) : (p.den w db ch s' o.full).errs = [] :=
  Classical.byContradiction fun hn => Rel.errs_input (ch := .node {} fun _ => ch) hin hn (he _)

/-- What the operator reads has no error on the rows of the written input. -/
theorem reads_errs {F q p : Rel} {s s' : Site} {o : Row} (hin : (p, 0, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (h : Placed w db q p [] s' s' o) (ch' : Choice) :
    ∀ r ∈ (q.den w db ch' s' o.full).rows, ∀ e ∈ F.reads, (e.eval w.env o.full r.full).errs = [] := by
  intro r hr e hm
  obtain ⟨ch, m⟩ := (h (input_errs hin he)).1 ch'
  exact Classical.byContradiction fun hn =>
    Rel.errs_reads (ch := .node {} fun _ => ch) hin hm (m.sound r hr).1 hn (he _)

/-- The same rows from the placed input, with the choices of the operator kept. -/
theorem placed_rows {F q p : Rel} {s s' : Site} {o : Row} (hin : (p, 0, s') ∈ F.inputs s)
    (he : ∀ ch, (F.den w db ch s o.full).errs = []) (h : Placed w db q p [] s' s' o) (ch' : Choice) :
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

/-- **A state of the written iterations is a state of the placed ones**, for other choices, where no error is possible in the placed ones.
`S i c` is the written recursive part in iteration `i` with the choices `c`, `S'` the placed one. -/
theorem _root_.Flowtract.GoogleSql.Core.Den.Turn.placed {α : Type} {d : Bool} {S S' : Nat → α → List Row → Den} {T : List Row → Prop} (a0 : α)
    (m : ∀ i t, T t → (∀ c, (S' i c t).errs = []) → ∀ c', ∃ c, (S i c' t).core = (S' i c t).core)
    (keep : ∀ i c seen t, T t → T (Den.fresh d seen (S i c t).rows)) {g' : Nat → α} {j i : Nat} {s t seen new : List Row}
    (h : Den.Turn d (fun k => S k (g' k)) j s t i seen new) : ∀ {f : Nat}, T new →
      (∀ g : Nat → α, (Den.rounds d (fun k => S' k (g k)) f i seen new).errs = []) →
      j ≤ i + f ∧ T t ∧ ∃ g : Nat → α, Den.Turn d (fun k => S' k (g k)) j s t i seen new := by
  induction h with
  | here => exact fun hT _ => ⟨Nat.le_add_right _ _, hT, fun _ => a0, .here⟩
  | @next i seen new hn ho _ ih =>
    intro f hT he
    cases f with
    | zero => have := he fun _ => a0; rw [Den.rounds_none hn] at this; cases this
    | succ f =>
      have hs : ∀ c, (S' i c new).errs = [] := fun c => by
        have := he fun _ => c
        rw [Den.rounds_some hn, Den.turn_errs] at this
        exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 this).1).1
      obtain ⟨c, hc⟩ := m i new hT hs (g' i)
      obtain ⟨hr, hk⟩ := Prod.mk.inj hc
      have ho' : (S' i c new).ok = true := hk ▸ ho
      obtain ⟨h1, h2, g, h3⟩ := ih (f := f) (keep i (g' i) seen new hT) fun g => by
        have := he fun k => if k = i then c else g k
        rw [Den.rounds_some hn, Den.turn_errs] at this
        simp only [↓reduceIte] at this
        rw [ite_eq_left ho'] at this
        have := (List.append_eq_nil_iff.1 this).2
        rw [← hr] at this
        rwa [Den.rounds_congr (step' := fun k => S' k (g k)) fun k hk t => by simp only [ite_eq_right (show k ≠ i by omega)]] at this
      refine ⟨by omega, h2, fun k => if k = i then c else g k, .next hn (by simpa only [↓reduceIte] using ho') ?_⟩
      simp only [↓reduceIte, ← hr]
      exact h3.agree_from fun k hk t => by simp only [ite_eq_right (show k ≠ i by omega)]

/-- **If no error is possible in the placed plan, the query as written meets none**, for tables whose rows are typed only.

意味: 条件を置き直した実行計画に、起こりうるエラーが無ければ、書かれたとおりの問い合わせの計算は、どのエンジンの選択でも、
エラーの可能性を持たない。 -/
theorem _root_.Flowtract.GoogleSql.Core.Rel.clean_given {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) :
    ∀ (q : Rel) (cs : List Expr), (∀ c ∈ cs, c.drops = true) → ∀ {os ts : List SqlType}, q.type? D os = some ts → ∀ (s : Site) {o : Row}, o.Typed os →
      (∀ ch, ((q.push cs).den w db ch s o.full).errs = []) → ∀ ch, q.Clean w db ch (s.under !cs.isEmpty) o
  | .scan n, cs, _, _, _, h, _, _, _, _, _ => by
    simp only [Rel.type?] at h
    obtain ⟨t, ht, _⟩ := hdb n _ h
    exact ⟨t, ht⟩
  | .values _ _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .filter p q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have hall : ∀ c ∈ p.conjs ++ cs, c.drops = true := fun c h => (List.mem_append.1 h).elim (p.conjs_drops c) (hcs c)
    have h1 := q.clean_given hw hdb _ hall ‹_› s ho he
    have h2 := (q.push_placed_given hw hdb hall ‹_› s ho he).1
    rw [isEmpty_append, Bool.not_and, ← Expr.drops, ← Site.under_under] at h1 h2
    refine ⟨h1 _, fun r hr => ?_⟩
    obtain ⟨_, m⟩ := h2 (ch.kid 0)
    exact (p.conjs_spec _ _ _ fun x hx => (m.sound r hr).2 x (List.mem_append_left _ hx)).1
  | .project es q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.project es (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _,
      reads_errs hin he (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) _⟩
  | .unnest e outer q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, (s.at 0).under (!outer)) ∈ (Rel.unnest e outer (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, fun r hr =>
      reads_errs hin he (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) _ r hr e (by simp [Rel.reads])⟩
  | .limit order n q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.limit order n (q.push [])).inputs s := by simp [Rel.inputs]
    exact ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _,
      reads_errs hin he (q.push_placed_given hw hdb (cs := []) nofun ‹_› _ ho) _⟩
  | .distinct q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    exact q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs (F := .distinct (q.push [])) (i := 0) (s' := s.at 0) (by simp [Rel.inputs]) he) _
  | .union l r, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    exact ⟨l.clean_given hw hdb [] nofun hl _ ho (input_errs (F := .union (l.push []) (r.push [])) (i := 0) (s' := s.at 0) (by simp [Rel.inputs]) he) _,
      r.clean_given hw hdb [] nofun hr _ ho (input_errs (F := .union (l.push []) (r.push [])) (i := 1) (s' := s.at 1) (by simp [Rel.inputs]) he) _⟩
  | .agg keys aggs q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.agg keys aggs (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun ‹_› (s.at 0) ho
    have hr := reads_errs hin he hp (ch.kid 0)
    refine ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, hr, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.agg_rows (he (.node ch.here fun _ => c))).2.1
  | .window part order f args q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.window part order f args (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun ‹_› (s.at 0) ho
    refine ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, reads_errs hin he hp _, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.window_rows (he (.node ch.here fun _ => c))).2.1
  | .join k wl wr on l r, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us vs hl hr
    split at h; rotate_left; · contradiction
    rename_i hc
    cases k with
    | left | full =>
      unfold Rel.push at he
      have he := where_errs hcs he
      generalize s.under (!cs.isEmpty) = s at he ⊢
      have h1 := input_errs (F := .join _ wl wr on (l.push []) (r.push [])) (i := 0) (p := l.push []) (s' := s.left _) (List.mem_cons_self ..) he
      have h2 := input_errs (F := .join _ wl wr on (l.push []) (r.push [])) (i := 1) (p := r.push []) (s' := s.right _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) he
      refine ⟨l.clean_given hw hdb [] nofun hl _ ho h1 _, r.clean_given hw hdb [] nofun hr _ ho h2 _, fun a ha b hb => ?_⟩
      obtain ⟨c, m⟩ := (l.push_placed_given hw hdb (cs := []) nofun hl _ ho h1).1 (ch.kid 0)
      obtain ⟨c', m'⟩ := (r.push_placed_given hw hdb (cs := []) nofun hr _ ho h2).1 (ch.kid 1)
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
      have hall : ∀ c ∈ on.conjs ++ cs, c.drops = true := fun c h => (List.mem_append.1 h).elim (on.conjs_drops c) (hcs c)
      have h1 := l.clean_given hw hdb (onLeft wl (on.conjs ++ cs)) (fun c h => hall c (List.mem_filter.1 h).1) hl _ ho
        (input_errs (s' := s.left .inner) (i := 0) (by simp [Rel.inputs]) hpl)
      have h2 := r.clean_given hw hdb (onRight wl (on.conjs ++ cs)) (fun c h => by
        obtain ⟨c, h', rfl⟩ := List.mem_map.1 h
        have := hall c (List.mem_filter.1 h').1
        unfold Expr.drops at this ⊢; rw [c.drops_drop]; exact this) hr _ ho (input_errs (s' := s.right .inner) (i := 1) (by simp [Rel.inputs]) hpr)
      rw [Site.under_of_above (by rfl)] at h1 h2
      refine ⟨h1 _, h2 _, fun a ha b hb => ?_⟩
      rw [hsame] at he
      obtain ⟨c, m⟩ := (Rel.push_placed_given hw hdb _ hall ht s ho he).1 ch
      have hm : a ++ b ∈ ((Rel.join .inner wl wr (.lit .bool (some (.bool true))) l r).den w db ch (s.under !(on.conjs ++ cs).isEmpty) o.full).rows := by
        have hk := m.ok
        simp only [Rel.den, Den.join] at hk ⊢
        simp only [Den.settle_rows, hk, ↓reduceIte]
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
        simp only [Den.leftRows, JoinKind.outerLeft, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨hb, rfl⟩)
      exact (on.conjs_spec _ _ _ fun x hx => (m.sound _ hm).2 x (List.mem_append_left _ hx)).1.1
  | .apply k n sub q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    rename_i us hq
    split at h; rotate_left; · contradiction
    obtain ⟨vs, hv⟩ : ∃ vs, sub.type? D us = some vs := by
      split at h
      · exact ⟨_, ‹_›⟩
      · exact ⟨_, ‹_›⟩
      · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.apply k n (sub.push []) (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun hq (s.at 0) ho
    refine ⟨q.clean_given hw hdb [] nofun hq _ ho (input_errs hin he) _, fun x hx => ?_⟩
    have ht : x.1.Typed us :=
      (q.den_given hw hdb hq (ch.kid 0) (s.at 0) (cellsTyped_full.2 ho)).rows _ (List.fst_mem_of_mem_zipIdx hx)
    obtain ⟨a, e, _⟩ := placed_rows hin he hp ch
    rw [e] at hx
    have hs : ∀ c, (Den.subVal k ((sub.push []).den w db c ((s.at 1).at (x.2 + 1)) x.1.full)).errs = [] := by
      intro c
      have := he (.node {} fun j => if j = 0 then a else c)
      simp only [Rel.den, Den.apply, Den.append, Den.settle_errs, List.append_eq_nil_iff] at this
      exact List.flatMap_eq_nil_iff.1 this.1.1.2 x hx
    have hs' := fun c => subVal_errs (hs c)
    refine ⟨sub.clean_given hw hdb [] nofun hv _ ht hs' _, ?_⟩
    obtain ⟨c, m⟩ := (sub.push_placed_given hw hdb (cs := []) nofun hv _ ht hs').1 (ch.kid (x.2 + 1 + 1))
    have hc : (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).core = _ := m.core
    rw [subVal_core_errs k hc]
    exact subVal_free (hs c)
  | .call f consts args q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.call f consts args (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun ‹_› (s.at 0) ho
    have hr := reads_errs hin he hp (ch.kid 0)
    refine ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, hr, fun x hx => ?_⟩
    have ha : ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true := fun g hg => by
      obtain ⟨e, hm, rfl⟩ := mem_exprsOf hg
      exact e.eval_good w.env o x.1 (hr _ (List.fst_mem_of_mem_zipIdx hx) e hm)
    obtain ⟨a, e, _⟩ := placed_rows hin he hp ch
    rw [e] at hx
    have := he (.node {} fun _ => a)
    simp only [Rel.den, Den.call, Den.append, Den.settle_errs, List.append_eq_nil_iff] at this
    have := List.flatMap_eq_nil_iff.1 this.1.1.2 x hx
    simpa only [fullRow_cellsOf ha] using this
  | .rowwise f consts is n q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.rowwise f consts is n (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun ‹_› (s.at 0) ho
    refine ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, ?_⟩
    obtain ⟨c, e, _⟩ := placed_rows hin he hp ch
    rw [e]
    exact (Rel.rowwise_rows (he (.node ch.here fun _ => c))).2.1
  | .table f consts q, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    simp only [Rel.type?] at h; split at h; rotate_left; · contradiction
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hin : (q.push [], 0, s.at 0) ∈ (Rel.table f consts (q.push [])).inputs s := by simp [Rel.inputs]
    have hp := q.push_placed_given hw hdb (cs := []) nofun ‹_› (s.at 0) ho
    refine ⟨q.clean_given hw hdb [] nofun ‹_› _ ho (input_errs hin he) _, ?_⟩
    obtain ⟨c, e, hk⟩ := placed_rows hin he hp ch
    rw [e]
    have := he (.node ch.here fun _ => c)
    simp only [Rel.den, Den.table, List.append_eq_nil_iff] at this
    have := this.1.2
    rw [show (q.push []).den w db ((Choice.node ch.here fun _ => c).kid 0) (s.at 0) o.full =
      (q.push []).den w db c (s.at 0) o.full from rfl, ite_eq_left hk] at this
    exact ext_ok this
  | .recur d b st, cs, hcs, os, ts, h, s, o, ho, he, ch => by
    obtain ⟨hb, hst, -⟩ := Rel.type?_recur h
    unfold Rel.push at he
    have he := where_errs hcs he
    generalize s.under (!cs.isEmpty) = s at he ⊢
    have hp : ∀ c, ((b.push []).den w db c (s.at 0) o.full).errs = [] :=
      input_errs (F := .recur d (b.push []) (st.push [])) (i := 0) (by simp [Rel.inputs]) he
    refine ⟨b.clean_given hw hdb [] nofun hb _ ho hp _, fun i seen new ht hn => ?_⟩
    obtain ⟨c, m⟩ := (b.push_placed_given hw hdb (cs := []) nofun hb _ ho hp).1 (ch.kid 0)
    obtain ⟨hr, hk⟩ := Prod.mk.inj m.core
    have hk' : ((b.push []).den w db c (s.at 0) o.full).ok = true := hk ▸ ht.1
    have typed := (b.den_given hw hdb hb (ch.kid 0) (s.at 0) (cellsTyped_full.2 ho)).rows
    -- every run of the placed plan, with the choices `g` of the iterations
    have run : ∀ g : Nat → Choice, (Den.recur d ((b.push []).den w db c (s.at 0) o.full) fun k t =>
        (st.push []).den w (db.set workName t) (g k) ((s.at 1).at k) o.full).errs = [] := fun g => by
      have := he (.node {} fun j => match j with | 0 => c | j + 1 => g j)
      rw [Rel.den] at this; exact this
    obtain ⟨h1, h2, g, h3⟩ := Den.Turn.placed (d := d) (S := fun k c t => st.den w (db.set workName t) c ((s.at 1).at k) o.full)
      (S' := fun k c t => (st.push []).den w (db.set workName t) c ((s.at 1).at k) o.full) (T := fun t => ∀ r ∈ t, r.Typed ts) Choice.plain
      (fun k t ht hn a => let ⟨a', m⟩ := (st.push_placed_given (D := D.set workName ts) hw (hdb.set ht) (cs := []) nofun hst _ ho hn).1 a; ⟨a', m.core⟩)
      (fun k a seen t ht r hr => (st.den_given (D := D.set workName ts) hw (hdb.set ht) hst a _ (cellsTyped_full.2 ho)).rows r (Den.mem_fresh hr))
      (g' := fun k => ch.kid (k + 1)) ht.2 (f := iterationLimit) (fun r hr => typed r (Den.mem_fresh hr)) fun g => by
        have := run g
        rw [Den.recur, Den.turn_errs, ite_eq_left hk', ← hr] at this
        exact (List.append_eq_nil_iff.1 this).2
    have ht' : Den.Turns d ((b.push []).den w db c (s.at 0) o.full) (fun k t => (st.push []).den w (db.set workName t) (g k) ((s.at 1).at k) o.full)
        i seen new := ⟨hk', by rw [← hr]; exact h3⟩
    have hl : i + 2 < iterationLimit := by
      refine Nat.lt_of_not_le fun hl => ?_
      have := Den.recur_iterations ht' hn (by omega) hl
      rw [run g] at this; cases this
    refine ⟨hl, st.clean_given (D := D.set workName ts) hw (hdb.set h2) [] nofun hst ((s.at 1).at i) ho (fun a => ?_) _⟩
    have ha : Den.Turns d ((b.push []).den w db c (s.at 0) o.full)
        (fun k t => (st.push []).den w (db.set workName t) (if k = i then a else g k) ((s.at 1).at k) o.full) i seen new :=
      ht'.agree rfl fun k hk t => by simp only [ite_eq_right (Nat.ne_of_lt hk)]
    refine List.eq_nil_iff_forall_not_mem.2 fun e h => ?_
    have := Den.recur_errs_turn ha hn (by omega) (a := e) (by simpa only [↓reduceIte] using h)
    rw [run fun k => if k = i then a else g k] at this; cases this

/-- 意味: 条件を置き直した実行計画に、起こりうるエラーが無ければ、書かれたとおりの問い合わせの計算は、どのエンジンの選択でも、
エラーの可能性を持たない。 -/
theorem _root_.Flowtract.GoogleSql.Core.Rel.clean {D : Decls} (hw : w.Conforms D.contracts) (hdb : D.Fits db) (q : Rel) {cs : List Expr} (hcs : ∀ c ∈ cs, c.drops = true)
    {os ts : List SqlType} (h : q.type? D os = some ts) (s : Site) {o : Row} (ho : o.Typed os)
    (he : ∀ ch, ((q.push cs).den w db ch s o.full).errs = []) (ch : Choice) : q.Clean w db ch (s.under !cs.isEmpty) o :=
  q.clean_given hw hdb.given cs hcs h s ho he ch

end Flowtract.GoogleSql.Tree
