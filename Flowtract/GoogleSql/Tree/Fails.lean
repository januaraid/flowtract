import Flowtract.GoogleSql.Tree.Near

/-!
# Flowtract.GoogleSql.Tree.Fails — the failures of a written plan

The other half of `Tree.Runs`. `Rel.Fails` says where a run without a result has stopped: a first operator whose inputs have all
given their rows, and an expression without a value on one of them, a subquery with several rows, a function or an external
call without an answer. `den_fails`: a run of the core without a result is one of these.
-/

namespace Flowtract.GoogleSql.Core

variable (w : World) (G : Reading) (F : String → Row → Prop) (node : String)

/-- 意味: 型の合うテーブル `u` のある行で、式 `es` のどれかが値を持たないこと。 -/
def Breaks (w : World) (o : Row) (es : List Expr) (u : Table) : Prop :=
  (∃ os ts us, o.Typed os ∧ (∀ ρ ∈ u, ρ.Typed ts) ∧ Expr.types? os ts es = some us) ∧
    ∃ ρ ∈ u, ∃ e ∈ es, (e.eval w.env o.full ρ.full).ok = false

/-- 意味: 集約関数が、値を返さないことがあること。 -/
def AggFn.Breaks (rows : List Row) (f : AggFn) : Prop := ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (f.run w s sh rows).ok = false

/-- 意味: 窓関数が、並べた区画のどれかの行に、値を返さないことがあること。 -/
def WinFn.Breaks (rows : List Row) (f : WinFn) : Prop :=
  ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ ∃ i < rows.length, (f.run w s sh rows i).ok = false

/-- 意味: 再帰の中で、名前を読んで失敗すること。作業テーブルを読むことは失敗しない。 -/
def workOk (F : String → Row → Prop) (n : String) (o : Row) : Prop := n ≠ workName ∧ F n o

/-- **Where a plan stops without a result**, for the row `o` of the query outside. `F n o`: reading the name `n` may fail.

意味: 書かれたとおりの実行計画が、結果を返さずに止まる場所。入力がすべてテーブルを返した後、それらの行の上で、式が値を持たないか、
関数や外部の処理が答えないこと。 -/
def Rel.Fails (w : World) (G : Reading) (F : String → Row → Prop) (node : String) : Rel → Row → Prop
  | .scan n, o => F n o
  | .values .., _ => False
  | .filter p q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ Breaks w o [p] u
  | .project es q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ Breaks w o es u
  | .join _ _ _ on l r, o => l.Fails w G F node o ∨ r.Fails w G F node o ∨ ∃ a b, l.Runs w G node o a ∧ r.Runs w G node o b ∧ Breaks w o [on] (Den.pairs a b)
  | .agg keys aggs q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ (Breaks w o (keys ++ aggs.flatMap (·.args)) u ∨
      OkOn w o (keys ++ aggs.flatMap (·.args)) u ∧ ∃ g ∈ Den.keptGroups (exprsOf w.env o.full keys) u, ∃ a ∈ aggs,
        a.fn.Breaks w node (g.2.map (rowOf (exprsOf w.env o.full a.args))))
  | .window part order f args q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ (Breaks w o (part ++ order.map (·.1) ++ args) u ∨
      OkOn w o (part ++ order.map (·.1) ++ args) u ∧ ∃ g ∈ Den.groups (rowOf (exprsOf w.env o.full part)) u, ∃ p : List Row, p.Perm g.2 ∧
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧
        f.Breaks w node (p.map (rowOf (exprsOf w.env o.full args))))
  | .unnest e _ q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ Breaks w o [e] u
  | .union l r, o => l.Fails w G F node o ∨ r.Fails w G F node o
  | .distinct q, o => q.Fails w G F node o
  | .limit order _ q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ Breaks w o (order.map (·.1)) u
  | .apply k _ sub q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ ∃ r ∈ u, sub.Fails w G F node r ∨
      ∃ s, sub.Runs w G node r s ∧ (Den.subVal k ⟨s, true, [], [], []⟩).ok = false
  | .call f consts args q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ (Breaks w o args u ∨ ∃ r ∈ u, OkOn w o args [r] ∧
      ∃ a, w.Answers node f consts [rowOf (exprsOf w.env o.full args) r] a ∧ (oneValue a).ok = false)
  | .rowwise f consts is _ q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ ∃ r ∈ u, ∃ e, w.Answers node f consts [Den.argRow is r] (.error e)
  | .table f consts q, o => q.Fails w G F node o ∨ ∃ u, q.Runs w G node o u ∧ ∃ e, w.Answers node f consts u (.error e)
  | .recur d b st, o => b.Fails w G F node o ∨ ∃ u, b.Runs w G node o u ∧ ∃ j seen x,
      Den.LoopAt d (fun x y => st.Runs w (G.bind x) node o y) j seen x 0 (Den.fresh d [] u) (Den.fresh d [] u) ∧ x ≠ [] ∧
        ((j < iterationLimit ∧ st.Fails w (G.bind x) (workOk F) node o) ∨ j = iterationLimit)

/-- 意味: ビューの名前を読んで失敗すること。保存された表を読むことは失敗しない。 -/
def Decls.failsOver (D : Decls) (vs : Views) (db : Database) (n : String) (o : Row) : Prop :=
  ((vs.lookup n).getD (.scan n)).Fails w (D.reading db) (fun _ _ => False) node o

variable {x' : Site → Callee → Args → Except Err Table} {w node}

/-- A failure depends on what the names give. -/
theorem Rel.fails_alike (q : Rel) : ∀ {G G' : Reading} {F F' : String → Row → Prop}, G.width = G'.width →
    (∀ n ∈ q.tables, G.GivesAt G' n ∧ ∀ o, F n o ↔ F' n o) → ∀ o, q.Fails w G F node o ↔ q.Fails w G' F' node o := by
  have hr := fun (q : Rel) {G G' : Reading} {F F' : String → Row → Prop} (hw : G.width = G'.width) (h : ∀ n ∈ q.tables, G.GivesAt G' n ∧ ∀ o, F n o ↔ F' n o) =>
    Rel.runs_alike (w := w) (node := node) q hw fun n hn => (h n hn).1
  induction q with
  | scan n => exact fun _ h o => (h n (List.mem_singleton.2 rfl)).2 o
  | values ts rows => exact fun _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro G G' F F' hw h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 := fun n hn => h n (List.mem_append_right _ hn)
    simp only [Rel.Fails, ihl hw h1, ihr hw h2, hr _ hw h1, hr _ hw h2]
  | apply k n sub q ihs ih =>
    intro G G' F F' hw h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 := fun n hn => h n (List.mem_append_right _ hn)
    simp only [Rel.Fails, ihs hw h1, ih hw h2, hr _ hw h1, hr _ hw h2]
  | recur d b st ihb ihs =>
    intro G G' F F' hw h o
    have h1 := fun n hn => h n (List.mem_append_left _ hn)
    have h2 : ∀ x, ∀ n ∈ st.tables, (G.bind x).GivesAt (G'.bind x) n ∧ ∀ o, workOk F n o ↔ workOk F' n o := fun x n hn => by
      have h' : n ≠ workName → G.GivesAt G' n ∧ ∀ o, F n o ↔ F' n o := fun e =>
        h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using e⟩))
      exact ⟨.bind x fun e => (h' e).1, fun o => ⟨fun a => ⟨a.1, ((h' a.1).2 o).1 a.2⟩, fun a => ⟨a.1, ((h' a.1).2 o).2 a.2⟩⟩⟩
    have hl : ∀ j s t i seen new, Den.LoopAt d (fun x y => st.Runs w (G.bind x) node o y) j s t i seen new ↔
        Den.LoopAt d (fun x y => st.Runs w (G'.bind x) node o y) j s t i seen new :=
      fun _ _ _ _ _ _ => Den.LoopAt.congr fun x y => hr st (G := G.bind x) (G' := G'.bind x) hw (h2 x) o y
    have hf := fun x => ihs (G := G.bind x) (G' := G'.bind x) hw (h2 x) o
    simp only [Rel.Fails, ihb hw h1, hr _ hw h1, hl, hf]
  | _ => rename_i q ih; intro G G' F F' hw h o; simp only [Rel.Fails, ih hw h, hr q hw h]

theorem Rel.fails_same {G G' : Reading} {F F' : String → Row → Prop} (hw : G.width = G'.width) (q : Rel)
    (h : ∀ n ∈ q.tables, (∀ o t, G.gives n o t ↔ G'.gives n o t) ∧ ∀ o, F n o ↔ F' n o) : ∀ o, q.Fails w G F node o ↔ q.Fails w G' F' node o :=
  q.fails_alike hw fun n hn => ⟨fun o t => by simp only [(h n hn).1], (h n hn).2⟩

/-- A failure with something in the place of a name is one of the query that reads the name. -/
theorem Rel.fails_put (q : Rel) : ∀ {v : String → Option Rel} {S G : Reading} {F E : String → Row → Prop}, S.width = G.width →
    (∀ n p, v n = some p → workName ∉ p.tables) → S.Puts w node v G → (∀ n o, F n o ↔ ((v n).getD (.scan n)).Fails w G E node o) →
    ∀ o, (q.inline v).Fails w G E node o ↔ q.Fails w S F node o := by
  have hr := fun (q : Rel) {v : String → Option Rel} {S G : Reading} (hw : S.width = G.width) (hv : ∀ n p, v n = some p → workName ∉ p.tables) (h : S.Puts w node v G) =>
    q.runs_put hw hv h
  induction q with
  | scan n => exact fun _ _ _ hf o => (hf n o).symm
  | values ts rows => exact fun _ _ _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro v S G F E hw hv h hf o; simp only [Rel.inline, Rel.Fails, ihl hw hv h hf, ihr hw hv h hf, hr _ hw hv h]
  | apply k n sub q ihs ih =>
    intro v S G F E hw hv h hf o; simp only [Rel.inline, Rel.Fails, ihs hw hv h hf, ih hw hv h hf, hr _ hw hv h]
  | recur d b st ihb ihs =>
    intro v S G F E hw hv h hf o
    have hf' : ∀ x n o, workOk F n o ↔ (((fun n => if n = workName then none else v n) n).getD (.scan n)).Fails w (G.bind x) (workOk E) node o := by
      intro x n o
      by_cases e : n = workName
      · subst e; simp only [↓reduceIte, Option.getD_none, Rel.Fails, workOk, ne_eq, not_true_eq_false, false_and]
      · simp only [ite_eq_right e]
        refine Iff.trans ⟨fun a => a.2, fun a => ⟨e, a⟩⟩ ((hf n o).trans (Rel.fails_alike _ (G := G) (G' := G.bind x) (F := E) (F' := workOk E) rfl (fun m hm => ?_) o))
        have hm' : m ≠ workName := fun he => Rel.unread hv e (he ▸ hm)
        exact ⟨Reading.bind_gives hm', fun o => ⟨fun a => ⟨hm', a⟩, fun a => a.2⟩⟩
    have hl : ∀ j s t i seen new, Den.LoopAt d (fun x y => (st.inline fun n => if n = workName then none else v n).Runs w (G.bind x) node o y) j s t i seen new ↔
        Den.LoopAt d (fun x y => st.Runs w (S.bind x) node o y) j s t i seen new :=
      fun _ _ _ _ _ _ => Den.LoopAt.congr fun x y => hr st (S := S.bind x) (G := G.bind x) hw (Rel.unread_step hv) (h.bind hv x) o y
    have hs := fun x => ihs (S := S.bind x) (G := G.bind x) hw (Rel.unread_step hv) (h.bind hv x) (hf' x) o
    simp only [Rel.inline, Rel.Fails, ihb hw hv h hf, hr _ hw hv h, hl, hs]
  | _ => rename_i q ih; intro v S G F E hw hv h hf o; simp only [Rel.inline, Rel.Fails, ih hw hv h hf, hr q hw hv h]

/-- A failure with the views in place is one of the query that reads them, where no view reads the working table of a recursion. -/
theorem Rel.fails_inline {D : Decls} {vs : Views} {db : Database} (hv : ∀ n p, vs.lookup n = some p → workName ∉ p.tables) (q : Rel) : ∀ o,
    (vs.plan q).Fails w (D.reading db) (fun _ _ => False) node o ↔ q.Fails w (D.runsOver w node vs db) (D.failsOver w node vs db) node o :=
  q.fails_put (v := fun n => vs.lookup n) rfl hv Decls.runsOver_puts fun _ _ => .rfl

/-! ## A run without a result -/

theorem any_false {α : Type} {l : List α} {p : α → Bool} (h : l.all p = false) : ∃ a ∈ l, p a = false := by
  obtain ⟨a, ha, h⟩ := List.all_eq_false.1 h; exact ⟨a, ha, by simpa using h⟩

theorem breaks_of_ready {o : Row} {es : List Expr} {d : Den} {os ts us : List SqlType} (ho : o.Typed os) (ht : ∀ ρ ∈ d.rows, ρ.Typed ts)
    (he : Expr.types? os ts es = some us) (hd : d.ok = true) (h : d.ready (exprsOf w.env o.full es) = false) : Breaks w o es d.rows := by
  refine ⟨⟨os, ts, us, ho, ht, he⟩, ?_⟩
  simp only [Den.ready, hd, Bool.true_and] at h
  obtain ⟨ρ, hρ, h⟩ := any_false h
  obtain ⟨f, hf, h⟩ := any_false h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
  exact ⟨ρ, hρ, e, he, h⟩

theorem types_one {os ts : List SqlType} {e : Expr} {t : SqlType} (h : e.type? os ts = some t) : Expr.types? os ts [e] = some [t] := by
  simp [Expr.types?, h]

theorem subVal_bad {k : SubKind} {d : Den} (h : (Den.subVal k d).ok = false) (hd : d.ok = true) : (Den.subVal k ⟨d.rows, true, [], [], []⟩).ok = false := by
  unfold Den.subVal at h ⊢
  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases k with
  | «exists» => exact h
  | scalar => simp only at h ⊢; split at h <;> first | (simp at h; done) | simp_all

theorem extErrs_bad {r : Except Err Table} (h : (Den.extErrs r).isEmpty = false) : ∃ e, r = .error e := by
  cases r with
  | ok => simp [Den.extErrs] at h
  | error e => exact ⟨e, rfl⟩

/-- **A run without a result has stopped at one of the places of `Rel.Fails`**, for tables whose rows are typed only. -/
theorem Rel.den_fails_given {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hx' : Near D w x') (hdb : D.Given db) : ∀ (q : Rel) {os ts : List SqlType} {ch : Choice} {s : Site} {o : Row},
    q.type? D os = some ts → o.Typed os → s.node = node →
    (q.den w db ch s o.full).ok = false → q.Fails ⟨w.env, x'⟩ (D.reading db) (fun _ _ => False) node o
  | .scan n, _, _, _, _, _, ht, _, _, h => by
    obtain ⟨t, e, _⟩ := hdb n _ ht
    simp [Rel.den, e] at h
  | .values _ _, _, _, _, _, _, _, _, _, h => by simp [Rel.den] at h
  | .filter p q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i hp
    simp only [Rel.den, Den.filter, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) (s.under p.drops) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.under p.drops) hq ho hs hd)
    | true =>
      rw [hd, Bool.and_true] at h
      exact .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.under p.drops) hq ho hs hd, breaks_of_ready (w := ⟨w.env, x'⟩) (es := [p]) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (types_one hp) hd h⟩
  | .project es q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    simp only [Rel.den, Den.project, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      rw [hd, Bool.and_true] at h
      exact .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, breaks_of_ready (w := ⟨w.env, x'⟩) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows ht hd h⟩
  | .unnest e outer q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i hp
    simp only [Rel.den, Den.unnest, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := (s.at 0).under (!outer)) hq ho hs hd)
    | true =>
      rw [hd, Bool.and_true] at h
      exact .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := (s.at 0).under (!outer)) hq ho hs hd, breaks_of_ready (w := ⟨w.env, x'⟩) (es := [e]) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (types_one hp) hd h⟩
  | .distinct q, _, _, _, s, _, ht, ho, hs, h => by
    kid ht with ts hq
    exact q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs h
  | .limit order n q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i hp
    simp only [Rel.den, Den.limit, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      rw [hd, Bool.and_true] at h
      exact .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, breaks_of_ready (w := ⟨w.env, x'⟩) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows hp hd h⟩
  | .union l r, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hl hr
    simp only [Rel.den, Den.union, Bool.and_eq_false_iff] at h
    exact h.imp (l.den_fails_given hw hx' hdb (s := s.at 0) hl ho hs) (r.den_fails_given hw hx' hdb (s := s.at 1) hr ho hs)
  | .join k wl wr on l r, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hl hr
    split at ht; rotate_left; · cases ht
    rename_i hp
    simp only [Rel.den, Den.join] at h
    cases hd : (l.den w db (ch.kid 0) (s.left k) o.full).ok with
    | false => exact .inl (l.den_fails_given hw hx' hdb (s := s.left k) hl ho hs hd)
    | true =>
      cases hd' : (r.den w db (ch.kid 1) (s.right k) o.full).ok with
      | false => exact .inr (.inl (r.den_fails_given hw hx' hdb (s := s.right k) hr ho hs hd'))
      | true =>
        rw [hd, hd', Bool.and_self, Bool.true_and] at h
        obtain ⟨ρ, hρ, h⟩ := any_false h
        refine .inr (.inr ⟨_, _, l.den_runs_near_given hw hx' hdb (s := s.left k) hl ho hs hd, r.den_runs_near_given hw hx' hdb (s := s.right k) hr ho hs hd',
          ⟨_, _, _, ho, fun ρ hρ => ?_, types_one hp.2.2⟩, ρ, hρ, on, .head _, h⟩)
        simp only [Den.pairs, List.mem_flatMap, List.mem_map] at hρ
        obtain ⟨a, ha, b, hb, rfl⟩ := hρ
        have h1 := cellsTyped_full.2 ((l.den_given hw hdb hl _ _ (cellsTyped_full.2 ho)).rows a ha)
        have h2 := cellsTyped_full.2 ((r.den_given hw hdb hr _ _ (cellsTyped_full.2 ho)).rows b hb)
        exact cellsTyped_full.1 (by simpa [Row.full] using h1.append h2)
  | .agg keys aggs q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i hk ha
    obtain ⟨⟨vs, hv⟩, -⟩ := aggTypes?_args ha
    simp only [Rel.den, Den.agg, Den.settle_ok, Den.settle_rows] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      refine .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, ?_⟩
      cases hr : (q.den w db (ch.kid 0) (s.at 0) o.full).ready (exprsOf w.env o.full keys ++ (aggSpec w aggs ch s o.full).args) with
      | false =>
        rw [aggSpec_args, ← exprsOf_append] at hr
        exact .inl (breaks_of_ready (w := ⟨w.env, x'⟩) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (Expr.types?_append hk hv) hd hr)
      | true =>
        simp only [hd, hr, Bool.and_self, Bool.true_and, ↓reduceIte] at h
        rw [aggSpec_args, ← exprsOf_append] at hr
        obtain ⟨x, hx, h⟩ := any_false h
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        obtain ⟨d, hd', h⟩ := any_false h
        simp only [Den.AggSpec.kept, aggSpec, List.map_map] at hd'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd'
        exact .inr ⟨okOn_of_ready hr, g.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hg), a.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha),
          (s.at (1 + a.2)).at g.2, ch.here.order (g.2 * aggs.length + a.2), hs,
          (congrArg EDen.ok (agg_near hx' ‹aggTypes? D _ _ _ = _› ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (okOn_of_ready hr) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha))
            (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hg)) _ _)).trans h⟩
  | .window part order f args q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    split at ht; rotate_left; · cases ht
    rename_i h1 h2 h3
    obtain ⟨us, h3, h4⟩ := Option.bind_eq_some_iff.1 h3
    simp only [Rel.den, Den.window, Den.settle_ok, Den.settle_rows] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      refine .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, ?_⟩
      rw [← exprsOf_append, ← exprsOf_append] at h
      cases hr : (q.den w db (ch.kid 0) (s.at 0) o.full).ready (exprsOf w.env o.full (part ++ order.map (·.1) ++ args)) with
      | false => exact .inl (breaks_of_ready (w := ⟨w.env, x'⟩) ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (Expr.types?_append (Expr.types?_append h1 h2) h3) hd hr)
      | true =>
        simp only [hd, hr, Bool.and_self, Bool.true_and, ↓reduceIte] at h
        obtain ⟨x, hx, h⟩ := any_false h
        obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        refine .inr ⟨okOn_of_ready hr, g.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hg), _, Den.sorted_perm _ _ (ch.here.order (2 * g.2)) _,
          Den.sorted_pairwise (fun a => by simp [rowOf, exprsOf]) _ _, (s.at 1).at g.2, ch.here.order (2 * g.2 + 1), hs, y.2, ?_,
          (congrArg EDen.ok (window_near hx' h3 h4 ho (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows (okOn_of_ready hr) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hg)) (Den.sorted_perm _ _ _ _) _ _ _)).trans h⟩
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hy)).1
  | .apply k n sub q, _, _, ch, s, o, ht, ho, hs, h => by
    kid ht with ts hq
    have hsub : ∃ vs, sub.type? D ts = some vs := by
      split at ht; rotate_left; · cases ht
      split at ht <;> first | exact ⟨_, ‹_›⟩ | cases ht
    obtain ⟨_, hsub⟩ := hsub
    simp only [Rel.den, Den.apply, Den.append, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      rw [hd, Bool.true_and, Bool.and_true] at h
      obtain ⟨x, hx, h⟩ := any_false h
      have hm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)
      have hty := (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ hm
      refine .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, x.1, hm, ?_⟩
      cases hd' : (sub.den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).ok with
      | false => exact .inl (sub.den_fails_given hw hx' hdb (s := (s.at 1).at (x.2 + 1)) hsub hty hs hd')
      | true => exact .inr ⟨_, sub.den_runs_near_given hw hx' hdb (s := (s.at 1).at (x.2 + 1)) hsub hty hs hd', subVal_bad h hd'⟩
  | .call f consts args q, os, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i ts c hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hargs
    simp only [Rel.den, Den.call, Den.append, Den.settle_ok] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      rw [hd, Bool.true_and, Bool.and_true] at h
      obtain ⟨x, hx, h⟩ := any_false h
      have hm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)
      refine .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, ?_⟩
      by_cases ha : ∀ e ∈ args, (e.eval w.env o.full x.1.full).ok = true
      · have ha' : ∀ g ∈ exprsOf w.env o.full args, (g x.1.full).ok = true := fun g hg => by obtain ⟨e, he, rfl⟩ := Flowtract.GoogleSql.Tree.mem_exprsOf hg; exact ha e he
        simp only [Flowtract.GoogleSql.Tree.fullRow_cellsOf ha'] at h
        exact .inr ⟨x.1, hm, fun r hr => by cases List.mem_singleton.1 hr; exact ha, _, ⟨(s.at 1).at x.2, hs, hx'.call hc ⟨hk, by
          rw [hform]; intro r hr; cases List.mem_singleton.1 hr; exact args_typed ho ((q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ hm) hargs ha, fun _ => rfl⟩⟩, h⟩
      · simp only [Classical.not_forall, Bool.not_eq_true] at ha
        obtain ⟨e, he, ha⟩ := ha
        exact .inl ⟨⟨_, _, _, ho, (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows, hargs⟩, x.1, hm, e, he, ha⟩
  | .rowwise f consts is n q, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hn
    simp only [Rel.den, Den.rowwise] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      rw [hd, Bool.true_and] at h
      obtain ⟨x, hx, h⟩ := any_false h
      obtain ⟨e, h⟩ := extErrs_bad h
      have hm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)
      exact .inr ⟨_, q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd, x.1, hm, e, (s.at 1).at x.2, hs, (hx'.call hc ⟨hk, by
        rw [hform]; simpa [Form.input] using Den.argRow_typed ((q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ hm) hn.1, fun _ => rfl⟩).trans h⟩
  | .table f consts q, _, _, ch, s, o, ht, ho, hs, h => by
    simp only [Rel.type?] at ht; split at ht; rotate_left; · cases ht
    rename_i hq hc
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    split at ht; rotate_left; · cases ht
    rename_i hk _ _ _ hform hn
    obtain ⟨e1, -, e3⟩ := Form.whole_spec hform
    simp only [Rel.den, Den.table] at h
    cases hd : (q.den w db (ch.kid 0) (s.at 0) o.full).ok with
    | false => exact .inl (q.den_fails_given hw hx' hdb (s := s.at 0) hq ho hs hd)
    | true =>
      simp only [hd, Bool.true_and, ↓reduceIte] at h
      obtain ⟨e, h⟩ := extErrs_bad h
      exact .inr ⟨_, (q.den_runs_near_given hw hx' hdb (s := s.at 0) hq ho hs hd).perm _ _ _ ((ch.here.order 0).perm _).symm, e, (s.at 1).at 0, hs, (hx'.call hc ⟨hk, by
        rw [e1]; exact hn ▸ fun r hr => (q.den_given hw hdb hq _ _ (cellsTyped_full.2 ho)).rows _ (((ch.here.order 0).perm _).mem_iff.1 hr), by simp [e3]⟩).trans h⟩
  | .recur d b st, _, ts, ch, s, o, ht, ho, hs, h => by
    obtain ⟨hb, hst, -⟩ := Rel.type?_recur ht
    rw [Rel.den] at h
    have typed := (b.den_given hw hdb hb (ch.kid 0) (s.at 0) (cellsTyped_full.2 ho)).rows
    rcases Den.recur_stop h with h | ⟨j, seen, x, hj, hx, h⟩
    · exact .inl (b.den_fails_given hw hx' hdb (s := s.at 0) hb ho hs h)
    · obtain ⟨hl, hT⟩ := hj.2.loopAt (S := fun x y => st.Runs ⟨w.env, x'⟩ ((D.reading db).bind x) node o y) (T := fun t => ∀ r ∈ t, r.Typed ts)
        (fun i t hT ho' => (Rel.runs_alike (w := ⟨w.env, x'⟩)
            (G := (D.set workName ts).reading (db.set workName t)) (G' := (D.reading db).bind t) st rfl (fun n _ => Decls.reading_set n) _ _).1
          (st.den_runs_near_given (D := D.set workName ts) hw hx' (hdb.set hT) (s := (s.at 1).at i) hst ho hs ho'))
        (fun i seen t hT _ r hr => (st.den_given (D := D.set workName ts) hw (hdb.set hT) hst _ _ (cellsTyped_full.2 ho)).rows r (Den.mem_fresh hr))
        fun r hr => typed r (Den.mem_fresh hr)
      refine .inr ⟨_, b.den_runs_near_given hw hx' hdb (s := s.at 0) hb ho hs hj.1, j, seen, x, hl, hx, h.imp (fun h => ⟨h.1, ?_⟩) id⟩
      exact (Rel.fails_alike (w := ⟨w.env, x'⟩) (G := (D.set workName ts).reading (db.set workName x)) (G' := (D.reading db).bind x) st rfl
         (fun n _ => ⟨Decls.reading_set n, fun o => ⟨False.elim, fun a => a.2⟩⟩) o).1
        (st.den_fails_given (D := D.set workName ts) hw hx' (hdb.set hT) (s := (s.at 1).at j) hst ho hs h.2)

theorem Rel.den_fails {D : Decls} {db : Database} (hw : w.Conforms D.contracts) (hx' : Near D w x') (hdb : D.Fits db) (q : Rel) {os ts : List SqlType}
    {ch : Choice} {s : Site} {o : Row} (ht : q.type? D os = some ts) (ho : o.Typed os) (hs : s.node = node) (h : (q.den w db ch s o.full).ok = false) :
    q.Fails ⟨w.env, x'⟩ (D.reading db) (fun _ _ => False) node o := q.den_fails_given hw hx' hdb.given ht ho hs h

/-! ## Expressions that always have a value -/

/-- A column of the row or of the row outside is there. -/
theorem Breaks.columns {o : Row} {es : List Expr} {u : Table} (h : Breaks w o es u) (hc : ∀ e ∈ es, (∃ i, e = .col i) ∨ (∃ i, e = .outer i) ∨ ∃ t v, e = .lit t v) : False := by
  obtain ⟨⟨os, ts, us, ho, hu, ht⟩, ρ, hρ, e, he, h⟩ := h
  have : ∃ t, e.type? os ts = some t := by
    clear h hc hu
    induction es generalizing us with
    | nil => cases he
    | cons a es ih =>
      simp only [Expr.types?] at ht
      split at ht; rotate_left; · cases ht
      rename_i h1 h2
      cases he with
      | head => exact ⟨_, h1⟩
      | tail _ he => exact ih _ h2 he
  obtain ⟨t, ht⟩ := this
  rcases hc e he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨_, _, rfl⟩
  rotate_right
  · simp [Expr.eval, EDen.pure] at h
  all_goals simp only [Expr.type?] at ht
  · have h1 := (List.getElem?_eq_some_iff.1 ht).1
    rw [← (cellsTyped_full.2 (hu ρ hρ)).length] at h1
    simp only [Row.full, List.length_map] at h1
    simp [Expr.eval, cellAt_full (List.getElem?_eq_getElem h1), EDen.pure] at h
  · have h1 := (List.getElem?_eq_some_iff.1 ht).1
    rw [← (cellsTyped_full.2 ho).length] at h1
    simp only [Row.full, List.length_map] at h1
    simp [Expr.eval, cellAt_full (List.getElem?_eq_getElem h1), EDen.pure] at h

/-- The part of the expressions that has failed. -/
theorem Breaks.append {o : Row} {es fs : List Expr} {u : Table} (h : Breaks w o (es ++ fs) u) : Breaks w o es u ∨ Breaks w o fs u := by
  obtain ⟨⟨os, ts, us, ho, hu, ht⟩, ρ, hρ, e, he, h⟩ := h
  have : ∀ {es : List Expr} {us}, Expr.types? os ts (es ++ fs) = some us → (∃ a, Expr.types? os ts es = some a) ∧ ∃ b, Expr.types? os ts fs = some b := by
    intro es
    induction es with
    | nil => exact fun h => ⟨⟨[], rfl⟩, _, h⟩
    | cons a es ih =>
      intro us h
      simp only [List.cons_append, Expr.types?] at h
      split at h; rotate_left; · cases h
      rename_i h1 h2
      obtain ⟨⟨a, h3⟩, h4⟩ := ih h2
      exact ⟨⟨_, by simp only [Expr.types?, h1, h3]; rfl⟩, h4⟩
  obtain ⟨⟨a, h1⟩, b, h2⟩ := this ht
  exact (List.mem_append.1 he).imp (fun he => ⟨⟨os, ts, a, ho, hu, h1⟩, ρ, hρ, e, he, h⟩) fun he => ⟨⟨os, ts, b, ho, hu, h2⟩, ρ, hρ, e, he, h⟩

end Flowtract.GoogleSql.Core
