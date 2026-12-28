import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Tree.Script.Copied
import Flowtract.GoogleSql.Tree.Reads

/-!
# Flowtract.GoogleSql.Tree.Script.Instants — a pipeline whose statements find the tables of the outside as they are at that moment

`works_nodes` compares the statements of a pipeline with its nodes over one content of every table of the outside. Others may write such a table
while the pipeline runs. Here every statement finds contents of its own (`Script.EvAt`, `Nodes.EvAt`), and every such run of the statements is one of
the nodes. That is the direction that soundness needs; the other is not proved.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Row)

variable {H : String → Tables} {M : String → Meaning} {its0 its : List (String × Item)} {start s s' : Names} {st : State}

/-! ## The nodes of one statement -/

/-- 意味: `n` の内容が、どの文にも同じであること。 -/
def Steady (H : String → Tables) (its : List (String × Item)) (n : String) : Prop := ∀ k k' m r, seen (H k) m its n r ↔ seen (H k') m its n r

theorem Steady.table {n : String} {rows} (h : its.lookup n = some (.table rows)) : Steady H its n := fun _ _ _ _ => (seen_table h).trans (seen_table h).symm

theorem Steady.push {n v : String} {rows} (h : Steady H its n) : Steady H ((v, .table rows) :: its) n := by
  intro k k' m r
  simp only [seen]
  split
  · exact .rfl
  · exact h k k' m r

/-- 意味: ノード `x` が、テーブルを 1 つそのまま読むだけのもので、読むテーブルの内容が、どの文にも同じであること。 -/
def Node.Copies (H : String → Tables) (its : List (String × Item)) (x : Node) : Prop :=
  ∃ o hd n a is b, x.stmt = ⟨o, .table hd n a is, b⟩ ∧ Steady H its n ∧ ∀ g, x.gate = some g → Steady H its g.flag ∧ ∀ p, g.before = some p → Steady H its p

theorem Node.Copies.push {x : Node} {v : String} {rows} (h : x.Copies H its) : x.Copies H ((v, .table rows) :: its) :=
  let ⟨o, hd, n, a, is, b, h1, h2, h3⟩ := h
  ⟨o, hd, n, a, is, b, h1, h2.push, fun g hg => ⟨(h3 g hg).1.push, fun p hp => ((h3 g hg).2 p hp).push⟩⟩

theorem ev_scan {m : Meaning} {T T' : Tables} {o hd n a is b res} (h : ∀ r, T n r ↔ T' n r) (h1 : Stmt.Ev m T ⟨o, .table hd n a is, b⟩ res) :
    Stmt.Ev m T' ⟨o, .table hd n a is, b⟩ res := by
  have go : ∀ {r}, Scan.Ev m (.mk T []) .empty (.table hd n a is) r → Scan.Ev m (.mk T' []) .empty (.table hd n a is) r := by
    intro r h2
    cases h2 with
    | input h3 => cases h3
    | table h3 h4 h5 => exact .table (x := .mk T' []) ((h _).1 h3) h4 h5
    | tableErr h3 => exact .tableErr (x := .mk T' []) ((h _).1 h3)
  cases h1 with
  | rows h2 h3 h4 => exact .rows (go h2) h3 h4
  | err h2 => exact .err (go h2)

theorem Node.Copies.ran {x : Node} (h : x.Copies H its) {k k' : String} {m : Meaning} {r} (h1 : Ran (H k) m its x.gate x.stmt r) : Ran (H k') m its x.gate x.stmt r := by
  obtain ⟨o, hd, n, a, is, b, e, h2, h3⟩ := h
  rw [e] at h1 ⊢
  cases hg : x.gate with
  | none => rw [hg] at h1; exact let ⟨res, h4, h5⟩ := h1; ⟨res, ev_scan (h2 k k' m) h4, h5⟩
  | some g =>
    rw [hg] at h1
    obtain ⟨hf, hb⟩ := h3 g hg
    obtain ⟨res, h4, h5⟩ := h1
    refine ⟨res, (hf k k' m res).1 h4, ?_⟩
    cases res with
    | error => exact h5
    | ok l =>
      refine h5.imp (fun h6 => ⟨h6.1, let ⟨res, h4, h5⟩ := h6.2; ⟨res, ev_scan (h2 k k' m) h4, h5⟩⟩) fun h6 => ⟨h6.1, ?_⟩
      have h6 := h6.2
      cases hp : g.before with
      | none => rw [hp] at h6; exact h6
      | some p => rw [hp] at h6; exact let ⟨res, h4, h5⟩ := h6; ⟨res, ev_scan (hb p hp k k' m) h4, h5⟩

/-- Nodes that all find the contents of one name, or read nothing that differs. -/
theorem nodes_at {m : String} {ns : List Node} {res} (h : Nodes.Ev (H m) M its ns res) :
    (∀ x ∈ ns, x.isView = false ∧ (H x.name = H m ∨ x.Copies H its)) → Nodes.EvAt H M its ns res := by
  induction h with
  | nil => intro _; exact .nil
  | view => intro hx; exact absurd (hx _ (.head _)).1 (by simp)
  | @table its n q g rest rows res h1 _ ih =>
    intro hx
    refine .table ?_ (ih fun x h => ⟨(hx x (.tail _ h)).1, (hx x (.tail _ h)).2.imp id (·.push)⟩)
    rcases (hx _ (.head _)).2 with h2 | h2
    · exact (show H n = H m from h2) ▸ h1
    · exact h2.ran h1
  | @fail its n q g rest e h1 =>
    intro hx
    refine .fail ?_
    rcases (hx _ (.head _)).2 with h2 | h2
    · exact (show H n = H m from h2) ▸ h1
    · exact h2.ran h1

/-- What a mark begins with `#` is no part of the name of the statement. -/
theorem statementOf_mark {a m : String} (h : m.toList.head? = some '#') : statementOf (a ++ m) = statementOf a := by
  unfold statementOf
  rw [String.toList_append]
  congr 1
  generalize a.toList = l
  generalize m.toList = k at h
  induction l with
  | nil => cases k with
    | nil => rfl
    | cons c k => cases h; rfl
  | cons c l ih => rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons, ih]

theorem Command.rename_sets (σ : String → String) (c : Command) : (c.rename σ).sets = c.sets.map (·.map σ) := by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

/-- The nodes of a statement other than SET are named after it. -/
theorem Command.nodes_named {vers : List String} {h : String} {c : Command} (hc : c.sets = none) :
    ∀ x ∈ (c.nodes vers h).1, x.isView = false ∧ statementOf x.name = statementOf (c.nodes vers h).2 ∧ (c.nodes vers h).2 ∈ (c.nodes vers h).1.map (·.name) := by
  induction c with
  | gated f c ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3⟩ := ih hc y hy
    refine ⟨h1, h2, ?_⟩
    simp only [Command.nodes, List.map_map]
    exact h3
  | dml t d =>
    cases d with
    | merge a on cs =>
      intro x hx
      simp only [Command.nodes, Dml.nodes, Dml.main, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨rfl, (statementOf_mark rfl).trans (statementOf_mark rfl).symm, by simp⟩
      · exact ⟨rfl, rfl, by simp⟩
      · exact ⟨rfl, (statementOf_mark rfl).symm, by simp⟩
    | _ => intro x hx; cases List.mem_singleton.1 hx; exact ⟨rfl, rfl, .head _⟩
  | create | empty | query => intro x hx; cases List.mem_singleton.1 hx; exact ⟨rfl, rfl, .head _⟩
  | drop => intro x hx; cases hx
  | set => cases hc
  | assert q =>
    intro x hx
    simp only [Command.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨rfl, rfl, by simp⟩
    · refine ⟨rfl, ?_, by simp⟩
      simp only [checkNode, checkName]
      split
      · exact statementOf_mark rfl
      · split <;> exact statementOf_mark rfl

/-- No statement becomes a view. -/
theorem Command.nodes_tables {vers : List String} {h : String} (c : Command) : ∀ x ∈ (c.nodes vers h).1, x.isView = false := by
  induction c with
  | gated f c ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ih y hy
  | set ns q =>
    intro x hx
    have several : x ∈ (⟨h, false, q, none⟩ : Node) :: (vers.zip q.output).zipIdx.map (nth h) → x.isView = false := fun hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
    match ns, hx with
    | [], hx => exact several hx
    | [_], hx => cases List.mem_singleton.1 hx; rfl
    | _ :: _ :: _, hx => exact several hx
  | _ => exact fun x hx => (Command.nodes_named rfl x hx).1

theorem steps_tables {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → ∀ x ∈ ns, x.isView = false
  | [], _, _, _, _, _, h => by cases h; nofun
  | c :: cs, i, s, s', ns, ms, h => by
    simp only [Script.steps, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v h1
    split at h
    · cases h
    rename_i v' h2
    cases h
    refine fun x hx => (List.mem_append.1 hx).elim (fun hx => ?_) (steps_tables h2 x)
    have one : ∀ {may s version h c v}, Command.write may s version h c = .ok v → ∀ x ∈ v.1, x.isView = false := by
      intro may s version h c v h1
      unfold Command.write at h1
      simp only [bind, Except.bind, noScript, refuse] at h1
      repeat' split at h1
      all_goals first | (cases h1; done) | skip
      cases h1
      exact Command.nodes_tables _
    unfold Command.step at h1
    repeat' split at h1
    all_goals first | (cases h1; done) | (cases h1; cases hx; done) | exact one h1 x hx

/-- The nodes of a script are tables, no views. -/
theorem Turned.no_view {T : Tables} {names : List String} {ns : List Node} {w : Work} (h : Turned T names ns w) (hw : w.outs?.isSome = true) : ∀ x ∈ ns, x.isView = false := by
  cases h with
  | query => cases hw
  | script h _ => obtain ⟨_, h1, -⟩ := nodes_spec h; exact steps_tables h1
  | tables h _ _ => exact steps_tables (tables_spec h).1

/-- 意味: ノード `ns` のうち、名前が書かれた同じ文のものであるノードは、同じ内容を見つけること。 -/
def OneMoment (H : String → Tables) (ns : List Node) : Prop := ∀ x ∈ ns, ∀ y ∈ ns, statementOf x.name = statementOf y.name → H x.name = H y.name

theorem OneMoment.sub {ns ns' : List Node} (h : OneMoment H ns) (hs : ∀ x ∈ ns', x ∈ ns) : OneMoment H ns' := fun x hx y hy => h x (hs x hx) y (hs y hy)

/-- What the nodes of a SET of several variables read, after its query, is the same whatever the moment is. -/
theorem set_at {ns : List String} {q : Stmt} {vers : List String} {h : String} {f : Node → Node} {res}
    (hf : ∀ x, (f x).name = x.name ∧ (f x).isView = x.isView ∧ (f x).stmt = x.stmt)
    (hg : ∀ x ∈ ((Command.set ns q).nodes vers h).1, ∀ g, (f x).gate = some g → Steady H its g.flag ∧ ∀ p, g.before = some p → Steady H its p)
    (h1 : Nodes.Ev (H ((Command.set ns q).nodes vers h).2) M its (((Command.set ns q).nodes vers h).1.map f) res) :
    Nodes.EvAt H M its (((Command.set ns q).nodes vers h).1.map f) res := by
  by_cases hs : ∃ n, ns = [n]
  · obtain ⟨n, rfl⟩ := hs
    refine nodes_at h1 fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    cases List.mem_singleton.1 hy
    exact ⟨(hf _).2.1, .inl (congrArg H (hf _).1)⟩
  · have e : (Command.set ns q).nodes vers h = (⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h), h) := by
      unfold Command.nodes
      split <;> first | (rename_i e; cases e; exact absurd ⟨_, rfl⟩ hs) | (rename_i e; cases e; rfl) | (rename_i e; cases e; done)
    rw [e] at h1 hg ⊢
    rw [List.map_cons] at h1 ⊢
    obtain ⟨f1, f2, f3⟩ := hf ⟨h, false, q, none⟩
    generalize f ⟨h, false, q, none⟩ = y at h1 f1 f2 f3 ⊢
    cases h1 with
    | view => cases f2
    | @table _ _ s g rest rows res h2 h3 =>
      cases f1
      refine .table h2 (nodes_at h3 fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hg := hg y (.tail _ hy)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨-, k2, k3⟩ := hf (nth h z)
      refine ⟨k2, .inr ⟨_, _, h, _, _, _, k3, .table (rows := rows) (by simp), fun g e => ?_⟩⟩
      exact ⟨(hg g e).1.push, fun p hp => ((hg g e).2 p hp).push⟩
    | fail h2 => cases f1; exact .fail h2

/-- One statement that finds the contents of its own moment. -/
theorem step_at {may : List String} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hs : c.step may s version h = .ok (ns, m, s')) (hk : ∀ k, Keeps (H k) its0 start s st its) (h1 : OneMoment H ns)
    (hv : ∀ ns, c.sets = some ns → ∀ n ∈ ns, Steady H its0 (start.now n)) {res} (hr : Nodes.Ev (H m) M its ns res) : Nodes.EvAt H M its ns res := by
  have write : c.write may s version h = .ok (ns, m, s') → Nodes.EvAt H M its ns res := by
    intro hw
    obtain ⟨rfl, rfl, rfl, w1, w2, ⟨w3, wr, wn⟩, w4, w5, w6, w7⟩ := write_spec hw
    cases hc : c.sets with
    | none =>
      have hc' : (c.rename s.now).sets = none := by rw [Command.rename_sets, hc]; rfl
      refine nodes_at hr fun x hx => ?_
      obtain ⟨a1, a2, a3⟩ := Command.nodes_named hc' x hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 a3
      exact ⟨a1, .inl (e ▸ h1 x hx y hy (a2.trans (congrArg statementOf e.symm)))⟩
    | some ns =>
      cases c with
      | set ns' q =>
        have hid : ∀ l : List Node, l.map id = l := List.map_id
        rw [← hid (Prod.fst _)] at hr ⊢
        refine set_at (f := id) (fun _ => ⟨rfl, rfl, rfl⟩) (fun x hx g e => ?_) hr
        exfalso
        change x ∈ ((Command.set _ _).nodes _ _).1 at hx
        unfold Command.nodes at hx
        split at hx <;> first | (rename_i e'; cases e'; done) | skip
        · cases List.mem_singleton.1 hx; cases e
        · rcases List.mem_cons.1 hx with rfl | hx
          · cases e
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; cases e
      | gated f d =>
        cases d with
        | set ns' q =>
          cases hc
          simp only [Command.fits, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at w1
          simp only [Command.only, Bool.and_eq_true, List.all_eq_true] at w3
          obtain ⟨m, rows, m1, m2⟩ := (hk "").made f w1.1.1.1
          have hflag : Steady H its (s.now f) := by rw [Names.now_cur m1]; exact .table m2
          have hold : ∀ n ∈ ns, (∃ t ∈ (Command.set ns q).kept.getD [], t.name = n) → Steady H its (s.now n) := by
            rintro n hn ⟨t, ht, rfl⟩
            have hr := w3.2 t ht
            simp only [Names.reads, Bool.and_eq_true] at hr
            cases hl : st.lookup t.name with
            | some a =>
              cases a with
              | none => have := (hk "").has _ _ hl; rw [this] at hr; simp at hr
              | some rows =>
                obtain ⟨m, m3, m4⟩ := (hk "").wrote _ _ hl
                rw [Names.now_cur m3]; exact .table m4
            | none =>
              have hr' : s.reads [] t.name = true := by
                simp only [Names.reads, Bool.and_eq_true, Bool.or_eq_true, List.nil_append]
                refine ⟨hr.1, (Bool.or_eq_true_iff.1 hr.2).imp id fun h => ?_⟩
                simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h ⊢
                exact fun h' => h (List.mem_append_right _ h')
              intro k k' m r
              refine ((hk k).same _ hr' m r).symm.trans (.trans ?_ ((hk k').same _ hr' m r))
              simp only [State.tables, hl, before]
              exact hv _ rfl _ hn k k' m r
          refine set_at (f := Node.under (s.now f) _) (fun _ => ⟨rfl, rfl, rfl⟩) (fun x hx g e => ?_) hr
          cases e
          refine ⟨hflag, fun p hp => ?_⟩
          have h5 := (List.of_mem_zip (lookup_in hp)).2
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h5
          rw [Command.rename_kept] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show t ∈ ((Command.set ns q).kept.getD []).map (·.rename s.now) from ht)
          refine hold u.name ?_ ⟨u, hu, rfl⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show u ∈ (ns.zip q.output).map _ from hu)
          exact (List.of_mem_zip hz).1
        | gated => change (Command.gated _ _).sound = true at w2; simp [Command.sound, Command.rename, Command.kept] at w2
        | _ => cases hc
      | _ => cases hc
  have empty : ns = [] → Nodes.EvAt H M its ns res := fun e => by subst e; cases nodes_nil.1 hr; exact .nil
  unfold Command.step at hs
  split at hs
  · split at hs
    · cases hs
    · split at hs
      · cases hs; exact empty rfl
      · cases hs
  all_goals
    split at hs
    · split at hs
      · exact write hs
      · split at hs
        · cases hs; exact empty rfl
        · cases hs
    · exact write hs

theorem nodesAt_append {ns ms : List Node} {res} : ∀ {its its' : List (String × Item)}, Nodes.EvAt H M its ns (.ok its') → Nodes.EvAt H M its' ms res →
    Nodes.EvAt H M its (ns ++ ms) res := by
  intro its its' h h1
  generalize e : (Except.ok its' : Except Err (List (String × Item))) = r at h
  induction h with
  | nil => cases e; exact h1
  | view _ ih => exact .view (ih e)
  | table h2 _ ih => exact .table h2 (ih e)
  | fail => cases e

theorem nodesAt_fail {ns ms : List Node} {e} : ∀ {its : List (String × Item)}, Nodes.EvAt H M its ns (.error e) → Nodes.EvAt H M its (ns ++ ms) (.error e) := by
  intro its h
  generalize e' : (Except.error e : Except Err (List (String × Item))) = r at h
  induction h with
  | nil => cases e'
  | view _ ih => exact .view (ih e')
  | table h2 _ ih => exact .table h2 (ih e')
  | fail h => cases e'; exact .fail h

/-! ## A script -/

/-- 意味: 文の並び `cs` が値を入れるどの変数の名前も、スクリプトの前に、文ごとに違う内容を持たないこと。変数は、外のテーブルではないので、そうである。 -/
def Unshared (H : String → Tables) (its0 : List (String × Item)) (start : Names) (cs : List Command) : Prop :=
  ∀ c ∈ cs, ∀ ns, c.sets = some ns → ∀ n ∈ ns, Steady H its0 (start.now n)

theorem steps_at (hP : ∀ n, Helpers (M n)) {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {st : State}
    {its : List (String × Item)} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → (∀ k, Keeps (H k) its0 start s st its) → OneMoment H ns → Unshared H its0 start cs →
    let Run := Script.EvAt (start.has.lookup ·) st (withMoment (fun m => before (H m) its0 start (M m)) M ms cs)
    (∀ st', Run (st', none) → ∃ its', Nodes.EvAt H M its ns (.ok its') ∧ ∀ k, Keeps (H k) its0 start s' st' its') ∧
    ∀ st' e, Run (st', some e) → ∃ e, Nodes.EvAt H M its ns (.error e)
  | [], i, s, s', st, its, ns, ms, h, hk, _, _ => by
    cases h
    exact ⟨fun st' h1 => by cases h1; exact ⟨its, .nil, hk⟩, fun st' e h1 => by cases h1⟩
  | c :: cs, i, s, s', st, its, ns, ms, h, hk, h1, hq => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h3, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨-, f1, e1⟩ := step_ok hP h2 (hk m1)
    have here := fun {res} => step_at (M := M) (res := res) h2 hk (h1.sub fun _ => List.mem_append_left _) (hq c (.head _))
    have rest := fun {st its} (hk : ∀ k, Keeps (H k) its0 start s1 st its) => steps_at hP h3 hk (h1.sub fun _ => List.mem_append_right _) fun c h => hq c (.tail _ h)
    refine ⟨fun st' h4 => ?_, fun st' e h4 => ?_⟩
    · cases h4 with
      | next h4 h5 =>
        obtain ⟨i1, h6, h7⟩ := f1 _ h4
        obtain ⟨i2, h8, h9⟩ := (rest fun k => h7 _ (hk k)).1 _ h5
        exact ⟨i2, nodesAt_append (here h6) h8, h9⟩
    · cases h4 with
      | next h4 h5 =>
        obtain ⟨i1, h6, h7⟩ := f1 _ h4
        obtain ⟨e2, h8⟩ := (rest fun k => h7 _ (hk k)).2 _ _ h5
        exact ⟨e2, nodesAt_append (here h6) h8⟩
      | stop h4 =>
        obtain ⟨e2, h6⟩ := e1.2 ⟨_, h4⟩
        exact ⟨e2, nodesAt_fail (here h6)⟩

/-- The nodes of a script permit what its statements permit, each with the contents of its own moment. -/
theorem Turned.at (hP : ∀ n, Helpers (M n)) {names : List String} {ns : List Node} {start : Names} {outs : List (String × String)} {cs : List Command} {ms : List String}
    (h : ∀ k, Turned (H k) names ns (.script start outs cs ms)) (hi : ∀ n ∈ names, its.lookup n = none) (h1 : OneMoment H ns) (hq : Unshared H its start cs) :
    let Run := Script.EvAt (start.has.lookup ·) [] (withMoment (fun m => before (H m) its start (M m)) M ms cs)
    (∀ st, Run (st, none) → ∃ its', Nodes.EvAt H M its ns (.ok its') ∧ SameRows outs st its') ∧ ∀ st e, Run (st, some e) → ∃ e, Nodes.EvAt H M its ns (.error e) := by
  have hr : ∀ k, start.Right (H k) its := fun k => by cases h k with | script _ h2 => exact h2 its hi | tables _ _ h2 => exact h2 its hi
  cases h "" with
  | script h2 _ =>
    obtain ⟨s', h3, hk, hfin⟩ := nodes_spec h2
    obtain ⟨f, e⟩ := steps_at hP h3 (fun k => hk (hr k)) h1 hq
    exact ⟨fun st h4 => let ⟨its', h5, h6⟩ := f st h4; ⟨its', h5, hfin (h6 "")⟩, e⟩
  | tables h2 ho _ =>
    obtain ⟨h3, hk, hfin⟩ := tables_spec h2
    obtain ⟨f, e⟩ := steps_at hP h3 (fun k => hk (hr k)) h1 hq
    exact ⟨fun st h4 => let ⟨its', h5, h6⟩ := f st h4; ⟨its', h5, fun o h => hfin (h6 "") o (ho o h)⟩, e⟩

/-! ## A pipeline -/

/-- The same statements do the same on two states that show the same, whatever each of them finds outside (`SameReads.nodes`). -/
theorem nodesAt_same {p : String → Bool} (hw : p Core.workName = true) {ns : List Node} {res} (h1 : Nodes.EvAt H M its ns res) :
    ∀ {its' : List (String × Item)}, (∀ k, SameReads (H k) p its its') → (∀ y ∈ ns, y.only p = true) →
    (∀ i, res = .ok i → ∃ extra, i = extra ++ its ∧ Nodes.EvAt H M its' ns (.ok (extra ++ its')) ∧ (∀ k, SameReads (H k) p i (extra ++ its')) ∧
      extra.map (·.1) = (ns.map (·.name)).reverse) ∧
    (∀ e, res = .error e → Nodes.EvAt H M its' ns (.error e)) := by
  have next : ∀ {its its' : List (String × Item)} {y : Node} {ns : List Node} {i : Item} {res : Except Err (List (String × Item))},
      ((∀ j, res = .ok j → ∃ extra, j = extra ++ ((y.name, i) :: its) ∧ Nodes.EvAt H M ((y.name, i) :: its') ns (.ok (extra ++ ((y.name, i) :: its'))) ∧
        (∀ k, SameReads (H k) p j (extra ++ ((y.name, i) :: its'))) ∧ extra.map (·.1) = (ns.map (·.name)).reverse) ∧
        (∀ e, res = .error e → Nodes.EvAt H M ((y.name, i) :: its') ns (.error e))) →
      (∀ {r}, Nodes.EvAt H M ((y.name, i) :: its') ns r → Nodes.EvAt H M its' (y :: ns) r) →
      (∀ j, res = .ok j → ∃ extra, j = extra ++ its ∧ Nodes.EvAt H M its' (y :: ns) (.ok (extra ++ its')) ∧ (∀ k, SameReads (H k) p j (extra ++ its')) ∧
        extra.map (·.1) = ((y :: ns).map (·.name)).reverse) ∧ (∀ e, res = .error e → Nodes.EvAt H M its' (y :: ns) (.error e)) := by
    intro its its' y ns i res ⟨a, b⟩ back
    refine ⟨fun j e => ?_, fun e he => back (b e he)⟩
    obtain ⟨extra, rfl, h4, h5, h6⟩ := a j e
    exact ⟨extra ++ [(y.name, i)], by simp, by simpa using back h4, by simpa using h5, by simp [h6]⟩
  induction h1 with
  | nil => intro its' h _; exact ⟨fun i e => by cases e; exact ⟨[], rfl, .nil, h, rfl⟩, fun _ e => by cases e⟩
  | @view its n s rest res _ ih =>
    intro its' h hs
    exact next (y := ⟨n, true, s, none⟩) (ih (fun k => (h k).push hw fun s e => by cases e; exact Node.only_scan (hs _ (.head _))) fun y hy => hs y (.tail _ hy)) .view
  | @table its n s g rest rows res h2 _ ih =>
    intro its' h hs
    exact next (y := ⟨n, false, s, g⟩) (ih (fun k => (h k).push hw fun _ e => by cases e) fun y hy => hs y (.tail _ hy)) (.table (((h n).ran hw (hs _ (.head _))).1 h2))
  | @fail its n s g rest e h2 =>
    intro its' h hs
    exact ⟨fun _ e => (by cases e), fun e he => by cases he; exact .fail (((h n).ran hw (hs _ (.head _))).1 h2)⟩

/-- **What one node of a pipeline does, said by whoever describes the run.**

意味: パイプラインの 1 つのノードがすること。
* `query` — 問い合わせの並び。
* `asks` — テーブル `name` を作る、1 つの問い合わせ。`run T r` は、見つけるテーブルの内容が `T` のとき、テーブルに残る行か、エラーとして、`r` が許されること。
* `script` — スクリプト。`start` は、その前に分かっている名前、`outs` は、残るテーブルの、文の中での名前と、後のノードがその内容を読む名前の組。`run S r` は、文の名前ごとの、外の内容が
  `S` のとき、後の状態とエラー `r` が許されること。書かれた文の実行でも、直した文の実行（`Script.EvAt`）でもよい。 -/
inductive Doing where
  | query (ns : List Node)
  | asks (name : String) (run : Tables → Except Err (List (List Value)) → Prop)
  | script (start : Names) (outs : List (String × String)) (run : (String → Tables) → State × Option Err → Prop)

/-- **A run of queries and scripts in which every statement finds the outside as it is at its moment.** `H n` is what the statement `n` finds.

意味: 問い合わせとスクリプトを、順に実行した結果として許されるもの。どの文も、その時点の外のテーブルの内容 `H n` を見つける。 -/
inductive Doings.EvAt (H : String → Tables) (M : String → Meaning) : List (String × Item) → List Doing → Except Err (List (String × Item)) → Prop
  | nil {its : List (String × Item)} : Doings.EvAt H M its [] (.ok its)
  | query {its : List (String × Item)} {ns its' rest res} : Nodes.EvAt H M its ns (.ok its') → Doings.EvAt H M its' rest res → Doings.EvAt H M its (.query ns :: rest) res
  | queryErr {its : List (String × Item)} {ns rest e} : Nodes.EvAt H M its ns (.error e) → Doings.EvAt H M its (.query ns :: rest) (.error e)
  | asks {its : List (String × Item)} {name run rows rest res} : run (seen (H name) (M name) its) (.ok rows) → Doings.EvAt H M ((name, .table rows) :: its) rest res →
      Doings.EvAt H M its (.asks name run :: rest) res
  | asksErr {its : List (String × Item)} {name run rest e} : run (seen (H name) (M name) its) (.error e) → Doings.EvAt H M its (.asks name run :: rest) (.error e)
  | script {its : List (String × Item)} {start : Names} {outs run} {st : State} {new rest res} : run (fun m => before (H m) its start (M m)) (st, none) → Left st outs new →
      Doings.EvAt H M (new ++ its) rest res → Doings.EvAt H M its (.script start outs run :: rest) res
  | scriptErr {its : List (String × Item)} {start : Names} {outs run} {st : State} {e rest} : run (fun m => before (H m) its start (M m)) (st, some e) →
      Doings.EvAt H M its (.script start outs run :: rest) (.error e)

/-- 意味: 問い合わせとスクリプトを順に実行した後の、`target` の行か、エラーとして許されるもの。対象がビューなら、それを読む文の見つける内容 `H target` の上で評価する。 -/
inductive Doings.LeavesAt (H : String → Tables) (M : String → Meaning) (ps : List Doing) (target : String) : Except Err (List (List Value)) → Prop
  | content {its : List (String × Item)} {r} : Doings.EvAt H M [] ps (.ok its) → Content (H target) (M target) its target r → Doings.LeavesAt H M ps target r
  | fail {e} : Doings.EvAt H M [] ps (.error e) → Doings.LeavesAt H M ps target (.error e)

/-- 意味: `w` の文の実行が、`q` のどの実行も含むこと。スクリプトの後に残るどのテーブルも、同じ行を持つ。 -/
def Doing.Within (M : String → Meaning) : Doing → Work → Prop
  | .query ns, .query ns' => ns = ns'
  | .asks name run, .query ns => ∃ s, ns = [⟨name, false, s, none⟩] ∧ ∀ T r, run T r → Written T (M name) [] s r
  | .script start outs run, .script start' outs' cs ms => start = start' ∧ outs = outs' ∧ ∀ S r, run S r →
      ∃ st, Script.EvAt (start.has.lookup ·) [] (withMoment S M ms cs) (st, r.2) ∧ ∀ o ∈ outs, st.lookup o.1 = r.1.lookup o.1
  | _, _ => False

/-- 意味: スクリプトの文が値を入れる変数の、スクリプトの前の内容を読む名前。 -/
def Work.variables : Work → List String
  | .query _ => []
  | .script start _ cs _ => (cs.flatMap fun c => c.sets.getD []).map start.now

/-- The names under which a script that was translated reads its variables are names of variables. -/
theorem Turned.variables {T : Tables} {names : List String} {ns : List Node} {w : Work} (h : Turned T names ns w) : ∀ n ∈ w.variables, ofVariable n = true := by
  have key : ∀ {start : Names} {cs : List Command}, Script.variablesApart start cs = true → ∀ n ∈ (cs.flatMap fun c => c.sets.getD []).map start.now, ofVariable n = true := by
    intro start cs h n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hm
    exact List.all_eq_true.1 (List.all_eq_true.1 h c hc) m hm
  cases h with
  | query => nofun
  | script h _ =>
    unfold Script.nodes at h
    simp only [bind, Except.bind, noScript, refuse] at h
    split at h
    · cases h
    · rename_i h1; exact key (by simpa using h1)
  | tables h _ _ =>
    unfold Script.tables at h
    simp only [bind, Except.bind, noScript, refuse] at h
    split at h
    · cases h
    · rename_i h1; exact key (by simpa using h1)

theorem Left.of_same {st st' : State} : ∀ {outs : List (String × String)} {new : List (String × Item)}, (∀ o ∈ outs, st'.lookup o.1 = st.lookup o.1) → Left st outs new → Left st' outs new
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ⟨⟨rows, h1, h2⟩, h3⟩ => ⟨⟨rows, h1, (h _ (.head _)).trans h2⟩, Left.of_same (fun o ho => h o (.tail _ ho)) h3⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem Steady.outside {n : String} (h : n ∉ its.map (·.1)) (h1 : ∀ k k' r, H k n r ↔ H k' n r) : Steady H its n := by
  intro k k' m r
  have a := fun k => (seen_append_none (T := H k) (its := []) (m := m) h).1 r
  simp only [List.append_nil] at a
  exact (a k).trans ((h1 k k' r).trans (a k').symm)

variable {hidden : String → Bool}

theorem doings_nodes_from (hP : ∀ n, Helpers (M n)) (hw : hidden Core.workName = false) {ps : List Doing} {its' : List (String × Item)} {res}
    (h : Doings.EvAt H M its' ps res) : ∀ {xs : List NodeWork} {its : List (String × Item)}, Core.Each (fun p x => p.Within M x.work) ps xs →
    (∀ x ∈ xs, ∀ k, x.Apart (H k) hidden) → (∀ x ∈ xs, x.work.outs?.isSome = true → OneMoment H x.nodes) → (∀ x ∈ xs, ∀ n ∈ x.work.variables, ∀ k k' r, H k n r ↔ H k' n r) →
    (xs.flatMap (·.names)).Nodup → (∀ x ∈ xs, ∀ n ∈ x.beside ++ x.work.variables, n ∉ xs.flatMap (·.names) ∧ n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) →
    (∀ n ∈ xs.flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) → (∀ k, SameReads (H k) (!hidden ·) its its') →
    (∀ i', res = .ok i' → ∃ i, Nodes.EvAt H M its (xs.flatMap (·.nodes)) (.ok i) ∧ ∀ k, SameReads (H k) (!hidden ·) i i') ∧
    (∀ e, res = .error e → ∃ e, Nodes.EvAt H M its (xs.flatMap (·.nodes)) (.error e)) := by
  -- what the step has to give for the rest
  have rest : ∀ {names beside ns w xs} {its its' i1 i1' : List (String × Item)},
      (((⟨names, beside, ns, w⟩ : NodeWork) :: xs).flatMap (·.names)).Nodup →
      (∀ x ∈ (⟨names, beside, ns, w⟩ : NodeWork) :: xs, ∀ n ∈ x.beside ++ x.work.variables, n ∉ ((⟨names, beside, ns, w⟩ : NodeWork) :: xs).flatMap (·.names) ∧ n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) →
      (∀ n ∈ ((⟨names, beside, ns, w⟩ : NodeWork) :: xs).flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) →
      (∃ e, i1 = e ++ its ∧ ∀ n ∈ e.map (·.1), n ∈ names) → (∃ e, i1' = e ++ its' ∧ ∀ n ∈ e.map (·.1), n ∈ names) →
      (xs.flatMap (·.names)).Nodup ∧ (∀ x ∈ xs, ∀ n ∈ x.beside ++ x.work.variables, n ∉ xs.flatMap (·.names) ∧ n ∉ i1.map (·.1) ∧ n ∉ i1'.map (·.1)) ∧
      ∀ n ∈ xs.flatMap (·.names), n ∉ i1.map (·.1) ∧ n ∉ i1'.map (·.1) := by
    rintro names beside ns w xs its its' _ _ hn hb hf ⟨e, rfl, h1⟩ ⟨e', rfl, h2⟩
    rw [List.flatMap_cons] at hn
    obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
    refine ⟨hn2, fun y hy n h => ?_, fun n h => ?_⟩
    · obtain ⟨h5, h3, h4⟩ := hb y (.tail _ hy) n h
      rw [List.flatMap_cons, List.mem_append, not_or] at h5
      rw [List.map_append, List.map_append, List.mem_append, List.mem_append]
      exact ⟨h5.2, fun h6 => h6.elim (fun h6 => h5.1 (h1 n h6)) h3, fun h6 => h6.elim (fun h6 => h5.1 (h2 n h6)) h4⟩
    · obtain ⟨h3, h4⟩ := hf n (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
      rw [List.map_append, List.map_append, List.mem_append, List.mem_append]
      exact ⟨fun h5 => h5.elim (fun h5 => hn3 n (h1 n h5) n h rfl) h3, fun h5 => h5.elim (fun h5 => hn3 n (h2 n h5) n h rfl) h4⟩
  -- the nodes of one step, run on the state of the statements, run on their own as well
  have back : ∀ {names beside ns w xs} {its its' : List (String × Item)}, (∀ k, (⟨names, beside, ns, w⟩ : NodeWork).Apart (H k) hidden) →
      (∀ n ∈ ((⟨names, beside, ns, w⟩ : NodeWork) :: xs).flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) → (∀ k, SameReads (H k) (!hidden ·) its its') → ∀ {res},
      Nodes.EvAt H M its' ns res → (∀ i, res = .ok i → ∃ e, i = e ++ its' ∧ Nodes.EvAt H M its ns (.ok (e ++ its)) ∧
        (∀ k, SameReads (H k) (fun n => !hidden n || names.contains n) (e ++ its) (e ++ its')) ∧ e.map (·.1) = (ns.map (·.name)).reverse ∧ ∀ n ∈ e.map (·.1), n ∈ names) ∧
        ∀ e, res = .error e → Nodes.EvAt H M its ns (.error e) := by
    intro names beside ns w xs its its' hX hf ha res h
    have hq : ∀ k, SameReads (H k) (fun n => !hidden n || names.contains n) its its' := fun k => (ha k).fresh fun n h => by
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact .inl h
      · exact .inr (hf n (by rw [List.flatMap_cons]; exact List.mem_append_left _ (by simpa using h)))
    obtain ⟨a, b⟩ := nodesAt_same (p := fun n => !hidden n || names.contains n) (by rw [hw]; rfl) h (fun k => (hq k).symm) (hX "").reads
    refine ⟨fun i e => ?_, b⟩
    obtain ⟨x, rfl, h1, h2, h3⟩ := a i e
    refine ⟨x, rfl, h1, fun k => (h2 k).symm, h3, fun n hm => ?_⟩
    rw [h3, List.mem_reverse] at hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    exact (hX "").made y hy
  have weaken : ∀ {names : List String} {a b : List (String × Item)}, (∀ k, SameReads (H k) (fun n => !hidden n || names.contains n) a b) → ∀ k, SameReads (H k) (!hidden ·) a b :=
    fun h k n hm => h k n (by simp only [hm, Bool.true_or])
  -- queries, however their run is described
  have asked : ∀ {its' i1 : List (String × Item)} {ns : List Node} {rest : List Doing} {res : Except Err (List (String × Item))}, Nodes.EvAt H M its' ns (.ok i1) → (∀ {xs : List NodeWork} {its : List (String × Item)}, Core.Each (fun p x => p.Within M x.work) rest xs →
      (∀ x ∈ xs, ∀ k, x.Apart (H k) hidden) → (∀ x ∈ xs, x.work.outs?.isSome = true → OneMoment H x.nodes) → (∀ x ∈ xs, ∀ n ∈ x.work.variables, ∀ k k' r, H k n r ↔ H k' n r) →
      (xs.flatMap (·.names)).Nodup → (∀ x ∈ xs, ∀ n ∈ x.beside ++ x.work.variables, n ∉ xs.flatMap (·.names) ∧ n ∉ its.map (·.1) ∧ n ∉ i1.map (·.1)) →
      (∀ n ∈ xs.flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ i1.map (·.1)) → (∀ k, SameReads (H k) (!hidden ·) its i1) →
      (∀ i', res = .ok i' → ∃ i, Nodes.EvAt H M its (xs.flatMap (·.nodes)) (.ok i) ∧ ∀ k, SameReads (H k) (!hidden ·) i i') ∧
      (∀ e, res = .error e → ∃ e, Nodes.EvAt H M its (xs.flatMap (·.nodes)) (.error e))) →
      ∀ {xs : List NodeWork} {names beside : List String} {ns0 : List Node} {its : List (String × Item)}, Core.Each (fun p x => p.Within M x.work) rest xs →
      let ys := (⟨names, beside, ns0, .query ns⟩ : NodeWork) :: xs
      (∀ x ∈ ys, ∀ k, x.Apart (H k) hidden) → (∀ x ∈ ys, x.work.outs?.isSome = true → OneMoment H x.nodes) → (∀ x ∈ ys, ∀ n ∈ x.work.variables, ∀ k k' r, H k n r ↔ H k' n r) →
      (ys.flatMap (·.names)).Nodup → (∀ x ∈ ys, ∀ n ∈ x.beside ++ x.work.variables, n ∉ ys.flatMap (·.names) ∧ n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) →
      (∀ n ∈ ys.flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) → (∀ k, SameReads (H k) (!hidden ·) its its') →
      (∀ i', res = .ok i' → ∃ i, Nodes.EvAt H M its (ys.flatMap (·.nodes)) (.ok i) ∧ ∀ k, SameReads (H k) (!hidden ·) i i') ∧
      (∀ e, res = .error e → ∃ e, Nodes.EvAt H M its (ys.flatMap (·.nodes)) (.error e)) := by
    intro its' i1 ns rest0 res h2 ih xs names beside ns0 its he ys hx h1 hv hn hb hf ha
    have hT : Turned (H "") (names ++ beside) ns0 (.query _) := (hx _ (.head _) "").turned
    cases hT
    obtain ⟨e, rfl, h3, h4, h5, h6⟩ := (back (hx _ (.head _)) hf ha h2).1 _ rfl
    obtain ⟨r1, r2, r3⟩ := rest hn hb hf ⟨e, rfl, h6⟩ ⟨e, rfl, h6⟩
    obtain ⟨a, b⟩ := ih he (fun y hy => hx y (.tail _ hy)) (fun y hy => h1 y (.tail _ hy)) (fun y hy => hv y (.tail _ hy)) r1 r2 r3 (weaken h4)
    rw [List.flatMap_cons]
    exact ⟨fun i' e => let ⟨i, h7, h8⟩ := a i' e; ⟨i, nodesAt_append h3 h7, h8⟩, fun e he => let ⟨e, h7⟩ := b e he; ⟨e, nodesAt_append h3 h7⟩⟩
  have askedErr : ∀ {its' : List (String × Item)} {ns : List Node} {e : Err}, Nodes.EvAt H M its' ns (.error e) → ∀ {xs : List NodeWork} {names beside : List String} {ns0 : List Node} {its : List (String × Item)},
      let ys := (⟨names, beside, ns0, .query ns⟩ : NodeWork) :: xs
      (∀ x ∈ ys, ∀ k, x.Apart (H k) hidden) → (∀ n ∈ ys.flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) → (∀ k, SameReads (H k) (!hidden ·) its its') →
      ∃ e, Nodes.EvAt H M its (ys.flatMap (·.nodes)) (.error e) := by
    intro its' ns e h2 xs names beside ns0 its ys hx hf ha
    have hT : Turned (H "") (names ++ beside) ns0 (.query _) := (hx _ (.head _) "").turned
    cases hT
    rw [List.flatMap_cons]
    exact ⟨_, nodesAt_fail ((back (hx _ (.head _)) hf ha h2).2 _ rfl)⟩
  -- the statement of a run said by its rows, on the tables it finds
  have ran : ∀ {its : List (String × Item)} {name : String} {s : Stmt} {r : Except Err (List (List Value))}, Written (seen (H name) (M name) its) (M name) [] s r → Ran (H name) (M name) its none s r := fun h => h
  induction h with
  | nil =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact ⟨fun i' e => by cases e; exact ⟨its, .nil, ha⟩, fun _ e => by cases e⟩
    | cons => exact he.elim
  | query h2 _ ih =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | script => exact he.1.elim
      | query ns' => obtain rfl := he.1; exact asked h2 ih he.2 hx h1 hv hn hb hf ha
  | queryErr h2 =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | script => exact he.1.elim
      | query ns' => obtain rfl := he.1; exact ⟨fun _ e => (by cases e), fun _ _ => askedErr h2 hx hf ha⟩
  | asks h2 _ ih =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | script => exact he.1.elim
      | query ns' => obtain ⟨⟨s, rfl, h3⟩, he⟩ := he; exact asked (.table (ran (h3 _ _ h2)) .nil) ih he hx h1 hv hn hb hf ha
  | asksErr h2 =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | script => exact he.1.elim
      | query ns' => obtain ⟨⟨s, rfl, h3⟩, he⟩ := he; exact ⟨fun _ e => (by cases e), fun _ _ => askedErr (.fail (ran (h3 _ _ h2))) hx hf ha⟩
  | @script its' start outs run st new _ _ h2 hl _ ih =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | query => exact he.1.elim
      | script start' outs' cs ms =>
        obtain ⟨⟨rfl, rfl, hR⟩, he⟩ := he
        have hX := hx _ (.head _)
        obtain ⟨st1, h3, h4⟩ := hR _ _ h2
        have hl1 : Left st1 outs new := hl.of_same h4
        obtain ⟨i1, h5, h6⟩ := (Turned.at (its := its') hP (fun k => (hX k).turned) (fun n hn => List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun e =>
            ((List.mem_append.1 hn).elim (fun h => (hf n (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)).2)
              (fun h => (hb _ (.head _) n (List.mem_append_left _ h)).2.2)) (by rw [show n = p.1 from e]; exact List.mem_map_of_mem hp))
          (h1 _ (.head _) rfl) (fun c hc ns e n hn => by
            have hm : start.now n ∈ (Work.script start outs cs ms).variables := List.mem_map_of_mem (List.mem_flatMap.2 ⟨c, hc, by rw [e]; exact hn⟩)
            exact Steady.outside (hb _ (.head _) _ (List.mem_append_right _ hm)).2.2 (hv _ (.head _) _ hm))).1 _ h3
        obtain ⟨e, rfl, h7, h8, h9, h10⟩ := (back hX hf ha h5).1 _ rfl
        -- after the script only what it leaves counts
        have after : ∀ k, SameReads (H k) (!hidden ·) (e ++ its) (new ++ its') := by
          intro k n hm
          by_cases h4 : n ∈ outs.map (·.2)
          · obtain ⟨rows, k1, k2⟩ := hl1.lookup (its' := its') h6 h4
            have h5 := weaken h8 k n hm
            refine ⟨fun M r => (h5.1 M r).trans ?_, fun M r => (h5.2 M r).trans ?_⟩
            · rw [seen_table k2, seen_table k1]
            · rw [content_lookup k2, content_lookup k1]
          · have h5 : n ∉ e.map (·.1) := fun h5 => by
              rw [h9, List.mem_reverse] at h5
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h5
              have := (hX k).inside _ rfl y hy h4
              simp only [this, Bool.not_true, Bool.false_eq_true] at hm
            have h6 : n ∉ new.map (·.1) := by rw [hl.names]; exact h4
            have a := fun M => seen_append_none (T := H k) (its := its) (m := M) h5
            have b := fun M => seen_append_none (T := H k) (its := its') (m := M) h6
            exact ⟨fun M r => ((a M).1 r).trans (((ha k n hm).1 M r).trans ((b M).1 r).symm), fun M r => ((a M).2 r).trans (((ha k n hm).2 M r).trans ((b M).2 r).symm)⟩
        obtain ⟨r1, r2, r3⟩ := rest hn hb hf ⟨e, rfl, h10⟩ ⟨new, rfl, fun n h => (hX "").outs _ rfl n (by rw [← hl.names]; exact h)⟩
        obtain ⟨a, b⟩ := ih he (fun y hy => hx y (.tail _ hy)) (fun y hy => h1 y (.tail _ hy)) (fun y hy => hv y (.tail _ hy)) r1 r2 r3 after
        rw [List.flatMap_cons]
        exact ⟨fun i' e => let ⟨i, h11, h12⟩ := a i' e; ⟨i, nodesAt_append h7 h11, h12⟩, fun e he => let ⟨e, h11⟩ := b e he; ⟨e, nodesAt_append h7 h11⟩⟩
  | @scriptErr its' start outs run st e _ h2 =>
    intro xs its he hx h1 hv hn hb hf ha
    cases xs with
    | nil => exact he.elim
    | cons x xs =>
      obtain ⟨names, beside, ns, w⟩ := x
      cases w with
      | query => exact he.1.elim
      | script start' outs' cs ms =>
        obtain ⟨⟨rfl, rfl, hR⟩, he⟩ := he
        have hX := hx _ (.head _)
        obtain ⟨st1, h3, h4⟩ := hR _ _ h2
        obtain ⟨e2, h5⟩ := (Turned.at (its := its') hP (fun k => (hX k).turned) (fun n hn => List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun e =>
            ((List.mem_append.1 hn).elim (fun h => (hf n (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)).2)
              (fun h => (hb _ (.head _) n (List.mem_append_left _ h)).2.2)) (by rw [show n = p.1 from e]; exact List.mem_map_of_mem hp))
          (h1 _ (.head _) rfl) (fun c hc ns e n hn => by
            have hm : start.now n ∈ (Work.script start outs cs ms).variables := List.mem_map_of_mem (List.mem_flatMap.2 ⟨c, hc, by rw [e]; exact hn⟩)
            exact Steady.outside (hb _ (.head _) _ (List.mem_append_right _ hm)).2.2 (hv _ (.head _) _ hm))).2 _ _ h3
        rw [List.flatMap_cons]
        exact ⟨fun _ e => (by cases e), fun _ _ => ⟨_, nodesAt_fail ((back hX hf ha h5).2 _ rfl)⟩⟩

/-- **What the statements permit while the outside changes, the nodes permit.** The other direction is not claimed.

題名: 文ごとに、その時点の外のテーブルの内容を見つける、問い合わせとスクリプトの実行に許される結果は、直したノードにも許される

どのエラーが起きるかは、比べない。

変数:
* `H` — 文の名前ごとの、その見つける外のテーブルの内容
* `M` — 名前ごとの、関数の意味
* `hidden` — スクリプトの途中の名前
* `ps` — ノードごとの、すること
* `xs` — ノードごとの、送る文と、それを直したノード
* `target` — 対象の名前 -/
theorem doings_nodes (hP : ∀ n, Helpers (M n)) {ps : List Doing} {xs : List NodeWork} (he : Core.Each (fun p x => p.Within M x.work) ps xs)
    (hx : ∀ x ∈ xs, ∀ k, x.Apart (H k) hidden) (h1 : ∀ x ∈ xs, x.work.outs?.isSome = true → OneMoment H x.nodes)
    (hv : ∀ x ∈ xs, ∀ n ∈ x.work.variables, n ∉ xs.flatMap (·.names) ∧ ∀ k k' r, H k n r ↔ H k' n r) (hn : (xs.flatMap (·.names)).Nodup)
    (hb : ∀ x ∈ xs, ∀ n ∈ x.beside, n ∉ xs.flatMap (·.names)) {target : String} (ht : hidden target = false) (hw : hidden Core.workName = false) :
    (∀ rows, Doings.LeavesAt H M ps target (.ok rows) → Pipeline.EvAt H M (xs.flatMap (·.nodes)) target (.ok rows)) ∧
    ∀ e, Doings.LeavesAt H M ps target (.error e) → ∃ e, Pipeline.EvAt H M (xs.flatMap (·.nodes)) target (.error e) := by
  have go := fun {res} (h : Doings.EvAt H M [] ps res) => doings_nodes_from hP hw h (its := []) he hx h1 (fun x h n hm => (hv x h n hm).2) hn
    (fun x h n hm => ⟨(List.mem_append.1 hm).elim (hb x h n) fun hm => (hv x h n hm).1, nofun, nofun⟩) (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ _ => ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩)
  have ht : (!hidden target) = true := by rw [ht]; rfl
  refine ⟨fun rows h => ?_, fun e h => ?_⟩
  · cases h with
    | content h1 h2 => exact let ⟨_, h3, h4⟩ := (go h1).1 _ rfl; .content h3 (((h4 target target ht).2 _ _).2 h2)
  · cases h with
    | content h1 h2 => exact let ⟨_, h3, h4⟩ := (go h1).1 _ rfl; ⟨e, .content h3 (((h4 target target ht).2 _ _).2 h2)⟩
    | fail h1 => exact let ⟨e, h3⟩ := (go h1).2 _ rfl; ⟨e, .fail h3⟩

end Flowtract.GoogleSql.Tree
