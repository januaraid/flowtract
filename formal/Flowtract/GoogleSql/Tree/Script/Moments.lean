import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Tree.Script.Copied
import Flowtract.GoogleSql.Tree.Reads

/-!
# Flowtract.GoogleSql.Tree.Script.Moments — a pipeline whose statements find the tables of the outside as they are at that moment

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

/-- 意味: 文が値を入れる変数の名前。SET でなければ「なし」。 -/
def Command.sets : Command → Option (List String)
  | .set ns _ => some ns
  | .gated _ c => c.sets
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query .. => none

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

end Flowtract.GoogleSql.Tree
