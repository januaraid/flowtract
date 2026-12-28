import Flowtract.Translate.Checked
import Flowtract.Translate.ViewsApart
import Flowtract.Translate.Rollback
import Flowtract.Translate.Moments
import Flowtract.GoogleSql.Tree.Script.Evolves
import Flowtract.GoogleSql.Tree.Script.LoneQuery

/-!
# Flowtract.Translate.OwnName — the name of a view is made once

CREATE OR REPLACE TABLE does not take the place of a view, and CREATE VIEW does not take the place of a table. A node that is a view, or an operation that makes one, and whose other statements
make a table of the same name fails at every run but the first. What is said here is about the statements as the analyzer answered them (`ReadItem.Makes`), in the order in which they are sent
(`Whole`), with no function that plans, writes or decides.

The proof goes over the nodes: a statement that makes something leaves a command that writes its name, every such command leaves a node or is `CREATE TABLE IF NOT EXISTS` of a table that is known to
be there, and of these scripts one node is left.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## One node, one statement that writes the name -/

section
variable {may : List String} {others : List (String × String)} {target : String}

private theorem version_own {i : Nat} {cs : List Command} (h : Script.version others target target i cs target = target) : ∀ d ∈ cs, target ∉ d.writes := by
  intro d hd hw
  unfold Script.version at h
  have hl : (cs.any fun d => d.writes.contains target) = true := List.any_eq_true.2 ⟨d, hd, by simpa using hw⟩
  simp only [hl, Bool.not_true, ite_true] at h
  have h := congrArg String.toList h
  simp only [Bool.false_eq_true, ite_false] at h
  rw [String.toList_append, String.toList_append, List.append_assoc] at h
  cases List.append_right_eq_self.1 h

private theorem silent_writes {s : Names} {c : Command} (h : c.silent s = true) (hn : s.has.lookup target ≠ some true) : target ∉ c.writes := by
  intro hw
  unfold Command.silent at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [(Command.hollow_writes h).1] at hw; cases hw
  · split at h
    · rename_i m p hc
      have hm : m = target := by cases c <;> cases hc <;> exact (List.mem_singleton.1 hw).symm
      subst hm
      unfold Names.there at h
      split at h
      · rename_i b hb; exact hn (hb.trans (congrArg some (by simpa using h)))
      · split at h <;> cases h
    · cases h

private theorem steps_unwritten : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ms : List String}, Script.steps may others target target i s cs = .ok ([], ms, s') →
    s.has.lookup target ≠ some true → ∀ d ∈ cs, target ∉ d.writes
  | [], _, _, _, _, _, _ => nofun
  | z :: cs, _, s, _, _, h, hn => by
    obtain ⟨_, _, _, _, _, _, _, h1, h2, e⟩ := steps_cons h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    rcases step_silent h1 with ⟨hs, -, rfl⟩ | ⟨-, hne, -⟩
    · exact List.forall_mem_cons.2 ⟨silent_writes hs hn, steps_unwritten h2 (Command.passed_has hn z)⟩
    · exact absurd rfl hne

/-- **Of statements that leave one node, one at most writes the name**: a second one would be a node of its own, or it would leave the table as it is, and then the node would not be the last version. -/
theorem steps_once : ∀ {cs : List Command} {i : Nat} {s s' : Names} {c : Node} {ms : List String}, Script.steps may others target target i s cs = .ok ([c], ms, s') →
    s.has.lookup target ≠ some true → s.cur.lookup target ≠ some target → (c.name = target ∨ s'.cur.lookup target = some target) → cs.countP (fun d => d.writes.contains target) ≤ 1
  | [], _, _, _, _, _, h, _, _, _ => by cases h
  | z :: cs, i, s, s', c, ms, h, hn, hc, hl => by
    simp only [Script.steps, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v h1
    split at h
    · cases h
    rename_i v' h2
    obtain ⟨ns1, m, s1⟩ := v
    obtain ⟨ns2, ms', s2⟩ := v'
    have e := congrArg Prod.fst (Except.ok.inj h)
    have e' := congrArg (fun x => x.2.2) (Except.ok.inj h)
    dsimp only at e e' h1 h2
    subst e'
    rcases step_silent h1 with ⟨hs, rfl, rfl⟩ | ⟨-, hne, hw⟩
    · rw [List.countP_cons_of_neg (by simpa using silent_writes hs hn)]
      cases e
      exact steps_once h2 (Command.passed_has hn z) ((z.passed_same s).1 ▸ hc) hl
    · obtain rfl : ns2 = [] := by
        rcases List.append_eq_singleton_iff.1 e with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hne
        · exact h
      rw [List.append_nil] at e
      subst e
      obtain ⟨hns, -, rfl, -, -, -, -, -, -, hin⟩ := write_spec hw
      by_cases ht : target ∈ z.writes
      · have hv : Script.version others target target i cs target = target := by
          rcases hl with hl | hl
          · have := hin _ (List.mem_map_of_mem ht)
            rw [← hns] at this
            exact (List.mem_singleton.1 this).trans hl
          · rw [(steps_silent h2).1] at hl
            exact Option.some.inj ((lookup_zip_map ht).symm.trans hl)
        have h0 : cs.countP (fun d => d.writes.contains target) = 0 := List.countP_eq_zero.2 fun d hd => by simpa using version_own hv d hd
        have := List.countP_cons (p := fun d : Command => d.writes.contains target) (a := z) (l := cs)
        rw [this, h0]; split <;> omega
      · have hn1 : (s.after z (z.writes.map (Script.version others target target i cs)) (((z.rename s.now).nodes (z.writes.map (Script.version others target target i cs)) (Script.helper others target target i z cs)).1.map (·.name))).has.lookup target ≠ some true := by
          show List.lookup target (z.writes.map (·, true) ++ s.has) ≠ some true
          rw [lookup_true_out ht]; exact hn
        have h0 : cs.countP (fun d => d.writes.contains target) = 0 := List.countP_eq_zero.2 fun d hd => by simpa using steps_unwritten h2 hn1 d hd
        rw [List.countP_cons_of_neg (by simpa using ht), h0]; omega

end

theorem counted_map {α β : Type} {f : α → List String} {g : β → List String} {t : String} : ∀ {l : List α} {l' : List β}, l.map f = l'.map g →
    l.countP (fun d => (f d).contains t) = l'.countP (fun d => (g d).contains t) := by
  intro l l' h
  have key : ∀ {γ : Type} (k : γ → List String) (l : List γ), l.countP (fun d => (k d).contains t) = (l.map k).countP (·.contains t) := fun k l => by
    rw [List.countP_map]; rfl
  rw [key f, key g, h]

theorem kept_writes {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {k : Known} {cs : List Command} :
    ((planOf ws names age outs k cs).map Frame.kept).map Command.writes = cs.map Command.writes := by
  conv => rhs; rw [← planOf_read cs k (ws := ws) (names := names) (age := age) (outs := outs)]
  simp only [List.map_map]
  exact List.map_congr_left fun f _ => Command.lossyAll_writes _

/-- What is written into a list takes no statement out of it. -/
theorem written_count {t : String} : ∀ fs : List Frame, (fs.map Frame.kept).countP (fun d => d.writes.contains t) ≤ (fs.flatMap Frame.written).countP (fun d => d.writes.contains t)
  | [] => Nat.le_refl _
  | f :: fs => by
    have ih := written_count (t := t) fs
    rw [List.map_cons, List.flatMap_cons, Frame.written, List.cons_append, List.countP_cons, List.countP_cons, List.countP_append]
    show _ + (if (Frame.kept f).writes.contains t = true then 1 else 0) ≤ _ + (if (Frame.kept f).writes.contains t = true then 1 else 0)
    omega

/-! ## What a statement leaves -/

/-- CREATE leaves a statement that creates the name in the way that was written. -/
theorem createOf_creates {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) :
    ∃ d ∈ r.1, ∃ mode temp, d.creates = some (c.name, mode, temp) ∧ createMode c.mode = .ok mode := by
  have key : Yields (fun r => ∃ d ∈ r.1, ∃ mode temp, d.creates = some (c.name, mode, temp) ∧ createMode c.mode = .ok mode) (s.createOf c) := by
    obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
    unfold Scope.createOf
    dsimp only [RawTable.mode, RawTable.name]
    refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
    have one : ∀ {l l' : List Command} {d : Command}, d.creates = some (pathName path, mode', temp) →
        ∃ x ∈ l ++ d :: l', ∃ m t, x.creates = some (pathName path, m, t) ∧ createMode mode = .ok m := fun h => ⟨_, List.mem_append_right _ (.head _), _, _, h, hmode⟩
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    refine yields_bind fun _ _ => yields_bind fun _ _ => yields_bind fun written1 _ => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    split
    · exact yields_bind nofun
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
      split
      · exact yields_ite (fun _ => nofun) fun _ => yields_bind fun y _ => yields_bind fun u _ => yields_ok (one (l := []) rfl)
      · nofun
    · refine yields_bind fun y _ => yields_bind fun u _ => ?_
      split
      · exact yields_ok (one (l := []) rfl)
      · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok (one (l := []) rfl)) fun _ => ?_
        exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (one (l := []) rfl)
  exact key r h

/-- CREATE VIEW IF NOT EXISTS is not read. -/
theorem createOf_view_mode {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hv : c.view = true) : c.mode ≠ "CREATE_IF_NOT_EXISTS" := by
  have key : Yields (fun _ => s.viewReasons c = []) (s.createOf c) := by
    unfold Scope.createOf
    dsimp only
    refine yields_bind fun src _ => yields_bind fun temp _ => yields_bind fun mode' hm => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    exact yields_bind fun _ hr => fun _ _ => by have h := (withReasons_ok.1 hr).1; simp only [List.append_eq_nil_iff] at h; exact h.1.1.1.1.1.1
  have h1 := (List.append_eq_nil_iff.1 (key _ h)).2
  intro hm
  simp [hv, hm] at h1

theorem Command.creates_writes {d : Command} {n : String} {m : CreateMode} {p : Bool} (h : d.creates = some (n, m, p)) : n ∈ d.writes ∧ d.kept = none := by
  cases d <;> cases h <;> exact ⟨.head _, rfl⟩

/-- What the text of a statement creates is among its commands, whatever is written beside it: a statement that creates something stands under no condition. -/
theorem item_command {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Proto.Msg} {r : List Command × Scope} {c : RawTable} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (.create c, joined)) (hn : c.name = s.target) :
    ∃ d ∈ r.1, ∃ mode temp, d.creates = some (c.name, mode, temp) ∧ (c.view = true → mode ≠ .keep) := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
  obtain ⟨cs, -, h1⟩ := bind_ok.1 h1
  have e2 : (RawStmt.create c).commands s it.place joined = .ok b := e2
  replace e2 := ((ite_eq_right fun h => Scope.idle_other h hn).trans (ite_eq_right fun h => Scope.opens_other h hn)).symm.trans e2
  obtain ⟨y, h2, rfl⟩ := map_ok.1 e2
  obtain ⟨d, hd, mode, temp, h3, h4⟩ := createOf_creates h2
  have hm : Original.other d ∈ raw := by
    have e := congrArg Prod.fst (Except.ok.inj h1)
    dsimp only at e
    rw [← e]; exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hd))
  have := behind_kept p.behind hm (by simp [Original.gates, (Command.creates_writes h3).2])
  refine ⟨d, List.mem_map.2 ⟨_, this ▸ hm, rfl⟩, mode, temp, h3, fun hv he => ?_⟩
  have h5 := createOf_view_mode h2 hv
  subst he
  unfold createMode at h4
  split at h4
  · cases h4
  · cases h4
  · exact h5 ‹_›
  · cases h4

/-- What is recorded as a view that is there was recorded before, or the statement is the CREATE VIEW of that name. -/
theorem item_view {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) {o : ScopeObject} (ho : o ∈ r.2.objects)
    (hv : o.kind = .view) (ht : o.there = true) :
    o ∈ s.objects ∨ ∃ ddl c joined, it.kind = .statement ddl ∧ it.raw env s m = .ok (.create c, joined) ∧ c.view = true ∧ c.name = o.name := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have ho : o ∈ z.2.objects := (unzoned_beside z.2).1.objects ▸ ho
  have h1 := p.steps
  have made : ∀ {x : ScopeObject} {mode : String}, o ∈ s.make x mode → o ∈ s.objects ∨ o = x := fun {x mode} h => by
    unfold Scope.make at h
    split at h
    · exact .inl h
    · exact (List.mem_cons.1 h).symm
  by_cases hi : ∃ ddl, it.kind = .statement ddl
  · obtain ⟨ddl, hi⟩ := hi
    unfold Script.Item.steps at h1
    simp only [hi] at h1
    obtain ⟨⟨st, joined⟩, hr, h1⟩ := bind_ok.1 h1
    obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
    obtain ⟨cs, e2, -⟩ := told_commands e2
    have e : z.2 = b.2 := by obtain ⟨_, -, h1⟩ := bind_ok.1 h1; exact (congrArg Prod.snd (Except.ok.inj h1)).symm
    have ho : o ∈ (cs, b.2).2.objects := e ▸ ho
    dsimp only at e2
    generalize (cs, b.2) = y at e2 ho
    cases he : Script.effect? (st.coded env s.target) with
    | none => exact .inl (Script.commands_objects e2 he ▸ ho)
    | some x =>
      generalize hst : st.coded env s.target = st' at e2 he
      unfold Script.effect? at he
      split at he
      · rename_i c
        rw [filesOf_ok e2] at ho
        rcases made ho with h | rfl
        · exact .inl h
        · cases hv
      · rename_i c
        rw [modelOf_ok e2] at ho
        rcases made ho with h | rfl
        · exact .inl h
        · cases hv
      · rename_i c
        split at he
        · rename_i hc
          rw [(Script.createOf_made hc e2).2.2] at ho
          rcases made ho with h | rfl
          · exact .inl h
          · exact .inr ⟨ddl, c, joined, hi, coded_create hst ▸ hr, hc, rfl⟩
        · cases he
      · rename_i c
        rw [asideOf_ok e2] at ho
        rcases made ho with h | rfl
        · exact .inl h
        · cases hv
      · rename_i object quiet path mode
        obtain ⟨k, hl, he⟩ := Option.map_eq_some_iff.1 he
        dsimp only [RawStmt.commands] at e2
        rw [hl] at e2
        obtain ⟨hr, -, -⟩ := dropObject_ok e2
        rw [hr] at ho
        rcases List.mem_cons.1 ho with rfl | h
        · cases ht
        · exact .inl h
      · cases he
  · obtain ⟨_, _, _, _, -, ddl, hd⟩ | ⟨h, -⟩ := steps_from h1
    · exact absurd ⟨ddl, hd⟩ hi
    · exact .inl (h.objects ▸ ho)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope Command)

/-! ## All statements of a script, in their order -/

/-- 意味: `zs` が、ジョブの文字列の並びにある文のすべてを、送る順に読んだものであること。引数は、最初のジョブの番号、最初の文の前に見えるもの、ジョブの文字列の並び。 -/
inductive Whole (t : Desk) : Nat → Scope → List String → List ReadItem → Prop
  | nil {j s} : Whole t j s [] []
  | cons {j s text texts r m its cs s' zs zs'} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → InOrder t j 0 s its zs → Whole t (j + 1) s'.nextJob texts zs' → Whole t j s (text :: texts) (zs ++ zs')

theorem Items.whole {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : ∃ zs, InOrder t j k s its zs ∧ cs = zs.flatMap (·.does.1) := by
  induction h with
  | nil => exact ⟨_, .nil, rfl⟩
  | cons h1 h2 h3 _ ih => obtain ⟨zs, hz, e⟩ := ih; exact ⟨_, .cons h1 h2 h3 hz, by rw [List.flatMap_cons, ← e]⟩

theorem Jobs.whole {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : ∃ zs, Whole t j s texts zs ∧ cs = zs.flatMap (·.does.1) := by
  induction h with
  | nil => exact ⟨_, .nil, rfl⟩
  | cons h1 h2 h3 h4 _ ih =>
    obtain ⟨zs, hz, e⟩ := h4.whole
    obtain ⟨zs', hz', e'⟩ := ih
    exact ⟨_, .cons h1 h2 h3 h4 hz hz', by rw [List.flatMap_append, ← e, ← e']⟩

/-- **The list holds every statement of the script, and nothing else.** -/
theorem Whole.mem {t : Desk} {j : Nat} {s : Scope} {texts zs} (h : Whole t j s texts zs) : ∀ z, z ∈ zs ↔ JobIn t j s texts z := by
  induction h with
  | nil => exact fun z => ⟨nofun, nofun⟩
  | cons h1 h2 h3 h4 h5 _ ih =>
    refine fun z => ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact .here h1 h2 h3 ((h5.mem z).1 h)
      · exact .later h1 h2 h3 h4 ((ih z).1 h)
    · cases h with
      | here a b c d =>
        cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
        exact List.mem_append_left _ ((h5.mem z).2 d)
      | later a b c d e =>
        cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
        cases d.unique h4
        exact List.mem_append_right _ ((ih z).2 e)

/-- 意味: 読んだ文 `z` が、名前 `n` のビュー（`view`）かテーブルを作る CREATE の文であること。解析器の答えを読んだものによる。CREATE TABLE には、OR REPLACE、IF NOT EXISTS、LIKE、COPY、CLONE のものも入る。
外部テーブルとモデルを作る文は入らない。 -/
def ReadItem.Makes (env : GoogleSql.Tree.Env) (n : String) (view : Bool) (z : ReadItem) : Prop :=
  ∃ ddl c joined, z.item.kind = .statement ddl ∧ z.item.raw env z.before z.answer = .ok (.create c, joined) ∧ c.view = view ∧ c.name = n

/-- 意味: 文の並び `zs` に、名前 `n` のビューかテーブルを作る CREATE の文が、多くても 1 つであること。 -/
def MadeOnce (env : GoogleSql.Tree.Env) (n : String) (zs : List ReadItem) : Prop :=
  ∀ before z after, zs = before ++ z :: after → (∃ v, z.Makes env n v) → ∀ y ∈ before ++ after, ∀ v, ¬ y.Makes env n v

theorem ReadItem.Makes.command {t : Desk} {j : Nat} {s : Scope} {texts z n v} (hz : JobIn t j s texts z) (hs : s.target = n) (h : z.Makes t.env n v) :
    ∃ d ∈ z.does.1, ∃ mode temp, d.creates = some (n, mode, temp) ∧ (v = true → mode ≠ .keep) := by
  obtain ⟨ddl, c, joined, h1, h2, rfl, rfl⟩ := h
  exact GoogleSql.Tree.item_command hz.does h1 h2 (hs.symm.trans hz.target.symm)

theorem Whole.once {t : Desk} {j : Nat} {s : Scope} {texts zs} {n : String} (h : Whole t j s texts zs) (hs : s.target = n) (hc : (zs.flatMap (·.does.1)).countP (fun d => d.writes.contains n) ≤ 1) :
    MadeOnce t.env n zs := by
  have one : ∀ {z v}, z ∈ zs → z.Makes t.env n v → 1 ≤ z.does.1.countP (fun d => d.writes.contains n) := fun hz hm => by
    obtain ⟨d, hd, _, _, e, -⟩ := hm.command ((h.mem _).1 hz) hs
    exact List.countP_pos_iff.2 ⟨d, hd, by simpa using (GoogleSql.Tree.Command.creates_writes e).1⟩
  rintro before z after rfl ⟨v, hz⟩ y hy v' hy'
  have h1 := one (by simp) hz
  have h2 := one (by rcases List.mem_append.1 hy with h | h <;> simp [h]) hy'
  simp only [List.flatMap_append, List.flatMap_cons, List.countP_append] at hc
  rcases List.mem_append.1 hy with h | h
  all_goals
    obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    simp only [List.flatMap_append, List.flatMap_cons, List.countP_append] at hc
    omega

/-! ## Views that are recorded -/

theorem Items.views {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') :
    ∀ o ∈ s'.objects, o.kind = .view → o.there = true → o ∈ s.objects ∨ ∃ z, ItemIn t j k s its z ∧ z.Makes t.env o.name true := by
  induction h with
  | nil => exact fun _ h _ _ => .inl h
  | cons h1 h2 h3 _ ih =>
    intro o ho hv ht
    rcases ih o ho hv ht with h | ⟨z, hz, hm⟩
    · exact (GoogleSql.Tree.item_view (Desk.reads_ok h3) h hv ht).imp id fun ⟨a, b, c, d, e, f, g⟩ => ⟨_, .here h1 h2 h3, a, b, c, d, e, f, g⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hm⟩

theorem Jobs.views {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') :
    ∀ o ∈ s'.objects, o.kind = .view → o.there = true → o ∈ s.objects ∨ ∃ z, JobIn t j s texts z ∧ z.Makes t.env o.name true := by
  induction h with
  | nil => exact fun _ h _ _ => .inl h
  | cons h1 h2 h3 h4 _ ih =>
    intro o ho hv ht
    rcases ih o ho hv ht with h | ⟨z, hz, hm⟩
    · exact (h4.views o h hv ht).imp id fun ⟨z, hz, hm⟩ => ⟨z, .here h1 h2 h3 hz, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 h4 hz, hm⟩

theorem latest_subset {o : GoogleSql.Tree.ScopeObject} : ∀ {l : List GoogleSql.Tree.ScopeObject}, o ∈ GoogleSql.Tree.latest l → o ∈ l
  | x :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (latest_subset (List.mem_filter.1 h).1)

/-- The view that is there at the end was made by a CREATE VIEW of the script. -/
theorem Jobs.viewed {t : Desk} {n : String} {there : GoogleSql.Tree.Surroundings} {texts cs s} (h : Jobs t 0 (.start n none there) texts cs s) (hp : s.present.map (·.name) = [n]) (hv : s.viewNames ≠ []) :
    ∃ z, JobIn t 0 (.start n none there) texts z ∧ z.Makes t.env n true := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hv
  obtain ⟨o, ho, -⟩ := List.mem_map.1 hx
  obtain ⟨ho, hk⟩ := List.mem_filter.1 ho
  have hn : o.name = n := by have := List.mem_map_of_mem (f := (·.name)) ho; rw [hp] at this; exact List.mem_singleton.1 this
  obtain ⟨h1, ht⟩ := List.mem_filter.1 ho
  have h2 := (List.mem_filter.1 (latest_subset h1)).1
  have hk : o.kind = .view := by cases e : o.kind <;> rw [e] at hk <;> first | rfl | (exact absurd hk (by decide)) | (exact absurd hk (by simp [GoogleSql.Tree.ObjectKind.said]))
  exact hn ▸ (h.views o h2 hk ht).resolve_left nofun

/-! ## The two scripts that leave one query -/

/-- The commands of a view that is sent with other SQL. -/
theorem view_once {n : RawNode} {moved : List String} {tables : List Schema.Table} {texts : List String} {desk : String → Desk} {c : GoogleSql.Tree.Node}
    (h : (tableScript n (startOf n moved tables) texts).Gives desk [c]) :
    ∃ cs s, Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s ∧ cs.countP (fun d => d.writes.contains n.name) ≤ 1 := by
  obtain ⟨st, cs, ms, h1, h2, -⟩ := h
  refine ⟨cs, st, h1, ?_⟩
  obtain ⟨s', h3, h4, h5, h6⟩ := GoogleSql.Tree.nodes_ends h2
  have hcur : (startOf n moved tables).names.cur.lookup n.name ≠ some n.name := fun e => h4 _ (GoogleSql.Tree.pair_of_lookup e) rfl
  have hhas : (startOf n moved tables).names.has.lookup n.name ≠ some true := fun e => h4 _ (startOf_has n moved tables _ (GoogleSql.Tree.pair_of_lookup e)) rfl
  have htypes : (startOf n moved tables).names.types.lookup n.name = none :=
    Option.eq_none_iff_forall_not_mem.2 fun v hv => h4 _ (startOf_types n moved tables _ (GoogleSql.Tree.pair_of_lookup hv)) rfl
  have h7 := GoogleSql.Tree.steps_targets_none h3 hcur htypes h6
  have h8 := GoogleSql.Tree.steps_once h3 hhas hcur (.inr h6)
  unfold Script.commands at h7 h8
  rw [(GoogleSql.Tree.plannedOf_lone h7).1, GoogleSql.Tree.counted_map GoogleSql.Tree.kept_writes] at h8
  unfold Script.all at h8
  simp only [List.countP_append] at h8
  change _ + (cs.countP (fun d => d.writes.contains n.name) + _) ≤ 1 at h8
  omega

/-- The commands of an operation that makes a view. -/
theorem shown_once {n : RawNode} {moved : List String} {declared tables : List Schema.Table} {fading : List String} {cs late : List Command} {c : GoogleSql.Tree.Node} {ms t}
    (h : GoogleSql.Tree.Script.tables [] (startOf n moved tables).names n.name (operationCommands (agesOf declared) n tables fading (cs ++ late)) = .ok ([c], ms, t)) (hc : c.name = n.name) :
    cs.countP (fun d => d.writes.contains n.name) ≤ 1 := by
  unfold GoogleSql.Tree.Script.tables at h
  simp only [bind, Except.bind, GoogleSql.Tree.noScript, GoogleSql.Tree.refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  rename_i h1 _ h3 _
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true] at h1
  have hcur : (startOf n moved tables).names.cur.lookup n.name = none := by simpa using h1.2 (n.name, n.name) (by simp)
  have hhas : (startOf n moved tables).names.has.lookup n.name ≠ some true := fun e => by
    have := List.lookup_eq_none_iff.1 hcur _ (startOf_has n moved tables _ (GoogleSql.Tree.pair_of_lookup e))
    simp at this
  have h8 := GoogleSql.Tree.steps_once h3 hhas (by rw [hcur]; nofun) (.inl hc)
  have h9 := Nat.le_trans (GoogleSql.Tree.written_count _) h8
  unfold operationFrames at h9
  rw [GoogleSql.Tree.counted_map GoogleSql.Tree.kept_writes, List.countP_append] at h9
  omega

/-- Of two commands that write a name, where one at most does, each is the other. -/
theorem same_writer {n : String} {cs : List Command} (h : cs.countP (fun d => d.writes.contains n) ≤ 1) {a b : Command} (ha : a ∈ cs) (hb : b ∈ cs) (h1 : n ∈ a.writes) (h2 : n ∈ b.writes) : a = b := by
  rw [List.countP_eq_length_filter] at h
  have ha : a ∈ cs.filter (fun d => d.writes.contains n) := List.mem_filter.2 ⟨ha, by simpa using h1⟩
  have hb : b ∈ cs.filter (fun d => d.writes.contains n) := List.mem_filter.2 ⟨hb, by simpa using h2⟩
  generalize cs.filter (fun d => d.writes.contains n) = l at *
  match l, h with
  | [], _ => cases ha
  | [x], _ => exact (List.mem_singleton.1 ha).trans (List.mem_singleton.1 hb).symm
  | _ :: _ :: _, h => simp at h

/-- 意味: ノード `n` の、`before` から始まるスクリプト `texts` が、`n` の名前のビューかテーブルを多くても 1 回しか作らず、`n` が操作なら、その名前のテーブルを作らないこと。 -/
def NamedOnce (t : Desk) (n : RawNode) (before : Scope) (texts : List String) : Prop :=
  ∃ zs, Whole t 0 before texts zs ∧ MadeOnce t.env n.name zs ∧ (n.kind = .operation → ∀ z ∈ zs, ¬ z.Makes t.env n.name false)

theorem Origin.namedOnce {snap : Bool} {desk : String → Desk} {declared tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    (ho : Origin snap desk declared tables moved n sql source) (hq : queryOnly n = false) (hp : n.kind.computed = true → plainView n = true) (hk : n.kind.computed = true ∨ n.kind = .operation ∧ ∃ v q, source = .single v q)
    {path : String} {before : Scope} {texts : List String} (hs : Sent desk (aroundTables n tables) n path before texts) : NamedOnce (desk path) n before texts := by
  have notOp : n.kind.computed = true → n.kind ≠ .operation := fun h e => by rw [e] at h; cases h
  -- a script that makes no table that stays between runs has one path
  have only : n.incremental = none → (∀ creation cs s, creationOf n = .ok creation → Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) creation cs s → n.kind = .operation → keepsOwn n cs = false) →
      path = "create" ∧ before = .start n.name none (aroundTables n tables) ∧ creationOf n = .ok texts := fun hi hno => by
    cases hs with
    | create h => exact ⟨rfl, rfl, h⟩
    | update h1 h2 h3 h4 =>
      rcases h4 with ⟨h, -⟩ | ⟨-, h, h', -⟩
      · rw [hi] at h; cases h
      · exact absurd ((hno _ _ _ h1 h2 h).symm.trans h') nofun
    | refresh _ _ _ h => rw [hi] at h; cases h
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | query h => rw [hq] at h; cases h
  | script _ h | only _ h =>
    rcases hk with hk | ⟨hk, -⟩
    · rw [h] at hk; cases hk
    · exact absurd hk ‹n.kind ≠ .operation›
  | update h =>
    rcases hk with hk | ⟨-, _, _, h⟩
    · have := hp hk; simp [plainView, h] at this
    · cases h
  | keeps _ h | operation _ h =>
    rcases hk with hk | ⟨-, _, _, h⟩
    · exact absurd h (notOp hk)
    · cases h
  | view _ h1 h2 h3 =>
    obtain ⟨ts, c, h4, h5, -⟩ := h3
    obtain ⟨rfl, rfl, h6⟩ := only h2 fun _ _ _ _ _ h => absurd h (notOp h1)
    unfold creationOf at h6
    rw [ite_eq_left (by rw [h2, h1]; rfl)] at h6
    cases h4.symm.trans h6
    obtain ⟨cs, s, hj, hc⟩ := view_once h5
    obtain ⟨zs, hw, rfl⟩ := hj.whole
    exact ⟨zs, hw, hw.once rfl hc, fun h => absurd h (notOp h1)⟩
  | @outer ts _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    have h7 : creationOf n = .ok ts := by unfold creationOf; rw [h2, h1]; exact h3
    obtain ⟨rfl, rfl, h6⟩ := only h2 fun creation cs s a b _ => by
      cases h7.symm.trans a
      cases (h4.unique b).1; unfold keepsOwn; simp
    cases h7.symm.trans h6
    obtain ⟨zs, hw, e⟩ := h4.whole
    have none : ∀ z ∈ zs, ∀ v, ¬ z.Makes (desk "create").env n.name v := fun z hz v hm => by
      obtain ⟨d, hd, -⟩ := hm.command ((hw.mem z).1 hz) rfl
      have : d ∈ zs.flatMap (·.does.1) := List.mem_flatMap.2 ⟨z, hz, hd⟩
      rw [← e] at this; cases this
    exact ⟨zs, hw, fun a z b e ⟨v, hz⟩ => absurd hz (none z (by rw [e]; simp) v), fun _ z hz => none z hz _⟩
  | @shown ts cs0 _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hc := shown_once h7 h8
    obtain ⟨z, hz, hv⟩ := h4.viewed h5 h6
    obtain ⟨zs, hw, e⟩ := h4.whole
    have hm := (hw.mem z).2 hz
    have h9 : creationOf n = .ok ts := by unfold creationOf; rw [h2, h1]; exact h3
    obtain ⟨rfl, rfl, h6⟩ := only h2 fun creation cs s a b _ => by
      cases h9.symm.trans a
      cases (h4.unique b).1
      obtain ⟨d, hd, m, p, hd1, hd2⟩ := hv.command hz rfl
      have hd : d ∈ zs.flatMap (·.does.1) := List.mem_flatMap.2 ⟨z, hm, hd⟩
      rw [← e] at hd
      unfold keepsOwn
      cases hf : (List.find? (fun c => (GoogleSql.Tree.Script.outside [] [c]).contains n.name) cs0) with
      | none => simp
      | some x =>
        cases hx : x.creates with
        | none => simp [hx]
        | some y =>
          obtain ⟨n', m', p'⟩ := y
          have ho : n.name ∈ x.outside [] := by
            have := List.find?_some hf
            simpa [GoogleSql.Tree.Script.outside] using this
          have hn : n' = n.name := by
            cases x <;> cases hx <;> (simp only [Command.outside] at ho; split at ho <;> simp_all)
          subst hn
          cases same_writer hc hd (List.mem_of_find?_eq_some hf) (GoogleSql.Tree.Command.creates_writes hd1).1 (GoogleSql.Tree.Command.creates_writes hx).1
          cases hd1.symm.trans hx
          simp [hx, hd2 rfl]
    cases h9.symm.trans h6
    have ho : MadeOnce (desk "create").env n.name zs := hw.once rfl (e ▸ hc)
    refine ⟨zs, hw, ho, fun _ y hy hy' => ?_⟩
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
    have : y ∈ a ++ b := by
      rcases List.mem_append.1 hy with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with rfl | h
        · obtain ⟨_, c1, _, a1, a2, a3, -⟩ := hv
          obtain ⟨_, c2, _, b1, b2, b3, -⟩ := hy'
          cases a2.symm.trans b2
          cases a3.symm.trans b3
        · exact List.mem_append_right _ h
    exact ho a z b rfl ⟨_, hv⟩ y this _ hy'

/-- **The name of a view is made once.** What the statements are is said by the answers of the analyzer to them, in the order in which they are sent.

題名: 渡された変換のビューのノードでも、ビューか外部テーブルを作る操作でも、送る文のうち、その名前のビューかテーブルを作る CREATE の文は、多くても 1 つである。操作では、同じ名前のテーブルを作る文は無い

ビューのノードの問い合わせは、解析器に、同じ名前のテーブルを作る文として渡す。だから、多くても 1 つというのは、開発者の書いた前後の文には無いということである。IF NOT EXISTS と、テンポラリのテーブルを作る文も数える。後の文が消すテーブルも数える。

述べていないこと: 名前の書き方が違うのに、BigQuery では同じものであるもの。モデルを作る文（`step_kinds`）。計算できない文字列の EXECUTE IMMEDIATE や、契約に任せた手続きが作るもの。それらのほかの文が全部であること（`step_reads`、`step_around`）。
問い合わせのほかに何も送らないノード。ビューのノードの名前に、前の実行が残したものの種類（`step_drops` の `kindOf?`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE OR REPLACE VIEW …` を送る操作
* `v`、`q` — 操作の処理が、ただ 1 つの問い合わせであること。ビューを作る操作と、外部テーブルを作る操作がそうである
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列 -/
theorem step_named_once {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → (e.raw.kind.computed = true ∨ e.raw.kind = .operation ∧ ∃ v q, e.source = .single v q) → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          NamedOnce (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) e.raw before texts := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq hk => ⟨(hd.scripted hf he hq).1, fun path before texts hs => ?_⟩⟩
  obtain ⟨k, hk'⟩ := List.getElem?_of_mem he
  obtain ⟨g, x, _, hx, hN⟩ := hd.facts k e hk'
  obtain ⟨-, -, -, snap, -, ho, -⟩ := hd.inTurn hf k e hk'
  exact ho.namedOnce hq (hN.raw ▸ (hf.nodes _ hx).2.2) hk hs

end Flowtract.Translate
