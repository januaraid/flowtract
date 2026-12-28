import Flowtract.GoogleSql.Tree.Script.Carried
import Flowtract.Translate.Added
import Flowtract.Translate.Meanwhile

/-!
# Flowtract.Translate.Carrying — the list of a node carries the statements that were read, also where rows can expire

`Carrying` is what the theorems about branches need of the list that is verified. It holds of every script that works on no copy of a table: with checks of keys only (`GoogleSql.Tree.Asserted`), and with the statements for the
rows that an expiration can take away, by the checks `Script.placed` and `operationPlaced` that `step` makes.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Command Conveys Fading Fullness Names Scope ScopeTable Target WearPlan)

/-- 意味: 検証の対象にした文の並び `all` が、読んだ文 `cs` のどの実行をも含むこと（`GoogleSql.Tree.Conveys`）。`tables` は依存先のテーブル、`before` は最初の文の前に見えるもの、`start` は、そのとき分かっているとするもの、`names` は、`all` の文のそれぞれの名前。
テーブルの内容についての仮定は、`tables` のうち期限で行が消えるもののいくつか `outs` の行の形と、`before` に見えるテーブルのいくつか `there` が、在って、どの時点にも同じであることだけである。 -/
def Carrying (tables : List Schema.Table) (before : Scope) (start : Names) (cs all : List Command) (names : List String) : Prop :=
  ∃ (outs : List Fading) (there : String → Option Target), (∀ f ∈ outs, f ∈ expiring tables) ∧
    (∀ n u, there n = some u → ∃ x, before.table? n = some x ∧ u.types = x.cols.filterMap (·.2.sql?)) ∧ ∃ (L : String → Prop) (is : List Nat), Conveys start cs all names L (Fullness outs there) is

section
variable {tables : List Schema.Table} {before : Scope} {start : Names} {cs all : List Command} {names : List String}

/-- With checks of keys only. -/
theorem Carrying.asserted {k : Nat} (h : GoogleSql.Tree.Asserted k cs all) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns}
    (hs : GoogleSql.Tree.Script.steps may others target final 0 start all = .ok (ns, names, s')) : Carrying tables before start cs all names := by
  obtain ⟨is, h1⟩ := h.conveys (GoogleSql.Tree.steps_names hs) hs
  exact ⟨[], fun _ => none, nofun, nofun, fun _ => False, is, h1.rises, h1.inside, h1.each, h1.keeps, fun D W S hD _ => h1.runs D W S hD trivial, h1.alone⟩
end

theorem fresh_target {n : String} {cs : List (String × GoogleSql.Tree.Ty)} : Target.types ⟨n, GoogleSql.Tree.fresh 1 (cs.map fun c => GoogleSql.Tree.Build.new 0 c.1 c.2), []⟩ = cs.filterMap (·.2.sql?) := by
  show List.filterMap (fun c : GoogleSql.Tree.Col => c.type.sql?) (GoogleSql.Tree.fresh 1 _) = _
  rw [GoogleSql.Tree.fresh_types, List.filterMap_map]; rfl

theorem seen_first {n : String} {own : ScopeTable} {around : GoogleSql.Tree.Surroundings} : (Scope.start n (some own) around).table? n = some { own with name := n, made := false } := by
  simp [Scope.table?, Scope.start]

/-- **Every script that works on no copy.** -/
theorem Script.carrying {w : Script} {t : Desk} {s : Scope} {cs : List Command} {ns ms} (hl : w.loose t (w.all s cs) = [])
    (h1 : GoogleSql.Tree.Calls w.before.target w.there) (hw : ∀ x, w.there = some x → ∃ y, w.before.table? w.before.target = some y ∧ x.types = y.cols.filterMap (·.2.sql?)) (hf : ∀ c ∈ w.first, ∃ q, c = .assert q)
    (h3 : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands t s cs) = .ok (ns, ms)) (h5 : w.copiesApart t (w.all s cs) = true) (h6 : w.placed t (w.all s cs) = true) :
    Carrying t.tables w.before w.start cs (w.commands t s cs) ms := by
  have hs := Script.settled h5 h6
  have calls := Script.table_calls (t := t) (al := w.all s cs) h1
  simp only [Script.placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, q1⟩, q2⟩, p5⟩, p6⟩, p7⟩ := h6
  have outs : expiringCopies [] t.tables = expiring t.tables := by
    unfold expiringCopies; rw [List.filter_eq_nil_iff.2 (by simp), List.map_nil, List.append_nil]
  have plan : WearPlan w.start (w.names t (w.all s cs)) (w.age t) (expiring t.tables) (w.table t (w.all s cs)) w.first cs (s.lastChecks w.late) (w.commands t s cs) := by
    rw [hl, outs] at p1
    refine
      { is := by rw [Script.commands, hl, outs]; rfl
        checks := fun c hc => (List.mem_append.1 hc).elim (hf c) (lastChecks_assert c)
        fits := p1
        sound := List.all_eq_true.2 p2
        nodup := of_decide_eq_true q2
        calls := calls
        listed := fun n hn => let ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hn; (hs.there n u hu).1
        has := fun n u hu => (hs.there n u hu).2
        gone := fun n hn h he => ?_
        one := fun f hf => hs.one f (expiringCopies_mem hf) (by rw [hl]; rfl)
        aged := fun f hf h2 => ?_
        apart := fun n hn => (hs.apart n hn).2.2
        work := fun f hf => hs.work f (expiringCopies_mem hf) }
    · rcases List.mem_cons.1 hn with rfl | hn
      · have h : w.there = none := by simpa [Script.table] using h
        have he : w.expires ≠ .never := by simpa [Script.age] using he
        simpa [h, he] using p4
      · have := (q1 n hn).1.1
        rw [h] at this; cases this
    · have h1 : fadingIn t.tables f.table ≠ none := by rw [hs.one f (expiringCopies_mem hf) (by rw [hl]; rfl)]; nofun
      rw [Script.age, ite_eq_right fun e => h1 (by rw [e]; exact p6)]; exact fadingIn_age h1
  obtain ⟨s', hsteps, -⟩ := GoogleSql.Tree.nodes_spec h3
  obtain ⟨is, h7⟩ := plan.conveys (scriptNodes_length h3) hsteps
  refine ⟨_, _, fun f hf => hf, fun n u hu => ?_, _, is, h7⟩
  unfold Script.table at hu
  split at hu
  · rename_i e; exact e ▸ hw u hu
  · split at hu
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨y, hy, fresh_target⟩
    · cases hu

/-- **Every operation**: it works on no copy. -/
theorem operation_carrying {ages tables : List Schema.Table} {n : RawNode} {fading : List String} {before s : Scope} {start : Names} {cs : List Command} {late : List (String × GoogleSql.TableKey)} {others : List (String × String)} {target : String} {ns ms t}
    (h5 : GoogleSql.Tree.Script.tables others start target (operationCommands ages n tables fading (cs ++ s.lastChecks late)) = .ok (ns, ms, t))
    (h6 : operationPlaced ages n tables fading (start.has.lookup ·) (cs ++ s.lastChecks late) = true) :
    Carrying tables before start cs (operationCommands ages n tables fading (cs ++ s.lastChecks late)) ms := by
  simp only [operationPlaced, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h6
  obtain ⟨⟨p1, p2⟩, p3⟩ := h6
  have unseen : ∀ (names : List String) (age : String → Schema.Expiry), GoogleSql.Tree.addedFirst names age (fun _ => none) = [] := fun names age => by
    unfold GoogleSql.Tree.addedFirst
    refine List.flatMap_eq_nil_iff.2 fun n _ => ?_
    unfold GoogleSql.Tree.goes
    cases age n <;> rfl
  have plan : WearPlan start (operationNames ages n fading (cs ++ s.lastChecks late)) (operationAge ages n fading) (expiring tables) (fun _ => none) [] cs (s.lastChecks late)
      (operationCommands ages n tables fading (cs ++ s.lastChecks late)) :=
    { is := by
        rw [GoogleSql.Tree.plannedOf, GoogleSql.Tree.onCopies_none]
        show _ = List.map _ (GoogleSql.Tree.addedFirst _ _ fun _ => none) ++ _
        rw [unseen, List.map_nil, List.nil_append, operationCommands, operationFrames]
        exact congrArg _ (GoogleSql.Tree.planOf_has rfl rfl)
      checks := fun c hc => lastChecks_assert c hc
      fits := p1
      sound := by rw [unseen]; rfl
      nodup := (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _
      calls := nofun
      listed := fun n h => absurd rfl h
      has := nofun
      gone := fun x hx _ _ => (p2 x hx).1.2
      one := fun f hf => (p3 f hf).2
      aged := fun f _ h => absurd rfl h
      apart := fun x hx => (p2 x hx).1.1
      work := fun f hf => (p3 f hf).1 }
  obtain ⟨hsteps, -⟩ := GoogleSql.Tree.tables_spec h5
  obtain ⟨is, h7⟩ := plan.conveys (GoogleSql.Tree.steps_names hsteps) hsteps
  exact ⟨expiring tables, fun _ => none, fun f hf => hf, (fun _ _ h => nomatch h), _, is, h7⟩

/-- **Every script of a node that nobody shares a table with and that touches no declared table whose rows expire.** The table of the node may expire, and so may every table that its statements only read.

題名: ほかの者も書くテーブルが無く、期限つきで宣言された依存先を、読むだけの文からなるノードでは、検証の対象にした文の並びが、読んだ文のどの実行をも含む -/
theorem Chosen.carrying {desk : String → Desk} {tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {w : Script} (h1 : Chosen desk tables moved n b w)
    (ht : (desk w.path).tables = tables) {s : Scope} {cs : List Command} {ns ms}
    (h3 : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (ns, ms)) (h5 : w.copiesApart (desk w.path) (w.all s cs) = true)
    (h6 : w.placed (desk w.path) (w.all s cs) = true) (hn : n.shared = []) (hq : ∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched) :
    Carrying tables w.before w.start cs (w.commands (desk w.path) s cs) ms := by
  have hf : ∀ c ∈ w.first, ∃ q, c = .assert q := by cases h1 <;> exact firstChecks_assert
  have hsh : w.shared = [] := by cases h1 <;> exact hn
  have hw : ∀ x, w.there = some x → ∃ y, w.before.table? w.before.target = some y ∧ x.types = y.cols.filterMap (·.2.sql?) := by
    cases h1 <;> intro x hx <;> cases hx <;> exact ⟨_, seen_first, fresh_target⟩
  rw [← ht]
  refine Script.carrying ?_ h1.calls hw hf h3 h5 h6
  rw [Script.loose, hsh, List.nil_append]
  have : w.aging (desk w.path) (w.all s cs) = [] := by
    refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun x hx h => ?_)
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨h2, -⟩, c, hc, h4⟩ := h
    have quiet : (∃ q, c = .assert q) → False := fun ⟨q, e⟩ => by subst e; cases h4
    rcases List.mem_append.1 hc with hc | hc
    · exact quiet (hf c hc)
    · rcases List.mem_append.1 hc with hc | hc
      · refine hq x (ht ▸ hx) h2 c hc ?_
        simpa [Command.touches, Command.touched] using h4
      · exact quiet (lastChecks_assert c hc)
  rw [this]; rfl

/-- A script to which only checks of keys were added, whatever expires. -/
theorem asserted_script {before : Scope} {start : Names} {helpers : List String} {target final : String} {cs all : List Command} {ns ms}
    (h : GoogleSql.Tree.Script.nodes helpers start target final all = .ok (ns, ms)) (k : Nat) (ha : GoogleSql.Tree.Asserted k cs all) : Carrying [] before start cs all ms :=
  let ⟨_, hs, _⟩ := GoogleSql.Tree.nodes_spec h
  .asserted ha hs

theorem asserted_operation {before : Scope} {start : Names} {others : List (String × String)} {target : String} {cs all : List Command} {ns ms t}
    (h : GoogleSql.Tree.Script.tables others start target all = .ok (ns, ms, t)) (k : Nat) (ha : GoogleSql.Tree.Asserted k cs all) : Carrying [] before start cs all ms :=
  .asserted ha (GoogleSql.Tree.tables_spec h).1

end Flowtract.Translate
