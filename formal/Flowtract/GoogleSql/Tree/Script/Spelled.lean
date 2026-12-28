import Flowtract.GoogleSql.Tree.Script.Updates
import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.Script.Spelled — the names whose functions the statements of a script use

A statement uses the functions of one node. `Script.steps` names it. For most statements it is a node; a statement that makes none (DROP, a CREATE TABLE IF NOT EXISTS that does nothing) has the name of the last version of the
table with `@` and a number. `Stages.signed`, which the conversion checks of the nodes of the project (`Translate.Delivered.Checked`), keeps such names away from the nodes of the other tables.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: `ms` のどの名前も、ノード `ns` のどれかの名前か、`n` に `@` と番号か、`@after@` と番号を付けたものであること。 -/
def Spelled (n : String) (ns : List Node) (ms : List String) : Prop :=
  ∀ m ∈ ms, m ∈ ns.map (·.name) ∨ ∃ i : Nat, m = n ++ ("@" ++ toString i) ∨ m = Core.after n ++ ("@" ++ toString i)

theorem nodes_main {vers : List String} {h : String} : ∀ {c : Command}, (c.nodes vers h).2 ∈ (c.nodes vers h).1.map (·.name) ∨ (c.nodes vers h).2 = h
  | .dml _ d => .inl (by cases d <;> simp [Command.nodes, Dml.main, Dml.nodes])
  | .create .. | .empty .. => .inl (by simp [Command.nodes])
  | .drop .. | .assert _ | .query .. => .inr rfl
  | .set [] _ | .set (_ :: _ :: _) _ => .inr rfl
  | .set [_] _ => .inl (by simp [Command.nodes])
  | .gated f c => by
    refine (nodes_main (vers := vers) (h := h) (c := c)).imp_left fun hm => ?_
    simpa [Command.nodes, Node.under] using hm

theorem beside_main {vers : List String} {h : String} : ∀ {c : Command}, c.isBeside = true → (c.nodes vers h).2 ∈ (c.nodes vers h).1.map (·.name)
  | .query true _, _ => by simp [Command.nodes]
  | .gated f c, hc => by
    have hm := beside_main (vers := vers) (h := h) (c := c) hc
    simpa [Command.nodes, Node.under] using hm

theorem rename_beside {f : String → String} : ∀ {c : Command}, (c.rename f).isBeside = c.isBeside
  | .dml .. | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => rfl
  | .gated _ c => rename_beside (c := c)

/-- The name of one statement is one of its nodes, or the name it was given. A calculation that belongs to the next statement has a node. -/
theorem step_main {may : List String} {s s' : Names} {version : String → String} {h m : String} {c : Command} {ns : List Node} (hs : c.step may s version h = .ok (ns, m, s')) :
    m ∈ ns.map (·.name) ∨ (m = h ∧ c.isBeside = false) := by
  have write : c.write may s version h = .ok (ns, m, s') → m ∈ ns.map (·.name) ∨ (m = h ∧ c.isBeside = false) := fun hw => by
    unfold Command.write at hw
    simp only [bind, Except.bind] at hw
    repeat' split at hw
    all_goals first | (cases hw; done) | skip
    all_goals
      cases hw
      cases hb : c.isBeside with
      | false => exact nodes_main.imp_right fun h => ⟨h, rfl⟩
      | true => exact .inl (beside_main (rename_beside.trans hb))
  unfold Command.step at hs
  split at hs
  · repeat' split at hs
    all_goals cases hs
    exact .inr ⟨rfl, rfl⟩
  all_goals
    split at hs
    · rename_i hc
      repeat' split at hs
      all_goals first | exact write hs | (cases hs; done) | skip
      all_goals cases hs; exact .inr ⟨rfl, by first | rfl | cases hc⟩
    · exact write hs

theorem steps_spelled {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → ∀ m ∈ ms, m ∈ ns.map (·.name) ∨ ∃ i : Nat, m = final ++ ("@" ++ toString i)
  | [], _, _, _, _, _, h => by cases h; exact nofun
  | c :: cs, i, s, s', ns, ms, h => by
    simp only [Script.steps, bind_ok] at h
    obtain ⟨⟨ns1, m, s1⟩, h1, ⟨ns2, ms2, s2⟩, h2, h3⟩ := h
    cases h3
    intro x hx
    rw [List.map_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · refine (step_main h1).imp (List.mem_append_left _) fun ⟨e, hb⟩ => ⟨i, ?_⟩
      rw [e, Script.helper, hb]
      simp [toString, String.append_assoc]
    · exact (steps_spelled h2 x hx).imp_left (List.mem_append_right _)

/-- 題名: スクリプトをノードに直したとき、文ごとの名前は、どれかのノードの名前か、対象のテーブルの名前に、`@` と番号か、`@after@` と番号を付けたものである

変数:
* `helpers`、`start`、`target`、`final`、`cs` — `Script.nodes` に渡すもの
* `n` — 対象のテーブルの名前。例: `mart.daily_sales`
* `ns`、`ms` — 直したノードと、文ごとの名前 -/
theorem nodes_spelled {helpers : List String} {start : Names} {target final n : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) (hf : final = n ∨ final = Core.after n) : Spelled n ns ms := by
  have key : ∀ m ∈ ms, m ∈ ns.map (·.name) ∨ ∃ i : Nat, m = final ++ ("@" ++ toString i) := by
    unfold Script.nodes at h
    simp only [bind, Except.bind, noScript, refuse] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i h2 _ _ _
    cases h
    exact steps_spelled h2
  rcases hf with rfl | rfl
  · exact fun m hm => (key m hm).imp_right fun ⟨i, e⟩ => ⟨i, .inl e⟩
  · exact fun m hm => (key m hm).imp_right fun ⟨i, e⟩ => ⟨i, .inr e⟩

theorem tables_spelled {others : List (String × String)} {start s : Names} {n : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.tables others start n cs = .ok (ns, ms, s)) : Spelled n ns ms := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h2 _
  cases h
  exact fun m hm => (steps_spelled h2 m hm).imp_right fun ⟨i, e⟩ => ⟨i, .inl e⟩

end Flowtract.GoogleSql.Tree
