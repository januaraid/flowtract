import Flowtract.GoogleSql.Tree.Script.Targets
import Flowtract.GoogleSql.Tree.Script.Touched
import Flowtract.GoogleSql.Tree.Script.Fades

/-!
# Flowtract.GoogleSql.Tree.Script.OneWriter — one query left means one statement that writes the table

The query of a view is sent to the analyzer as a statement that makes a table under the name of the view, and the statements of the project stand around it. The translation accepts the view where one
query is left of them all. `nodes_one_writer`: then only one of the statements writes that name, so that no other one makes a table there. A statement that is passed over because the table is there already
(`CREATE TABLE IF NOT EXISTS` behind the query) is none that could hide: the last statement that writes a name has to give its last version (`Script.nodes`).
-/

namespace Flowtract.GoogleSql.Tree

variable {may : List String} {others : List (String × String)} {target final : String}

/-- A statement that gives no node leaves the version of every name. -/
theorem step_quiet {s s' : Names} {version : String → String} {h m : String} {c : Command} {ns : List Node} (he : c.step may s version h = .ok (ns, m, s')) (hn : ns = []) (w : String) :
    s'.cur.lookup w = s.cur.lookup w := by
  subst hn
  have wrote : c.write may s version h = .ok ([], m, s') → s'.cur.lookup w = s.cur.lookup w := by
    intro hw
    obtain ⟨h1, -, h2, -, -, -, -, -, -, h3⟩ := write_spec hw
    subst h2
    refine lookup_zip_out fun hc => ?_
    have := h3 _ (List.mem_map_of_mem hc)
    rw [← h1] at this
    cases this
  unfold Command.step at he
  repeat' split at he
  all_goals first | (cases he; done) | exact wrote he | (cases he; rfl)

/-- A statement that writes a table which is not known to be there gives a node, and the table that version. Any other one leaves what is known of the version, and does not make the table known to be there. -/
theorem step_writer {s s' : Names} {version : String → String} {h m w : String} {c : Command} {ns : List Node} (he : c.step may s version h = .ok (ns, m, s')) (hh : s.has.lookup w ≠ some true) :
    (w ∈ c.writes → ns ≠ [] ∧ s'.cur.lookup w = some (version w)) ∧ (w ∉ c.writes → s'.cur.lookup w = s.cur.lookup w ∧ s'.has.lookup w ≠ some true) := by
  have wrote : c.write may s version h = .ok (ns, m, s') →
      (w ∈ c.writes → ns ≠ [] ∧ s'.cur.lookup w = some (version w)) ∧ (w ∉ c.writes → s'.cur.lookup w = s.cur.lookup w ∧ s'.has.lookup w ≠ some true) := by
    intro hw
    obtain ⟨h1, -, h2, -, -, -, -, -, -, h3⟩ := write_spec hw
    subst h2
    refine ⟨fun hc => ⟨fun e => ?_, lookup_zip_map hc⟩, fun hc => ⟨lookup_zip_out hc, fun e => hh ((lookup_true_out hc).symm.trans e)⟩⟩
    have := h3 _ (List.mem_map_of_mem hc)
    rw [← h1, e] at this
    cases this
  by_cases hd : ∃ n q, c = .drop n q
  · obtain ⟨n, q, rfl⟩ := hd
    refine ⟨fun hc => absurd hc (by simp [Command.writes]), fun _ => ?_⟩
    unfold Command.step at he
    dsimp only at he
    split at he
    · cases he
    · split at he
      · cases he
        refine ⟨rfl, ?_⟩
        rw [List.lookup_cons]
        split
        · nofun
        · exact hh
      · cases he
  · have key : (match c.creates with
        | some (n, m, p) =>
          if m = CreateMode.replace || s.there n p == some false then c.write may s version h
          else if m = CreateMode.keep && s.there n p == some true then .ok ([], h, s)
          else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist"
        | none => c.write may s version h) = .ok (ns, m, s') := by
      cases c <;> first | exact absurd ⟨_, _, rfl⟩ hd | exact he
    split at key
    · rename_i n mode p hc
      split at key
      · exact wrote key
      · split at key
        · rename_i hk
          cases key
          refine ⟨fun hw => ?_, fun _ => ⟨rfl, hh⟩⟩
          have : w = n := by
            cases c <;> simp only [Command.creates, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hc
            all_goals (obtain ⟨rfl, -, -⟩ := hc; exact List.mem_singleton.1 hw)
          subst this
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          have h1 := hk.2
          unfold Names.there at h1
          split at h1
          · rename_i b hb; cases h1; exact absurd hb hh
          · split at h1 <;> cases h1
        · cases key
    · exact wrote key

/-- The table gets its last version from a node. -/
theorem steps_final : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String}, Script.steps may others target final i s cs = .ok (ns, ms, s') →
    s'.cur.lookup target = some final → s.cur.lookup target ≠ some final → ns ≠ []
  | [], _, _, _, _, _, h, h1, h2 => by cases h; exact absurd h1 h2
  | c :: cs, i, s, s', ns, ms, h, h1, h2 => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h3, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h4, h⟩ := bind_ok.1 h
    cases h
    by_cases e : s1.cur.lookup target = some final
    · refine fun hn => ?_
      have e1 : n1 = [] := (List.append_eq_nil_iff.1 hn).1
      exact h2 ((step_quiet h3 e1 target).symm.trans e)
    · exact fun hn => steps_final h4 h1 e (List.append_eq_nil_iff.1 hn).2

theorem steps_one_writer (hf : ∀ i : Nat, s!"{target}@{i}" ≠ final) : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → s'.cur.lookup target = some final → s.cur.lookup target ≠ some final → s.has.lookup target ≠ some true →
      2 ≤ cs.countP (·.writes.contains target) → 2 ≤ ns.length
  | [], _, _, _, _, _, _, _, _, _, hc => by simp at hc
  | c :: cs, i, s, s', ns, ms, h, h1, h2, hh, hc => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h3, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h4, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨a1, a2⟩ := step_writer h3 hh
    rw [List.length_append]
    by_cases hw : target ∈ c.writes
    · obtain ⟨b1, b2⟩ := a1 hw
      have hp : 0 < cs.countP (·.writes.contains target) := by
        rw [List.countP_cons] at hc
        split at hc <;> omega
      have hv : Script.version others target final i cs target = s!"{target}@{i}" := by
        obtain ⟨d, hd, hd'⟩ := List.countP_pos_iff.1 hp
        have : (cs.any fun d => d.writes.contains target) = true := List.any_eq_true.2 ⟨d, hd, hd'⟩
        unfold Script.version
        simp only [this, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      have h5 := steps_final h4 h1 (by rw [b2, hv]; exact fun e => hf i (Option.some.inj e))
      have := List.length_pos_iff.2 b1
      have := List.length_pos_iff.2 h5
      omega
    · obtain ⟨b1, b2⟩ := a2 hw
      have := steps_one_writer hf h4 h1 (b1 ▸ h2) b2 (by
        rw [List.countP_cons, ite_eq_right (by simpa using hw)] at hc; exact hc)
      omega

/-- **One query is left of the statements, so one of them writes the table.**

題名: 文の並びを直した後に、ノードが 1 つだけ残るなら、対象の名前のテーブルを書く文は、1 つだけである

在るテーブルをそのままにする `CREATE TABLE IF NOT EXISTS` も、書く文に数える。

変数:
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること。`hh`: 対象が在るとは分かっていない
* `target` — 対象のテーブル。例: ビューの名前
* `cs` — 書き加えた後の文の並び
* `ns`、`ms` — 直したノードと、文ごとの、式を計算するノードの名前 -/
theorem nodes_one_writer {helpers : List String} {start : Names} {cs : List Command} {ns : List Node} {ms : List String} (h : Script.nodes helpers start target target cs = .ok (ns, ms))
    (hh : start.has.lookup target ≠ some true) (hn : ns.length ≤ 1) : cs.countP (·.writes.contains target) ≤ 1 := by
  have hspec : ∃ s', Script.steps (target :: helpers) [] target target 0 start cs = .ok (ns, ms, s') ∧ (∀ c ∈ start.cur, c.2 ≠ target) ∧ s'.cur.lookup target = some target := by
    unfold Script.nodes at h
    simp only [bind, Except.bind, noScript, refuse] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i h1 _ v h2 h3 h4 _
    cases h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem, bne_iff_ne, List.isEmpty_iff] at h1
    exact ⟨_, h2, fun c hc => (h1.1.1.2 c hc).2, Classical.not_not.1 h3⟩
  obtain ⟨s', h1, h2, h3⟩ := hspec
  refine Nat.le_of_not_lt fun hc => ?_
  have := steps_one_writer (fun i e => ?_) h1 h3 (fun e => h2 _ (lookup_in e) rfl) hh hc
  · omega
  · have := congrArg String.length e
    simp only [String.length_append, toString] at this
    have : "@".length = 1 := rfl
    omega

/-- Writing the losses into the statements keeps every one that writes the table. -/
theorem planOf_writers {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {w : String} : ∀ {cs : List Command} {k : Known},
    cs.countP (·.writes.contains w) ≤ ((planOf ws names age outs k cs).flatMap Frame.written).countP (·.writes.contains w)
  | [], _ => Nat.zero_le _
  | c :: cs, k => by
    rw [planOf, List.flatMap_cons, List.countP_append, Frame.written, List.countP_cons, List.countP_cons, Command.lossyAll_writes]
    have := planOf_writers (ws := ws) (names := names) (age := age) (outs := outs) (w := w) (cs := cs) (k := k.after ws c)
    dsimp only at *
    omega

end Flowtract.GoogleSql.Tree
