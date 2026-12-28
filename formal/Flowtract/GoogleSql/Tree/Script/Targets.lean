import Flowtract.GoogleSql.Tree.Script.Plan
import Flowtract.GoogleSql.Tree.Script.Shared
import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Targets — the tables whose rows the statements change are ones the translation can write

The translation refuses a statement whose table has two columns of one number, or a column without values (`Command.sound`). It looks at the list that is
written. Here: what it found there holds for the statements that were read as well, because neither a copy (`onCopies`) nor a loss (`planOf`) changes the
columns of such a table.
-/

namespace Flowtract.GoogleSql.Tree

variable {s s' : Names}

theorem Command.lossy_target (es : List Fading) (c : Command) : (c.lossy es).target? = c.target? := by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

theorem Command.sound_target {c : Command} (h : c.sound = true) : ∀ u, c.target? = some u → u.sound = true := by
  induction c with
  | gated f c ih => simp only [Command.sound, Bool.and_eq_true] at h; exact ih h.1
  | dml t d => simp only [Command.sound, Bool.and_eq_true] at h; intro u e; cases e; exact h.1
  | _ => nofun

/-- 題名: 直すことのできた並びの、行を変えるどの文の対象も、列が別々の番号と、値の意味を持つ型である -/
theorem steps_targets {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → ∀ c ∈ cs, ∀ u, c.target? = some u → u.Sound
  | [], _, _, _, _, _, _ => nofun
  | c :: cs, i, s, s', ns, ms, h => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h3, -⟩ := bind_ok.1 h
    intro d hd u hu
    rcases List.mem_cons.1 hd with rfl | hd
    · have one : ∀ {may s version h v}, Command.write may s version h d = .ok v → u.Sound := by
        intro may s version h v hw
        obtain ⟨-, -, -, -, w, -⟩ := write_spec (ns := v.1) (m := v.2.1) (s' := v.2.2) hw
        have := Command.sound_target w _ (by rw [Command.target_rename, hu]; rfl)
        exact Target.sound_iff.1 this
      unfold Command.step at h2
      repeat' split at h2
      all_goals first | (cases h2; done) | (cases hu; done) | exact one h2 | (rename_i h3 _ _; cases h3; done)
    · exact steps_targets h3 d hd u hu

/-- 意味: 文 `c` が行を変える対象があれば、名前のほかはそれと同じ対象を持つ文が、並び `ds` に在ること。 -/
def Command.KeptIn (c : Command) (ds : List Command) : Prop := ∀ u, c.target? = some u → ∃ d ∈ ds, ∃ m, d.target? = some { u with name := m }

theorem Command.lossyAll_target (ess : List (List Fading)) : ∀ c : Command, (c.lossyAll ess).target? = c.target? := by
  induction ess with
  | nil => exact fun _ => rfl
  | cons es ess ih => exact fun c => (ih (c.lossy es)).trans (Command.lossy_target es c)

theorem planOf_target {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {d : Command} : ∀ {cs : List Command} {k : Known}, d ∈ cs →
    ∃ d' ∈ (planOf ws names age outs k cs).flatMap Frame.written, d'.target? = d.target?
  | c :: cs, k, h => by
    rw [planOf, List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .head _, Command.lossyAll_target _ _⟩
    · obtain ⟨d', h1, h2⟩ := planOf_target (k := k.after ws c) h
      exact ⟨d', List.mem_append_right _ h1, h2⟩

theorem onCopies_target {ws : List String} {c : Command} : ∀ {cs part : List Command}, c ∈ part ++ cs → c.KeptIn (onCopies ws part cs)
  | [], part, h => fun u hu => ⟨c, by simpa [onCopies] using h, u.name, hu⟩
  | d :: cs, part, h => by
    intro u hu
    rw [onCopies]
    split
    · exact onCopies_target (part := part ++ [d]) (by simpa using h) u hu
    · split
      · rename_i t _
        have h : c ∈ part ++ [d] ∨ c ∈ cs := by simpa [or_assoc] using h
        rcases h with h | h
        · exact ⟨_, .tail _ (List.mem_append_left _ (List.mem_map_of_mem h)), _, by rw [Command.target_rename, hu]; rfl⟩
        · obtain ⟨d', h1, h2⟩ := onCopies_target (part := []) h u hu
          exact ⟨d', .tail _ (List.mem_append_right _ h1), h2⟩
      · have h : c ∈ part ++ [d] ∨ c ∈ cs := by simpa [or_assoc] using h
        rcases h with h | h
        · refine ⟨c, ?_, u.name, hu⟩
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_singleton.1 h ▸ .head _)
        · obtain ⟨d', h1, h2⟩ := onCopies_target (part := []) h u hu
          exact ⟨d', List.mem_append_right _ (.tail _ h1), h2⟩

theorem Target.Sound.named {t : Target} {m : String} (h : ({ t with name := m } : Target).Sound) : t.Sound := ⟨h.types, h.nodup, h.limits⟩

/-- **The statements that were read change tables that the translation can write.**

題名: 直すことのできたスクリプトの、読んだどの文の対象も、列が別々の番号と、値の意味を持つ型である

変数:
* `ws` — ほかの者も書くテーブル
* `vs`、`names`、`age`、`outs`、`k` — 書き加えた、期限で行が消えること（`planOf`）
* `pre` — 最初の文の前に書き加えたもの
* `cs` — 読んだ文 -/
theorem nodes_targets {helpers : List String} {start : Names} {target final : String} {ws vs names : List String} {age : String → Schema.Expiry} {outs : List Fading} {k : Known}
    {pre cs : List Command} {ns : List Node} {ms : List String} (h : Script.nodes helpers start target final (pre ++ (planOf vs names age outs k (onCopies ws [] cs)).flatMap Frame.written) = .ok (ns, ms)) :
    ∀ c ∈ cs, ∀ u, c.target? = some u → u.Sound := by
  intro c hc u hu
  obtain ⟨s', h1, -⟩ := nodes_spec h
  obtain ⟨d, h2, m, h3⟩ := onCopies_target (ws := ws) (part := []) (cs := cs) hc u hu
  obtain ⟨d', h4, h5⟩ := planOf_target (ws := vs) (names := names) (age := age) (outs := outs) (k := k) h2
  exact (steps_targets h1 d' (List.mem_append_right _ h4) _ (h5.trans h3)).named

end Flowtract.GoogleSql.Tree
