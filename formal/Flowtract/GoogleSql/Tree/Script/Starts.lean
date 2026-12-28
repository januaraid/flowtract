import Flowtract.GoogleSql.Tree.Script.Answers
import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.GoogleSql.Tree.Script.Runs

/-!
# Flowtract.GoogleSql.Tree.Script.Starts — what is known of the tables where a script starts

The comparison of a script with its branches starts from facts about the tables before the first statement (`KnownTables.Hold`). Here is what of them follows from the translation of the
statements: a `CREATE TABLE IF NOT EXISTS` that comes first is accepted only where it is known whether the table is there (`Script.first_keep`), and nothing a script does to
other tables changes what is known of this one (`step_has`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Each Err Value)

variable {T : Tables} {M : String → Meaning} {its : List (String × Item)} {start : Names}

/-! ## The statement that was read, and the one that is run -/

theorem reads_touch {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) : c.writes ++ c.dropped = w.touches := by
  induction h with
  | set h1 => simp [Command.writes, Command.dropped, Original.touches, h1]
  | setIf _ ih => simpa only [Command.writes, Command.dropped, Original.touches] using ih
  | gated _ _ ih => simpa only [Command.writes, Command.dropped, Original.touches] using ih
  | _ => rfl

theorem reads_creates {τ : VarTypes} {c0 c : Command} (h : Original.Reads τ (.other c0) c) : c.creates = c0.creates := by
  cases h <;> rfl

theorem made_touch {c : Command} (h : c.Made) : c.writes ++ c.dropped = [] := by cases h <;> rfl

/-- The first statement that touches a table stands among the commands, and no command before it touches the table. -/
theorem Script.Reads.first {n : String} {σ : VarTypes} {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)} (h : Script.Reads σ ws cs) :
    ∀ {w : Original} {c0 : Command}, (ws.map (·.2.2)).find? (fun x => x.touches.contains n) = some w → w = .other c0 →
      ∃ pre M c post, cs = pre ++ (M, c) :: post ∧ (∀ d ∈ pre, n ∉ d.2.writes ++ d.2.dropped) ∧ c.creates = c0.creates := by
  induction h with
  | nil => intro w c0 hw; cases hw
  | beside hc _ ih =>
    intro w c0 hw e
    obtain ⟨pre, M, c, post, rfl, h1, h2⟩ := ih hw e
    refine ⟨_ :: pre, M, c, post, rfl, fun d hd => ?_, h2⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [made_touch hc]; exact nofun
    · exact h1 d hd
  | @cons _ _ M τ x c _ _ _ _ _ hr _ _ _ ih =>
    intro w c0 hw e
    rw [List.map_cons, List.find?_cons] at hw
    split at hw
    · cases hw; subst e
      exact ⟨[], M, c, _, rfl, nofun, reads_creates hr⟩
    · rename_i hx
      obtain ⟨pre, M', c', post, rfl, h1, h2⟩ := ih hw e
      refine ⟨_ :: pre, M', c', post, rfl, fun d hd => ?_, h2⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [reads_touch hr]; simpa using hx
      · exact h1 d hd

/-! ## What is known of a table no statement touched -/

theorem lookup_marked {n : String} {has : List (String × Bool)} : ∀ {l : List String}, n ∉ l → (l.map (·, true) ++ has).lookup n = has.lookup n
  | [], _ => rfl
  | m :: l, h => by
    have e : (n == m) = false := beq_eq_false_iff_ne.2 fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [List.map_cons, List.cons_append, List.lookup_cons, e]
    exact lookup_marked fun hm => h (List.mem_cons_of_mem _ hm)

theorem write_has {may : List String} {s s' : Names} {version : String → String} {h m n : String} {c : Command} {ns : List Node}
    (hs : c.write may s version h = .ok (ns, m, s')) (hn : n ∉ c.writes) : s'.has.lookup n = s.has.lookup n := by
  unfold Command.write at hs
  simp only [bind, Except.bind, noScript, refuse] at hs
  repeat' split at hs
  all_goals first | (cases hs; done) | skip
  cases hs
  exact lookup_marked hn

theorem step_has {may : List String} {s s' : Names} {version : String → String} {h m n : String} {c : Command} {ns : List Node}
    (hs : c.step may s version h = .ok (ns, m, s')) (hn : n ∉ c.writes ++ c.dropped) : s'.has.lookup n = s.has.lookup n := by
  have h1 : n ∉ c.writes := fun h => hn (List.mem_append_left _ h)
  have h2 : n ∉ c.dropped := fun h => hn (List.mem_append_right _ h)
  unfold Command.step at hs
  repeat' split at hs
  all_goals first | exact write_has hs h1 | (cases hs; done) | skip
  · cases hs
    rename_i m _ _ _
    have e : (n == m) = false := beq_eq_false_iff_ne.2 fun e => h2 (by rw [e]; exact List.mem_singleton_self _)
    simp only [List.lookup_cons, e]
  all_goals (cases hs; rfl)

/-- A `CREATE TABLE IF NOT EXISTS` is accepted only where it is known whether the table is there. -/
theorem step_keep {may : List String} {s s' : Names} {version : String → String} {h m n : String} {c : Command} {ns : List Node}
    (hs : c.step may s version h = .ok (ns, m, s')) (hc : c.creates = some (n, .keep, false)) : s.has.lookup n ≠ none := by
  intro e
  have ht : s.there n false = none := by simp [Names.there, e]
  cases c with
  | create | empty =>
    cases hc
    simp [Command.step, Command.creates, ht, noScript, refuse] at hs
  | _ => cases hc

/-- 補助定理: 変換が受け付けた文の並びで、テーブル `n` を最初に書くか消す文が、一時的でないテーブルの `CREATE TABLE IF NOT EXISTS` なら、`n` が在るかどうかは、初めから分かっている。 -/
theorem steps_keep {may : List String} {others : List (String × String)} {target final n : String} {c : Command} {post : List Command} :
    ∀ {pre : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String}, Script.steps may others target final i s (pre ++ c :: post) = .ok (ns, ms, s') →
      (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → c.creates = some (n, .keep, false) → s.has.lookup n ≠ none
  | [], _, _, _, _, _, h, _, hc => by
    rw [List.nil_append] at h
    unfold Script.steps at h
    obtain ⟨⟨_, _, _⟩, h1, -⟩ := bind_ok.1 h
    exact step_keep h1 hc
  | d :: pre, _, _, _, _, _, h, hp, hc => by
    rw [List.cons_append] at h
    unfold Script.steps at h
    obtain ⟨⟨_, _, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨_, _, _⟩, h2, -⟩ := bind_ok.1 h
    rw [← step_has h1 (hp d List.mem_cons_self)]
    exact steps_keep h2 (fun d hd => hp d (List.mem_cons_of_mem _ hd)) hc

/-! ## Scripts that were turned into nodes, whatever they leave -/

theorem scriptTables_steps {others : List (String × String)} {target : String} {cs : List Command} {ns : List Node} {ms : List String} {s' : Names}
    (h : Script.tables others start target cs = .ok (ns, ms, s')) (hr : start.Right T its) :
    Script.steps (target :: others.map (·.1)) others target target 0 start cs = .ok (ns, ms, s') ∧ Keeps T its start start [] its := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i h1
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at h1
    split at h
    · cases h
    rename_i v h2
    split at h <;> cases h
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, -⟩ := h1
    exact ⟨h2, ⟨fun _ _ _ _ => .rfl, fun _ _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => (by cases h),
      fun n ts h => ⟨a3 _ (lookup_in h), hr n ts h⟩, by rw [a4]; nofun, a2, a1⟩⟩

/-- The steps behind a script and its nodes. -/
theorem Turned.steps {names : List String} {ns : List Node} {outs : List (String × String)} {cs : List Command} {ms : List String}
    (h : Turned T names ns (.script start outs cs ms)) (hi : ∀ n ∈ names, its.lookup n = none) :
    ∃ may others target final s', Script.steps may others target final 0 start cs = .ok (ns, ms, s') ∧ Keeps T its start start [] its ∧ start.Right T its := by
  cases h with
  | script h1 h2 => obtain ⟨s', a, b⟩ := scriptNodes_steps h1 (h2 its hi); exact ⟨_, _, _, _, s', a, b, h2 its hi⟩
  | tables h1 _ h2 => obtain ⟨a, b⟩ := scriptTables_steps h1 (h2 its hi); exact ⟨_, _, _, _, _, a, b, h2 its hi⟩

/-- 題名: 残りのノードにいつも結果かエラーがあるなら、いくつのテーブルを残すスクリプトでも、途中のどこまで普通に終わっても、次の文に、許される結果かエラーがある

変数:
* `M` — ノードごとの、関数の意味
* `T` — スクリプトの外のテーブルの内容
* `names` — スクリプトのものである名前
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること
* `outs` — 残るテーブル
* `cs` — 文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前 -/
theorem Turned.lives (hP : ∀ n, Helpers (M n)) {names : List String} {ns : List Node} {outs : List (String × String)} {cs : List Command} {ms : List String}
    (h : Turned T names ns (.script start outs cs ms)) (hi : ∀ n ∈ names, its.lookup n = none) (hg : Goes T M its ns) :
    Script.Lives (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs) := by
  obtain ⟨_, _, _, _, _, h1, h2, -⟩ := h.steps hi
  exact steps_live hP h1 h2 hg

/-- 題名: 残りのノードにいつも結果かエラーがあるなら、いくつのテーブルを残すスクリプトも、許される結果の無い文に着かない

変数:
* `M` — ノードごとの、関数の意味
* `T` — スクリプトの外のテーブルの内容
* `names` — スクリプトのものである名前
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること
* `outs` — 残るテーブル
* `cs` — 文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前 -/
theorem Turned.free (hP : ∀ n, Helpers (M n)) {names : List String} {ns : List Node} {outs : List (String × String)} {cs : List Command} {ms : List String}
    (h : Turned T names ns (.script start outs cs ms)) (hi : ∀ n ∈ names, its.lookup n = none) (hg : Goes T M its ns) :
    ¬ Script.Stuck (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs) :=
   (h.lives hP hi hg).free

end Flowtract.GoogleSql.Tree
