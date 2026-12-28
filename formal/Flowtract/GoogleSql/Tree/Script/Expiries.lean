import Flowtract.GoogleSql.Tree.Script.Copies

/-!
# Flowtract.GoogleSql.Tree.Script.Expiries — an expiration of partitions that a statement writes is noticed

Rows of a partition that is old enough go away by themselves, so a table with such an expiration is not what its query gave. `ExpiryWritten` says of the options of a
statement that they set one, without the test that the reading uses, and in any letter case. A statement that is read and writes one leaves its table in `Scope.fading`
(`item_expiry`), and reading the statements after it takes nothing away (`item_fading`), so that it is still there after the last one, where `Translate.checkScopes` looks.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 設定 `os` のどれかが、名前の大文字と小文字を区別しなければ、分割の期限（`partition_expiration_days`）であること。値は問わない。 -/
def ExpiryWritten (os : List RawOption) : Prop := ∃ o ∈ os, o.2.1.toLower = "partition_expiration_days"

/-- 意味: 文がテーブルかビューに付ける設定。CREATE TABLE と、ALTER の SET OPTIONS に書かれたもの。ほかの文では、空。列の設定は入らない。 -/
def RawStmt.tableOptions : RawStmt → List RawOption
  | .create c => c.1.2.1
  | .alter _ (_, actions, _) => actions.flatMap fun
    | .options os => os
    | _ => []
  | .options _ os _ => os
  | _ => []

theorem expiry_listed {n : String} (h : n ∈ harmlessOptions ++ ["default_rounding_mode", "expiration_timestamp"]) : n.toLower ≠ "partition_expiration_days" := by
  revert n
  decide +kernel

/-- The options of a new table are refused, or the one that sets an expiration has the name that is looked for. -/
theorem options_expiry {os : List RawOption} (h : optionReasons os = []) (he : ExpiryWritten os) : os.any expiresPartitions = true := by
  obtain ⟨⟨q, n, v, x⟩, ho, hn⟩ := he
  refine List.any_eq_true.2 ⟨_, ho, ?_⟩
  have h := List.filterMap_eq_nil_iff.1 h _ ho
  dsimp only at h hn
  split at h
  · rename_i hc
    refine absurd hn (expiry_listed (List.mem_append_right _ ?_))
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · split at h
    · rename_i hc
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · exact absurd hn (expiry_listed (List.mem_append_left _ (List.contains_iff_mem.1 hc)))
      · exact hc
    · cases h

/-- An ALTER beside a change of columns accepts no such option at all. -/
theorem altered_expiry {table : Bool} {os : List RawOption} (h : alterReasons table os = []) : ¬ ExpiryWritten os := by
  rintro ⟨⟨q, n, v, x⟩, ho, hn⟩
  have h := List.filterMap_eq_nil_iff.1 h _ ho
  dsimp only at h hn
  split at h
  · cases h
  · rename_i hc
    refine expiry_listed (List.mem_append_left _ (List.mem_append_left _ ?_)) hn
    simpa using hc

theorem fades_grown (s : Scope) (n : String) (os : List RawOption) : s.fading ⊆ (s.fades n os).fading := by
  unfold Scope.fades; split
  · exact List.subset_append_left _ _
  · exact fun _ h => h

theorem fades_expiry {s : Scope} {n : String} {os : List RawOption} (h : os.any expiresPartitions = true) : n ∈ (s.fades n os).fading := by
  unfold Scope.fades; rw [ite_eq_left h]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem relies_fading (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).fading = s.fading := by
  unfold Scope.relies; split <;> rfl

theorem unzoned_fading (s : Scope) : s.unzoned.fading = s.fading := by unfold Scope.unzoned; split <;> rfl

theorem fading_of {a b : List String} (h : b = a) : a ⊆ b := h ▸ fun _ h => h

theorem began_fading (s : Scope) (n : String) (os : List RawOption) : (s.began n os).fading = (s.fades n os).fading := by
  unfold Scope.began; dsimp only; split <;> rfl

theorem passOver_fading {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    LeavesAll Scope.fading s.fading (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  retains

/-- What an ALTER that only sets options leaves: what was there, and the table if an option is an expiration. -/
theorem setOptions_fades {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {r : List Command × Scope}
    (h : s.setOptions place view name actions quiet = .ok r) :
    s.fading ⊆ r.2.fading ∧ (ExpiryWritten (actions.flatMap (·.only?.getD [])) → name ∈ r.2.fading) := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨hw, h⟩ := withReasons_ok.1 h
    obtain ⟨keys, -, h⟩ := bind_ok.1 h
    have k := passOver_fading r h
    refine ⟨fun _ hx => k (fades_grown _ _ _ hx), fun he => k (fades_expiry ?_)⟩
    simp only [List.append_eq_nil_iff] at hw
    refine Classical.byContradiction fun hn => ?_
    have hn : ∀ o ∈ actions.flatMap (·.only?.getD []), expiresPartitions o = false := fun o ho => Bool.eq_false_iff.2 fun h => hn (List.any_eq_true.2 ⟨o, ho, h⟩)
    refine altered_expiry (os := (actions.flatMap (·.only?.getD [])).filter (!expiresPartitions ·)) (table := !view) (by simp only [hw]) ?_
    obtain ⟨o, ho, e⟩ := he
    exact ⟨o, List.mem_filter.2 ⟨ho, by rw [hn o ho]; rfl⟩, e⟩

theorem alterOf_fading {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll Scope.fading s.fading (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · retains
  · dsimp only
    retains

theorem functionOf_fading {s : Scope} {f : RawFunction} : LeavesAll Scope.fading s.fading (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem made_fading {s s0 : Scope} {c : Prop} [Decidable c] {asks temp : Bool} {n : String} {w : Option SplitForm} {t : ScopeTable} {filter timed : Bool} {laid : SplitForm}
    (h : s0.fading ⊆ s.fading) :
    s0.fading ⊆ (if c then s else ((s.needing filter timed laid).replacing asks temp n w).withTable t).fading := by
  split
  · exact h
  · exact h

theorem inherited_fading {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    LeavesAll Scope.fading s.fading (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | exact retains_ok fun _ h => List.mem_append_left _ (relies_fading s _ _ ▸ h)
    | exact retains_ok fun _ h => h
    | split

/-- A CREATE TABLE keeps what was there, and adds its table if one of its options is an expiration. -/
theorem createOf_fades {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) :
    s.fading ⊆ r.2.fading ∧ (ExpiryWritten c.1.2.1 → c.name ∈ r.2.fading) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  have key : optionReasons options = [] ∧ (s.began (pathName path) options).fading ⊆ r.2.fading := by
    unfold Scope.createOf at h
    dsimp only at h
    generalize RawTable.splitAfter _ = split at h
    generalize RawTable.laidAfter _ = laid at h
    obtain ⟨src, -, h⟩ := bind_ok.1 h
    obtain ⟨temp, -, h⟩ := bind_ok.1 h
    obtain ⟨mode, -, h⟩ := bind_ok.1 h
    obtain ⟨-, h⟩ := refuse_passed h
    obtain ⟨-, h⟩ := refuse_passed h
    obtain ⟨_, hw, h⟩ := bind_ok.1 h
    have hw := (withReasons_ok.1 hw).1
    simp only [List.append_eq_nil_iff] at hw
    refine ⟨by simp only [hw], ?_⟩
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    generalize s.began (pathName path) options = s1 at h ⊢
    refine (?_ : LeavesAll Scope.fading s1.fading _) r h
    repeat' first
      | with_reducible exact retains_notCovered
      | with_reducible exact retains_refuse
      | with_reducible exact retains_uncovered
      | with_reducible exact retains_refused
      | exact fun _ h => h
      | with_reducible refine retains_ite ?_ ?_
      | with_reducible refine retains_next (p := Scope.fading) (l := s1.fading) inherited_fading fun _ _ => ?_
      | with_reducible refine retains_next (p := Scope.fading) (l := s1.fading) ?_ fun _ _ => ?_
      | with_reducible refine retains_ok ?_
      | with_reducible refine made_fading ?_
      | with_reducible refine retains_bind fun _ _ => ?_
      | with_reducible exact inherited_fading
      | assumption
      | split
  rw [began_fading] at key
  exact ⟨fun _ hx => key.2 (fades_grown _ _ _ hx), fun he => key.2 (fades_expiry (options_expiry key.1 he))⟩

/-- An ALTER that changes columns sets no expiration: BigQuery takes no option of the table beside such a change, and each action is refused that would. -/
theorem alterOf_unexpired {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) (ha : actions.all (·.only?.isSome) = false) : ∀ os, .options os ∉ actions := by
  have hc : combined actions = true := by
    refine Classical.byContradiction fun hc => ?_
    have hc : combined actions = false := by simpa using hc
    unfold Scope.alterOf at h
    rw [hc] at h
    split at h
    · rw [Bool.and_false, Bool.false_and, ite_eq_right Bool.false_ne_true] at h
      cases h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h
      exact (refuse_passed h).1 rfl
  intro os hm
  unfold combined at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc.2 with ((((hc | hc) | hc) | hc) | hc) | hc
  · rcases actions with _ | ⟨a, _ | ⟨b, l⟩⟩
    · cases hm
    · cases List.mem_singleton.1 hm; cases ha
    · simp at hc
  all_goals cases List.all_eq_true.1 hc _ hm

theorem only_options {actions : List RawAction} : ExpiryWritten (RawStmt.tableOptions (.alter false ([], actions, none))) → ExpiryWritten (actions.flatMap (·.only?.getD [])) := by
  rintro ⟨o, ho, e⟩
  obtain ⟨a, ha, ho⟩ := List.mem_flatMap.1 ho
  refine ⟨o, List.mem_flatMap.2 ⟨a, ha, ?_⟩, e⟩
  cases a <;> first | exact ho | cases ho

/-- 意味: CREATE TABLE の文 `c` が、何もしない CREATE TABLE IF NOT EXISTS ではないこと。何もしないのは、テーブルが必ず在るとき（`Scope.idle`）と、前までの実行が残した内容を読むテーブルを、同じスクリプトの前の文がもう作り、その後に消していないとき（`Scope.opens`、`Scope.begun`）。 -/
def Scope.does (s : Scope) (c : RawTable) : Prop := s.idle c = false ∧ ¬ (s.opens c = true ∧ s.begun.contains c.name = true ∧ (s.dropped ++ s.ended).contains c.name = false)

/-- **A statement that writes an expiration of partitions leaves it noticed.** Nothing that was noticed before is lost.

題名: 読めた文が分割の期限を書いていれば、文の後に、分割の期限のあるテーブルが知られている

テーブルが必ず在るために何もしない CREATE TABLE IF NOT EXISTS を除く。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 文
* `r` — 読んだ結果 -/
theorem commands_expiry {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {r : List Command × Scope} (h : st.commands s place joined = .ok r) :
    s.fading ⊆ r.2.fading ∧ (ExpiryWritten st.tableOptions → (∀ c, st = .create c → s.does c) → r.2.fading ≠ []) := by
  have none' : ∀ {st : RawStmt}, st.tableOptions = [] → ¬ ExpiryWritten st.tableOptions := fun e => by rw [e]; rintro ⟨_, h, -⟩; cases h
  have rest {st : RawStmt} (e : st.tableOptions = []) (h : LeavesAll Scope.fading s.fading (st.commands s place joined)) {r} (hr : st.commands s place joined = .ok r) :
      s.fading ⊆ r.2.fading ∧ (ExpiryWritten st.tableOptions → (∀ c, st = .create c → s.does c) → r.2.fading ≠ []) :=
    ⟨h r hr, fun he => absurd he (none' e)⟩
  cases st with
  | create c =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · rename_i hi
      exact ⟨fun _ hx => passOver_fading (s := { s with copied := _ }) _ h hx, fun _ hn => absurd hi (by rw [(hn c rfl).1]; exact Bool.false_ne_true)⟩
    split at h
    · rename_i ho
      obtain ⟨-, -, _, e, hm⟩ := Scope.beginOf_ok h
      refine ⟨by rw [e]; exact fun _ hx => hx, fun he hn => ?_⟩
      rcases hm with ⟨-, hb⟩ | ⟨o, _, -, hm⟩
      · exact absurd ⟨ho, hb⟩ (hn c rfl).2
      · have hf := hm.first
        unfold Scope.openFault? at hf
        split at hf
        · cases hf
        split at hf
        · cases hf
        · rename_i hw
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.isEmpty_iff] at hw
          exact absurd he (none' hw.1)
    · obtain ⟨b, h1, rfl⟩ := map_ok.1 h
      obtain ⟨a1, a2⟩ := createOf_fades h1
      exact ⟨a1, fun he _ => List.ne_nil_of_mem (a2 he)⟩
  | options path os quiet =>
    obtain ⟨a1, a2⟩ := setOptions_fades h
    exact ⟨a1, fun he _ => List.ne_nil_of_mem (a2 (by simpa [RawStmt.tableOptions, RawAction.only?] using he))⟩
  | alter view a =>
    obtain ⟨path, actions, quiet⟩ := a
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · obtain ⟨a1, a2⟩ := setOptions_fades h
      exact ⟨a1, fun he _ => List.ne_nil_of_mem (a2 (only_options he))⟩
    split at h
    · cases h
    split at h
    · cases h
    · rename_i ha _ _
      obtain ⟨b, h1, rfl⟩ := map_ok.1 h
      refine ⟨alterOf_fading b h1, fun ⟨o, ho, _⟩ _ => ?_⟩
      obtain ⟨a, hm, ho⟩ := List.mem_flatMap.1 ho
      cases a with
      | options os => exact absurd hm (alterOf_unexpired h1 (by simpa using ha) os)
      | _ => cases ho
  | function f => exact rest rfl functionOf_fading h
  | access b g =>
    obtain ⟨roles, object, path, who⟩ := g
    cases b with
    | true => exact rest rfl (by unfold RawStmt.commands; exact retains_notCovered) h
    | false =>
      refine rest rfl ?_ h
      unfold RawStmt.commands
      dsimp only
      retains
      all_goals exact passOver_fading
  | _ =>
    refine rest rfl ?_ h
    unfold RawStmt.commands
    dsimp only
    retains
    all_goals first
      | exact fading_of (relies_fading s _ _)
      | (dsimp only; split <;> exact retains_ok (fading_of (relies_fading s _ _)))

theorem setOf_fading {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : LeavesAll Scope.fading s.fading (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem steps_fading {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : LeavesAll Scope.fading s.fading (it.steps env s m read) := fun x h => by
  have set {declared names q} (h : s.setOf declared names q = .ok x) : s.fading ⊆ x.2.fading := setOf_fading x h
  unfold Script.Item.steps at h
  dsimp only at h
  split at h
  · split at h
    · exact set h
    · cases h
  · cases h; dsimp only; split <;> exact fun _ h => h
  · cases h; exact fun _ h => h
  · cases h; exact fun _ h => h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact fun _ h => h
  · split at h <;>
      (obtain ⟨_, _, h⟩ := bind_ok.1 h
       cases h
       exact fun _ h => h)
  · cases h; exact fading_of (unzoned_fading _)
  · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact (commands_expiry h1).1
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact set h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, _, _, _, e⟩ := refilled_from h1
    cases h
    dsimp only
    rw [e]
    exact fun _ h => h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact fun _ h => h
    · cases h

/-- What is seen after a statement is what its steps leave, as far as expirations go. -/
theorem item_left {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ r.2.fading = x.2.fading := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  exact ⟨(raw, z.2), p.steps, unzoned_fading z.2⟩

theorem item_fading {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : s.fading ⊆ r.2.fading := by
  obtain ⟨x, h1, h2⟩ := item_left h
  rw [h2]; exact steps_fading x h1

theorem written_same {st : RawStmt} (he : ExpiryWritten st.tableOptions) {env : Env} {n : String} {own : Bool} : (st.coded env n).told own = st := by
  obtain ⟨_, ho, -⟩ := he
  cases st with
  | create _ => rfl
  | alter _ _ => rfl
  | options _ _ _ => rfl
  | _ => cases ho

/-- 題名: 分割の期限を書いた文を読み終えると、分割の期限のあるテーブルが知られている

テーブルが必ず在るために何もしない CREATE TABLE IF NOT EXISTS を除く。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `st` — 答えのとおりの文。例: `ALTER TABLE p.d.t SET OPTIONS (partition_expiration_days = 3)`
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem item_expiry {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    {ddl : Bool} (hk : it.kind = .statement ddl) {st : RawStmt} {joined : List (Col × String)} (hr : it.raw env s m = .ok (st, joined))
    (he : ExpiryWritten st.tableOptions) (hi : ∀ c, st = .create c → s.does c) : r.2.fading ≠ [] := by
  obtain ⟨x, h1, h2⟩ := item_left h
  rw [h2]
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  rw [hr] at h1
  obtain ⟨a, h0, h1⟩ := bind_ok.1 h1
  cases h0
  obtain ⟨y, h4, h5⟩ := bind_ok.1 h1
  obtain ⟨_, -, h5⟩ := bind_ok.1 h5
  cases h5
  rw [written_same he] at h4
  exact (commands_expiry h4).2 he hi

end Flowtract.GoogleSql.Tree
