import Flowtract.GoogleSql.Tree.Pruned
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.GoogleSql.Tree.Script.Undone

/-!
# Flowtract.GoogleSql.Tree.Script.Marked — which nodes check a condition, told by where they come from

A statement becomes a sequence of nodes, and a question about the statements (does every one of them have a partition filter; which table does it write) has to tell the nodes that Flowtract added to check a declared key from the statements of the
author. The names of the columns do not tell them: an author can write ``SELECT x AS `$key` ``. The node beside does (`Node.keyedIn`): only an ASSERT makes a check, under the name of its condition with a mark, and no other node may have a name with such a mark
(`Command.write`, which refuses every written name with a `#`: an author can give one to a variable, and `statementOf` would take two such variables for parts of one statement).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType)
open Flowtract.Proto (Msg)

/-- 意味: 文が、一部の道でだけ実行するものも含めて、ASSERT なら、その問い合わせ。 -/
def Command.asserted (c : Command) : Option Stmt := match c.ungated with
  | .assert q => some q
  | _ => none

theorem Command.checksKey_iff {c : Command} : c.checksKey = true ↔ ∃ q, c.asserted = some q ∧ q.checksKey = true := by
  cases h : c.ungated <;> simp [checksKey, asserted, h]

theorem Command.asserted_rename (σ : String → String) : ∀ c : Command, (c.rename σ).asserted = c.asserted.map (·.rename σ)
  | .gated _ c => c.asserted_rename σ
  | .assert _ | .dml .. | .create .. | .empty .. | .drop .. | .set .. | .query .. => rfl

theorem isMarked_checkName (h c : String) : isMarked (checkName h c) = true := by
  have e : ∀ m ∈ checkMarks, isMarked (h ++ m) = true := fun m hm => List.any_eq_true.2 ⟨m, hm, by rw [List.isSuffixOf_iff_suffix, String.toList_append]; exact List.suffix_append _ _⟩
  unfold checkName
  split
  · exact e _ (by simp [checkMarks])
  · split
    · exact e _ (by simp [checkMarks])
    · exact e _ (by simp [checkMarks])

theorem isMarked_part (a : String) {m : String} (hm : m = "#old" ∨ m = "#acts") : isMarked (a ++ m) = false := by
  rcases hm with rfl | rfl <;>
  · simp only [isMarked, checkMarks, List.any_cons, List.any_nil, Bool.or_false, List.isSuffixOf, String.toList_append, List.reverse_append]
    simp [Core.guessMark, keyMark, List.isPrefixOf]

/-- The marks all have six letters, so a name with a mark is the name of one condition with one mark. -/
theorem checkName_parts {h c x : String} {m : String} (hm : m ∈ checkMarks) (e : checkName h c = x ++ m) : h = x ∧ (m = keyMark ↔ c = keyColumn) := by
  obtain ⟨k, hk, hc, hkey⟩ : ∃ k, checkName h c = h ++ k ∧ k ∈ checkMarks ∧ (k = keyMark ↔ c = keyColumn) := by
    unfold checkName
    split
    · rename_i a; subst a; exact ⟨_, rfl, by simp [checkMarks], by decide⟩
    · split
      · rename_i a; exact ⟨_, rfl, by simp [checkMarks], by simp [a]⟩
      · rename_i a; exact ⟨_, rfl, by simp [checkMarks], iff_of_false (by decide) a⟩
  have len : ∀ {k}, k ∈ checkMarks → k.toList.length = 6 := fun hk => by
    simp only [checkMarks, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> decide
  have e := congrArg String.toList (hk.symm.trans e)
  rw [String.toList_append, String.toList_append] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [len hc, len hm])
  exact ⟨String.toList_inj.1 e1, String.toList_inj.1 e2 ▸ hkey⟩

/-- 意味: 名前に、条件の値を確かめるノードの印（`checkMarks`）のあるノードは、どれも、並び `cs` の中の ASSERT のものであり、条件の値を求めるノードがそれと並んであること。`ns` は、並びから作ったノード。 -/
def MarksOf (cs : List Command) (ns : List Node) : Prop :=
  ∀ y ∈ ns, isMarked y.name = true → ∃ c ∈ cs, ∃ q, c.asserted = some q ∧ ∃ h, y.name = checkName h (q.output.headD ("", Build.new 0 "" Build.boolT)).1 ∧
    (∃ x ∈ ns, x.name = h) ∧ ∀ x ∈ ns, x.name = h → ∃ σ, x.stmt = q.rename σ

theorem nodes_marked {vers : List String} {h : String} (hu : ∀ n ∈ h :: vers, isMarked n = false) : ∀ (c : Command), (∀ q, c.asserted ≠ some q) →
    ∀ y ∈ (c.nodes vers h).1, isMarked y.name = false := by
  intro c
  have hd : isMarked (vers.headD h) = false := by cases vers with
    | nil => exact hu _ (.head _)
    | cons v _ => exact hu _ (.tail _ (.head _))
  induction c with
  | gated f c ih =>
    intro hc y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact ih hc z hz
  | dml t d =>
    intro _ y hy
    cases d with
    | merge a on cs =>
      simp only [Command.nodes, Dml.nodes, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact isMarked_part _ (.inl rfl)
      · exact isMarked_part _ (.inr rfl)
      · exact hd
    | _ => cases List.mem_singleton.1 hy; exact hd
  | create | empty => intro _ y hy; cases List.mem_singleton.1 hy; exact hd
  | query => intro _ y hy; cases List.mem_singleton.1 hy; exact hu _ (.head _)
  | drop => intro _ y hy; cases hy
  | assert q => intro hc; exact (hc q rfl).elim
  | set ns q =>
    intro _ y hy
    have several : y ∈ (⟨h, false, q, none⟩ : Node) :: (vers.zip q.output).zipIdx.map (nth h) → isMarked y.name = false := fun hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hu _ (.head _)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact hu _ (.tail _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)).1)
    match ns, hy with
    | [], hy => exact several hy
    | [_], hy => cases List.mem_singleton.1 hy; exact hd
    | _ :: _ :: _, hy => exact several hy

/-- The two nodes of an ASSERT. -/
theorem nodes_asserted {vers : List String} {h : String} {q : Stmt} : ∀ {c : Command}, c.asserted = some q →
    ∃ x y, (c.nodes vers h).1 = [x, y] ∧ x.name = h ∧ x.stmt = q ∧ y.name = checkName h (q.output.headD ("", Build.new 0 "" Build.boolT)).1
  | .gated f c, hc => by
    obtain ⟨x, y, h1, h2, h3, h4⟩ := nodes_asserted (vers := vers) (h := h) (c := c) hc
    exact ⟨x.under f _, y.under f _, by rw [Command.nodes, h1]; rfl, h2, h3, h4⟩
  | .assert _, hc => by cases hc; exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | .dml .., hc | .create .., hc | .empty .., hc | .drop .., hc | .set .., hc | .query .., hc => by cases hc

theorem write_marked {may : List String} {s s' : Names} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hw : c.write may s version h = .ok (ns, m, s')) : ∀ n ∈ h :: c.writes.map version, isMarked n = false := by
  unfold Command.write at hw
  simp only [bind, Except.bind, noScript, refuse] at hw
  repeat' split at hw
  all_goals first | (cases hw; done) | skip
  rename_i w4
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true] at w4
  exact w4.1.1.2.2.1

theorem Command.asserted_some {c : Command} {σ : String → String} {q : Stmt} (h : (c.rename σ).asserted = some q) : ∃ p, c.asserted = some p ∧ q = p.rename σ := by
  rw [c.asserted_rename] at h
  obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨p, h1, h2.symm⟩

/-- 意味: 文 `c` と、それから作ったノード `ns` について、印のある名前のノードが ASSERT だけのものであり（`MarksOf`）、ASSERT なら、条件の値を求めるノードと、それを確かめるノードがあること。 -/
def Paired (c : Command) (ns : List Node) : Prop :=
  MarksOf [c] ns ∧ ∀ q, c.asserted = some q → ∃ x ∈ ns, (∃ σ, x.stmt = q.rename σ) ∧ ∃ y ∈ ns, y.name = checkName x.name (q.output.headD ("", Build.new 0 "" Build.boolT)).1

theorem write_marks {may : List String} {s s' : Names} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hw : c.write may s version h = .ok (ns, m, s')) : Paired c ns := by
  have hu := write_marked hw
  obtain ⟨rfl, -, -, -, -, -, hn, -⟩ := write_spec hw
  cases ha : c.asserted with
  | none =>
    refine ⟨fun y hy hm => ?_, fun q hq => by rw [ha] at hq; cases hq⟩
    have := nodes_marked hu (c.rename s.now) (fun q hq => by obtain ⟨p, h1, -⟩ := Command.asserted_some hq; rw [ha] at h1; cases h1) y hy
    rw [this] at hm; cases hm
  | some q =>
    have hq : (c.rename s.now).asserted = some (q.rename s.now) := by rw [c.asserted_rename, ha]; rfl
    obtain ⟨x, y, h1, h2, h3, h4⟩ := nodes_asserted (vers := c.writes.map version) (h := h) hq
    have e : ((q.rename s.now).output.headD ("", Build.new 0 "" Build.boolT)).1 = (q.output.headD ("", Build.new 0 "" Build.boolT)).1 := rfl
    rw [e] at h4
    rw [h1]
    refine ⟨fun z hz hm => ⟨c, .head _, q, ha, h, ?_, ⟨x, .head _, h2⟩, fun w hw' hwn => ?_⟩, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [h2, hu _ (.head _)] at hm; cases hm
      · cases List.mem_singleton.1 hz; exact h4
    · rcases List.mem_cons.1 hw' with rfl | hz
      · exact ⟨_, h3⟩
      · cases List.mem_singleton.1 hz
        have := isMarked_checkName h (q.output.headD ("", Build.new 0 "" Build.boolT)).1
        rw [← h4, hwn, hu _ (.head _)] at this; cases this
    · cases ha.symm.trans hp
      exact ⟨x, .head _, ⟨_, h3⟩, y, .tail _ (.head _), by rw [h2]; exact h4⟩

private theorem asserted_creates {c : Command} {x : String × CreateMode × Bool} (h : c.creates = some x) : c.asserted = none := by
  cases c <;> first | rfl | cases h

theorem step_marks {may : List String} {s s' : Names} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hs : c.step may s version h = .ok (ns, m, s')) : Paired c ns ∧ (∀ x ∈ ns, x.name ∉ s.used) ∧ (∀ x ∈ ns, x.name ∈ s'.used) ∧ ∀ n ∈ s.used, n ∈ s'.used := by
  have none_ : c.asserted = none → Paired c [] := fun h => ⟨nofun, fun q hq => by rw [h] at hq; cases hq⟩
  have one : c.write may s version h = .ok (ns, m, s') → Paired c ns ∧ (∀ x ∈ ns, x.name ∉ s.used) ∧ (∀ x ∈ ns, x.name ∈ s'.used) ∧ ∀ n ∈ s.used, n ∈ s'.used := fun hw => by
    refine ⟨write_marks hw, ?_⟩
    obtain ⟨rfl, -, rfl, -, -, -, -, -, h1, -⟩ := write_spec hw
    exact ⟨fun x hx => h1 _ (List.mem_map_of_mem hx), fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx), fun n hn => List.mem_append_right _ hn⟩
  unfold Command.step at hs
  split at hs
  · repeat' split at hs
    all_goals first | (cases hs; done) | (cases hs; exact ⟨none_ rfl, nofun, nofun, fun _ h => h⟩) | (cases hs; rename_i hc _ _; cases hc; done) | (cases hs; rename_i hc _ _; exact ⟨none_ (asserted_creates hc), nofun, nofun, fun _ h => h⟩)
  all_goals
    repeat' split at hs
    all_goals first | exact one hs | (cases hs; done) | (cases hs; exact ⟨none_ rfl, nofun, nofun, fun _ h => h⟩) | (cases hs; rename_i hc _ _; cases hc; done) | (cases hs; rename_i hc _ _; exact ⟨none_ (asserted_creates hc), nofun, nofun, fun _ h => h⟩)

/-- **What marks a check is the ASSERT that it was made for.**

題名: 文の並びから作ったノードのうち、宣言されたキーを確かめるために Flowtract が加えたものとして扱うのは、並びの中の、そのための ASSERT の問い合わせだけであり、そのような ASSERT の問い合わせは、どれもそう扱う

著者の問い合わせの列に `$key` という名前が付いていても、確かめるものとしては扱わない。

変数:
* `may` — 書いてよいテーブル
* `others` — `target` のほかに書いてよいテーブルと、その最後の版の名前
* `target`、`final` — 対象のテーブルと、その最後の版の名前
* `i` — 最初の文の番号
* `s`、`s'` — 文の並びの前と後に分かっていること
* `cs` — 文の並び
* `ns`、`ms` — 作ったノードと、文ごとの、式を計算するノードの名前 -/
theorem steps_keyed {may : List String} {others : List (String × String)} {target final : String} {i : Nat} {s s' : Names} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.steps may others target final i s cs = .ok (ns, ms, s')) :
    (∀ x ∈ ns, x.keyedIn ns = true → ∃ c ∈ cs, c.checksKey = true ∧ ∃ q, c.asserted = some q ∧ ∃ σ, x.stmt = q.rename σ) ∧
    ∀ c ∈ cs, c.checksKey = true → ∃ x ∈ ns, x.keyedIn ns = true ∧ ∃ q, c.asserted = some q ∧ ∃ σ, x.stmt = q.rename σ := by
  have key : ∀ {cs : List Command} {i s ns ms}, Script.steps may others target final i s cs = .ok (ns, ms, s') →
      MarksOf cs ns ∧ (∀ c ∈ cs, ∀ q, c.asserted = some q → ∃ x ∈ ns, (∃ σ, x.stmt = q.rename σ) ∧ ∃ y ∈ ns, y.name = checkName x.name (q.output.headD ("", Build.new 0 "" Build.boolT)).1) ∧
        ∀ x ∈ ns, x.name ∉ s.used := by
    intro cs
    induction cs with
    | nil => intro i s ns ms h; cases h; exact ⟨nofun, nofun, nofun⟩
    | cons c cs ih =>
      intro i s ns ms h
      simp only [Script.steps, bind, Except.bind] at h
      split at h
      · cases h
      rename_i v h1
      split at h
      · cases h
      rename_i v' h2
      cases h
      obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := step_marks (ns := v.1) (m := v.2.1) (s' := v.2.2) h1
      obtain ⟨b1, b2, b3⟩ := ih h2
      have apart : ∀ x ∈ v.1, ∀ y ∈ v'.1, x.name ≠ y.name := fun x hx y hy e => b3 y hy (e ▸ a4 x hx)
      refine ⟨fun y hy hm => ?_, fun d hd q hq => ?_, fun x hx => (List.mem_append.1 hx).elim (a3 x) fun hx hu => b3 x hx (a5 _ hu)⟩
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨d, hd, q, h3, n, h4, ⟨x, hx, hn⟩, h5⟩ := a1 y hy hm
          obtain rfl := List.mem_singleton.1 hd
          exact ⟨_, .head _, q, h3, n, h4, ⟨x, List.mem_append_left _ hx, hn⟩, fun w hw e => (List.mem_append.1 hw).elim (h5 w · e) fun hw => absurd (hn.trans e.symm) (apart x hx w hw)⟩
        · obtain ⟨d, hd, q, h3, n, h4, ⟨x, hx, hn⟩, h5⟩ := b1 y hy hm
          exact ⟨d, .tail _ hd, q, h3, n, h4, ⟨x, List.mem_append_right _ hx, hn⟩, fun w hw e => (List.mem_append.1 hw).elim (fun hw => absurd (e.trans hn.symm) (apart w hw x hx)) (h5 w · e)⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · obtain ⟨x, hx, h3, y, hy, h4⟩ := a2 q hq
          exact ⟨x, List.mem_append_left _ hx, h3, y, List.mem_append_left _ hy, h4⟩
        · obtain ⟨x, hx, h3, y, hy, h4⟩ := b2 d hd q hq
          exact ⟨x, List.mem_append_right _ hx, h3, y, List.mem_append_right _ hy, h4⟩
  obtain ⟨a, b, -⟩ := key h
  refine ⟨fun x hx hk => ?_, fun c hc hk => ?_⟩
  · simp only [Node.keyedIn, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hk
    obtain ⟨h1, y, hy, e⟩ := hk
    have hm : isMarked y.name = true := by rw [e]; exact List.any_eq_true.2 ⟨keyMark, by simp [checkMarks], by rw [List.isSuffixOf_iff_suffix, String.toList_append]; exact List.suffix_append _ _⟩
    obtain ⟨c, hc, q, hq, n, h2, -, h3⟩ := a y hy hm
    obtain ⟨σ, h4⟩ := h3 x hx (checkName_parts (by simp [checkMarks]) (h2.symm.trans e)).1.symm
    refine ⟨c, hc, Command.checksKey_iff.2 ⟨q, hq, ?_⟩, q, hq, σ, h4⟩
    rw [h4] at h1; exact h1
  · obtain ⟨q, hq, h1⟩ := Command.checksKey_iff.1 hk
    obtain ⟨x, hx, ⟨σ, h2⟩, y, hy, h3⟩ := b c hc q hq
    refine ⟨x, hx, ?_, q, hq, σ, h2⟩
    simp only [Node.keyedIn, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨by rw [h2]; exact h1, y, hy, h3.trans ?_⟩
    have : (q.output.headD ("", Build.new 0 "" Build.boolT)).1 = keyColumn := by
      simp only [Stmt.checksKey, beq_iff_eq] at h1
      cases ho : q.output with
      | nil => rw [ho] at h1; cases h1
      | cons o l => rw [ho] at h1; exact (List.cons.inj h1).1
    rw [this]; rfl

/-! ## The statements an author writes -/

/-- 意味: 並びのどの文も、宣言されたキーを確かめるために Flowtract が加えたものとは扱わないこと。 -/
def Unkeyed (cs : List Command) : Prop := ∀ c ∈ cs, c.checksKey = false

private theorem unkeyed_nil : Unkeyed [] := nofun

private theorem unkeyed_cons {c : Command} {cs : List Command} (h : c.checksKey = false) (hs : Unkeyed cs) : Unkeyed (c :: cs) := fun d hd => (List.mem_cons.1 hd).elim (· ▸ h) (hs d)

private theorem unkeyed_append {a b : List Command} (ha : Unkeyed a) (hb : Unkeyed b) : Unkeyed (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

private theorem unkeyed_drop {b : Prop} [Decidable b] {n : String} {q : Bool} : Unkeyed (if b then [Command.drop n q] else []) := by
  split
  · exact unkeyed_cons rfl unkeyed_nil
  · exact unkeyed_nil

private theorem passOver_unkeyed {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Yields (fun y => Unkeyed y.1) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact unkeyed_nil)

private theorem setOptions_unkeyed {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Yields (fun y => Unkeyed y.1) (s.setOptions place view name actions quiet) := by
  intro r h
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact passOver_unkeyed r h

private theorem alterOf_unkeyed {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Yields (fun y => Unkeyed y.1) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact unkeyed_nil
    · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    obtain ⟨⟨cs, moved⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    cases h
    dsimp only
    repeat' split
    all_goals first
      | exact unkeyed_nil
      | exact unkeyed_cons rfl unkeyed_nil
      | exact unkeyed_cons rfl (unkeyed_cons rfl unkeyed_nil)

private theorem createOf_unkeyed {s : Scope} {c : RawTable} : Yields (fun y => Unkeyed y.1) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  have key : ∀ {b : Prop} [Decidable b] {n : String} {cs : List Command} {a : Scope}, Unkeyed cs → Unkeyed ((if b then [Command.drop n true] else []) ++ cs, a).1 := fun h => unkeyed_append unkeyed_drop h
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      exact key (unkeyed_cons rfl unkeyed_nil)
    · nofun
  · refine yields_bind fun y hy => yields_bind fun u _ => ?_
    split
    · exact yields_ok (key (unkeyed_cons rfl unkeyed_nil))
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok (key (unkeyed_cons rfl unkeyed_nil))) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (key (unkeyed_cons rfl (unkeyed_cons rfl unkeyed_nil)))

/-- **A statement an author writes is never taken for a check Flowtract added.** Not by the names of its columns either: the key column stands only in an ASSERT, and the ASSERT of an author gives its value a name of its own.

題名: 著者の書いたどの文も、宣言されたキーを確かめるために Flowtract が加えたものとは扱わない

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 読んだ文。例: ``SELECT x AS `$key` FROM t``
* `r` — 実行する文の並びと、文の後に見えるもの -/
theorem commands_unkeyed {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {r : List Command × Scope} (h : st.commands s place joined = .ok r) :
    ∀ c ∈ r.1, c.checksKey = false := by
  have one : ∀ {c : Command}, c.checksKey = false → Unkeyed [c] := fun h => unkeyed_cons h unkeyed_nil
  have dropped : ∀ {b : Nat} {i : Scan} {es : List Expr}, Unkeyed (onDropped b i es) := by
    intro b i es
    unfold onDropped
    dsimp only
    split
    · exact unkeyed_nil
    · exact one rfl
  have idle : ∀ {t : Target} {d : Dml}, Unkeyed (t.beside d) := by
    intro t d
    unfold Target.beside
    dsimp only
    split
    · exact dropped
    · repeat' apply unkeyed_append
      all_goals first | exact dropped | (split <;> first | exact unkeyed_nil | exact one rfl)
    · exact unkeyed_nil
  change Unkeyed r.1
  unfold RawStmt.commands at h
  split at h
  · cases h; exact one rfl
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact one rfl
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h; exact one rfl
    · cases h
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact unkeyed_append idle (one rfl)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact one rfl
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h; exact unkeyed_append idle (one rfl)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    cases h; exact one rfl
  · split at h
    · unfold Scope.passOver at h
      repeat' split at h
      all_goals first | (cases h; exact unkeyed_nil) | cases h
    · split at h
      · exact (Scope.beginOf_ok h).1 ▸ unkeyed_nil
      · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
        exact createOf_unkeyed y h1
  · exact functionOf_nil r h ▸ unkeyed_nil
  · dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := dropObject_ok h; exact unkeyed_nil
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h
      exact unkeyed_append unkeyed_drop (one rfl)
  · cases h
    refine one ?_
    simp only [Command.checksKey, Command.ungated, Stmt.checksKey, List.map_cons, List.map_nil]
    split <;> decide
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · exact passOver_unkeyed r h
  · split at h
    · exact setOptions_unkeyed r h
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact alterOf_unkeyed y h1
  · exact setOptions_unkeyed r h
  · split at h
    · cases h
    · exact passOver_unkeyed r h
  · rw [filesOf_ok h]; exact unkeyed_nil
  · rw [modelOf_ok h]
    rename_i c
    intro x hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
  · rw [asideOf_ok h]
    unfold RawAside.queries
    split
    · exact one rfl
    · exact unkeyed_nil

end Flowtract.GoogleSql.Tree
