import Flowtract.GoogleSql.Tree.Script.Plan

/-!
# Flowtract.GoogleSql.Tree.Script.Lone — statements that make one view, and nothing else

An operation that makes a logical view becomes one query, the one of the view. `loneQuery?` finds it among the statements **as they were read**, before anything about rows that expire is written
into them, and `lone_node`: the node into which the written statements were turned is that query, with the losses of the tables it reads in each of its scans, and nothing else.
-/

namespace Flowtract.GoogleSql.Tree

/-- **The query of the view that the statements make.** Only statements that drop something come before it. None of the tables they drop is one whose rows expire (`outs`): such a table could not
be read afterwards, and the losses are written into every scan only while no statement has touched it.

意味: 文の並びが初めに作るものの問い合わせ。その前にあるのは、消す文だけである。消す文が、行の消えうるテーブル `outs` を消すか、作る文が、在ればそのままにするもの（IF NOT EXISTS）で、前から在ると分かっているか、ほかの文が先にあれば「なし」。`outs` に、再帰の作業テーブルの名前があるときも「なし」。
`has` は、名前と、スクリプトの間だけのものかどうかから、最初の文の前に在るかどうか。 -/
def loneQuery? (outs : List Fading) (has : String → Bool → Option Bool) : List Command → Option Stmt
  | .drop n _ :: cs => if outs.any (·.table == n) then none else loneQuery? outs has cs
  | .create n mode p q :: _ => if mode == .keep && has n p == some true || outs.any (·.table == Core.workName) then none else some q
  | _ => none

/-- 意味: 前に消す文だけがあるとき、分かっていること。どのテーブルも、作っても変えてもおらず、`outs` のテーブルは、消していない。 -/
structure Known.Bare (outs : List Fading) (k : Known) : Prop where
  table : ∀ n, k.table n = none
  used : ∀ f ∈ outs, k.used f.table = false

theorem Known.Bare.added {outs : List Fading} {k : Known} (h : k.Bare outs) (names : List String) (age : String → Schema.Expiry) : addedIn names age outs k = outs := by
  have h1 : (names.flatMap fun n => ((k.table n).bind (Target.fading (age n))).toList) = [] := List.flatMap_eq_nil_iff.2 fun n _ => by rw [h.table]; rfl
  rw [addedIn, h1, List.nil_append]
  exact List.filter_eq_self.2 fun f hf => by simp [h.used f hf]

/-- 題名: 文の並びが 1 つのノードになるなら、そのノードの問い合わせは、読んだ文のうち、初めに作る文の問い合わせに、行の消えうるテーブルの走査ごとの欠けを書き加えたものである

変数:
* `names`、`age` — 期限のあるかもしれないテーブルと、その期限。`outs`: 読むだけのテーブルの、消えうる行
* `cs` — 読んだ文。`k`: 最初の文の前に分かっていること
* `s` — 翻訳が、最初の文の前に知っていること。`x`: 直したノード
* `q` — 初めに作る文の問い合わせ。`hh`: 最初の文の前に在ると分かっているものは、`has` も在るとする -/
theorem lone_node {names may : List String} {age : String → Schema.Expiry} {outs : List Fading} {others : List (String × String)} {target final : String} {has : String → Bool → Option Bool} {q : Stmt} :
    ∀ {cs : List Command} {k : Known} {i : Nat} {s s' : Names} {x : Node} {ms : List String}, k.Bare outs → (∀ n p, s.there n p = some true → has n p = some true) → loneQuery? outs has cs = some q →
      Script.steps may others target final i s ((planOf [] names age outs k cs).flatMap Frame.written) = .ok ([x], ms, s') → x.stmt = (q.lossy outs).rename s.now ∧ x.stmt.asRead = false ∧ s.now Core.workName = Core.workName
  | [], _, _, _, _, _, _, _, _, hq, _ => by cases hq
  | c :: cs, k, i, s, s', x, ms, hk, hh, hq, hs => by
    rw [planOf, List.flatMap_cons] at hs
    cases c with
    | drop n quiet =>
      simp only [loneQuery?] at hq
      split at hq
      · cases hq
      rename_i hn
      have hw : (⟨.drop n quiet, [addedIn names age outs k], addedAfter names age k (.drop n quiet)⟩ : Frame).written = [.drop n quiet] := by
        have : addedAfter names age k (.drop n quiet) = [] := List.flatMap_eq_nil_iff.2 fun m _ => by
          simp only [Command.leaves, hk.table, ite_self, goes]; rfl
        rw [Frame.written, this]; rfl
      rw [hw, List.singleton_append] at hs
      unfold Script.steps at hs
      obtain ⟨⟨n1, m1, s1⟩, h1, hs⟩ := bind_ok.1 hs
      obtain ⟨⟨n2, m2, s2⟩, h2, hs⟩ := bind_ok.1 hs
      have hx : n1 ++ n2 = [x] := congrArg (·.1) (Except.ok.inj hs)
      simp only [Command.step, noScript, refuse] at h1
      split at h1
      · cases h1
      split at h1
      · cases h1
        cases hx
        have := lone_node (cs := cs) (k := k.after [] (.drop n quiet)) ?_ ?_ hq h2
        · exact this
        · refine ⟨fun m => ?_, fun f hf => ?_⟩
          · simp only [Known.after, Command.leaves, hk.table, ite_self]
          · have : f.table ≠ n := fun e => hn (List.any_eq_true.2 ⟨f, hf, by simp [e]⟩)
            simp [Known.after, hk.used f hf, Command.touches, Command.writes, Command.dropped, this]
        · intro m p h
          refine hh m p ?_
          by_cases e : m = n
          · subst e; simp [Names.there] at h
          · simpa [Names.there, List.lookup_cons, beq_eq_false_iff_ne.2 e] using h
      · cases h1
    | create n mode p q0 =>
      simp only [loneQuery?] at hq
      split at hq
      · cases hq
      rename_i hn
      cases hq
      have hw : (⟨.create n mode p q, [addedIn names age outs k], addedAfter names age k (.create n mode p q)⟩ : Frame).written =
          .create n mode p (q.lossy outs) :: (addedAfter names age k (.create n mode p q)).map fun x => x.1.loseRows x.2 := by
        rw [Frame.written, hk.added]; rfl
      rw [hw, List.cons_append] at hs
      unfold Script.steps at hs
      obtain ⟨⟨n1, m1, s1⟩, h1, hs⟩ := bind_ok.1 hs
      obtain ⟨⟨n2, m2, s2⟩, h2, hs⟩ := bind_ok.1 hs
      have hx : n1 ++ n2 = [x] := congrArg (·.1) (Except.ok.inj hs)
      have go : ∀ {v h}, Command.write may s v h (.create n mode p (q.lossy outs)) = .ok (n1, m1, s1) → x.stmt = (q.lossy outs).rename s.now ∧ x.stmt.asRead = false ∧ s.now Core.workName = Core.workName := by
        intro v h h1
        unfold Command.write at h1
        simp only [bind, Except.bind, noScript, refuse] at h1
        split at h1
        · cases h1
        split at h1
        · cases h1
        split at h1
        · cases h1
        split at h1
        · cases h1
        split at h1
        · cases h1
        rename_i h3 h4 _
        cases h1
        cases hx
        refine ⟨rfl, ?_, ?_⟩
        · simp only [Command.rename, Command.sound, Stmt.kept] at h3
          simp_all
        · simp_all
      simp only [Command.step, Command.creates] at h1
      split at h1
      · exact go h1
      split at h1
      · rename_i h3 h4
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
        exact absurd (by simp [h4.1, hh _ _ h4.2]) hn
      · cases h1
    | _ => cases hq

/-- No table that loses rows has the name of the working table of a recursion. -/
theorem loneQuery_work {outs : List Fading} {has : String → Bool → Option Bool} {q : Stmt} : ∀ {cs : List Command}, loneQuery? outs has cs = some q → outs.find? (·.table = Core.workName) = none
  | [], h => by cases h
  | c :: cs, h => by
    cases c with
    | drop => simp only [loneQuery?] at h; split at h; · cases h
              exact loneQuery_work h
    | create =>
      simp only [loneQuery?] at h
      split at h
      · cases h
      · rename_i hn
        simp only [Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and, beq_iff_eq] at hn
        exact List.find?_eq_none.2 fun f hf => by simpa using hn.2 f hf
    | _ => cases h

/-- 題名: 操作の書いた文の並びが 1 つのノードになるなら、そのノードの問い合わせは、読んだ文の、ビューを作る問い合わせに、行の消えうるテーブルの走査ごとの欠けを書き加えたものである

変数:
* `others`、`target`、`start` — 書いてよいほかのテーブル、途中の名前の頭に付ける名前、最初の文の前に分かっていること
* `cs` — 読んだ文。`q`: その、ビューを作る問い合わせ
* `outs` — 読むテーブルの、消えうる行。`x`: 直したノード -/
theorem tables_lone {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {others : List (String × String)} {start s' : Names} {target : String} {cs : List Command} {x : Node} {ms : List String} {q : Stmt}
    (hq : loneQuery? outs start.there cs = some q) (h : Script.tables others start target ((planOf [] names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs).flatMap Frame.written) = .ok ([x], ms, s')) :
    x.stmt = (q.lossy outs).rename start.now ∧ x.stmt.asRead = false ∧ start.now Core.workName = Core.workName := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  exact lone_node ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun _ _ h => h) hq ‹_›

end Flowtract.GoogleSql.Tree
