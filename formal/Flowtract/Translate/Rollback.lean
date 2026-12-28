import Flowtract.Translate.Variables
import Flowtract.GoogleSql.Tree.Script.Aim
import Flowtract.GoogleSql.Tree.Script.Columns

/-!
# Flowtract.Translate.Rollback — every ROLLBACK of a script that was read puts back what the transaction changed

`WrittenItems.rollback` finds, for a ROLLBACK among the statements of a job, the BEGIN before it and the statements between them, as they were read. `Script.rollback` puts
`Tree.rolled_back` on top of it: in every run that succeeds, the tables are behind the ROLLBACK as they were at the BEGIN. `Written.job` finds the statements of a job, and that no
transaction is open before them.
-/

namespace Flowtract.GoogleSql.Tree

theorem read_undoing {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) : x.2.undoing = it.undoing s := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · obtain ⟨y, _, h2⟩ := bind_ok.1 h
    split at h2
    · cases h2
    · cases h2; rfl

theorem original_steps {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {os : List Original} {ds : List (String × FunDef)}
    (h : it.original env s m = .ok (os, ds)) :
    (∃ read x, it.steps env s m read = .ok x ∧ os = withoutBeside x.1) ∧ ∀ ss, s.undoing = some ss → ∀ o ∈ os, o.undoable ss = true := by
  unfold Script.Item.original Script.Item.originalBy at h
  obtain ⟨x, h1, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · cases h
  · rename_i h2
    cases h
    refine ⟨⟨_, x, h1, rfl⟩, fun ss e => ?_⟩
    simpa [e] using h2

theorem toUndo_made {s : Scope} {ts : List String} {ss : List Saved} (h : s.toUndo ts = .ok ss) : Saved.Made ts ss := by
  unfold Scope.toUndo at h
  obtain ⟨x, h2, h⟩ := bind_ok.1 h
  split at h
  · rename_i h1
    cases h
    refine ⟨Saved.fineB_ok h1, (mapV_same (g := (·.target.name)) (k := (·.1)) (fun a b hb => ?_) h2).trans (by simp),
      (mapV_same (g := (·.kept)) (k := (Saved.nameAt ·.2)) (fun a b hb => ?_) h2).trans ?_⟩
    · split at hb
      · cases hb
      · rename_i t ht
        split at hb
        · cases hb
        · cases hb
          exact by simpa using List.find?_some ht
    · split at hb
      · cases hb
      · split at hb
        · cases hb
        · cases hb; rfl
    · have : ts.zipIdx.map (Saved.nameAt ·.2) = (ts.zipIdx.map (·.2)).map Saved.nameAt := by rw [List.map_map]; rfl
      rw [this, List.zipIdx_map_snd, List.range_eq_range']
  · cases h

theorem withoutBeside_copies {ss : List Saved} {f : Saved → Command} (hf : ∀ s, ∃ n p q, f s = .create n .replace p q) :
    withoutBeside (ss.map fun s => .other (f s)) = ss.map fun s => .other (f s) := by
  unfold withoutBeside
  split
  · rename_i h
    obtain ⟨o, h1, h2⟩ := List.any_eq_true.1 h
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨n, p, q, e⟩ := hf s
    rw [e] at h2; cases h2
  · rfl

theorem withoutBeside_none {os : List Original} (h : ∀ o ∈ os, (match o with | .other (.dml ..) => true | _ => false) = false) : withoutBeside os = os := by
  unfold withoutBeside
  split
  · rename_i h'
    obtain ⟨o, h1, h2⟩ := List.any_eq_true.1 h'
    exact absurd (h2.symm.trans (h o h1)) (by decide)
  · rfl

/-- What the condition of a branch makes of the statements: statements that touch the same tables. -/
theorem behind_from {s : Scope} {it : Script.Item} {os gs : List Original} (h : it.behind s os = .ok gs) : ∀ g ∈ gs, ∃ o ∈ os, g.touches = o.touches := by
  have same : ∀ {f : String} {o : Original}, (o.under f).touches = o.touches := fun {f o} => by cases o <;> rfl
  unfold Script.Item.behind at h
  split at h
  · cases h; exact fun g hg => ⟨g, hg, rfl⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
    intro g hg
    obtain ⟨o, ho, h⟩ := List.mem_flatMap.1 hg
    refine ⟨o, ho, ?_⟩
    cases o with
    | set a =>
      dsimp only [Scope.declaresUnder] at h
      split at h
      · cases List.mem_singleton.1 h; rfl
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · rfl
          · cases List.mem_singleton.1 h; rfl
        · cases List.mem_singleton.1 h; rfl
    | _ => cases List.mem_singleton.1 h; exact same
  · cases h
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    exact ⟨o, ho, same⟩

theorem behind_undoable {s : Scope} {it : Script.Item} {os gs : List Original} {ss : List Saved} (h : it.behind s os = .ok gs) (ho : ∀ o ∈ os, o.undoable ss = true) :
    ∀ g ∈ gs, g.undoable ss = true := fun g hg => by
  obtain ⟨o, h1, h2⟩ := behind_from h g hg
  unfold Original.undoable
  rw [h2]; exact ho o h1

/-- Statements that take no condition are read as they stand. -/
theorem behind_same {s : Scope} {it : Script.Item} {os gs : List Original} (h : it.behind s os = .ok gs) (hn : ∀ o ∈ os, o.gates = false) : gs = os := by
  cases os with
  | nil => exact List.eq_nil_iff_forall_not_mem.2 fun g hg => by obtain ⟨_, h1, _⟩ := behind_from h g hg; cases h1
  | cons o os =>
    unfold Script.Item.behind at h
    split at h
    · cases h; rfl
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i h1; exact absurd (by simp [hn o List.mem_cons_self]) h1

/-- The same where one of them takes no condition. -/
theorem behind_kept {s : Scope} {it : Script.Item} {os gs : List Original} (h : it.behind s os = .ok gs) {o : Original} (ho : o ∈ os) (hn : o.gates = false) : gs = os := by
  unfold Script.Item.behind at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i h1; exact absurd (List.all_eq_false.2 ⟨o, ho, by simp [hn]⟩) h1

theorem begin_original {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {os : List Original} {ds : List (String × FunDef)} {ts : List String}
    (h : it.original env s m = .ok (os, ds)) (hk : it.kind = .transaction true (some ts)) :
    ∃ ss, it.undoing s = some ss ∧ Saved.Made ts ss ∧ os = ss.map fun s => .other s.save := by
  obtain ⟨⟨read, x, h1, rfl⟩, _⟩ := original_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  split at h1
  · rename_i e _; cases e
  · rename_i e1 _
    cases e1
    obtain ⟨y, h2, h3⟩ := bind_ok.1 h1
    cases h3
    obtain ⟨ss, h4, rfl⟩ := map_ok.1 h2
    exact ⟨ss, by simp [Script.Item.undoing, hk, h4, Except.toOption], toUndo_made h4, withoutBeside_copies fun s => ⟨_, _, _, rfl⟩⟩
  · rename_i e _ _; cases e
  · obtain ⟨y, h2, -⟩ := bind_ok.1 h1; cases h2

/-- A ROLLBACK is read as the statements that put the kept rows back, and behind them only checks of keys. -/
theorem end_original {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {os : List Original} {ds : List (String × FunDef)} {ts : List String}
    (h : it.original env s m = .ok (os, ds)) (hk : it.kind = .transaction false (some ts)) :
    ∃ ss cs, s.undoing = some ss ∧ os = (ss.map fun s => .other s.back) ++ cs ∧ ∀ o ∈ cs, ∃ q, o = .other (.assert q) := by
  obtain ⟨⟨read, x, h1, rfl⟩, _⟩ := original_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  split at h1
  · rename_i e _; cases e
  · rename_i e _ _; cases e
  · rename_i ss _ _ e
    obtain ⟨y, h2, h3⟩ := bind_ok.1 h1
    cases h3
    cases hb : s.backs ss with
    | error _ => rw [hb] at h2; cases h2
    | ok bs =>
    rw [hb] at h2
    unfold Scope.backs at hb
    split at hb
    · cases hb
      cases h2
      refine ⟨ss, _, e, withoutBeside_none fun o ho => ?_, fun o ho => ?_⟩
      · rcases List.mem_append.1 ho with ho | ho
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ho; rfl
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ho
          obtain ⟨q, rfl⟩ := keyChecks_asks hc
          rfl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ho
        obtain ⟨q, rfl⟩ := keyChecks_asks hc
        exact ⟨q, rfl⟩
    · cases hb
  · obtain ⟨y, h2, -⟩ := bind_ok.1 h1; cases h2

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Meaning Tables State Original VarTypes Saved)

/-- 意味: トランザクションの始まりでも終わりでもない文であること。 -/
def Plain (it : GoogleSql.Tree.Script.Item) : Prop := ∀ b u, it.kind ≠ .transaction b u

theorem undoing_plain {s : Scope} {it : GoogleSql.Tree.Script.Item} (h : Plain it) : it.undoing s = s.undoing := by
  unfold GoogleSql.Tree.Script.Item.undoing
  split
  · rename_i e; exact absurd e (h _ _)
  · rename_i e; exact absurd e (h _ _)
  · rfl

/-- 意味: 読んだ文の並び `ws` の中で、`begins` が `ss` の行を控え、`mid` が `ss` と変数のテーブルのほかは変えず、`ends` が控えた行を戻すこと。`ts` は、元に戻すテーブルの名前。 -/
structure Undone (ts : List String) (ss : List Saved) (begins mid ends : List (VarTypes × Original)) : Prop where
  made : Saved.Made ts ss
  begins : begins.map (·.2) = ss.map fun s => .other s.save
  mid : ∀ w ∈ mid, w.2.undoable ss = true
  ends : ends.map (·.2) = ss.map fun s => .other s.back

/-- Seen from the ROLLBACK `e`: the transaction was open before the first of the statements, or its BEGIN is one of them. -/
theorem WrittenItems.back {t : Desk} {j : Nat} {e : GoogleSql.Tree.Script.Item} {u : List String} (he : e.kind = .transaction false (some u))
    {rest : List GoogleSql.Tree.Script.Item} : ∀ {pre : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {ws : List (VarTypes × Original)},
    WrittenItems t j k s (pre ++ e :: rest) ws →
      (∃ ss m ends r, s.undoing = some ss ∧ ws = m ++ (ends ++ r) ∧ (∀ it ∈ pre, Plain it) ∧ (∀ w ∈ m, w.2.undoable ss = true) ∧
        ends.map (·.2) = ss.map fun s => .other s.back) ∨
      ∃ p a q ts ss w0 begins m ends r, pre = p ++ a :: q ∧ a.kind = .transaction true (some ts) ∧ (∀ it ∈ q, Plain it) ∧
        ws = w0 ++ (begins ++ (m ++ (ends ++ r))) ∧ WrittenItems t j k s p w0 ∧ Undone ts ss begins m ends
  | [], k, s, ws, h => by
    cases h with
    | @cons _ _ _ _ _ _ _ _ os ds gs ws h1 h2 h3 h4 hg h5 =>
      obtain ⟨ss, cs, h6, rfl, _⟩ := GoogleSql.Tree.end_original h4 he
      cases ss with
      | nil => exact .inl ⟨[], [], [], _, h6, rfl, nofun, nofun, rfl⟩
      | cons x ss =>
        cases GoogleSql.Tree.behind_kept hg (o := .other x.back) (by simp) rfl
        rw [List.map_append, List.append_assoc]
        exact .inl ⟨x :: ss, [], ((x :: ss).map fun s => .other s.back).map fun o => (GoogleSql.Tree.typesOf (s.hiding e.hides).types ds, o), _, h6, rfl, nofun, nofun, by
          simp only [List.map_map]; rfl⟩
  | i :: pre, k, s, ws, h => by
    cases h with
    | @cons _ _ _ _ _ _ _ s' os ds gs ws h1 h2 h3 h4 hg h5 =>
      have hu : s'.undoing = i.undoing s := GoogleSql.Tree.read_undoing (Desk.reads_ok h3)
      rcases WrittenItems.back he h5 with ⟨ss, m, ends, r, a1, rfl, a2, a3, a4⟩ | ⟨p, a, q, ts, ss, w0, begins, m, ends, r, rfl, a1, a2, rfl, a3, a4⟩
      · by_cases hp : Plain i
        · refine .inl ⟨ss, gs.map (fun o => (GoogleSql.Tree.typesOf (s.hiding i.hides).types ds, o)) ++ m, ends, r, by rw [← undoing_plain hp, ← hu, a1], by simp only [List.append_assoc], ?_, ?_, a4⟩
          · intro it hit; exact (List.mem_cons.1 hit).elim (fun e => e ▸ hp) (a2 it)
          · intro w hw
            rcases List.mem_append.1 hw with hw | hw
            · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
              exact GoogleSql.Tree.behind_undoable hg ((GoogleSql.Tree.original_steps h4).2 ss (by rw [← undoing_plain hp, ← hu, a1])) o ho
            · exact a3 w hw
        · obtain ⟨b, v, hk⟩ : ∃ b v, i.kind = .transaction b v := Classical.byContradiction fun h => hp fun b v e => h ⟨b, v, e⟩
          rw [hu] at a1
          match b, v, hk with
          | true, some ts, hk =>
            obtain ⟨ss', b1, b2, rfl⟩ := GoogleSql.Tree.begin_original h4 hk
            cases a1.symm.trans b1
            cases GoogleSql.Tree.behind_same hg fun o ho => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 ho; rfl
            exact .inr ⟨[], i, pre, ts, ss, [], _, m, ends, r, rfl, hk, a2, rfl, .nil, b2, by simp [Function.comp_def], a3, a4⟩
          | true, none, hk => simp [GoogleSql.Tree.Script.Item.undoing, hk] at a1
          | false, _, hk => simp [GoogleSql.Tree.Script.Item.undoing, hk] at a1
      · exact .inr ⟨i :: p, a, q, ts, ss, _, begins, m, ends, r, rfl, a1, a2, (List.append_assoc ..).symm, .cons h1 h2 h3 h4 hg a3, a4⟩

/-- **Every ROLLBACK of a script that was read puts back what the transaction changed.**

題名: 読めたスクリプトのどの `ROLLBACK` にも、対応するトランザクションの始まりがその前に在り、正常に終わった実行では、変数のテーブルと、行を控えるテーブルを除き、`ROLLBACK` の後のどのテーブルの内容も、トランザクションの始まりの時に
読めるものである

控えるテーブルの名前は、このトランザクションのために Flowtract が付けた `flowtract_saved_0` からの番号で、その数は、元に戻すテーブルの数と同じである（`Saved.Made`）。スクリプトに書かれた名前がこれを含めば、断ってある。
成り立たなくなるのは、間の文が `ts` に無い名前のテーブルを変えるか、控えた行が戻らないときである。

始まりと終わりの間の文が変えるテーブルは、書かれた文字列からではなく、読んだ文から確かめてある（`Tree.Original.undoable`）。

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — ジョブの番号
* `k` — 最初の文の番号
* `s` — 最初の文の前に見えるもの
* `pre` — `ROLLBACK` より前の文
* `e` — `ROLLBACK`
* `u` — 書かれた文字列から見つけた、元に戻すテーブルの名前
* `rest` — `ROLLBACK` より後の文
* `ws` — 変数と関数の呼び出しを残したまま読んだ文と、文ごとの関数の意味
* `E` — スクリプトの前にテーブルがあるか
* `S` — スクリプトの前のテーブルの内容
* `st` — 始まりの状態
* `st'` — 終わりの状態 -/
theorem WrittenItems.rollback {t : Desk} {j k : Nat} {s : Scope} {pre rest : List GoogleSql.Tree.Script.Item} {e : GoogleSql.Tree.Script.Item} {u : List String}
    {ws : List (Meaning × VarTypes × Original)} (h : WrittenItems t j k s (pre ++ e :: rest) (ws.map (·.2))) (hs : s.undoing = none)
    (he : e.kind = .transaction false (some u)) {E : String → Option Bool} {S : Meaning → Tables} {st st' : State} (hr : Original.Ev E S st ws (st', none)) :
    ∃ (p : List GoogleSql.Tree.Script.Item) (a : GoogleSql.Tree.Script.Item) (q : List GoogleSql.Tree.Script.Item) (ts : List String) (ss : List Saved)
      (before inside after : List (Meaning × VarTypes × Original)) (st0 st1 : State), pre = p ++ a :: q ∧ a.kind = .transaction true (some ts) ∧ (∀ it ∈ q, Plain it) ∧
      ws = before ++ (inside ++ after) ∧ WrittenItems t j k s p (before.map (·.2)) ∧
      Original.Ev E S st before (st0, none) ∧ Original.Ev E S st0 inside (st1, none) ∧ Original.Ev E S st1 after (st', none) ∧
      (∃ saves rest, inside = saves ++ rest ∧ saves.map (·.2.2) = ss.map fun x => .other x.save) ∧ Saved.Made ts ss ∧
      (∀ x ∈ ss, ∃ w ∈ inside, ∃ K, x.target.Holds (st0.tables (S w.1)) K ∧ st1.lookup x.target.name = some (some K)) ∧
      ∀ n, n ∉ ts → n ∉ (List.range ts.length).map Saved.nameAt → GoogleSql.Tree.ofVariable n = false → st1.lookup n = st0.lookup n := by
  rcases h.back he with ⟨ss, _, _, _, h1, _⟩ | ⟨p, a, q, ts, ss, w0, begins, m, ends, r, h1, h2, h3, h4, h5, h6⟩
  · rw [hs] at h1; cases h1
  · obtain ⟨x0, y, rfl, rfl, g1⟩ := List.map_eq_append_iff.1 h4
    obtain ⟨xb, y, rfl, rfl, g2⟩ := List.map_eq_append_iff.1 g1
    obtain ⟨xm, y, rfl, rfl, g3⟩ := List.map_eq_append_iff.1 g2
    obtain ⟨xe, xr, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 g3
    obtain ⟨st0, r1, r2⟩ := GoogleSql.Tree.ev_append hr
    have e1 : xb ++ (xm ++ (xe ++ xr)) = (xb ++ (xm ++ xe)) ++ xr := by simp only [List.append_assoc]
    rw [e1] at r2
    obtain ⟨st1, r3, r4⟩ := GoogleSql.Tree.ev_append r2
    have h7 := GoogleSql.Tree.rolled_back h6.made.fine (by simpa [Function.comp_def] using h6.begins) (by simpa [Function.comp_def] using h6.ends)
      (fun w hw => h6.mid _ (List.mem_map_of_mem hw)) r3
    refine ⟨p, a, q, ts, ss, x0, xb ++ (xm ++ xe), xr, st0, st1, h1, h2, h3, by simp only [List.append_assoc], h5, r1, r3, r4,
      ⟨xb, xm ++ xe, rfl, by simpa [Function.comp_def] using h6.begins⟩, h6.made, fun x hx => ?_, fun n hn hk => h7.2 n (h6.made.targets ▸ hn) (h6.made.names ▸ hk)⟩
    obtain ⟨w, hw, h8⟩ := h7.1 x hx
    exact ⟨w, List.mem_append_left _ hw, h8⟩

/-- **No transaction is open where a job begins.** This gives `WrittenItems.rollback` its hypothesis for every job of a script that was read.

題名: 読めたスクリプトのどのジョブの文も、ROLLBACK で終わるトランザクションの外で始まる

COMMIT で終わるトランザクションがジョブをまたがないことは、この定理でなく、スクリプトごとの検査（`transactions`、`step_transactions`）が確かめる。

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの。`Scope.start` では、トランザクションの中でない
* `texts` — ジョブの文字列
* `ws` — 変数と関数の呼び出しを残したまま読んだ文
* `i` — ジョブの、並びの中での番号
* `text` — そのジョブの文字列 -/
theorem Written.job {t : Desk} {j : Nat} {s : Scope} {texts : List String} {ws : List (VarTypes × Original)} (h : Written t j s texts ws) (hs : s.undoing = none)
    {i : Nat} {text : String} (hi : texts[i]? = some text) :
    ∃ r m its s0 vs before after, t.parse (j + i) text = .ok r ∧ Answered t.ds t.responses r m ∧
      GoogleSql.Tree.Script.items t.served (t.joined (j + i)) text m = .ok its ∧ WrittenItems t (j + i) 0 s0 its vs ∧ s0.undoing = none ∧ ws = before ++ (vs ++ after) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons j s text' texts r m its cs s' vs ws h1 h2 h3 h4 h5 _ ih =>
    cases i with
    | zero => cases hi; exact ⟨r, m, its, s, vs, [], ws, h1, h2, h3, h5, hs, rfl⟩
    | succ i =>
      obtain ⟨r', m', its', s0, vs', b, a, a1, a2, a3, a4, a5, rfl⟩ := ih rfl hi
      rw [Nat.add_right_comm, Nat.add_assoc] at a1 a3 a4
      exact ⟨r', m', its', s0, vs', vs ++ b, a, a1, a2, a3, a4, a5, by simp only [List.append_assoc]⟩

/-- 題名: 条件のために書く文が使う `IS TRUE` と `NOT` は、どの契約を宣言していても、GoogleSQL の意味を持つ

変数:
* `D` — 宣言。外部の処理は、契約 `cs` から作ったものである
* `cs` — 契約の並び
* `w` — 世界
* `n` — ノードの名前 -/
theorem truths_declared {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) {w : GoogleSql.Core.World} {n : String} :
    GoogleSql.Tree.Truths (GoogleSql.Tree.meaning D w n) := by
  refine GoogleSql.Tree.truths_meaning fun e he => ?_
  rw [h] at he
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have := (externs_not_builtin cs e he "$is_true" hn).2
    rw [hn] at this
    exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$not" hn).2
    rw [hn] at this
    exact absurd this (by decide +kernel)

end Flowtract.Translate
