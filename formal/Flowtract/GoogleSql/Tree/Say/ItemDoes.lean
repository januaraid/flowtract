import Flowtract.GoogleSql.Tree.Say.Does
import Flowtract.GoogleSql.Tree.Script.Columns

/-!
# What one item of a script changes, by the answer for it

`item_change` joins `raw_says` (the answer says the copy of the statement), `Change.dml_does` (the command does what the copy says) and the steps between them (`Script.Item.read`): the description of an ASSERT, the checks of default values
and of keys, the condition of a branch. Among the commands of the statement exactly one changes a table, under the condition of the statement, and it is the change the answer says.

What it does not say: that a statement standing beside it (`Target.beside`) or a check is right; these write nothing.
-/

namespace Flowtract.GoogleSql.Tree.Change

open Proto (Msg)

/-- 意味: コマンドがテーブルの行を変えるなら、そのための条件の変数の並び、変えるテーブル、変更。 -/
def ofCommand : Command → Option (List String × Target × Dml)
  | .dml t d => some ([], t, d)
  | .gated f c => (ofCommand c).map fun x => (f :: x.1, x.2)
  | _ => none

theorem beside_none {t : Target} {d : Dml} : ∀ c ∈ t.beside d, ofCommand c = none := by
  have dropped : ∀ b i es, ∀ c ∈ onDropped b i es, ofCommand c = none := fun b i es c h => by
    unfold onDropped at h
    dsimp only at h
    split at h
    · cases h
    · cases List.mem_singleton.1 h; rfl
  intro c h
  unfold Target.beside at h
  dsimp only at h
  split at h
  · exact dropped _ _ _ _ h
  · simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact dropped _ _ _ _ h
    · exact dropped _ _ _ _ h
    · exact dropped _ _ _ _ h
    · split at h
      · cases List.mem_singleton.1 h; rfl
      · cases h
  · cases h

theorem changed_one {t : Target} {d : Dml} : (t.changed d).filterMap ofCommand = [([], t, d)] := by
  rw [Target.changed, List.filterMap_append, List.filterMap_eq_nil_iff.2 beside_none]; rfl

/-- **The answer says the statement `q`**, by the official names, after the reader wrote the bodies of functions, the tables of variables and the time zone of the script into it. For the statements of this file nothing is asked of default
values: their answers have none.

意味: 解析器の答え `m` が、文 `it` として、写し `q` を公式の名前で言うこと。答えの言わない部分は、読み取りの定義が作るものであることを求める（`RawStmt.Written`）。 -/
def SaysChange (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (q : RawStmt) : Prop :=
  eraseMsg (s.readable it.kind.assigns it.kind.takesFields (unplaced (s.placed it.sql m))).1 = Say.raw leftOut.rewrites q ∧ q.Written (it.readAs env s m).varies fun _ _ => False

/-- 意味: 文に付いた条件の変数のテーブル。条件が無ければ、空。 -/
def gates (s : Scope) (it : Script.Item) : List String := (it.gate.bind fun n => (s.var? n).map (·.table)).toList

/-- 題名: 行を変える文 1 つのコマンドのうち、テーブルを変えるものはちょうど 1 つで、解析器の答えの言うとおりに変える

**例えば、`IF ok THEN DELETE FROM t WHERE a = 1; END IF` の DELETE は、`ok` が TRUE のときだけ、`a = 1` の行を除く。**

The other commands of the statement ask something (ASSERT) or are queries nobody reads; they write nothing.

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it`、`ddl` — 文と、その種類
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `r` — 読んだ文の写し
* `rt` — 写しにある、変えるテーブル
* `vars` — 文が読むスクリプトの変数 -/
theorem item_change {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {r : RawStmt} {rt : RawTarget} {vars : List (Col × String)} {ddl}
    (h : it.read env s m = .ok y) (hk : it.kind = .statement ddl) (hraw : it.raw env s m = .ok (r, vars)) (hr : table? r = some rt) :
    SaysChange env s it m r ∧ (∀ q, SaysChange env s it m q → q = r) ∧
      ∃ x t d, s.table? rt.2.1 = some x ∧ OfTable rt x t ∧ y.1.filterMap ofCommand = [(gates s it, t, d)] ∧
        Does t (DefaultIs t x.defaults) vars r d ∧ ∀ d', Does t (DefaultIs t x.defaults) vars r d' → d' = d := by
  have w : r.Written (it.readAs env s m).varies fun _ _ => False := by have hw := raw_as_written hraw; cases r <;> first | exact hw | cases hr
  refine ⟨⟨raw_says hraw, w⟩, fun q hq => raw_only hraw (fun _ _ _ h => h.elim) w hq.1 hq.2, ?_⟩
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  have h2 := p.behind
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
  cases hraw.symm.trans e
  obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨ks, h4, h1⟩ := bind_ok.1 h1
  obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 (Except.ok.inj h1)
  dsimp only at hz1 hz2
  have same : (r.coded env s.target).told it.guesses = r := by cases r <;> first | rfl | cases hr
  have same' : r.coded env s.target = r := by cases r <;> first | rfl | cases hr
  rw [same] at h3
  rw [same'] at h4
  have hks : ks = [] := by cases r <;> first | (cases h4; rfl) | cases hr
  obtain ⟨x, t, d, a1, a2, a3, a4⟩ := dml_does hr h3
  have one : (cs ++ s.keyChecks s' cs).filterMap ofCommand = [([], t, d)] := by
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 (fun c (hc : c ∈ s.keyChecks s' cs) => by obtain ⟨q, rfl⟩ := keyChecks_asks hc; rfl), List.append_nil]
    rcases a4 with rfl | rfl
    · rfl
    · exact changed_one
  subst hks
  rw [List.nil_append] at hz1
  unfold Script.Item.behind at h2
  rw [← hz1] at h2
  cases hg : it.gate with
  | none =>
    rw [hg] at h2
    refine ⟨x, t, d, a1, a2, ?_, a3, fun d' h' => does_unique defaultIs_only h' a3⟩
    rw [show gates s it = [] by unfold gates; rw [hg]; rfl]
    rw [← Except.ok.inj h2]
    simpa [Function.comp_def, Original.command] using one
  | some n =>
    rw [hg] at h2
    dsimp only at h2
    split at h2
    · cases h2
    · rename_i v hv
      split at h2
      · cases h2
      · split at h2
        · cases h2
        · rw [hk] at h2
          refine ⟨x, t, d, a1, a2, ?_, a3, fun d' h' => does_unique defaultIs_only h' a3⟩
          rw [show gates s it = [v.table] by unfold gates; rw [hg, Option.bind_some, hv]; rfl]
          rw [← Except.ok.inj h2]
          have under : ((cs ++ s.keyChecks s' cs).map fun c => (Original.other c |>.under v.table).command).filterMap ofCommand = ((cs ++ s.keyChecks s' cs).filterMap ofCommand).map fun x => (v.table :: x.1, x.2) := by
            rw [List.filterMap_map, List.map_filterMap]; rfl
          rw [one] at under
          simpa [Function.comp_def] using under

end Flowtract.GoogleSql.Tree.Change
