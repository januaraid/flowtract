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

/-- 意味: 何も書かず、作らず、消さないコマンド。確かめるもの（ASSERT）と、結果を誰も読まない問い合わせ。 -/
def Asks : Command → Prop
  | .assert _ | .query .. => True
  | _ => False

theorem beside_asks {t : Target} {d : Dml} : ∀ c ∈ t.beside d, Asks c := by
  have dropped : ∀ b i es, ∀ c ∈ onDropped b i es, Asks c := fun b i es c h => by
    unfold onDropped at h
    dsimp only at h
    split at h
    · cases h
    · cases List.mem_singleton.1 h; trivial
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
      · cases List.mem_singleton.1 h; trivial
      · cases h
  · cases h

/-- **The answer says the statement `q`**, by the official names, after the reader wrote the bodies of functions, the tables of variables and the time zone of the script into it. What a default value means is not in the answer
but by its copy, so its meaning is a parameter.

意味: 解析器の答え `m` が、文 `it` として、写し `q` を公式の名前で言うこと。答えの言わない部分は、読み取りの定義が作るものであることを求める（`RawStmt.Written`）。`D k d` は、既定の値の写し `k` が `d` を意味すること。 -/
def SaysCopy (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (D : Kept → Default → Prop) (q : RawStmt) : Prop :=
  eraseMsg (s.readable it.kind.assigns it.kind.takesFields (unplaced (s.placed it.sql m))).1 = Say.raw leftOut.rewrites q ∧ q.Written (it.readAs env s m).varies D

/-- 意味: `SaysCopy` のうち、答えに既定の値の無い文についてのもの。INSERT、UPDATE、DELETE、MERGE、TRUNCATE の答えには無い。 -/
def SaysChange (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (q : RawStmt) : Prop := SaysCopy env s it m (fun _ _ => False) q

/-- 意味: 文に付いた条件の変数のテーブル。条件が無ければ、空。 -/
def gates (s : Scope) (it : Script.Item) : List String := (it.gate.bind fun n => (s.var? n).map (·.table)).toList

theorem behind_gated {s : Scope} {it : Script.Item} {ddl} {cs : List Command} {zs : List Original} (hk : it.kind = .statement ddl) (h : it.behind s (cs.map .other) = .ok zs) :
    zs.map Original.command = cs.map fun c => (gates s it).foldr .gated c := by
  unfold Script.Item.behind at h
  cases hg : it.gate with
  | none =>
    rw [hg] at h
    rw [show gates s it = [] by unfold gates; rw [hg]; rfl, ← Except.ok.inj h]
    simp [Function.comp_def, Original.command]
  | some n =>
    rw [hg] at h
    dsimp only at h
    split at h
    · cases h
    rename_i v hv
    split at h
    · cases h
    split at h
    · cases h
    rw [hk] at h
    rw [show gates s it = [v.table] by unfold gates; rw [hg, Option.bind_some, hv]; rfl, ← Except.ok.inj h]
    simp [Function.comp_def, Original.command, Original.under]

/-- 題名: 行を変える文 1 つのコマンドのうち、テーブルを変えるものはちょうど 1 つで、解析器の答えの言うとおりに変える

**例えば、`IF ok THEN DELETE FROM t WHERE a = 1; END IF` の DELETE は、`ok` が TRUE のときだけ、`a = 1` の行を除く。**

The other commands of the statement ask something (ASSERT) or are queries nobody reads; they write nothing (`Asks`). The theorem names the variable under which the commands stand (`gates`); that this variable holds the condition
written in the IF is not said here (`Control.flat_permits`, `item_aimed`). It does not notice an error in `Limit.rounded` or `sourceWith`, which `Does` shares with the reader.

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
      ∃ x t d before asked, s.table? rt.2.1 = some x ∧ OfTable rt x t ∧ y.1 = (before ++ .dml t d :: asked).map (fun c => (gates s it).foldr .gated c) ∧
        (∀ c ∈ before, Asks c) ∧ (∀ c ∈ asked, Asks c) ∧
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
  have h5 : ∃ before, cs = before ++ [.dml t d] ∧ ∀ c ∈ before, Asks c := by
    rcases a4 with rfl | rfl
    · exact ⟨[], rfl, nofun⟩
    · exact ⟨_, rfl, beside_asks⟩
  obtain ⟨before, rfl, h5⟩ := h5
  subst hks
  refine ⟨x, t, d, before, s.keyChecks s' (before ++ [.dml t d]), a1, a2, ?_, h5, fun c hc => by obtain ⟨q, rfl⟩ := keyChecks_asks hc; trivial, a3, fun d' h' => does_unique defaultIs_only h' a3⟩
  rw [List.append_cons before]
  rw [List.nil_append] at hz1
  exact behind_gated hk (hz1 ▸ h2)

end Flowtract.GoogleSql.Tree.Change
