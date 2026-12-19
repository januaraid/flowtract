import Flowtract.Translate
import Lean

/-!
# Flowtract.Translate.Checked — what a delivered translation says about the checks before it

`Translate.step_translated` says that a delivered translation satisfies the premises of the
closure theorem. This module states that the checks made **before** the translation were
passed: the reading of the artifacts accepted the target, and the tables the queries name
agree with the dependencies the artifact declares (`step_reading_checked`).
-/

open Lean Elab Tactic Meta in
/-- h : (have x := v; b) = y  gives  x, hx : x = v, h -/
elab "peel" h:ident x:ident hx:ident : tactic => withMainContext do
  let fv ← getFVarId h
  let ty ← instantiateMVars (← fv.getType)
  let some (_, l, r) := ty.eq? | throwError "not eq"
  let mut l := l.consumeMData.headBeta
  if !l.isLet then
    if let .reduced e ← Lean.Meta.reduceMatcher? l then l := e.headBeta
  let .letE n t v b _ := l.consumeMData | throwError "not let {l.ctorName}"
  let g ← getMainGoal
  -- ∀ x, x = v → b x = r → goal
  let tgt ← g.getType
  let newT ← withLocalDeclD n t fun y => do
    let e1 ← mkEq y v
    let e2 ← mkEq (b.instantiate1 y) r
    mkForallFVars #[y] (← mkArrow e1 (← mkArrow e2 tgt))
  let m ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkAppN m #[v, ← mkEqRefl v, mkFVar fv])
  let (_, g') ← m.mvarId!.introN 3 [x.getId, hx.getId, h.getId]
  replaceMainGoal [g']

namespace Flowtract.Translate
open Flowtract

/-- A successful sequence of two steps: both succeeded. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- What `prepare` hands on has passed the closure check. -/
theorem prepare_checked {sha ds rs st mg} (h : prepare sha ds rs st = .ok mg) :
    Dependency.checkClosure mg.2 st.tr.name st.tr.closure = true ∧
      mg.2 = graphOf sha st.content mg.1 := by
  unfold prepare at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨m, _, h⟩ := bind_ok h
  cases hc : Dependency.checkClosure (graphOf sha st.content m) st.tr.name st.tr.closure with
  | false => simp only [hc] at h; cases h
  | true => simp only [hc] at h; cases h; exact ⟨hc, rfl⟩


/-- What the judgement before any answer of the analyzer hands on comes from a delivered
reading that names the target. -/
theorem static_read {sha i st} (h : static sha i = .ok st) :
    let a := Adapter.readAnswer { operation := Cli.Operation.read.name, options := readOptions i.read.options, artifacts := i.read.artifacts }
    a.outcome = .delivered ∧ a.report = some st.report ∧ st.report.target = some st.tr := by
  intro a
  unfold static at h
  obtain ⟨inv, _, h⟩ := bind_ok h
  peel h typed htyped
  peel h jp hjp
  have h : jp () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp
  peel h answer hanswer
  peel h jp1 hjp1
  have key : ∃ rep tr, a.outcome = .delivered ∧ a.report = some rep ∧ rep.target = some tr ∧ jp1 (rep, tr) = .ok st := by
    subst hanswer
    split at h
    · rename_i rep ho hr
      split at h
      · rename_i tr ht
        obtain ⟨_, hx, h⟩ := bind_ok h
        cases hx
        exact ⟨rep, tr, ho, hr, ht, h⟩
      · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
  obtain ⟨rep, tr, ho, hr, ht, h⟩ := key
  suffices hs : st.report = rep ∧ st.tr = tr by
    rw [hs.1, hs.2]; exact ⟨ho, hr, ht⟩
  clear ho hr ht
  subst hjp1
  peel h content hcontent
  peel h jp2 hjp2
  have h : jp2 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp2
  peel h jp3 hjp3
  have h : jp3 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp3
  peel h jp4 hjp4
  have h : jp4 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp4
  peel h jp5 hjp5
  have h : ∃ d, jp5 d = .ok st := by
    split at h
    · obtain ⟨d, _, h⟩ := bind_ok h; exact ⟨d, h⟩
    · split at h <;> (obtain ⟨_, hx, _⟩ := bind_ok h; cases hx)
  obtain ⟨d, h⟩ := h
  subst hjp5
  peel h sd hsd
  peel h jp6 hjp6
  have h : jp6 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp6
  peel h jp7 hjp7
  have h : jp7 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp7
  peel h jp8 hjp8
  have h : jp8 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp8
  obtain ⟨src, _, h⟩ := bind_ok h
  obtain ⟨nodes, _, h⟩ := bind_ok h
  peel h jp9 hjp9
  have h : jp9 () = .ok st := by
    split at h
    · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
    · exact h
  subst hjp9
  peel h jp10 hjp10
  have h : jp10 () = .ok st := by
    split at h
    · split at h
      · obtain ⟨_, hx, _⟩ := bind_ok h; cases hx
      · exact h
    · exact h
  subst hjp10
  obtain ⟨sq, _, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

/-- 題名: 変換の結果を出したなら、成果物の読み取りが対象を受け付けており、閉包のどのノードの SQL が読むテーブルも、宣言された依存と合っている

**What `step` delivered rests on a delivered reading and a checked closure**: the reading of
the same artifacts (`readAnswer` with the options of `read`) ended as delivered, for the
target and the closure of the translation, and the closure check of the dependency graph —
the declared dependencies of the artifact against the table names the analyzer listed for
every query (`mentioned`) — succeeded. So whatever the reading refuses, and whatever does not
agree with the declared dependencies, gets no translation.

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `T` — 出した変換の結果
* `rep`、`tr` — 成果物の読み取りの報告と、その対象についての部分
* `mentioned` — ノードごとの、SQL に現れるテーブルの名前 -/
theorem step_reading_checked {sha i format toFile T} (h : step sha i = .done format toFile T) :
    ∃ rep tr mentioned,
      (Adapter.readAnswer { operation := Cli.Operation.read.name, options := readOptions i.read.options, artifacts := i.read.artifacts }).outcome = .delivered ∧
      (Adapter.readAnswer { operation := Cli.Operation.read.name, options := readOptions i.read.options, artifacts := i.read.artifacts }).report = some rep ∧
      rep.target = some tr ∧ T.target = tr.name ∧ T.order = tr.closure ∧
      Dependency.checkClosure (graphOf sha rep.reading.extraction.content mentioned) tr.name tr.closure = true := by
  unfold step at h
  split at h
  · rename_i f tf t hrun
    cases h
    unfold run at hrun
    split at hrun
    · cases hrun
    · rename_i st hst
      split at hrun
      · cases hrun
      · split at hrun
        · cases hrun
        · rename_i mg hprep
          split at hrun
          · cases hrun
          · rename_i progress _
            unfold finish at hrun
            split at hrun
            · cases hrun
            · split at hrun
              · cases hrun
              · obtain ⟨rfl, _⟩ := deliver_ok hrun
                obtain ⟨h1, h2, h3⟩ := static_read hst
                obtain ⟨hc, hg⟩ := prepare_checked hprep
                exact ⟨st.report, st.tr, mg.1, h1, h2, h3, rfl, rfl, hg ▸ hc⟩
  · rename_i e _
    cases e <;> cases h
end Flowtract.Translate
