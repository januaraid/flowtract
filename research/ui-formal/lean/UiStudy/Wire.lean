import UiStudy.Css

/-!
# The boundary to the shell

The view goes to the browser as one string of tokens separated by U+001F; the data come in the same form, so that no text
of the data can contain the separator. The words and the icon of a state are given here and nowhere else.
-/

namespace UiStudy.Wire

open Flowtract Flowtract.Verify
open Flowtract.Verify.Status

def sep : Char := '\x1f'

def markWord : Mark → String × String
  | .proved => ("good", "✓ 証明済み") | .notProved => ("bad", "？ 未証明") | .counterexample => ("bad", "✗ 反例あり")
  | .unformalized => ("un", "− 未形式化") | .formalized => ("un", "● 形式化済み")

/-- Two marks never have the same words. -/
theorem markWord_inj (a b : Mark) (h : (markWord a).2 = (markWord b).2) : a = b := by
  revert h; cases a <;> cases b <;> decide

def verdictMark : Status.Verdict → Mark
  | .proved => .proved | .notProved => .notProved | .counterexample => .counterexample

def countWords (b : GoalBreakdown) : List (String × String) :=
  ([(Mark.proved, b.proved), (.notProved, b.notProved), (.counterexample, b.counterexample),
    (.unformalized, b.unformalized), (.formalized, b.formalized)].filter (·.2 ≠ 0)).map
      fun x => ((markWord x.1).1, (markWord x.1).2 ++ " " ++ toString x.2)

def kindWord (k : String) : String :=
  if k = "purpose" then "目的" else if k = "goal" then "目標" else if k = "means" then "手段" else ""

/-- The words of a fact, each with its tone. -/
def words : Fact → List (String × String)
  | .goal _ k t c => [("kind", kindWord k), ("", t)] ++ countWords c
  | .req _ id t c => [("kind", id), ("", t)] ++ countWords c
  | .cond _ i t m rec => [("kind", s!"条件 {i + 1}"), ("", t), markWord m] ++
      (match rec with | some r => [("old", "保存時の記録: " ++ (markWord r).2)] | none => [])
  | .prop _ _ j t v => [("kind", s!"命題 {j + 1}"), ("", t)] ++
      (match v with | some v => [markWord (verdictMark v)] | none => [])
  | .form _ _ _ _ t => [("form", t)]
  | .stale _ .needsReverification => [("warn", "再検証が必要です。保存した検証結果は、現在の検証対象と一致しません。")]
  | .stale _ _ => [("warn", "検証結果の有効性を確認できません。比較に必要な情報が足りません。")]

/-- **The words of the state beside a condition are those of its mark.** -/
theorem words_cond (r i : Nat) (t : String) (m : Mark) (rec : Option Mark) : markWord m ∈ words (.cond r i t m rec) := by
  simp [words]

def put (out s : String) : String := (out ++ s).push sep

def onWord {μ : Type} : On μ → String
  | .click _ => "click" | .key .left _ => "ArrowLeft" | .key .right _ => "ArrowRight" | .drag _ => "drag"

def controlHead (out : String) (c : Control) (label : String) : String :=
  match c with
  | .button => put (put (put out "C") "button") label
  | .link => put (put (put out "C") "link") label
  | .separator now lo hi => put (put (put (put (put (put out "S") "separator") label) (toString now)) (toString lo)) (toString hi)

mutual
def emit (out : String) : V → String
  | .text s => put (put out "T") s
  | .fact f =>
    let ws := words f
    ws.foldl (fun o w => put (put o w.1) w.2) (put (put out "F") (toString ws.length))
  | .box b w ks =>
    emitL (put (put (put (put out "B") (Css.boxName b)) (match w with | some n => toString n | none => "")) (toString ks.length)) ks
  | .control c l on ks =>
    emitL (put (put (controlHead out c l) (" ".intercalate (on.map onWord))) (toString ks.length)) ks
def emitL (out : String) : List V → String
  | [] => out
  | k :: ks => emitL (emit out k) ks
end

/-! ## Reading the data -/

abbrev Read := StateT (List String) Option

def tok : Read String := fun s => match s with
  | [] => none
  | t :: ts => some (t, ts)

def num : Read Nat := do (← tok).toNat?

def many {α : Type} (x : Read α) : Read (List α) := do
  let rec go : Nat → Read (List α)
    | 0 => pure []
    | n + 1 => do return (← x) :: (← go n)
  go (← num)

def corr (s : String) : Option Saved.Correspondence :=
  if s = "corresponds" then some .corresponds else if s = "needsReverification" then some .needsReverification
  else if s = "" then none else some .cannotBeConfirmed

def readProp : Read PropData :=
  return { id := ← tok, title := ← tok, reading := ← tok, formula := ← tok, source := ← tok, verdict := Status.Verdict.ofName? (← tok) }
def readCond : Read CondData := return { title := ← tok, scene := ← tok, limits := ← many tok, props := ← many readProp }
def readReq : Read ReqData := return { target := ← tok, id := ← tok, title := ← tok, corr := corr (← tok), conds := ← many readCond }
def readRef : Read Catalog.ItemRef := return { target := ← tok, id := ← tok }
def readGoal : Read Catalog.Purpose :=
  return { id := ← tok, title := ← tok, parent := ← tok, kind := ← tok, requirements := ← many readRef }
def readData : Read Data := return { title := ← tok, goals := ← many readGoal, reqs := ← many readReq }

def decode (s : String) : Data :=
  match readData ((s.split (· == sep)).toList.map (·.copy)) with
  | some (d, _) => d
  | none => { title := "データを読めません。", goals := [], reqs := [] }

/-! ## What the shell calls -/

def readPath (s : String) : List Nat :=
  if s = "" then [] else ((s.split (· == '.')).toList.map (·.copy)).filterMap String.toNat?

def readEv (kind x : UInt32) : Ev :=
  if kind = 0 then .click else if kind = 1 then .key .left else if kind = 2 then .key .right else .drag x.toNat

@[export ui_start] def uiStart (data : String) (width : UInt32) (wide : UInt8) : App := start (decode data) width.toNat (wide ≠ 0)
@[export ui_event] def uiEvent (a : App) (path : String) (kind x : UInt32) : App := step a (readPath path) (readEv kind x)
@[export ui_env] def uiEnv (a : App) (wide : UInt8) : App := update a (.viewport (wide ≠ 0))
@[export ui_view] def uiView (a : App) : String := emit "" (view a)
@[export ui_width] def uiWidth (a : App) : UInt32 := a.width.toUInt32

end UiStudy.Wire
