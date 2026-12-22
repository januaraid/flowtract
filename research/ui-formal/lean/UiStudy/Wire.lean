import UiStudy.Css
import Std.Data.String.ToNat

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

def put (out s : String) : String := (out ++ s).push sep

def onWord {μ : Type} : On μ → String
  | .click _ => "click" | .key .left _ => "ArrowLeft" | .key .right _ => "ArrowRight" | .drag _ => "drag"

/-- The words of a control: its kind, its label and, for a separator, its value and bounds. -/
def controlWords (l : String) : Control → List String
  | .button => ["C", "button", l] | .link => ["C", "link", l]
  | .separator now lo hi => ["S", "separator", l, toString now, toString lo, toString hi]

def widthWord : Option Nat → String
  | some n => toString n | none => ""

mutual
/-- The view as tokens. -/
def toks : V → List String
  | .text s => ["T", s]
  | .fact f => "F" :: toString (words f).length :: (words f).flatMap fun w => [w.1, w.2]
  | .box b w ks => "B" :: Css.boxName b :: widthWord w :: toString ks.length :: toksL ks
  | .control c l on ks => controlWords l c ++ " ".intercalate (on.map onWord) :: toString ks.length :: toksL ks
def toksL : List V → List String
  | [] => []
  | k :: ks => toks k ++ toksL ks
end

def emit (v : V) : String := (toks v).foldl put ""

/-! ### The tokens can be read back

What a reader gets from the tokens is the view with every handler replaced by the name of its event. So no element,
control or word is lost or moved between the view the theorems speak of and what the shell receives. -/

inductive Shown where
  | text (s : String)
  | words (ws : List (String × String))
  | box (name width : String) (kids : List Shown)
  | control (head : List String) (on : String) (kids : List Shown)

mutual
def shown : V → Shown
  | .text s => .text s
  | .fact f => .words (words f)
  | .box b w ks => .box (Css.boxName b) (widthWord w) (shownL ks)
  | .control c l on ks => .control (controlWords l c) (" ".intercalate (on.map onWord)) (shownL ks)
def shownL : List V → List Shown
  | [] => []
  | k :: ks => shown k :: shownL ks
end

mutual
/-- The groups of words a reader finds, in order. -/
def Shown.groups : Shown → List (List (String × String))
  | .text _ => []
  | .words ws => [ws]
  | .box _ _ ks | .control _ _ ks => Shown.groupsL ks
def Shown.groupsL : List Shown → List (List (String × String))
  | [] => []
  | k :: ks => k.groups ++ Shown.groupsL ks
end

def pairs : Nat → List String → Option (List (String × String) × List String)
  | 0, r => some ([], r)
  | n + 1, a :: b :: r => (pairs n r).map fun x => ((a, b) :: x.1, x.2)
  | _, _ => none

mutual
/-- A reader of the format; the first argument bounds the depth. -/
def readOne : Nat → List String → Option (Shown × List String)
  | 0, _ => none
  | _ + 1, "T" :: s :: r => some (.text s, r)
  | _ + 1, "F" :: n :: r => (n.toNat?.bind (pairs · r)).map fun x => (.words x.1, x.2)
  | d + 1, "B" :: b :: w :: n :: r => (n.toNat?.bind (readMany d · r)).map fun x => (.box b w x.1, x.2)
  | d + 1, "C" :: k :: l :: on :: n :: r =>
    (n.toNat?.bind (readMany d · r)).map fun x => (.control ["C", k, l] on x.1, x.2)
  | d + 1, "S" :: k :: l :: a :: b :: c :: on :: n :: r =>
    (n.toNat?.bind (readMany d · r)).map fun x => (.control ["S", k, l, a, b, c] on x.1, x.2)
  | _, _ => none
termination_by d => (d, 0)
def readMany : Nat → Nat → List String → Option (List Shown × List String)
  | _, 0, r => some ([], r)
  | d, n + 1, r => (readOne d r).bind fun x => (readMany d n x.2).map fun y => (x.1 :: y.1, y.2)
termination_by d n => (d, n + 1)
end

mutual
def depth : V → Nat
  | .text _ | .fact _ => 1
  | .box _ _ ks | .control _ _ _ ks => depthL ks + 1
def depthL : List V → Nat
  | [] => 0
  | k :: ks => max (depth k) (depthL ks)
end

private theorem pairs_words (ws : List (String × String)) (r : List String) :
    pairs ws.length ((ws.flatMap fun w => [w.1, w.2]) ++ r) = some (ws, r) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [pairs, ih]

mutual
/-- **The view can be recovered from what the shell receives.** -/
theorem readOne_toks (r : List String) : ∀ (v : V) (d : Nat), depth v ≤ d → readOne d (toks v ++ r) = some (shown v, r)
  | .text s, 0, h | .fact f, 0, h | .box b w ks, 0, h | .control c l on ks, 0, h => by simp [depth] at h
  | .text s, d + 1, _ => by simp [toks, readOne, shown]
  | .fact f, d + 1, _ => by simp [toks, readOne, shown, Nat.toNat?_repr, pairs_words]
  | .box b w ks, d + 1, h => by
    have := readMany_toks r ks d (by simpa [depth] using h)
    simp [toks, readOne, shown, Nat.toNat?_repr, this]
  | .control c l on ks, d + 1, h => by
    have := readMany_toks r ks d (by simpa [depth] using h)
    cases c <;> simp [toks, controlWords, readOne, shown, Nat.toNat?_repr, this]
theorem readMany_toks (r : List String) : ∀ (ks : List V) (d : Nat), depthL ks ≤ d →
    readMany d ks.length (toksL ks ++ r) = some (shownL ks, r)
  | [], d, _ => by simp [readMany, shownL, toksL]
  | k :: ks, d, h => by
    simp only [depthL, Nat.max_le] at h
    simp [readMany, toksL, shownL, readOne_toks _ k d h.1, readMany_toks r ks d h.2]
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
@[export ui_view] def uiView (a : App) : String := emit (view a)
@[export ui_width] def uiWidth (a : App) : UInt32 := a.width.toUInt32

end UiStudy.Wire
