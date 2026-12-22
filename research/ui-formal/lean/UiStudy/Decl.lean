import UiStudy.Wire

/-!
# Rival C: a declarative document and a small expression language

The page is one document with all its content, a list of numbers as its state, and expressions over it. Lean writes the
document; the browser interprets it (`shell/core_decl.js`, a second implementation of `Doc.render` and `Doc.act`). The
trial covers the frame and the purpose tree down to the conditions.
-/

namespace UiStudy.Decl

open Flowtract
open UiStudy.Wire (put)

inductive Exp where
  | lit (n : Nat) | var (i : Nat) | arg
  | add (a b : Exp) | sub (a b : Exp) | min (a b : Exp) | max (a b : Exp)

def Exp.eval (s : List Nat) (x : Nat) : Exp → Nat
  | .lit n => n | .var i => s.getD i 0 | .arg => x
  | .add a b => a.eval s x + b.eval s x | .sub a b => a.eval s x - b.eval s x
  | .min a b => Nat.min (a.eval s x) (b.eval s x) | .max a b => Nat.max (a.eval s x) (b.eval s x)

/-- A handler: every assignment reads the state before the event. -/
abbrev Act := List (Nat × Exp)

def act (s : List Nat) (x : Nat) (a : Act) : List Nat := a.foldl (fun t p => t.set p.1 (p.2.eval s x)) s

inductive Doc where
  | text (s : String)
  | words (ws : List (String × String))
  | box (name : String) (width : Option Exp) (kids : List Doc)
  | button (label : String) (click : Act) (kids : List Doc)
  | separator (label : String) (now : Exp) (lo hi : Nat) (left right drag : Act)
  /-- The children when the expression is not zero, else the others. -/
  | choose (c : Exp) (yes no : List Doc)

mutual
/-- What stands on the page in a state: `choose` leaves only what holds. -/
def Doc.now (s : List Nat) : Doc → List (Doc × List Doc)
  | .choose c y n => if c.eval s 0 ≠ 0 then nowL s y else nowL s n
  | .box b w ks => [(.box b w ks, (nowL s ks).map (·.1))]
  | d => [(d, [])]
def nowL (s : List Nat) : List Doc → List (Doc × List Doc)
  | [] => []
  | k :: ks => k.now s ++ nowL s ks
end

def clampE (e : Exp) : Exp := .max (.lit minWidth) (.min (.lit maxWidth) e)

def gripDoc : Doc := .separator gripLabel (.var 0) minWidth maxWidth
  [(0, clampE (.sub (.var 0) (.lit 16)))] [(0, clampE (.add (.var 0) (.lit 16)))] [(0, clampE .arg)]

/-- The availability of the operation in this form: the separator is there in every state, and its drag gives the width. -/
theorem grip_now (s : List Nat) : gripDoc.now s = [(gripDoc, [])] := by simp [gripDoc, Doc.now]

theorem grip_drag (s : List Nat) (hs : s ≠ []) (w : Nat) (h1 : minWidth ≤ w) (h2 : w ≤ maxWidth) :
    (act s w [(0, clampE .arg)]).head? = some w := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a s =>
    simp only [act, List.foldl, List.set, clampE, Exp.eval, List.head?_cons, Option.some.injEq]
    simp only [minWidth, maxWidth, Nat.max_def, Nat.min_def] at *
    repeat split
    all_goals omega

/-! ## The document of a catalog -/

def keyIndex (ks : List (NodeKey × Nat)) (k : NodeKey) : Nat := (ks.map (·.1)).idxOf k + 1

def openerDoc (i : Nat) : Doc :=
  .choose (.var i) [.button "閉じる" [(i, .lit 0)] [.text "▾"]] [.button "開く" [(i, .lit 1)] [.text "▸"]]

def treeDoc (d : Data) (ks : List (NodeKey × Nat)) : Nat → Catalog.Purpose → Doc
  | 0, g => .box "node" none [.box "row" none [.words (Wire.words (goalFact d g))]]
  | n + 1, g =>
    let i := keyIndex ks (.goal g.id)
    .box "node" none [.box "row" none [openerDoc i, .words (Wire.words (goalFact d g))],
      .choose (.var i) [.box "kids" none ((reqsOf d g).map (fun x =>
          let j := keyIndex ks (.req g.id x.1)
          .box "node" none [.box "row" none [openerDoc j, .words (Wire.words (reqFact x.1 x.2))],
            .choose (.var j) [.box "kids" none (x.2.conds.mapIdx fun i c =>
              .box "row" none [.words (Wire.words (condFact x.1 x.2 i c))])] []]) ++
        (d.goals.filter (·.parent = g.id)).map (treeDoc d ks n))] []]

def pageDoc (d : Data) : Doc :=
  let ks := treeKeys d
  .box "app" none [.box "top" none [.text "Flowtract"], .box "body" none [
    .box "side" (some (.var 0)) (d.reqs.mapIdx fun r q => .words (Wire.words (reqFact r q))), gripDoc,
    .box "main" none [.box "title" none [.text d.title],
      .box "bar" none (Level.all.map fun l => .button l.label
        (ks.mapIdx fun i k => (i + 1, .lit (if k.2 < (if l = .reqs then 4 else l.rank) then 1 else 0))) [.text l.label]),
      .box "kids" none ((d.goals.filter (·.parent = "")).map (treeDoc d ks d.goals.length))]]]

/-! ## The document as text -/

def expText : Exp → String
  | .lit n => toString n | .var i => s!"[\"v\",{i}]" | .arg => "[\"x\"]"
  | .add a b => s!"[\"+\",{expText a},{expText b}]" | .sub a b => s!"[\"-\",{expText a},{expText b}]"
  | .min a b => s!"[\"min\",{expText a},{expText b}]" | .max a b => s!"[\"max\",{expText a},{expText b}]"

def actText (a : Act) : String := "[" ++ ",".intercalate (a.map fun p => s!"[{p.1},{expText p.2}]") ++ "]"

def str (s : String) : String :=
  s.foldl (init := "\"") (fun o c => if c = '"' then o ++ "\\\"" else if c = '\\' then o ++ "\\\\" else if c = '\n' then o ++ "\\n" else
    if c.toNat < 32 then o ++ " " else o.push c) ++ "\""

mutual
def docText : Doc → String
  | .text s => s!"[\"T\",{str s}]"
  | .words ws => "[\"F\"," ++ ",".intercalate (ws.map fun w => s!"{str w.1},{str w.2}") ++ "]"
  | .box b w ks => s!"[\"B\",{str b},{match w with | some e => expText e | none => "null"},{docsText ks}]"
  | .button l a ks => s!"[\"C\",{str l},{actText a},{docsText ks}]"
  | .separator l e lo hi a b c => s!"[\"S\",{str l},{expText e},{lo},{hi},{actText a},{actText b},{actText c}]"
  | .choose c y n => s!"[\"?\",{expText c},{docsText y},{docsText n}]"
def docsText (l : List Doc) : String := "[" ++ ",".intercalate (docTexts l) ++ "]"
def docTexts : List Doc → List String
  | [] => []
  | k :: ks => docText k :: docTexts ks
end

end UiStudy.Decl
