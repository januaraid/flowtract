import Flowtract.Viewer.Model

/-!
# Flowtract.Viewer.Words — the signs of the states and of the differences, and the texts of the author

One sign per state, everywhere the same: an icon, never colour alone, with its word. Which state applies and every count is
computed by the generator (`Flowtract.Verify.Status`); a name this page does not know is shown as it is.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Flowtract.Verify.Status (State)

/-- What a sign stands for: a state of proof, or that a proposition exists and nothing is known of its proof. -/
inductive Sign where
  | state (s : State)
  | formalized
  /-- A proved state whose proofs rest on contracts of external processing: never shown as the unconditional one. -/
  | contracted (s : State)
  /-- A name that is no state this page knows. -/
  | other (name : String)
  deriving DecidableEq, Repr

namespace Sign

def proved : Sign := .state .proved
def notProved : Sign := .state .notProved
def counterexample : Sign := .state .counterexample
def unformalized : Sign := .state .unformalized

def name : Sign → String
  | .state s => s.name
  | .formalized => "formalized"
  | .contracted s => s.name ++ "UnderContracts"
  | .other n => n

def word : Sign → String
  | .state .proved => "証明済み"
  | .state .notProved => "未証明"
  | .state .counterexample => "反例あり"
  | .state .unformalized => "未形式化"
  | .state .provedWithUnformalized => "証明済み・未形式化あり"
  | .formalized => "形式化済み"
  | .contracted .provedWithUnformalized => "証明済み（外部契約が前提）・未形式化あり"
  | .contracted _ => "証明済み（外部契約が前提）"
  | .other n => n

def glyph : Sign → String
  | .state .proved => "✓"
  | .state .notProved => "？"
  | .state .counterexample => "✗"
  | .state .unformalized => "−"
  | .state .provedWithUnformalized => "✓−"
  | .formalized => "●"
  | .contracted .provedWithUnformalized => "✓＊−"
  | .contracted _ => "✓＊"
  | .other n => n

def cls : Sign → String
  | .state .proved => "ok"
  | .state .provedWithUnformalized | .contracted _ => "pu"
  | .state .notProved | .state .counterexample => "ng"
  | .state .unformalized => "un"
  | .formalized => "fo"
  | .other _ => ""

/-- The sign a name in the data stands for. -/
def of (n : String) : Sign :=
  match [State.proved, .provedWithUnformalized, .notProved, .counterexample, .unformalized].find? (·.name == n) with
  | some s => .state s
  | none => if n = "formalized" then .formalized else .other n

/-- The marks of the conditions that are counted, in the order they are shown. -/
def counted : List Sign := [proved, .contracted .proved, notProved, counterexample, unformalized, .formalized]

/-- The sign of the same state where its proofs rest on contracts: only what is said to be proved changes. -/
def under : Sign → Sign
  | .state .proved => .contracted .proved
  | .state .provedWithUnformalized => .contracted .provedWithUnformalized
  | s => s

end Sign

def icon (s : Sign) : Node := el .span [s.glyph] ("ic " ++ s.cls) [.silent]

/-! What a state on the page is about, for the checks of the page. -/

def ofReq (it : Json) : String := "|".intercalate ["r", J.s it "target", J.s it "id"]
def ofCond (it : Json) (i : Nat) : String := "|".intercalate ["c", J.s it "target", J.s it "id", toString (i + 1)]
def ofProp (it : Json) (i j : Nat) : String := "|".intercalate ["p", J.s it "target", J.s it "id", toString (i + 1), toString (j + 1)]

def stated (of' : String) (s : Sign) (record : Bool := false) : List Attr :=
  [.mark .of of', .mark .st s.name] ++ if record then [.mark .record "1"] else []

/-- A state by its icon alone: the word is its label and its title. -/
def stIcon (s : Sign) (of' : String) : Node :=
  el .span [s.glyph] ("ic gl " ++ s.cls) ([.role "img", .title s.word, .label s.word] ++ stated of' s)

/-- A state with its word. A record of a saved result says that it is one. -/
def stWord (s : Sign) (of' : String) (record : Bool := false) : Node :=
  el .span (Node.text s.glyph :: " " :: when record ["保存時の記録: "] ++ [Node.text s.word])
    ("stv " ++ if record then "rec" else s.cls) (stated of' s record)

/-- A condition without a proposition. -/
def factMark (words : Bool) : Node :=
  el .span (icon .unformalized :: if words then [" 未形式化"] else []) "stv un" [.mark .fact "formalization"]

/-- The marks that occur in a count, with how often. -/
def countOf (b : Json) (s : Sign) : Nat :=
  if s = .proved then J.n b "proved" - J.n b "underContracts" else if s = .contracted .proved then J.n b "underContracts" else J.n b s.name

def countedIn (b : Json) : List (Sign × Nat) := (Sign.counted.map fun s => (s, countOf b s)).filter (·.2 != 0)

def counts (b : Json) (of' : String) : H :=
  let xs := countedIn b
  if xs.isEmpty then [] else
  [el .span (xs.map fun (s, n) => el .span [icon s, toString n] "cnt") "cnts"
    [.role "img", .mark .cnt of', .label ("条件: " ++ "、".intercalate (xs.map fun (s, n) => s!"{s.word} {n} 件")),
      .title ("、".intercalate (xs.map fun (s, n) => s!"{s.word} {n}"))]]

/-- What the icons of a list mean: the marks that occur in it. -/
def legend (bs : List Json) : H :=
  let xs := Sign.counted.filter fun s => bs.any fun b => countOf b s != 0
  if xs.isEmpty then [] else
  [el .p (xs.map (fun s => el .span [icon s, " ", s.word]) ++ [el .span ["数は条件の件数"] "meta"]) "legend"]

/-! ## Facts about a project -/

/-- A requirement Flowtract adds by itself (`addedBy` among its attributes). -/
def isCommon (it : Json) : Bool := (J.l it "attributes").any fun a => J.ats a 0 == "addedBy"
def commonMark (it : Json) : H := when (isCommon it) [el .span ["Flowtract が自動で加えた要件"] "added"]

def goalCounts (P : Project) (id : String) : Json :=
  match P.goalStatus[id]? with
  | some s => J.get s "breakdown"
  | none => P.formalGoals.getD id .null

def reqCounts (P : Project) (r : Req) : Json :=
  match P.reqStatus[stKey r.item]? with
  | some s => J.get s "breakdown"
  | none => J.at' (J.get (J.get P.cat "conditionCounts") "requirements") r.n

/-- A saved result that is not about the present object: a mark, never its states. -/
def staleMark (P : Project) (it : Json) : H :=
  match P.targetStatus[J.s it "target"]? with
  | some ts => if corresponds ts then [] else
    [el .span ["⚠"] "gl stale" [.role "img", .title (J.s ts "headlineJa"), .label (J.s ts "headlineJa")]]
  | none => []

/-- The content of a saved result is a present result only of a run that ended normally and is about the present object. -/
def isPresent (ts : Option Json) : Bool :=
  match ts with
  | some ts => corresponds ts && J.s ts "run" == Verify.Status.RunKind.normal.name && !J.has ts "incomplete"
  | none => false

def resultFor (P : Project) (target : String) : Json := (P.results.find? fun r => J.s r "target" == target).getD .null

def parts (r : Req) : List Json := J.l r.item "parts"

/-- The state of a condition, by its position in the requirement (`index`, from 1). -/
def condStatus (P : Project) (r : Req) (i : Nat) (record : Bool := false) : Option Json :=
  (if record then P.recStatus else P.reqStatus)[stKey r.item]?.bind fun s =>
    (J.l s "conditions").find? fun c => J.n c "index" == i + 1

/-- The proposition of the catalog at position `j` of a condition. -/
def propOf (c : Json) (j : Nat) : Option Json :=
  if (J.l c "propositions").length == (J.l c "statements").length then (J.l c "propositions")[j]? else none

/-- The state of a proposition by its position; one whose identifier is not the one of the catalog there is not shown. -/
def propStatus (P : Project) (r : Req) (i j : Nat) (record : Bool := false) : Option Json := do
  let c ← condStatus P r i record
  let prop ← propOf ((parts r).getD i .null) j
  let x ← (J.l c "propositions").find? fun p => J.n p "position" == j + 1
  if J.s x "id" == J.s prop "id" then some x else none

def signOf (x : Json) : Sign := let s := Sign.of (J.s x "status"); if (J.l x "contracts").isEmpty then s else s.under

/-- The statements a condition lists: the entry of the requirement's own list, and the digest. -/
def condStatements (r : Req) (c : Json) : List (String × Option Json) :=
  (J.strs (J.get c "statements")).map fun dg => (dg, (r.statements.reverse.find? fun s => J.s s "digest" == dg))

def formal? (c : Json) : Bool := !(J.l c "statements").isEmpty

/-- The conditions without a proposition, with the requirement and the position of each. -/
def unformalized (P : Project) : List (Req × Nat × Json) :=
  P.reqs.toList.flatMap fun r => ((parts r).zipIdx.filter fun (c, _) => !formal? c).map fun (c, i) => (r, i, c)

def normalOf (P : Project) (target : String) : Option Req :=
  P.targetStatus[target]?.bind fun ts => P.reqs.toList.find? fun q =>
    J.s q.item "target" == target && J.s q.item "id" == J.s ts "normalExecutionOf"

def targetOf (P : Project) (name : String) : Json := ((J.l P.cat "targets").find? fun t => J.s t "name" == name).getD .null

def word (P : Project) (id : String) (first : String := id) : String := (P.words[id]?.map J.text).getD first
def label (P : Project) (id first : String) : String := ((P.vocabulary.bind fun v => v.labels[id]?).map J.text).getD first

/-- The purposes, goals and means above one, from the root. -/
def goalPath (P : Project) (id : String) : List Json := go P.goals.size id []
where
  go : Nat → String → List Json → List Json
    | 0, _, acc => acc
    | n + 1, id, acc => match P.goals[id]? with
      | some g => go n (J.s g "parent") (g :: acc)
      | none => acc

def goalsOf (P : Project) (r : Req) : List Json :=
  let k := keyOf r.item
  (J.l P.cat "goals").filter fun g => (J.list (P.goalItems.getD (J.s g "id") .null)).any fun x => joined x == k

def goalWord : String → String
  | "purpose" => "目的" | "goal" => "目標" | "means" => "手段" | _ => ""

def kindWord (k : String) : String :=
  (["theorem", "definition", "inductive", "structure", "constructor", "axiom", "opaque", "recursor", "quotient", "instance",
    "abbreviation"].zip ["定理", "定義", "型（帰納型）", "型（構造体）", "構成子", "公理", "不透明な定義", "再帰子", "商", "インスタンス", "略記"]
    |>.lookup k).getD k

/-! ## Signs of a difference -/

def diffWord : String → String
  | "added" => "追加" | "removed" => "削除" | "changed" => "変更" | "affected" => "影響の可能性" | "unconfirmed" => "影響未確認"
  | "text" => "表示の文だけ" | "wording" => "言い回しだけ" | m => m
def diffCls : String → String
  | "added" => "ad" | "removed" => "rm" | "changed" => "ch" | _ => "af"
/-- The compact signs of the navigation. -/
def diffGlyph : String → Option String
  | "added" => some "＋" | "removed" => some "－" | "changed" => some "△" | "affected" => some "◇" | "unconfirmed" => some "？"
  | _ => none
def markSpan (m : String) : Node := el .span [diffWord m] ("kind " ++ diffCls m)

def Project.mark? (P : Project) (it : Json) : Option String := P.delta.bind fun d => d.mark[keyOf it]?
def Project.declMark? (P : Project) (name : String) : Option String := P.delta.bind fun d => d.declMark[name]?

/-! ## Texts of the author -/

def titleOf (d : Json) : String := match J.get d "title" with | .str s => s | _ => ""

def blocks (bs : Json) : H :=
  (J.list bs).map fun b =>
    if J.ats b 0 == "h" then el .h5 (tx (J.ats b 1))
    else if J.ats b 0 == "ul" then el .ul ((J.list (J.at' b 1)).map fun x => el .li (tx (J.text x)))
    else el .p (tx (J.ats b 1))

def orNone (h : H) (say : String := "書かれていない") : H := if h.isEmpty then [none' say] else h
def textOr (s : String) (say : String := "書かれていない") : H := if s = "" then [none' say] else [s]

/-- One part of a description, under the name of its role. -/
def section' (P : Project) (s : Json) (as : List Attr := []) : Node :=
  let role := J.s s "role"
  el .section (el .h4 [word P role] :: if role == "scene" then
      [el .dl [el .dt [word P "who" "誰が"], el .dd (orNone (tx (J.s s "who"))),
        el .dt [word P "situation" "状況"], el .dd (orNone (tx (J.s s "situation"))),
        el .dt [word P "wants" "したいこと"], el .dd (orNone (tx (J.s s "wants")))] "scene"]
    else if J.has s "checks" then
      [el .ul ((J.l s "checks").map fun c => el .li (tx (J.s c "what") ++ when (J.has c "how")
        [el .div [word P "how" "確かめ方の例" ++ ": " ++ J.s c "how"] "meta"]))]
    else blocks (J.get s "blocks")) ("ds ds-" ++ role) as

/-- Problems of the author's description, where the item is shown. They concern the display only, never a proof. -/
def problemsOf (P : Project) (key : List String) (about : Option String := none) : H :=
  let xs := (J.l P.cat "descriptionProblems").filter fun d =>
    J.strs (J.get d "subject") == key && match about with
      | none => true
      | some a => J.null? d "about" || J.s d "about" == a
  if xs.isEmpty then [] else
  [el .div [el .p ["説明の書き方の問題（表示の品質の問題で、命題や証明の成否とは関係が無い）"],
    el .ul (xs.map fun d => el .li (when (!J.null? d "about" && about.isNone) [el .span ["（" ++ J.s d "about" ++ "）"] "meta"]
      ++ [el .span [if J.has d "text" then J.s d "text" else J.s d "fault"] "diag" [.english]]))] "dprob"]

/-- What a reader has to know of a source text: whether it is known to be the one everything else was made from. -/
def Ctx.sourceNote (c : Ctx) (name : String) : Get H := do
  let some e ← c.entry name | return []
  if J.nat (J.at' e 2) == 2 then return []
  let m := J.s ((J.l c.P.cat "modules").getD (J.nat (J.at' e 1)) .null) "name"
  let told (what : String) := (J.l c.P.cat "diagnostics").any fun x => J.s x "what" == what && J.s x "subject" == m
  return if told "source-unconfirmed" then [el .p ["この原文は、命題・型・読み下しのもとになったものと違う可能性があります。原文がコンパイルされたものと同じかどうかを確認できませんでした（書き換えた後にコンパイルし直していない場合など）。命題・型・読み下しは、コンパイルされたものから作っています。"] "warn srcwarn"]
    else if told "source-missing" then [el .p ["原文のファイルが見つからないため、原文を示せません。"] "warn srcwarn"] else []

/-- A list of references that could not be read is not a list without references. -/
def refsNote (d : Json) : H :=
  match J.get d "dependenciesAvailable" with
  | .bool false => [warn ["参照している宣言を読み取れませんでした（参照が無いという意味ではありません）。"]]
  | _ => []

/-- A premise by its title; its Lean name where it has none. -/
def Ctx.premiseTitle (c : Ctx) (name : String) : Node :=
  match c.decl name with
  | .ok (some d) => if titleOf d = "" then termBtn (.decl name) [short name] "code" else termBtn (.decl name) (tx (titleOf d))
  | .ok none => termBtn (.decl name) [short name] "code"
  | .error e => el .span [.wait e]

/-- A name: explained if the catalog has it. -/
def Ctx.nameOr (c : Ctx) (name : String) (known : H) : H :=
  wait do return if (← c.hasName name) then known else [code name]

def propTitle (name : String) (d : Option Json) : Node :=
  let t := (d.map titleOf).getD ""
  if t = "" then el .span [code (short name), "（題名なし）"] "pt untitled" else el .span (tx t) "pt"

end Flowtract.Viewer
