import Flowtract.Viewer.Words

/-!
# Flowtract.Viewer.Read — one proposition in its displays: reading, structure table, formula, Lean

Every sentence of a reading arrives as `lines`; it is shown character for character. A part of each display carries its place
in the proposition, so that the same part can be marked in every display that is open.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

namespace Reading

/-- The node itself and those above it, from the inside out. -/
def above (R : Reading) (k : Nat) : List Nat := go R.nodes.size (some k)
where
  go : Nat → Option Nat → List Nat
    | 0, _ => []
    | _ + 1, none => []
    | n + 1, some k => k :: go n (R.nodes[k]?.bind (·.up))

def within (R : Reading) (k top : Nat) : Bool := (R.above k).contains top

/-- The variable or alias a node names, by the generator's record of binders. -/
def nameOf (R : Reading) (nd : RNode) : Option (Nat × Json) :=
  if nd.kind == "var" || nd.kind == "name" then
    let i := J.nat nd.ref
    if nd.ref.isNull then none else (R.names[i]?).map fun x => (i, x)
  else none

/-- The line in which a node stands. -/
def lineOf (R : Reading) (f : Nat → Bool) : Option Nat := R.lines.toList.findIdx? fun ln => ln.2.any fun s => f s.2

/-- The lines that open and close below a line: each with those it folds. -/
def folds (R : Reading) : List (Nat × List Nat) := walk 10000 (J.get R.raw "logic")
where
  lines : Nat → Json → List Nat
    | 0, _ => []
    | n + 1, x => J.n x "l" :: ((J.l x "parts").flatMap (lines n) ++ if J.has x "rest" then lines n (J.get x "rest") else [])
  walk : Nat → Json → List (Nat × List Nat)
    | 0, _ => []
    | n + 1, x => if x.isNull then [] else
      let l := J.n x "l"
      let own := ((J.l x "parts").flatMap (lines n)).filter (· != l)
      (if own.isEmpty then [] else [(l, own)]) ++ (J.l x "parts").flatMap (walk n) ++ walk n (J.get x "rest")

def fieldRows (R : Reading) : List Json := J.l (J.get R.raw "fields") "rows"

/-- The lines that only identify what the proposition is about; the generator says which. -/
def technical (R : Reading) : List Nat :=
  (R.fieldRows.filter fun r => ["identification", "columnTypes", "scope", "noAbsence"].contains (J.ats r 4)).flatMap fun r =>
    let a := J.nat (J.at' r 2); (List.range (J.nat (J.at' r 3) + 1 - a)).map (a + ·)

end Reading

/-- Which reading is drawn, and the declaration whose author described its variables. -/
structure Of where
  src : Src
  R : Reading
  decl : String

/-- The term a segment stands for: the node itself, or the nearest enclosing node that is a term. -/
def termOf (P : Project) (o : Of) (k : Nat) : Option Term := go (o.R.above k) true
where
  go : List Nat → Bool → Option Term
    | [], _ => none
    | n :: ns, first =>
      match o.R.nodes[n]? with
      | none => none
      | some nd =>
        if nd.kind == "phrase" then some (.phrase (J.nat nd.ref))
        else if nd.kind == "const" then some (.decl (J.text nd.ref))
        else match o.R.nameOf nd with
        | some (i, _) => some (.name o.src i o.decl)
        | none =>
          if nd.kind == "column" && (o.R.columns[J.nat nd.ref]?).isSome then some (.column o.src (J.nat nd.ref))
          else if nd.kind == "field" && J.some? nd.ref then some (.decl (J.text nd.ref))
          else if (P.vocabulary.bind fun v => v.say[nd.kind]?).any fun w => J.some? (J.at' w 2) then some (.word nd.kind)
          else if first then go ns false else none

/-- Whether a name is made of the characters of a Lean name. -/
def latin (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_' || c == '\''
  | [] => false

/-- One segment of a reading. `disp` is the display it is in, if its parts can be chosen; `mark` says a term by a class. -/
def segEl (P : Project) (o : Of) (s : String × Nat) (disp : Option String) (picked : Option Nat) (mark : Bool := false) : Node :=
  let nd : RNode := (o.R.nodes[s.2]?).getD { up := none, kind := "", place := "", ref := .null }
  let nm := o.R.nameOf nd
  let alias' := nm.any fun x => J.ats x.2 2 == "alias"
  let cls := "sg k-" ++ nd.kind
    ++ (if nd.kind == "const" || nd.kind == "lean" then " code" else "")
    ++ (if nd.kind == "field" && (J.l o.R.raw "bare").any (fun b => J.text b == J.text nd.ref) then " code" else "")
    ++ (match nm with
      | some (_, x) => (if J.ats x 0 == J.ats x 1 then " code"
          else if J.some? (J.at' x 1) && latin (J.ats x 0) then " made" else "") ++ if alias' then " al" else " vv"
      | none => "")
  let term := termOf P o s.2
  let around := (o.R.above s.2).findSome? fun k => (o.R.nodes[k]?).bind fun x => if x.kind == "alias" then some x.place else none
  .el .span ([.cls (if mark && term.isSome then cls ++ " t" else cls) false (nm.any fun x => picked == some x.1), .node s.2]
      ++ (if nd.place != "" then [.place nd.place] else [])
      ++ (match around with | some a => [.alias a] | none => [])
      ++ (match nm with | some (i, _) => .binder i :: (if alias' then [.aliasName i] else []) | none => [])
      ++ (if disp.isSome then [.tab false] else []))
    { click := match disp with
        | none => []
        | some d => (match nm with | some (i, _) => if mark then [.pick d i] else [] | none => [])
            ++ match term with | some t => [.term t] | none => [] }
    [s.1]

/-- The head of a line: its indentation and its bullet are signs of the nesting. -/
def headEl (s : String) : Node :=
  el .span (go s.toList "") "rh"
where
  out (acc : String) (rest : H) : H := if acc = "" then rest else .text acc :: rest
  go : List Char → String → H
    | [], acc => out acc []
    | c :: cs, acc =>
      if c = '　' then out acc (el .span ["　"] "ind" :: go cs "")
      else if c = '・' then out acc (el .span ["・"] "bul" :: go cs "")
      else go cs (acc.push c)

/-- A line of a reading, only to be read. -/
def lineText (P : Project) (o : Of) (i : Nat) : H :=
  match o.R.lines[i]? with
  | some ln => [el .span [ln.1] "rh", el .span (ln.2.map fun s => segEl P o s none none) "rb"]
  | none => []

def nullWord : String → String
  | "NULLABLE" => "あり得る" | "REQUIRED" => "なし" | "REPEATED" => "配列" | m => m

/-- Columns in the order of the table: name, type and, where it is known, whether NULL may occur. -/
def columnsTable (cols : List (String × String × String)) (caption : String := "") (hidden : Bool := false) : Node :=
  let modes := cols.any fun c => c.2.2 != ""
  el .div [el .table (when (caption != "") [el .caption [code caption]]
    ++ [el .tr ([el .th ["順"], el .th ["カラム"], el .th ["型"]] ++ when modes [el .th ["NULL"]])]
    ++ cols.zipIdx.map fun (c, i) => el .tr ([el .td [toString (i + 1)], el .td [code c.1], el .td [c.2.1]]
      ++ when modes [el .td [nullWord c.2.2]])) "dt small cols"] "scroll" (if hidden then [.hide] else [])

def cols (j : Json) : List (String × String × String) := (J.list j).map fun c => (J.ats c 0, J.ats c 1, J.ats c 2)

/-- What the button before the lines that only identify the table says. -/
def techLabel (R : Reading) : String :=
  match R.fieldRows.find? (fun r => J.ats r 4 == "scope") with
  | some r => if J.some? (J.at' r 5) then "前提が読むテーブル: " ++ "、".intercalate (J.strs (J.at' r 5)) else target
  | none => target
where
  target : String :=
    let t := J.get R.raw "target"
    "対象テーブルと出力の列" ++ if t.isNull then "" else if !J.has t "columns" then "（列の一覧を読み取れない）"
      else let cs := J.l t "columns"
        if cs.isEmpty then "" else s!"（{cs.length}）: " ++ "、".intercalate (cs.map fun c =>
          if (J.at' c 0).isNull then "位置 " ++ J.ats c 2 else J.ats c 0)

/-- The key of the button that folds what is below a line, and of the lines that only identify the table. -/
def lineKey (k : String) (l : Nat) : String := s!"{k}/l{l}"
def techKey (k : String) : String := k ++ "/tech"

/-- The lines of a reading that are out of sight. -/
def Ctx.hiddenLines (c : Ctx) (k : String) (R : Reading) : List Nat :=
  (if c.isOpen (techKey k) then [] else R.technical)
    ++ (R.folds.filter fun f => !c.isOpen (lineKey k f.1) true).flatMap (·.2)

/-- One line of a reading: the button that folds what is below it, its head, its segments. -/
def Ctx.readingLine (c : Ctx) (k : String) (o : Of) (i : Nat) (ln : String × List (String × Nat)) (fold : Option (Nat × List Nat))
    (hidden : Bool) : Node :=
  el .div ((match fold with
      | some (l, ls) =>
        let o' := c.isOpen (lineKey k l) true
        [.el .button [.cls "fd" false false, .button, .expanded o', .tab false,
            .label s!"この行の下の入れ子（{ls.length} 行）を畳む・開く", .title ((if o' then "畳む" else "開く") ++ s!"（下の {ls.length} 行）")]
          { click := [.put [lineKey k l] (!o')], stop := true, span := l :: ls } []]
      | none => [])
      ++ [headEl ln.1, el .span (ln.2.map fun s => segEl c.P o s (some k) (c.ui.picks.lookup k) true) "rb"]) "rl"
    (.mark .line (toString i) :: (if hidden then [.hide] else [])
      ++ match fold with | some (l, _) => if c.isOpen (lineKey k l) true then [] else [.mark .folded ""] | none => [])

/-- A reading: one element per line, one per segment. `k` names it on its page. -/
def Ctx.readingView (c : Ctx) (k : String) (o : Of) : Node :=
  let R := o.R
  let fs := R.folds
  let tech := R.technical
  let hidden := c.hiddenLines k R
  let techOpen := c.isOpen (techKey k)
  let target := J.get R.raw "target"
  let techEl : H := [el .div ([button [.put [techKey k] (!techOpen)] [techLabel R] "techb" [.expanded techOpen]]
    ++ when (J.has target "columns") [columnsTable ((cols (J.get target "columns")).map fun x => (x.1, x.2.1, "")) (J.s target "table") (!techOpen)])
    "tech"]
  let rows := R.lines.toList.zipIdx.flatMap fun (ln, i) =>
    let row := c.readingLine k o i ln (fs.find? (·.1 == i)) (hidden.contains i)
    if tech.head? == some i then techEl ++ [row] else [row]
  .el .div [.cls "rd" false false, .disp .reading, .role "group", .label "読み下し（矢印キーで部分を移る。Enter で用語の説明）"]
    { walk := some (k, true) } ((if J.has target "why" then [meta' [J.s target "why"]] else []) ++ rows)

/-- The parts of a reading that are shown as Lean wrote them, with the reason of each. -/
def unreadList (P : Project) (R : Reading) : H :=
  let xs := J.l R.raw "unread"
  when (!xs.isEmpty) [el .div [el .p [label P "unread" "Lean の原文のまま示した部分がある。"],
    el .ul (xs.map fun u => el .li [code (J.ats u 1) "lean", " ", el .span ["理由: "] "meta", el .span [J.ats u 2] "diag" [.english]] ""
      [.place (J.ats u 0)])] "unread"]

/-! ## The structure table -/

def Ctx.cell (c : Ctx) (k : String) (o : Of) (x : Json) : H :=
  let a := J.nat (J.at' x 0)
  if (J.list x).length == 3 then
    let top := J.nat (J.at' x 2)
    [el .div (((o.R.lines[a]?.map (·.2)).getD []).filter (fun s => o.R.within s.2 top) |>.map fun s => segEl c.P o s (some k) none) "tc"]
  else (List.range (J.nat (J.at' x 1) + 1 - a)).map fun i =>
    let ln := (o.R.lines[a + i]?).getD ("", [])
    el .div [headEl ln.1, el .span (ln.2.map fun s => segEl c.P o s (some k) none) "rb"] "tc"

def Ctx.structTable (c : Ctx) (k : String) (o : Of) : Node :=
  let R := o.R
  let raw := R.raw
  let tab (key : String) (kids : H) : Node :=
    el .div [.el .table [.cls "st" false false, .disp .table] { walk := some (key, false) } kids] "scroll"
  let one := when (J.has raw "table") [tab (k ++ "/st") ((J.l raw "table").flatMap fun row =>
    let cs := J.list (J.at' row 1)
    cs.zipIdx.map fun (x, i) => el .tr (when (i == 0) [el .th [label c.P (J.ats row 0) (J.ats row 0)] "" [.rowHead, .rowspan cs.length]]
      ++ [el .td (c.cell (k ++ "/st") o x)]))]
  let two := when (J.has raw "fields") <|
    let subject := J.n (J.get raw "fields") "subject"
    let line := (R.lineOf fun n => R.within n subject).bind fun i => R.lines[i]?
    let subj := ((line.map (·.2)).getD []).filter fun s => R.within s.2 subject
    [tab (k ++ "/ft") (when (!subj.isEmpty) [el .caption (subj.map fun s => segEl c.P o s (some (k ++ "/ft")) none)]
      ++ [el .tr [el .th [label c.P "item" "項目"], el .th [label c.P "content" "内容"]]]
      ++ R.fieldRows.map fun r => el .tr [el .th (.text (J.ats r 0) :: when (J.ats r 0 != short (J.ats r 1)) [el .br [], code (short (J.ats r 1)) "small"]) "" [.rowHead],
          el .td (c.cell (k ++ "/ft") o (.arr [J.at' r 2, J.at' r 3]))])]
  el .div (one ++ two) "tables"

/-! ## The formula: the display model the generator made, as MathML -/

namespace Formula

def segText (j : Json) : String := String.join ((J.list j).map fun x => match x with | .str s => s | x => J.ats x 1)

/-- What is needed to draw a formula. -/
structure Env where
  P : Project
  decl : String
  picked : Option Nat
  names : List String
  vars : Array Json
  body : Bool
  /-- Whether the catalog explains a name. -/
  has : String → Bool

def fuel : Nat := 100000

def kind (n : Json) : String := J.s n "k"
def binder? (n : Json) : Bool := ["all", "ex", "lam"].contains (kind n)
def kid (n : Json) (i : Nat) : Json := (J.l n "c").getD i .null

variable (e : Env)

def Env.rule (id : String) : Nat × String × String :=
  match e.P.sym[id]? with | some r => (J.n r "prec", J.s r "sym", J.s r "form") | none => (9, id, "call")

def Env.prec (n : Json) : Nat :=
  if kind n == "op" then (e.rule (J.s n "r")).1
  else if binder? n || (kind n == "app" && J.s n "r" == "ite") then 0
  else if kind n == "lean" && (segText (J.get n "t")).any Char.isWhitespace then 0 else 9

def Env.varName (n : Json) : String := ((e.vars[J.n n "v"]?).map (J.s · "n")).getD ""
def Env.varType (n : Json) : String := ((e.vars[J.n n "v"]?).map fun x => segText (J.get x "ty")).getD ""

/-- About how long the text of a part is. -/
def Env.size : Nat → Json → Nat
  | 0, _ => 0
  | f + 1, n =>
    if kind n == "lean" then (segText (J.get n "t")).length
    else if kind n == "var" then max 1 (e.varName n).length
    else (match J.get n "t" with | .str s => s.length | _ => 0)
      + (if binder? n then 5 + (e.varName n).length + (e.varType n).length else 0)
      + (if kind n == "proj" then (J.s n "f").length + 1 else if J.has n "f" then Env.size f (J.get n "f") else 0)
      + ((J.l n "c").map fun c => Env.size f c + 3).sum

def mrow (kids : H) (as : List Attr := []) : Node := el .mrow kids "" as
def mo (s : String) (as : List Attr := []) (on : On := {}) : Node := el .mo [s] "" as on
def mtext (cls s : String) : Node := el .mtext [s] cls

/-- A sign of a rule: choosing it explains it. -/
def Env.sign (s id : String) : Node :=
  mo s [.rule id] { click := if e.P.sym.contains id then [.term (.sym id)] else [] }

/-- A variable keeps the number of its binder: the same number is the same variable. -/
def Env.var (i : Nat) : Node :=
  let name := ((e.vars[i]?).map (J.s · "n")).getD "?"
  let twins := (e.names.filter (· == name)).length > 1
  let nth := ((e.names.take (i + 1)).filter (· == name)).length
  let on : On := { click := [.pick e.decl i, .term (.fvar e.decl i)] }
  let sel := e.picked == some i
  if twins then .el .msub [.cls "" false sel, .var i] on [el .mi [name] "mv", el .mn [toString nth]]
  else .el .mi [.cls "mv" false sel, .var i] on [name]

def Env.const (s name : String) : Node :=
  if name = "" then el .mi [s] "mc" else el .mi [s] "mc" [.const name] { click := if e.has name then [.term (.decl name)] else [] }

/-- A part carries its place in the proposition. -/
def placed (n : Json) : Node → Node
  | .el t as on ks => if J.has n "p" then .el t (as ++ [.place (J.s n "p"), .tab false]) on ks else .el t as on ks
  | x => x

def listed (xs : H) : H := commas (xs.map fun x => [x]) "," |>.map fun x => match x with | .text s => mo s | x => x

mutual
def Env.par : Nat → Json → Bool → Node
  | 0, _, _ => ""
  | f + 1, n, need => let r := Env.inl f n; if need then mrow [mo "(", r, mo ")"] else r
def Env.inl : Nat → Json → Node
  | 0, _ => ""
  | f + 1, n => placed n <|
    let item (x : Json) : Node := Env.par f x (e.prec x == 0)
    let kids := J.l n "c"
    match kind n with
    | "var" => if J.null? n "v" || (e.vars[J.n n "v"]?).isNone then el .mi ["?"] else e.var (J.n n "v")
    | "const" => e.const (J.s n "t") (J.s n "n")
    | "num" => el .mn [J.s n "t"]
    | "str" => mtext "str" (Json.quote (J.s n "t"))
    | "lean" => mtext "lean" (segText (J.get n "t"))
    | "proj" => mrow [Env.par f (kid n 0) (e.prec (kid n 0) < 9), mo ".", e.const (J.s n "f") (J.s n "n")]
    | "all" | "ex" => mrow [e.sign (e.rule (kind n)).2.1 (kind n), e.var (J.n n "v"), mo ":", mtext "lean" (e.varType n), mo ",", Env.inl f (kid n 0)]
    | "lam" => mrow [e.var (J.n n "v"), mo ":", mtext "lean" (e.varType n), e.sign "↦" "lam", Env.inl f (kid n 0)]
    | "app" =>
      if J.s n "r" == "ite" then
        mrow [mtext "kw" "if ", item (kid n 0), mtext "kw" " then ", item (kid n 1), mtext "kw" " else ", item (kid n 2)]
      else mrow (Env.par f (J.get n "f") (e.prec (J.get n "f") < 9)
        :: when (!kids.isEmpty) (mo "(" :: listed (kids.map item) ++ [mo ")"]))
    | "op" =>
      let r := J.s n "r"
      let (p, s, form) := e.rule r
      if form == "infix" || form == "infixrev" then
        let a := kid n (if form == "infix" then 0 else 1)
        let b := kid n (if form == "infix" then 1 else 0)
        mrow [Env.par f a (e.prec a ≤ p), e.sign s r, Env.par f b (e.prec b ≤ p)]
      else if form == "prefix" then mrow [e.sign s r, Env.par f (kid n 0) (e.prec (kid n 0) < 9)]
      else if form == "abs" then mrow [e.sign "|" r, item (kid n 0), mo "|"]
      else mrow (mo (if form == "list" then "[" else "(") :: listed (kids.map item) ++ [mo (if form == "list" then "]" else ")")])
    | _ => mtext "lean" "?"
end

def math (n : Node) (as : List Attr := []) : Node := el .math [n] "" as

/-- The operands of a chain of one connective, each with the node that joins it to the one before. -/
def chain (r : String) : Nat → Json → Option Json → List (Json × Option Json)
  | 0, n, by' => [(n, by')]
  | f + 1, n, by' =>
    if kind n == "op" && J.s n "r" == r then (kid n 0, by') :: chain r f (kid n 1) (some n) else [(n, by')]

mutual
/-- A formula in lines: one per variable introduced, one per operand of a long chain. -/
def Env.block : Nat → Json → Bool → Node
  | 0, _, _ => ""
  | f + 1, n, top =>
    if binder? n then el .div (Env.binders f n top) "fq"
    else
      let r := J.s n "r"
      if kind n == "op" && ["imp", "and", "or", "iff"].contains r && e.size fuel n > 60 then
        let (p, s, _) := e.rule r
        let rows := if r == "iff" then [(kid n 0, none), (kid n 1, some n)] else chain r f n none
        el .div (rows.map fun (x, by') =>
          let sym : Node := match by' with
            | some op => .el .span ([.cls "fs" false false, .rule r] ++ if J.has op "p" then [.place (J.s op "p"), .tab false] else [])
                { click := if e.P.sym.contains r then [.term (.sym r)] else [] } [s]
            | none => el .span [""] "fs"
          el .div [sym, el .div [Env.block f x false] (if e.prec x ≤ p then "fg" else "")] "frow") "fr"
      else el .div [math (e.inl fuel n)] "fl"
def Env.binders : Nat → Json → Bool → H
  | 0, _, _ => []
  | f + 1, n, top =>
    if binder? n then
      let argument := top && e.body && kind n == "lam"
      let head := if kind n == "lam" then e.var (J.n n "v") else mrow [e.sign (e.rule (kind n)).2.1 (kind n), e.var (J.n n "v")]
      el .div (when argument [el .span ["引数 "] "fw"] ++ [placed n (math head), " : ", code (e.varType n)]
          ++ when (!argument) [if kind n == "lam" then " ↦" else " ,"]) "fb"
        :: Env.binders f (kid n 0) (top && !(e.body && kind (kid n 0) != "lam"))
    else [Env.block f n false]
end

end Formula

/-- The names of definitions in a formula. -/
def Formula.consts : Nat → Json → List String
  | 0, _ => []
  | f + 1, n => (if J.has n "n" then [J.s n "n"] else []) ++ (if J.has n "f" then Formula.consts f (J.get n "f") else [])
    ++ (J.l n "c").flatMap (Formula.consts f)

/-- The formula of a declaration, or why there is none. `k` names it on its page. -/
def Ctx.formulaView (c : Ctx) (k : String) (d : Json) : Get Node := do
  let m := J.get (J.get d "views") "math"
  if m.isNull then return meta' ["この宣言には数式の表示が無い。"]
  if J.has m "none" then return meta' ["数式では表示していない（表示モデルから元の項を組み立て直す照合に通らなかった）。Lean の表記を見る。"]
  let vars := J.l m "vars"
  let known ← (Formula.consts Formula.fuel (J.get m "m")).eraseDups.filterM c.hasName
  let e : Formula.Env := { P := c.P, decl := J.s d "name", picked := c.ui.picks.lookup k, names := vars.map (J.s · "n"), vars := vars.toArray
                           body := J.s m "of" == "body", has := known.contains }
  let syms := (J.strs (J.get m "rules")).filterMap fun id => c.P.sym[id]?
  return el .div ([.el .div [.cls "fm" false false, .disp .formula] { walk := some (k, false) } [e.block Formula.fuel (J.get m "m") true]]
    ++ when (J.has m "hidden") [meta' [s!"Lean が自動で補う引数 {J.s m "hidden"} 個は数式に出していない。"]]
    ++ when (!syms.isEmpty) [el .p ("この式の記号: " :: commas (syms.map fun r => [termBtn (.sym (J.s r "id")) [J.s r "sym" ++ " " ++ J.s r "read"]]) "　") "meta syms"]
    ++ [meta' ["変数・定義の名前・記号を選ぶと説明が開く。変数を選ぶと、同じ変数（同じ束縛）の所に印が付く。"]])

/-- The printed Lean of the proposition, the form the places refer to. -/
def Ctx.leanView (c : Ctx) (k : String) (R : Reading) : Get Node := do
  let kids ← (J.l R.raw "lean").mapM fun s => do
    if !J.some? (J.at' s 1) then return (.text (J.ats s 0) : Node)
    let n := J.ats s 2
    let known ← if n = "" then pure false else c.hasName n
    return .el .span ([.place (J.ats s 1), .tab false] ++ if n = "" then [] else [.cls "lc" false false, .const n])
      { click := if known then [.term (.decl n)] else [] } [J.ats s 0]
  return .el .pre [.cls "lean" false false, .disp .lean] { walk := some (k, false) } kids

/-! ## Tables of values and data structures of definitions -/

/-- Why a definition whose arguments are all finite has no table; where they are not, no table is to be expected. -/
def noTable : String → String
  | "too-many" => "入力の組合せが上限を超える" | "no-value" => "結果を値として評価できない" | "too-much" => "評価の計算の量が上限に達した"
  | "too-long" => "値が大きすぎて、書き出せない" | "internal" => "検査に通らなかった" | _ => ""

def Ctx.tableDecl (c : Ctx) (k : String) (d : Json) : Node :=
  let t := J.get (J.get d "views") "table"
  let folded := J.has t "folded"
  let key := k ++ "/rows"
  let full := !folded || c.isOpen key
  let n := (J.l t "columns").length
  let rows := J.l t (if full then "rows" else "folded")
  el .div [
    el .div [el .div [el .table (el .tr ((J.l t "columns").map (fun x => el .th [J.text x]) ++ [el .th [J.s t "result"] "res"])
      :: rows.map fun r => el .tr ((List.range n).map (fun i =>
          if (J.at' r i).isNull then el .td ["どれでも"] "any" else el .td [if J.ats r i = "" then "—" else J.ats r i])
        ++ [el .td [J.ats r n] "res"])) "dt"] "scroll"] "db",
    el .div (.text s!"入力 {J.s t "inputs"} 通りのすべてについて、Lean の定義を評価した値。入力に漏れが無いことと各行の値は、生成時に Lean のカーネルが検査した。"
      :: when folded [.text (if full then " 全行を表示中。" else s!" 結果が変わらない列を「どれでも」にまとめた {(J.l t "folded").length} 行（全行と同じ判定になることを検査済み）。"),
        " ", button [.put [key] (!full)] [if full then "まとめた表に戻す" else s!"全 {J.s t "inputs"} 行を表示"] "pbtn allrows" [.expanded full]]) "df"] "dg"

def Ctx.fieldsDecl (c : Ctx) (d : Json) : Get Node := do
  let f := J.get (J.get d "views") "fields"
  let cs := J.l f "constructors"
  let rows ← if J.has f "structure" then
      (el .tr [el .th ["項目"], el .th ["型"]] :: ·) <$> (J.l (cs.getD 0 .null) "fields").mapM fun x => do
        return el .tr [el .td [J.ats x 0], el .td (← c.leanSegs (J.at' x 1))]
    else
      (el .tr [el .th ["形"], el .th ["持つ値"]] :: ·) <$> cs.mapM fun k => do
        let xs ← (J.l k "fields").mapM fun x => return (.text (J.ats x 0 ++ " : ") : Node) :: (← c.leanSegs (J.at' x 1))
        return el .tr [el .td [J.s k "short"], el .td (if xs.isEmpty then [none' "なし"] else commas xs "、 ")]
  return el .div [el .div [el .table rows "dt"] "scroll", meta' ["型の定義から取り出した項目。矢印や流れは描かない。"]]

end Flowtract.Viewer
