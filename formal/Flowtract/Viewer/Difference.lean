import Flowtract.Viewer.ReadingDiff

/-!
# Flowtract.Viewer.Difference — the difference from the catalog the caller named

What differs, which requirement it touches and whether it matters for the guarantee are Lean's (`Flowtract.Catalog`); the page
says it, losses first. Changes of texts for people stand apart, in one fold.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

def ITEMKIND : List (String × String) := [("title", "題名"), ("category", "区分"), ("purpose", "目的の文"), ("subject", "対象の文"),
  ("attributes", "属性"), ("notes", "適用範囲・制約などの文"), ("guarantees", "満たすべき条件の構成"), ("statements", "挙げている命題"), ("premises", "前提"),
  ("premisePlacement", "前提の書き方（並び順や置き場所。どの命題の前提も同じ）"), ("unread", "読み取れなかった宣言"), ("description", "役割ごとに分けた説明")]
def DECLKIND : List (String × String) := [("kind", "宣言の種類"), ("body", "本体の有無"), ("signature", "型"), ("variables", "変数"), ("premises", "前提"),
  ("conclusion", "結論"), ("conclusion-unconfirmed", "結論（比較未確認: 変数の対応を確定できない）"), ("arrangement", "変数と前提の並び"), ("members", "構成子"), ("title", "題名（著者）")]
def GOALKIND : List (String × String) := [("kind", "種別"), ("title", "題名"), ("about", "説明文"), ("parent", "親の項目"),
  ("requirements", "挙げている要件"), ("targets", "関わる検証対象")]
def CONDRULE : String := "条件は題名だけで対応づけている。題名が書き換えられた条件は、削除と追加として示す（どれがどれを引き継いだかは推測しない）。両方に同じ内容である条件は示さない。"

def said (names : List (String × String)) (k : String) : String := (names.lookup k).getD k
def nonEmpty (xs : List String) : List String := xs.filter (· != "")

/-! ## The difference of a source text -/

/-- The rows that begin a run of changed rows. -/
def changeStarts (rows : List Json) : List Nat :=
  ((rows.zip (Json.null :: rows)).zipIdx.filter fun ((r, b), _) => J.ats r 0 != "=" && (b.isNull || J.ats b 0 == "=")).map (·.2)

/-- The place of a change on its page. -/
def changeId (k : String) (i : Nat) : String := s!"{k}/change{i}"

/-- How many unchanged rows stay in view beside a change. -/
def NEAR : Nat := 3

/-- The long runs of unchanged rows without the rows beside a change: where each begins, and how many rows it has. `at'`: the
place of the first row; `run`: how many unchanged rows end before it, from the first row on or from a change on. -/
def unchangedFrom : List Json → Nat → Nat → List (Nat × Nat)
  | [], at', run => let head := if run = at' then 0 else NEAR; if run > head + 2 then [(at' - run + head, run - head)] else []
  | r :: rs, at', run =>
    if J.ats r 0 == "=" then unchangedFrom rs (at' + 1) (run + 1) else
    let head := if run = at' then 0 else NEAR
    (if run > head + NEAR + 2 then [(at' - run + head, run - head - NEAR)] else []) ++ unchangedFrom rs (at' + 1) 0
def unchanged (rows : List Json) : List (Nat × Nat) := unchangedFrom rows 0 0
def sameKey (k : String) (i : Nat) : String := s!"{k}/same{i}"

/-- A line of one of the two texts, by the number the row has for it. -/
def lineAt (xs : Array String) (r : Json) (i : Nat) : String := (xs[J.nat (J.at' r i) - 1]?).getD ""
/-- A changed line in pieces, those that differ marked. -/
def pieces (x : Json) (t : Tag) : H := (J.list x).map fun p => if J.some? (J.at' p 0) then el t [J.ats p 1] else .text (J.ats p 1)
/-- What a changed row takes away, and what it brings. -/
def oldSide (a : Array String) (r : Json) : H := if J.ats r 0 == "~" then pieces (J.at' r 3) .del else [lineAt a r 1]
def newSide (b : Array String) (r : Json) : H := if J.ats r 0 == "~" then pieces (J.at' r 4) .ins else [lineAt b r 2]
def lineNo (n : String) : Node := el .td [n] "ln"

/-- A row both texts have. -/
def sameRow (split : Bool) (a b : Array String) (r : Json) : Node :=
  if split then el .tr [lineNo (J.ats r 1), el .td [lineAt a r 1], lineNo (J.ats r 2), el .td [lineAt b r 2]]
  else el .tr [lineNo (J.ats r 1), lineNo (J.ats r 2), el .td [""] "sg", el .td [lineAt b r 2]]

/-- A changed row: what was removed on the left or after −, what was added on the right or after ＋, each in its colour. `as`: the
place of a change, on its first row. -/
def changedRow (split : Bool) (a b : Array String) (r : Json) (as : List Attr) : H :=
  let was := oldSide a r
  let is := newSide b r
  let o := lineNo (J.ats r 1)
  let n := lineNo (J.ats r 2)
  let kind := J.ats r 0
  if split then
    [if kind == "-" then el .tr [o, el .td was "r", lineNo "", el .td [""] "e"] "" as
      else if kind == "+" then el .tr [lineNo "", el .td [""] "e", n, el .td is "a"] "" as
      else el .tr [o, el .td was "r", n, el .td is "a"] "" as]
  else
    when (kind != "+") [el .tr [o, lineNo "", el .td ["−"] "sg", el .td was] "r" as]
      ++ when (kind != "-") [el .tr [lineNo "", n, el .td ["＋"] "sg", el .td is] "a" (if kind == "+" then as else [])]

/-- The row that stands for a run of unchanged rows and opens it. -/
def foldRow (k : String) (s n : Nat) : Node :=
  el .tr [el .td [button [.put [sameKey k s] true] [s!"変更のない {n} 行を表示"]] "" [.colspan 4]] "fold"

/-- What stands in the table for the row at a place. -/
def diffRow (split : Bool) (k : String) (a b : Array String) (starts : List Nat) (shut : List (Nat × Nat)) (r : Json) (i : Nat) : H :=
  match shut.find? (·.1 == i) with
  | some (s, n) => [foldRow k s n]
  | none =>
    if shut.any fun x => x.1 ≤ i && i < x.1 + x.2 then [] else
    if J.ats r 0 == "=" then [sameRow split a b r] else
    changedRow split a b r (match starts.idxOf? i with | some n => [.id (changeId k n)] | none => [])

/-- The runs of unchanged rows the reader has not opened. -/
def Ctx.shutRuns (c : Ctx) (k : String) (rows : List Json) : List (Nat × Nat) := (unchanged rows).filter fun x => !c.isOpen (sameKey k x.1)

/-- The rows of the comparison of two texts, long runs of unchanged rows as one row that opens them; side by side or in one
column, and the way from change to change. -/
def Ctx.diffTable (c : Ctx) (k : String) (rows : List Json) (old new : String) : Node :=
  let a := (old.splitOn "\n").toArray
  let b := (new.splitOn "\n").toArray
  let starts := changeStarts rows
  let split := c.ui.split
  let shut := c.shutRuns k rows
  let body := rows.zipIdx.flatMap fun (r, i) => diffRow split k a b starts shut r i
  let count := starts.length
  let mode (s : Bool) (w : String) : Node := button [.sides s] [w] (if split == s then "on" else "")
  el .div [el .div ([mode true "左右に並べる", mode false "1 列にまとめる"]
      ++ when (count > 1) [button [.change k count false] ["前の変更"], button [.change k count true] ["次の変更"]]) "dbar",
    el .div [el .div [if split then "左: 比較対象（旧）　右: 現在（新）" else "− 比較対象（旧）　＋ 現在（新）"] "fh", el .div [el .table body "d"] "scroll"] "dfile"]

def twoside (title : H) (a b : String) : H :=
  if (a = "") != (b = "") then
    [el .h4 title, el .div [el .b [if a != "" then "削除された文" else "追加された文"], if a != "" then a else b] "oneside"]
  else [el .h4 title, el .div [el .div (el .b ["比較対象（旧）"] :: textOr a "なし") "o", el .div (el .b ["現在（新）"] :: textOr b "なし") "nw"] "twoside"]

/-! ## Words of a changed requirement -/

section
variable (c : Ctx) (D : Delta)

/-- The parts of a description that differ, each by its name. -/
def roleWords (rs : Json) : List String := (J.list rs).map fun x => J.ats x 0 ++
  match J.ats x 1 with | "added" => "の追加" | "removed" => "の削除" | "changed" => "の変更" | _ => ""

def kindsOf (x : Json) : List String := J.strs (J.get x "kinds")
def condsOf (ch : Json) (k : String) : List Json := (J.l (J.get ch "conditions") "changed").filter fun x => (kindsOf x).contains k
def textConds (ch : Json) : List Json := condsOf ch "about"

def substanceOf (k : String) : List String := match D.review[k]? with | some e => J.strs (J.get e "substance") | none => []

/-- What changed of the target of a requirement, not of its text. -/
def ofTarget : List String := ["outputColumns", "outputColumnsUnread", "inputSchemas", "inputSchemasUnread", "externalContracts", "externalContractsUnread"]
def ownSubstance (ch : Json) : List String := (substanceOf D (keyOf (J.get (J.get ch "new") "item"))).filter fun s => !ofTarget.contains s

/-- The kinds of the change of a requirement that concern only what is written for people. -/
def textKinds (ch : Json) : List String :=
  (J.strs (J.get ch "textKinds")).flatMap (fun k =>
      if k == "description" && !(J.l ch "roles").isEmpty then (roleWords (J.get ch "roles")).map ("要件の" ++ ·)
      else if k == "guarantees" then [] else [said ITEMKIND k])
    ++ ((textConds ch).flatMap fun x => if (J.l x "roles").isEmpty then ["説明文の変更"] else roleWords (J.get x "roles")).eraseDups.map ("条件の" ++ ·)
    ++ if J.has ch "conditionsRearranged" || ((ownSubstance D ch).isEmpty && (kindsOf ch).contains "statements") then ["条件や定理の並び順"] else []

def condName (x : Json) : H :=
  tx (J.s x "title") ++ when (J.l x "statements").isEmpty [el .span ["（形式命題なし）"] "meta"]

def premisesOfChange (ch : Json) : List String :=
  (J.strs (J.get ch "premisesRemoved") ++ J.strs (J.get ch "premisesAdded")
    ++ (J.l ch "premiseMoves").flatMap fun m => J.strs (J.get m "removed") ++ J.strs (J.get m "added")).eraseDups

def premiseOr (name : String) : H := c.nameOr name [c.premiseTitle name]

/-- The external processing a differing contract is about: as declared now, or before where it is declared no more. -/
def contractCallee (x : Json) : String := calleeText (J.get x (if J.some? (J.get x "new") then "new" else "old"))

/-- What matters for the guarantee in a changed requirement: how it is marked, its word, and what it is about. -/
def substance (ch : Json) (k : String) : String × String × List H :=
  let cds := J.get ch "conditions"
  let titles (xs : List Json) : List H := xs.map fun x => tx (J.s (J.get x "new") "title")
  match k with
  | "conditionRemoved" => ("rm", "削除された条件", (J.l cds "removed").map condName)
  | "unformalized" => ("rm", "形式命題が無くなった条件", titles (condsOf ch "unformalized"))
  | "propositions" => ("ch", "形式命題が変わった条件", titles (condsOf ch "statements"))
  | "premises" => ("ch", "前提の変更", (premisesOfChange ch).map (premiseOr c))
  | "unread" => ("rm", "読み取れない宣言の違い", (J.strs (J.get (J.get (J.get ch "new") "item") "missing")).map fun x => [code x])
  | "conditionAdded" => ("ad", "追加された条件", (J.l cds "added").map condName)
  | "formalized" => ("ad", "形式命題が付いた条件", titles (condsOf ch "formalized"))
  | "supporting" => ("ch", "補助的な定理の違い", [])
  | "outputColumns" => ("ch", "出力の列の変更", [])
  | "outputColumnsUnread" => ("rm", "出力の列を比べられない", [])
  | "inputSchemas" => ("ch", "前提にしている入力テーブルの宣言の変更", (J.strs (J.get D.df "premiseTables")).map fun t => [code t])
  | "inputSchemasUnread" => ("rm", "入力テーブルの宣言を読み取れず、比べられない", [])
  | "externalContracts" => ("ch", "前提にしている外部の処理の契約の変更", (J.l (J.get D.df "contracts") "contracts").map fun x => [code (contractCallee x)])
  | "externalContractsUnread" => ("rm", "外部の処理の契約を読み取れず、比べられない", [])
  | k => ("ch", k, [])

def MANYNAMES : Nat := 5

def substanceView (ch : Json) (kinds : List String) : Node :=
  el .ul (kinds.map fun k =>
    let (cls, w, xs) := substance c D ch k
    let most := if cls == "rm" then xs.length else MANYNAMES
    el .li (el .span [w ++ if xs.length > 1 then s!" {xs.length} 件" else ""] ("kind " ++ cls) :: match xs with
      | [] => []
      | [x] => ": " :: x
      | xs => [el .ul ((xs.take most).map (el .li ·) ++ when (xs.length > most) [el .li [s!"ほか {xs.length - most} 件"] "meta"])]) "" [.mark .sub k]) "subst"

/-- What the comparison of two specifications cannot know of a verification target. -/
def diffLimit : Node := meta' ["SQL と、検証対象がテーブルかビューかは、ここでは比べていません。新しく宣言された入力テーブルを検証対象が読むかどうかと、契約のある外部の処理を呼び出すかどうかは、SQL で決まります。"]

def columnsUnread (t : Json) : Node := el .div [el .p ["出力の列の一覧に問題があり、比べられません。"],
  el .ul ((J.strs (J.get t "old")).map (fun x => el .li [tn ("比較対象: " ++ x)]) ++ (J.strs (J.get t "new")).map fun x => el .li [tn ("現在: " ++ x)]) "plain"] "warn"

def columnDiffTable (t : Json) : Node :=
  let side (x : Json) := if J.some? x then some (J.ats x 0, J.ats x 1, J.ats x 2) else none
  columnDifferences ((J.l t "differences").map fun d => (J.n d "position", side (J.get d "old"), side (J.get d "new"))) "比較対象" "現在"

def formalSpan (x : Json) : Node :=
  if formal? x then el .span [icon .formalized, " 形式化済み"] "stv fo" [.mark .fact "formalization"] else factMark true

def declLink (name : String) : Node := link (.project c.P.id (.decl name)) ["違いを見る"]

/-- Statements no longer named and newly named; one named on both sides is the same name with another content. -/
def stmtMarks (rm ad : List String) : Node :=
  let li (m n : String) : Node :=
    let o := if m == "removed" then (D.oldDecl[n]?.map titleOf).getD "" else ""
    el .li (markSpan m :: " " :: if o != "" then tx o else
      c.nameOr n (c.premiseTitle n :: when (D.declMark[n]? == some "changed") ["　", declLink c n]))
  el .ul ((rm.filter ad.contains).map (li "changed") ++ (rm.filter (!ad.contains ·)).map (li "removed")
    ++ (ad.filter (!rm.contains ·)).map (li "added")) "plain"

def condDiff (k : String) (cd : Json) : Node :=
  let one (m : String) (x : Json) (i : Nat) : Node :=
    let about := J.s x "about"
    el .div (el .div ([markSpan m, " ", el .b (tx (J.s x "title")), "　", formalSpan x]) :: if about = "" then [] else
      if about.length > SHORT then [c.fold s!"{k}/{m}{i}" ["説明"] (fun _ => [el .p [about] "say"]) "sm"] else [el .p [about] "say"]) "cd"
  let changed := (J.l cd "changed").filter fun x => !J.has x "text"
  let lost (x : Json) := (kindsOf x).contains "unformalized"
  el .div ((J.l cd "removed").zipIdx.map (fun (x, i) => one "removed" x i)
    ++ (changed.filter lost ++ changed.filter (!lost ·)).map (fun x =>
        let new := J.get x "new"
        let rm := J.strs (J.get x "statementsRemoved")
        let ad := J.strs (J.get x "statementsAdded")
        el .div (el .div [markSpan "changed", " ", el .b (tx (J.s new "title")), "　", formalSpan new]
          :: when (lost x) [warn ["この条件は形式命題を持たなくなった。この条件について、形式的には何も述べられなくなった。"]]
          ++ when ((kindsOf x).contains "formalized") [meta' ["形式命題が付いた。"]]
          ++ when (!(rm ++ ad).isEmpty) [stmtMarks c D rm ad]) "cd")
    ++ (J.l cd "added").zipIdx.map fun (x, i) => one "added" x i) "cds"

/-- Said once per page, at its head: that premises changed and what that may mean. Which did is Lean's. -/
def premiseWarning (names : H) (more : H := []) : Node :=
  el .div (el .p [el .b ["前提が変わっています。"], "前提が増えたり強くなったりした場合、保証される入力の範囲が狭くなっている可能性があります。狭くなったかどうかは証明されていないため、内容を確認してください。"]
    :: when (!names.isEmpty) [el .ul names "plain"] ++ more) "warn pwarn"

/-- Whether the difference tells a changed premise of a requirement: its own, or one something below it makes. -/
def premiseOf (k : String) : Bool :=
  (substanceOf D k).contains "inputSchemas" || (substanceOf D k).contains "externalContracts" || (D.change[k]?).any (fun ch => (kindsOf ch).contains "premises")
    || (D.impact[k]?).any fun im => (J.l im "causes").any (J.has · "premise")

/-- One premise that differs: its title, with the way to its difference. -/
def premiseLine (name mark : String) : Node :=
  el .li (markSpan mark :: " " :: c.nameOr name (c.premiseTitle name :: when (D.declMark.contains name) ["　", declLink c name]))

def SOURCEDIFF : String := "Lean の原文の違い"

/-- Which texts of a declaration differ, its content being the same. -/
def textParts (t : Json) : String := "・".intercalate (nonEmpty
  [if J.has t "title" then "題名" else "", if J.has t "doc" then "説明文" else "", if J.has t "source" then "原文" else ""])

/-- The source of a declaration on both sides, as far as it differs. -/
def sourceView (k name : String) (new : Option Json) (note : H) : H :=
  let so := J.get (D.oldDecl.getD name .null) "source"
  let sn := J.get (new.getD .null) "source"
  when new.isSome note
    ++ (match D.text[name]? with
      | some rows => if new.isSome && !so.isNull && !sn.isNull then [c.diffTable (k ++ "/src") (J.list rows) (J.text so) (J.text sn)] else rest so new
      | none => rest so new)
where
  rest (so : Json) (new : Option Json) : H :=
    if D.sameSource.contains name then [meta' ["原文（書かれた文字列）は、比較対象と現在とで同じである。違うのは、その原文から Lean が組み立てた内容（型や本体）である。"]]
    else when (new.isNone && !so.isNull) [el .pre [J.text so] "lean src"]

/-- The difference of one declaration, from what the catalog has of it: first what its readings tell, then its source. The source
stands behind one step where the readings show the difference, and in the open where they do not. `under`: the difference stands
under the heading of the changed propositions of a requirement; whether the warning of changed premises stands on that page already. -/
def declDiffOf (k name : String) (outside : Bool) (new : Option Json) (note : H) (r : Option Reading) (under : Option Bool := none) : H :=
  let old := D.oldDecl.getD name .null
  let kinds := D.declKinds[name]?.map J.strs
  let has (x : String) := (kinds.getD []).contains x
  let tc := D.textChange.getD name .null
  let scope : H := if D.declMark.contains name then when under.isNone [meta' ["形式仕様（証明の対象）の変更"]]
    else if J.some? tc then [meta' [tn ("表示だけの変更（内容は同じ。" ++ textParts tc ++ (if J.has tc "spaceOnly" then "、空白のみ" else "") ++ "）")]] else []
  let changed := D.declMark[name]? == some "changed"
  let what := told ((D.oldReading[name]?).map Reading.of) r
  let source := sourceView c D k name new note
  scope
    ++ (if outside then [el .p ["この宣言は、カタログに載せるモジュールの外にあるため、違いの内容は表示できません。原文で確認してください。"]]
      else match kinds with
        | some ks => [el .p [tn ("構造の違い: " ++ if ks.isEmpty then "挙げられる違いは無い（内容の識別子は異なる）" else "、".intercalate (ks.map (said DECLKIND)))]]
        | none => [])
    ++ when (has "premises" || (J.strs (J.get D.df "premiseDeclarations")).contains name) (when (under != some true) [premiseWarning []])
    ++ when (J.has tc "title" || has "title") (twoside ["題名（著者）"] (titleOf old) ((new.map titleOf).getD ""))
    ++ toldView changed (D.under name) what
    ++ (if what.shown && changed then [c.fold (k ++ "/source") [.text SOURCEDIFF] (fun _ => source) "sm"] else source)
    ++ (match r with
      | some R =>
        let now : Node := el .div [c.readingView (k ++ "/rd") { src := .decl name, R, decl := name }] "prop" [] { group := some k }
        when (new.isSome && R.read) (if what.shown then [c.fold (k ++ "/now") ["現在の読み下し（言葉の説明を開ける）"] (fun _ => [now]) "sm"]
          else [el .h4 ["現在（新）の読み下し"], now])
      | none => [])

/-- The difference of one declaration, when its data are there. -/
def declDiff (k name : String) (under : Option Bool := none) : H := wait do
  return declDiffOf c D k name ((← c.origin name) == some 2) (← c.decl name) (← c.sourceNote name) (← c.reading name) under

/-! ## The difference of one requirement -/

def WORDSTOO : String := "読み下しの言葉も変わっているため、読み下しの違いには、言い回しだけの違いが混じることがあります。"

/-- Whether the words of the readings differ too. -/
def _root_.Flowtract.Viewer.Delta.vocabulary (D : Delta) : Bool := !(J.l (J.get D.raw "declChanges") "display").isEmpty

/-- What differs of propositions that are the same. -/
def wordsOnly (names : List String) : List String :=
  when' (names.any D.textChange.contains) "命題の題名や説明文" ++ when' (names.any D.reworded) "読み下しの言い回し"
where when' (b : Bool) (s : String) : List String := if b then [s] else []

def REREADS : String := "Lean の文は同じで、読み下しが違う命題"
def ONESIDED : String := "次の命題は、Lean の文は同じですが、読み下しがどちらかの版に無いため、比べていません。"

/-- The propositions that are the same and of which only one side has a reading. -/
def oneSidedList (r : Req) (names : List String) : H :=
  when (!names.isEmpty) [warn [.text ONESIDED], el .ul (names.map fun n =>
    let gone := D.oneSided.getD n ""
    el .li ([c.titleEl n, el .div [.text (missingWhy (gone == "old") (gone == "new"))] "meta"]
      ++ when (gone == "new") [el .div [link (.project c.P.id (.req r.n none)) ["作れなかった理由は、要件のページの命題にあります。"]] "meta"])) "plain"]

def unconfirmedWhy (x : Json) : String :=
  let ms := J.strs (J.get x "missing")
  if ms.isEmpty then "参照している定義の一部を読み取れず、比べられませんでした。" else "読み取れなかった文または前提があり、比べられませんでした: " ++ "、".intercalate ms

def propName (statement id : String) : H :=
  code id :: when (statement != "") (wait do return if (← c.hasName statement) then ["（", c.premiseTitle statement, "）"] else [])

/-- The premises of a changed requirement: those whose content changed, then under the propositions whose premises changed. -/
def premiseChanges (ch : Json) : H :=
  let rm := J.strs (J.get ch "premisesRemoved")
  let ad := J.strs (J.get ch "premisesAdded")
  let moves := J.l ch "premiseMoves"
  let both := ad.filter rm.contains
  let told := both ++ moves.flatMap (fun m => J.strs (J.get m "removed") ++ J.strs (J.get m "added"))
    ++ (J.l ch "propositionsRemoved" ++ J.l ch "propositionsAdded").flatMap fun p => J.strs (J.get p "premises")
  let rest (xs : List String) := xs.filter fun x => !told.contains x
  let lines := both.map (premiseLine c D · "changed") ++ (rest rm).map (premiseLine c D · "removed") ++ (rest ad).map (premiseLine c D · "added")
  let sides (m : Json) := (J.strs (J.get m "removed"), J.strs (J.get m "added"))
  let groups := (moves.map sides).eraseDups
  when (!lines.isEmpty || !groups.isEmpty) [h3 "前提"] ++ when (!lines.isEmpty) [el .ul lines "plain"]
    ++ groups.flatMap fun g => [el .p (tn "命題 " :: commas ((moves.filter fun m => sides m == g).map fun m => propName c (J.s m "statement") (J.s m "proposition")) ++ [tn "の前提"]),
        el .ul (g.1.map (premiseLine c D · "removed") ++ g.2.map (premiseLine c D · "added")) "plain"]

def propositionChanges (ch : Json) : H :=
  let rm := J.l ch "propositionsRemoved"
  let ad := J.l ch "propositionsAdded"
  let line (m : String) (p : Json) : Node :=
    let ps := J.strs (J.get p "premises")
    el .li (markSpan m :: " " :: propName c (J.s p "statement") (J.s p "id")
      ++ [el .div (tn "前提: " :: if ps.isEmpty then [tn "なし"] else commas (ps.map (premiseOr c))) "meta"])
  when (!(rm ++ ad).isEmpty) (h3 "命題の追加と削除"
    :: when (!rm.isEmpty && !ad.isEmpty) [meta' ["命題は識別子で対応づけています。識別子が変わった命題は、削除と追加として示します。"]]
    ++ [el .ul (rm.map (line "removed") ++ ad.map (line "added")) "plain"])

/-- What the texts for people were and are. -/
def textChanges (ch : Json) : H :=
  let o := J.get (J.get ch "old") "item"
  let n := J.get (J.get ch "new") "item"
  let has (k : String) := (J.strs (J.get ch "textKinds")).contains k
  let notes (x : Json) : String := "\n".intercalate ((J.l x "notes").map fun m =>
    word c.P (short (J.ats m 0)) (word c.P (J.ats m 0) (short (J.ats m 0))) ++ ":\n" ++ "\n".intercalate ((J.strs (J.at' m 1)).map ("  ・" ++ ·)))
  let pair (k title field : String) : H := when (has k) (twoside [title] (J.s o field) (J.s n field))
  pair "title" "題名" "title" ++ pair "category" "区分" "category" ++ pair "purpose" "目的" "purpose" ++ pair "subject" "対象" "subject"
    ++ pair "description" "要件の説明" "descriptionText" ++ when (has "notes") (twoside ["適用範囲・制約など"] (notes o) (notes n))
    ++ (textConds ch).flatMap fun x => twoside ["条件「", .text (J.s (J.get x "new") "title"), "」の説明"] (J.s (J.get x "old") "about") (J.s (J.get x "new") "about")

/-- The propositions of a requirement whose content changed. -/
def changedOf (r : Req) : List Json := (r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? == some "changed"

/-- How many changed propositions are all open at first. -/
def FEW : Nat := 3
def fewChanged (r : Req) : Bool := (changedOf D r).length ≤ FEW

/-- The block of the difference of one proposition. -/
def statementBlock (name : String) (first : Bool) (warned : Bool) : Node :=
  c.fold ("decl/" ++ name) [c.titleEl name] (fun _ => declDiff c D ("dd/" ++ name) name (some warned)) "sm" first

/-- The difference of one requirement: first what matters for the guarantee, then what differs below it, last, in one fold,
what is written for people. -/
def reqDiff (r : Req) : H :=
  let it := r.item
  let k := keyOf it
  let target := J.s it "target"
  let start := when (target != "") [diffLimit] ++ when (premiseOf D k) [premiseWarning []] ++ D.unmadeWarn
  if (J.l D.df "added").any fun x => keyOf (J.get x "item") == k then start ++ [el .p [markSpan "added", " この要件は比較対象には無い。"]] else
  let ch := D.change.getD k .null
  let own := if J.some? ch then ownSubstance D ch else []
  let tgt := (substanceOf D k).filter ofTarget.contains
  let mine (f : String) := (J.l D.df f).filter fun t => J.s t "target" == target
  let cc := J.get ch "conditions"
  let told := (J.l cc "added" ++ J.l cc "removed").flatMap (fun x => J.strs (J.get x "statements"))
    ++ (J.l cc "changed").flatMap fun x => J.strs (J.get x "statementsRemoved") ++ J.strs (J.get x "statementsAdded")
  let supR := (J.strs (J.get ch "statementsRemoved")).filter fun x => !told.contains x
  let supA := (J.strs (J.get ch "statementsAdded")).filter fun x => !told.contains x
  let named := r.statements.filter (J.has · "name")
  let block (first : Bool) (s : Json) : Node := statementBlock c D (J.s s "name") first (premiseOf D k)
  let changed := changedOf D r
  let reread := named.filter fun s => D.reread (J.s s "name")
  let titles := named.filter fun s => D.declMark[J.s s "name"]? != some "changed" && !D.reread (J.s s "name") &&
    (D.textChange.contains (J.s s "name") || D.reworded (J.s s "name"))
  let af := D.impact.getD k .null
  let causes := J.l af "causes"
  let causeList : Node := el .ul (causes.map fun x =>
    let n := J.s x "name"
    let path := J.strs (J.get x "path")
    el .li (markSpan (J.s x "change") :: " " :: c.nameOr n [termBtn (.decl n) [n] "code"]
      ++ if path.length > 1 then [el .div [tn ("参照の経路: " ++ " → ".intercalate path)] "meta"]
        else when path.isEmpty [el .div ["参照の経路は確認できなかった。"] "meta"])) "plain"
  let texts := (if J.some? ch then textKinds D ch else []) ++ wordsOnly D (titles.map (J.s · "name"))
  start ++ when (!own.isEmpty || !tgt.isEmpty) [sect ["保証に関わる変更"]]
    ++ when (!tgt.isEmpty) ([substanceView c D ch tgt] ++ (mine "outputColumnsUnread").map columnsUnread ++ (mine "outputColumns").map columnDiffTable
      ++ when (tgt.any (·.startsWith "inputSchemas")) [meta' ["入力テーブルの宣言は、検証対象を持つすべての要件の前提です。", link (.project c.P.id .diff) ["違いを見る"]]]
      ++ when (tgt.any (·.startsWith "externalContracts")) [meta' ["外部の処理の契約は、その処理を呼び出す検証対象の要件の前提です。どの検証対象が呼び出すかは SQL で決まるため、検証対象を持つすべての要件に挙げています。", link (.project c.P.id .diff) ["違いを見る"]]])
    ++ (if !own.isEmpty then
        when (own.contains "unread") [substanceView c D ch ["unread"]]
        ++ when (!(J.l cc "added").isEmpty || !(J.l cc "removed").isEmpty || (J.l cc "changed").any fun x => !J.has x "text")
            (h3 "満たすべき条件" :: when (!(J.l cc "added").isEmpty && !(J.l cc "removed").isEmpty) [meta' [CONDRULE]] ++ [condDiff c D "cd" cc])
        ++ when (own.contains "premises") (premiseChanges c D ch)
        ++ propositionChanges c ch
        ++ when (!(supR ++ supA).isEmpty) [c.fold "sup" [tn s!"補助的な定理の違い（{(supR ++ supA).eraseDups.length} 件）"] (fun _ => [stmtMarks c D supR supA]) "sm"]
      else when ((D.review[k]?).any (J.s · "group" == "text")) [el .p [if target != "" then "条件、形式命題、明示された前提、出力の列、以前から宣言されている入力テーブル、外部の処理の契約は、比較対象と同じです。" else "条件、形式命題、前提は、比較対象と同じです。"]])
    ++ when (!changed.isEmpty) (sect ["形式命題そのものの違い"] :: when (D.vocabulary && D.unmade.isEmpty) [meta' [.text WORDSTOO]] ++ changed.map (block (fewChanged D r)))
    ++ when (!reread.isEmpty) (sect [.text REREADS] :: reread.map (block (reread.length ≤ FEW)))
    ++ oneSidedList c D r ((named.map (J.s · "name")).filter D.oneSided.contains)
    ++ when (!causes.isEmpty) [sect [tn s!"参照している宣言の違い（{causes.length} 件）"],
        meta' ["この要件の命題と前提がたどって参照する宣言のうち、違いのあるもの。この要件の意味が変わったことを示すものではない。"],
        if causes.length > LONG then c.fold "causes" ["一覧を開く"] (fun _ => [causeList]) "sm" else causeList]
    ++ when (J.s af "impact" == "unconfirmed") [warn [tn (unconfirmedWhy af ++ " 変わっていないとは言えません。")]]
    ++ when (!texts.isEmpty) [c.fold "texts" [tn ("表示の文の変更: " ++ "、".intercalate texts)] fun _ =>
        (if J.some? ch then textChanges c ch else [])
          ++ when (!titles.isEmpty) (el .h4 [.text ("、".intercalate (wordsOnly D (titles.map (J.s · "name"))))] :: titles.map (block false))]

/-! ## The page of the whole difference -/

/-- The declared input schemas, once: which requirement reads which table is not known to the catalog. -/
def schemaDiff : H :=
  let s := J.get D.df "schemas"
  let tables := J.l s "tables"
  let col (x : Json) : String := J.s x "type" ++ if J.s x "mode" == "NULLABLE" then "" else " " ++ J.s x "mode"
  if s.isNull || (J.has s "compared" && tables.isEmpty) then []
  else if !J.has s "compared" then [sect ["入力テーブルのスキーマ"],
    warn [tn ("宣言した入力テーブルのスキーマを読み取れず、比べられませんでした。この前提が変わったかどうかは、確認できていません。" ++ "　".intercalate (nonEmpty
      [if J.has s "oldWhy" then "比較対象: " ++ J.s s "oldWhy" else "", if J.has s "newWhy" then "現在: " ++ J.s s "newWhy" else ""]))]]
  else [sect ["入力テーブルのスキーマの違い"]]
    ++ when (tables.any (J.has · "positionsMoved")) [warn ["列の位置が変わったテーブルがあります。命題は列を位置で指すため、書き換えていない命題でも、指す列が変わっていることがあります。"]]
    ++ [el .p [tn ("宣言したスキーマは検証の前提です。どの最終テーブルがこれらを読むかは、ここでは分かりません。" ++ if J.has s "premiseChanged"
        then "そのため、前からあった宣言の変更は、検証対象を持つすべての要件に挙げています。" else "該当するテーブルを読む要件を確認してください。")],
      el .ul (tables.map fun t =>
        let ps := J.strs (J.get t "premises")
        let cs := J.l t "columns"
        el .li ([markSpan (J.s t "change"), " ", code (J.s t "table")]
          ++ when (!ps.isEmpty) [el .div (tn "このテーブルについての前提: " :: commas (ps.map (premiseOr c))) "meta"]
          ++ when (J.s t "expires" != "") [el .span [tn ("　" ++ J.s t "expires")] "meta"]
          ++ if !cs.isEmpty then [el .ul (cs.map fun x =>
              let a := "、".intercalate ((J.l x "old").map col)
              let b := "、".intercalate ((J.l x "new").map col)
              el .li [markSpan (J.s x "change"), " 列 ", code (J.s x "name"), "　", if a != "" && b != "" then a ++ " → " ++ b else a ++ b]) "plain"]
            else when (J.s t "change" == "changed" && J.s t "expires" == "") [el .span ["　列の並び順が違う"] "meta"])) "plain"]
    ++ when (!(J.l s "undetermined").isEmpty) [meta' ["対象のテーブルを読み取れなかった前提: ", code ("、".intercalate (J.strs (J.get s "undetermined")))]]

/-- One declared contract that differs: the processing, the constant that states it, and the way to its difference. -/
def contractLine (x : Json) : Node :=
  let name := J.s x "name"
  let old := J.get x "old"
  let new := J.get x "new"
  el .li ([markSpan (J.s x "change"), " ", code (contractCallee x)]
    ++ when (J.some? old && J.some? new && calleeText old != calleeText new) [el .span ["　比較対象での対象: ", code (calleeText old)] "meta"]
    ++ (.text "　" :: c.nameOr name [termBtn (.decl name) [name] "code"])
    ++ (if D.declMark.contains name then [.text "　", declLink c name]
      else when (J.s x "change" == "changed") [el .span ["　参照する定義が違う"] "meta"]))

/-- How the declared contracts of external processing differ. -/
def contractDiff : H :=
  let s := J.get D.df "contracts"
  let xs := J.l s "contracts"
  if s.isNull || (J.has s "compared" && xs.isEmpty) then []
  else if !J.has s "compared" then [sect ["外部の処理の契約"],
    warn [tn ("宣言した外部の処理の契約を読み取れず、比べられませんでした。この前提が変わったかどうかは、確認できていません。" ++ "　".intercalate (nonEmpty
      [if J.has s "oldWhy" then "比較対象: " ++ J.s s "oldWhy" else "", if J.has s "newWhy" then "現在: " ++ J.s s "newWhy" else ""]))]]
  else [sect ["外部の処理の契約の違い"],
    el .p ["契約は、その処理を呼び出す検証対象の前提です。どの検証対象が呼び出すかはここでは分からないため、違いは、検証対象を持つすべての要件に挙げています。契約が強くなったか弱くなったかは判定していません。"],
    el .ul (xs.map (contractLine c D)) "plain"]

/-- A requirement in a list of the difference, with what is said below it. -/
structure Listed where
  item : Json
  below : H := []

/-- The line of a requirement: its identifier, its title as a way to it, and what is said below it. -/
def reqLine (mark : String) (x : Listed) : Node :=
  let it := x.item
  let name : H := match c.P.byKey[keyOf it]? with
    | some n => if mark == "removed" then [.text (J.s it "title")] else
        [link (.project c.P.id (if mark == "added" then .req n none else .change n)) (if J.has it "title" then tx (J.s it "title") else ["（題名なし）"])]
    | none => [.text (J.s it "title")]
  el .li ([el .span [if isCommon it then "共通" else J.s it "id"] "rid", " "] ++ name ++ x.below) "" [.mark .listed (mark ++ "|" ++ keyOf it)]

/-- A requirement is named by its verification target and its identifier: lists are grouped by target, and every line names it. -/
def reqList (title mark : String) (xs : List Listed) : H :=
  let targets := (xs.map fun x => J.s x.item "target").eraseDups
  let say (t : String) : String := if t = "" then "対象を持たない要件" else
    let title := J.s (targetOf c.P t) "title"; "検証対象: " ++ if title = "" then t else title ++ "（" ++ t ++ "）"
  when (!xs.isEmpty) (when (title != "") [sect [tn s!"{title} {xs.length} 件"]] ++ targets.flatMap fun t =>
    when (targets.length > 1 || t != "") [el .h4 [tn (say t)] "dtg"]
    ++ [el .ul ((xs.filter fun x => J.s x.item "target" == t).map (reqLine c mark)) "dl"])

/-- The requirements of one group of the difference, in the order of the catalog, those that lost a proposition first. -/
def groupOf (g : String) : List (Json × String × List String) :=
  let xs := ((J.l D.df "review").filter fun x => J.s x "group" == g).map fun x =>
    let k := joined (J.get x "key")
    let ids := J.strs (J.get x "key")
    let q := c.P.byKey[k]?.bind fun n => c.P.reqs[n]?
    (q.map (·.n), (q.map (·.item)).getD (.obj [("id", .str (ids.getD 2 "")), ("title", .str ""), ("group", .str (ids.getD 0 "")), ("target", .str (ids.getD 1 ""))]),
      k, J.strs (J.get x "substance"))
  let sorted := (xs.toArray.qsort fun a b => match a.1, b.1 with | some a, some b => a < b | some _, none => true | _, _ => false).toList.map (·.2)
  let lost (x : Json × String × List String) := g == "guarantee" && x.2.2.contains "unformalized"
  sorted.filter lost ++ sorted.filter (!lost ·)

def metaLine (ts : List String) : H := let xs := nonEmpty ts; when (!xs.isEmpty) [el .div [tn ("。".intercalate xs)] "meta"]

def belowWord (im : Json) : String :=
  let cs := J.l im "causes"
  if cs.isEmpty then "" else s!"参照する宣言の違い {cs.length} 件" ++ if cs.any (J.has · "premise") then "（前提の違いを含む）" else ""

/-- What a proposition takes as given is a premise too. -/
def within (k : String) (su : List String) : H :=
  let r := c.P.byKey[k]?.bind fun n => c.P.reqs[n]?
  when (D.change.contains k && !su.contains "premises" && (r.any fun r => r.statements.any fun s => (D.declKinds[J.s s "name"]?).any fun ks => (J.strs ks).contains "premises"))
    [el .div [el .span ["形式命題の中の前提の変更"] "warn-i"]]

def goalWords (g : Json) : String :=
  (let w := goalWord (J.s g "kind"); if w != "" then w else if J.has g "kind" then J.s g "kind" else "（種別なし）") ++ " " ++ J.s g "id" ++ " " ++ J.s g "title"

def goalChanged (x : Json) : Node :=
  let o := J.get x "old"
  let n := J.get x "new"
  el .li ([markSpan "changed", tn (" " ++ goalWords n), el .div [tn ("違い: " ++ "、".intercalate ((kindsOf x).map (said GOALKIND)))] "meta"]
    ++ when ((kindsOf x).contains "title") (twoside ["題名"] (J.s o "title") (J.s n "title"))
    ++ when ((kindsOf x).contains "about") (twoside ["説明文"] (J.s o "about") (J.s n "about")))

/-- A name with the way to its page, if the catalog still has it. -/
def nameLink (n : String) : H :=
  wait do return if (← c.hasName n) then [link (.project c.P.id (.decl n)) [n]] else [.text n]

/-- The changed declarations the author wrote, without those that only word a reading. -/
def declList (key title : String) (names : List String) (note : String := "") : Get H := do
  let premise (n : String) := (D.declKinds[n]?).any fun ks => (J.strs ks).contains "premises"
  let list : Node := el .ul (names.map fun n => el .li (nameLink c n ++ when (premise n) [el .span [" 前提の変更"] "warn-i"])) "names"
  return when (!names.isEmpty) (h3 s!"{title} {names.length} 件" :: when (note != "" && names.any premise) [meta' [note]]
    ++ [if names.length > LONG then c.fold key ["一覧を開く"] (fun _ => [list]) "sm" else list])

/-- Whether a changed declaration was written by the author. -/
def written (n : String) : Get Bool := do
  return match ← c.entry n with
    | some e => J.nat (J.at' e 2) == 0
    | none => (D.oldDecl[n]?).any (J.has · "written")

/-- Changed definitions and theorems, and in one fold what is written for people only. -/
def declChanges : H := wait do
  let dc := J.get D.raw "declChanges"
  let display := J.strs (J.get dc "display")
  let hide := display ++ J.strs (J.get dc "requirementTexts")
  let own (k : String) : Get (List String) := do return (← (J.strs (J.get dc k)).filterM (written c D)).filter fun n => !hide.contains n
  let defs := (← declList c D "dchanged" "内容（証明の対象）が変更された宣言" (← own "changed") "前提が変わった宣言には印を付ける。前提の追加・変更は、保証される範囲が狭くなっている可能性がある（証明されていないので断定しない）。")
    ++ (← declList c D "dadded" "追加された宣言" (← own "added")) ++ (← declList c D "dremoved" "削除された宣言" (← own "removed"))
  let gtext := (J.l (J.get D.df "goals") "changed").filter (J.has · "text")
  let dv ← display.filterM (written c D)
  let only := (J.l D.raw "textChanges").filter fun t => !D.declMark.contains (J.s t "name")
  let wordsOf (it : Json) : List String := match c.P.byKey[keyOf it]?.bind fun n => c.P.reqs[n]? with
    | some r => ["、".intercalate (wordsOnly D (r.statements.map (J.s · "name")))]
    | none => []
  let tr := (groupOf c D "text").map (fun x => ({ item := x.1, below := metaLine (match D.change[x.2.1]? with
      | some ch => ["、".intercalate (textKinds D ch)] | none => wordsOf x.1) } : Listed))
    ++ (c.P.quiet D).map
      fun r => { item := r.item, below := metaLine (wordsOf r.item) }
  let say (n : Nat) (w : String) : String := if n == 0 then "" else s!"{w} {n} 件"
  let parts := nonEmpty [say tr.length "要件", say gtext.length "目的・目標・手段", say only.length "宣言", say dv.length "読み下しの言葉"]
  return when (!defs.isEmpty) (sect ["定義・定理の違い"] :: defs)
    ++ when (!parts.isEmpty) [c.fold "texts" [tn ("表示の文だけの変更（" ++ "、".intercalate parts ++ "）")] (fun _ =>
      when (!tr.isEmpty) [h3 "要件"] ++ reqList c "" "text" tr
        ++ when (!gtext.isEmpty) [h3 "目的・目標・手段", el .ul (gtext.map goalChanged) "dl"]
        ++ when (!only.isEmpty) [h3 "宣言（内容は同じ）", el .ul (only.map fun t => el .li [link (.project c.P.id (.decl (J.s t "name"))) [J.s t "name"],
            el .span [tn (" " ++ textParts t ++ if J.has t "spaceOnly" then "（空白のみ）" else "")] "meta"]) "names"]
        ++ when (!dv.isEmpty) [h3 "読み下しの言葉", el .ul (dv.map fun n => el .li (nameLink c n ++ [tn " ", markSpan
            (if (J.strs (J.get dc "added")).contains n then "added" else if (J.strs (J.get dc "removed")).contains n then "removed" else "changed")])) "names"])
      "" false [.mark .texts ""]]

def UNSETTLED : String := "条件・命題・前提の書かれ方は同じで、言い回しだけの違いと言えない命題か、読み下しを比べていない命題のある要件"
def UNSETTLEDDIFFER : String := "読み下しが違い、拠るものも違うか、比べられない"
def UNSETTLEDGONE : String := "読み下しがどちらかの版に無く、比べていない"

/-- Which of the two it is: a difference of the readings, or none compared. -/
def unsettledWhy (r : Req) : List String :=
  let ns := (r.statements.filter (J.has · "name")).map (J.s · "name")
  (if ns.any D.reread then [UNSETTLEDDIFFER] else []) ++ if ns.any D.oneSided.contains then [UNSETTLEDGONE] else []

/-- What the difference says where no requirement is in one of its lists: a change of the declared schemas or contracts, or that they
could not be compared, is not denied. -/
def noneListed (df : Json) : String :=
  if J.has (J.get df "schemas") "premiseChanged" || J.has (J.get df "contracts") "premiseChanged" then "要件の条件、形式命題、前提の書かれ方に違いはありません。"
  else "要件の条件、形式命題、前提、それらが参照する宣言に違いはありません。"

def diffPage : Node :=
  let P := c.P
  let df := D.df
  let pj := J.get P.cat "project"
  let revision (k say : String) : Node := if J.has pj k then code (J.s pj k) else none' say
  let pd := J.strs (J.get df "premiseDeclarations")
  let byPremise := ((J.l df "review").filter fun x => premiseOf D (joined (J.get x "key"))).length
  -- schemas that could only not be compared are no changed premise: their section says that it is not known
  let sch := J.get df "schemas"
  let schOpen := J.has sch "premiseChanged"
  let schWarn := schOpen && J.has sch "compared"
  let con := J.get df "contracts"
  let conOpen := J.has con "premiseChanged"
  let conWarn := conOpen && J.has con "compared"
  let columns := J.l df "outputColumns"
  let unread := J.l df "outputColumnsUnread"
  let im (k : String) := D.impact.getD k .null
  let matters (x : Json × String × List String) : Listed :=
    { item := x.1, below := substanceView c D (D.change.getD x.2.1 .null) x.2.2 :: within c D x.2.1 x.2.2
        ++ metaLine [belowWord (im x.2.1), if J.s (im x.2.1) "impact" == "unconfirmed" then unconfirmedWhy (im x.2.1) else ""] }
  let whole (k : String) : List Listed := (J.l df k).map fun x => { item := J.get x "item" }
  let lists := reqList c "削除された要件" "removed" (whole "removed")
    ++ reqList c "保証に関わる変更がある要件" "changed" ((groupOf c D "guarantee").map matters)
    ++ reqList c "条件・命題・前提の書かれ方は同じで、出力の列、入力テーブルの宣言、外部の処理の契約のいずれかが違うか、比べられない要件" "changed" ((groupOf c D "target").map matters)
    ++ reqList c "追加された要件" "added" (whole "added")
    ++ reqList c "影響を確認できない要件" "unconfirmed" ((groupOf c D "unconfirmed").map fun x => { item := x.1, below := metaLine [unconfirmedWhy (im x.2.1), belowWord (im x.2.1)] })
    ++ reqList c "影響の可能性がある要件（参照する宣言が違う）" "affected" ((groupOf c D "affected").map fun x =>
        { item := x.1, below := metaLine [let w := belowWord (im x.2.1); if w = "" then "Lean の配布物にある宣言だけが違う" else w] })
    ++ reqList c UNSETTLED "text" ((P.unsettled D).map fun r => { item := r.item, below := metaLine (unsettledWhy D r) })
  let gd := J.get df "goals"
  let gmore := (J.l gd "changed").filter fun x => !J.has x "text"
  let links := J.l df "links"
  let ids (j : Json) : String := match J.strs j with | [] => "なし" | xs => "、".intercalate xs
  el .article ([crumb P [" › 差分"], el .h1 ["比較対象との差分"],
      meta' ["比較対象: ", revision "baselineRevision" "版の指定なし", "　現在: ", revision "revision" "指定なし"]]
    ++ when (P.reqs.any fun r => J.has r.item "target") [diffLimit] ++ D.unmadeWarn
    ++ when (!pd.isEmpty || byPremise != 0 || schWarn || conWarn) [premiseWarning (pd.map fun n => premiseLine c D n (D.declMark.getD n "changed"))
        (when schWarn [el .p [if pd.isEmpty then "変わったのは、宣言した入力テーブルのスキーマです（下に示します）。" else "宣言した入力テーブルのスキーマも変わっています（下に示します）。"]]
          ++ when conWarn [el .p [if pd.isEmpty && !schWarn then "変わったのは、宣言した外部の処理の契約です（下に示します）。" else "宣言した外部の処理の契約も変わっています（下に示します）。"]]
          ++ when (byPremise != 0) [el .p [tn s!"関係する要件: {byPremise} 件"]])]
    ++ when (!(columns ++ unread).isEmpty) (sect ["出力の列の違い"] :: unread.flatMap (fun t => [el .p [code (J.s t "target")], columnsUnread t])
        ++ columns.flatMap fun t => [el .p [code (J.s t "target")], columnDiffTable t])
    ++ schemaDiff c D
    ++ contractDiff c D
    ++ [meta' ["書かれたものと構造の違いです。意味が変わったかどうかは、内容を読んで判断してください。"]]
    ++ (if !lists.isEmpty then lists else [el .p [noneListed df]])
    ++ when (!(J.l gd "added" ++ J.l gd "removed" ++ gmore ++ links).isEmpty) [sect ["目的・目標・手段の違い"],
        el .ul ((J.l gd "added").map (fun g => el .li [markSpan "added", tn (" " ++ goalWords g)])
          ++ (J.l gd "removed").map (fun g => el .li [markSpan "removed", tn (" " ++ goalWords g)]) ++ gmore.map goalChanged
          ++ links.map fun l => el .li [markSpan "changed", tn (" " ++ J.ats (J.get l "key") 2 ++ " を挙げる項目: " ++ ids (J.get l "old") ++ " → " ++ ids (J.get l "new"))]) "dl"]
    ++ declChanges c D)

/-- The page of the difference of one requirement. -/
def reqDiffPage (r : Req) : Node :=
  el .article ([el .p [link (.project c.P.id (.req r.n none)) [tn (J.s r.item "id" ++ " " ++ J.s r.item "title")], " › 差分"] "crumb",
    el .h1 [el .span [J.s r.item "id"] "rid", .text (J.s r.item "title")]] ++ reqDiff c D r)

end

end Flowtract.Viewer
