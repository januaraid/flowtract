import Flowtract.Viewer.Difference

/-!
# Flowtract.Viewer.Reference — a declaration, the words, the signs, the modules
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

def Ctx.declPage (c : Ctx) (name : String) : Node :=
  let P := c.P
  let more : H := wait do
    let some d ← c.decl name | return []
    let r ← c.reading name
    let math := J.get (J.get d "views") "math"
    let used := J.strs (J.get d "usedBy")
    let made := J.strs (J.get d "generated")
    let madeFold := when (!made.isEmpty) [c.fold "made" [tn s!"Lean が自動で作った宣言（{made.length}）"] fun _ => [el .ul (made.map fun (x : String) => el .li [termBtn (.decl x) [x] "code"]) "refs"]]
    if J.s d "shown" != "content" then
      return (match P.delta with
        | some D => when (D.declMark.contains name || D.textChange.contains name) [el .h2 ["比較対象との違い"], el .div (declDiff c D "dd" name)]
        | none => []) ++ madeFold
    return (match P.delta with
        | some D => when (D.declMark.contains name || D.textChange.contains name) [el .h2 ["比較対象との違い"], el .div (declDiff c D "dd" name)]
        | none => [])
      ++ (match r with
        | some R => when (J.has R.raw "lean") [c.fold "lean" ["Lean の標準の表記"] fun _ => wait do return [← c.leanView "lean" R]]
            ++ when (R.read && J.some? math && !J.has math "none") [c.fold "math" ["数式"] fun _ => wait do return [← c.formulaView "fm" d]]
        | none => [])
      ++ [c.fold "tech" ["技術的な詳細（識別子・公理・依存・完全な形）"] fun _ => [el .div (
          [dl [("内容の識別子", [code (if J.has d "digest" then J.s d "digest" else "—") "small"]),
            ("依存する公理", [if (J.l d "axioms").isEmpty then "なし" else "、".intercalate (J.strs (J.get d "axioms"))])]]
          ++ when (!used.isEmpty) [el .div [h5 s!"この宣言を参照している宣言（{used.length}）", el .ul (used.map fun x => el .li [termBtn (.decl x) [.text x] "code"]) "refs"]]
          ++ [c.fold "forms" ["完全な形（省略のない項）"] (fun _ => wait do
              let f ← if J.null? d "typeForm" then c.forms name else pure (some (.arr [J.get d "typeForm", J.get d "valueForm"]))
              return match f with
                | some f => el .pre [J.ats f 0] "lean small" :: when (!(J.at' f 1).isNull) [el .pre [J.ats f 1] "lean small"]
                | none => [meta' ["完全な形は無い。"]]) "sm"]) "tech"]]
      ++ madeFold
  let head : H := wait do
    let v ← c.declView "d" name false
    let titled := ((← c.decl name).map titleOf).getD "" != ""
    return el .h1 (v.1 ++ when titled [code name "ln block"]) :: v.2
  el .article (crumb P [" › ", link (.project P.id .words) ["リファレンス"], " › 宣言"] :: head ++ more) "decl" [] { group := some "d" }

/-- What the author of the specification has to mend of what is shown: at the end of the reference, not on the overview. -/
def Ctx.authorProblems (c : Ctx) : H :=
  let P := c.P
  let line (j : Json) (ks : List String) : String := " / ".intercalate (nonEmpty (ks.map (J.s j)))
  let outline := J.l P.cat "outline"
  let unlinked := if (J.l P.cat "goals").isEmpty then [] else J.l P.cat "unlinked"
  let desc := J.l P.cat "descriptionProblems"
  let lost := J.l P.cat "diagnostics"
  let part (title : String) (xs : H) : H := when (!xs.isEmpty) [h3 title, el .ul xs]
  let n := outline.length + unlinked.length + desc.length + lost.length
  when (n != 0) [c.fold "author" [tn s!"仕様の作成者向け: 表示の問題（{n} 件）"] fun _ =>
    part "目的ツリーの構造の問題" (outline.map fun p => el .li [tn (line p ["kind", "goal", "parent", "target", "id"])])
    ++ part "目的に結びついていない要件" (unlinked.map fun k => el .li [match P.byKey[joined k]?.bind fun n => P.reqs[n]? with
        | some r => link (.project P.id (.req r.n none)) [tn (J.s r.item "id" ++ " " ++ J.s r.item "title")]
        | none => tn (" / ".intercalate (J.strs k))])
    ++ part "説明の書き方の問題" (desc.map fun d => el .li [code (" / ".intercalate (nonEmpty (J.strs (J.get d "subject")))), " ",
        el .span [if J.has d "text" then J.s d "text" else J.s d "fault"] "diag" [.english]])
    ++ part "表示できなかったもの" (lost.map fun d => el .li [el .span [tn (line d ["kind", "what", "subject", "name", "detail"])] "diag" [.english]])]

def Ctx.wordsPage (c : Ctx) (V : Vocabulary) : H :=
  -- a word may read the same for several types: each row names its own entry and its note, so that they can be told apart
  let id (x : Json) : String := J.ats x 1 ++ sep ++ J.ats x 4
  let seen : Std.HashMap String Nat := V.phrases.foldl (fun m x => m.insert (id x) (m.getD (id x) 0 + 1)) ∅
  let words := J.l V.raw "words"
  let problems := J.l V.raw "problems"
  [el .h2 [tn s!"言葉（{V.phrases.size}）"],
    table' "st voc" ["言葉", "言葉の定義", "先頭の定義", "書いたのは"] (V.phrases.toList.zipIdx.map fun (x, i) =>
      let who : H := wait do
        let e ← c.origin (J.ats x 0)
        return [if J.some? (J.at' x 5) && (e == some 0 || e == some 1) then "仕様の作者"
          else if (J.ats x 0).startsWith "Flowtract." || !J.some? (J.at' x 5) then "Flowtract" else "依存するパッケージ"]
      el .tr [el .td (termBtn (.phrase i) [J.ats x 1] :: if J.some? (J.at' x 2) then [el .div [J.ats x 2] "meta"]
          else when (seen.getD (id x) 0 > 1) [el .div ["同じ言葉の別の定義がある（型が違う）"] "meta"]),
        el .td [code (short (J.ats x 0)) "small"], el .td (c.nameOr (J.ats x 4) [termBtn (.decl (J.ats x 4)) [short (J.ats x 4)] "code"]), el .td who "meta"]),
    el .h2 [tn s!"論理の言い方（{words.length}）"],
    table' "st" ["論理の言い方", "説明"] (words.map fun x => el .tr [el .td [J.ats x 1] "tmpl", el .td (textOr (J.ats x 2))])]
  ++ c.authorProblems
  ++ when (!problems.isEmpty) [c.fold "problems" [tn s!"言葉の問題（{problems.length}）"] fun _ => [el .ul (problems.map fun p =>
      el .li ([code (J.ats p 0), " ", el .span [J.ats p 1] "diag" [.english]] ++ when (!J.some? (J.at' p 2)) [el .span ["（使われていない）"] "meta"]))]]

def symbolsPage (P : Project) : H :=
  let xs := J.l P.cat "symbols"
  (xs.map (J.s · "group")).eraseDups.flatMap fun g => [el .h2 [.text g],
    table' "st" ["記号", "読み方", "意味", "Lean の表記"] ((xs.filter (J.s · "group" == g)).map fun r =>
      el .tr [el .td [J.s r "sym"] "sym", el .td [J.s r "read"], el .td [J.s r "mean"], el .td (if J.has r "lean" then [code (J.s r "lean")] else [""])])]

/-- How many declarations a module has, and how many are shown with their content, with their texts, by name. -/
def moduleCounts (m : Json) : String :=
  let n (k : String) := J.nat (J.get m k)
  let parts := [("内容まで", n "written" + n "generated" - n "texts" - n "names"), ("書かれた文だけ", n "texts"), ("名前だけ", n "names")].filterMap fun (w, n) =>
    if n = 0 then none else some (w ++ " " ++ toString n)
  "　宣言 " ++ toString (n "written" + n "generated") ++ if parts.isEmpty then "" else "（" ++ "、".intercalate parts ++ "）"

def Ctx.modulesPage (c : Ctx) : H :=
  (J.l c.P.cat "modules").zipIdx.map fun (m, i) =>
    c.fold s!"m{i}" [el .span [code (J.s m "name"), el .span [tn (moduleCounts m)] "meta"]] (fun _ => wait do
      let ds ← c.module i
      return [el .ul (ds.map fun d =>
        let t := titleOf d
        let name := J.s d "name"
        el .li ([el .span [tn (kindWord (J.s d "kind") ++ " ")] "meta", link (.project c.P.id (.decl name)) [if t = "" then name else t]]
          ++ when (t != "") [code (" " ++ short name) "ln"] ++ when (J.has (J.get d "about") "mean") [el .div [J.s (J.get d "about") "mean"] "meta"])) "mods"]) "sm"

/-- A text whose words between `**` stand out. -/
def strong (t : String) : H := (t.splitOn "**").zipIdx.flatMap fun (s, i) => if i % 2 == 1 then [el .b (tx s)] else tx s

/-- The types of the arguments and of the result of a call. -/
def signatureText (s : Json) : String := "（" ++ "、".intercalate (J.strs (J.get s "arguments")) ++ "）→ " ++ J.s s "result"

/-- A function in one use, with every signature the catalog lists. -/
def functionRow (f : Json) : Node :=
  el .tr [el .td [code (J.s f "name")], el .td [J.s f "useJa"], el .td ((J.l f "signatures").map fun s => el .div [signatureText s])]

def functionsKey : String := "functions"

/-- The functions SQL may use without a contract, as the conversion itself answers; what the table leaves out is said above it. -/
def Ctx.functionsView (c : Ctx) : H :=
  let x := J.get c.P.cat "supportedFunctions"
  let fs := J.l x "table"
  when (!fs.isEmpty) [c.fold functionsKey [tn s!"契約を書かずに使える SQL の関数（{(fs.map (J.s · "name")).eraseDups.length}）"] fun _ =>
    [el .p (strong (J.s x "note")), table' "st fns" ["関数", "使い方", "引数と結果の型"] (fs.map functionRow)]]

/-- The reference: the vocabulary with every place it is defined, the signs, the modules. -/
def Ctx.refPage (c : Ctx) (pg : Page) : Node :=
  let P := c.P
  let tab (p : Page) (w : String) : Node := link (.project P.id p) [w] (if p == pg then "on" else "")
  el .article ([crumb P [" › リファレンス"], el .h1 ["リファレンス"],
      meta' ["読み下し・表・数式の中の言葉や名前は、その場で選べば説明が開く。ここは一覧である。"],
      el .div [tab .words "言葉（語彙）", tab .symbols "記号", tab .modules "定義と定理（モジュール）"] "tabs"]
    ++ match pg, P.vocabulary with
      | .symbols, _ => symbolsPage P
      | .modules, _ => c.modulesPage
      | _, some V => c.functionsView ++ c.wordsPage V
      | _, none => c.functionsView ++ [el .p [none' "このカタログには読み下しの言葉が無い"]])

end Flowtract.Viewer
