import Flowtract.Viewer.Result

/-!
# Flowtract.Viewer.Requirement — the page of a requirement

First what is to hold and its state; structure, formula, Lean and technical text when the reader opens them. What narrows a
condition — its premises, what it leaves out, its limits — stays in view while the condition is closed.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- How a proposition is shown. -/
structure PropOf where
  /-- The proposition of the requirement system, if it is one. -/
  prop : Option Json := none
  /-- Its title is already above it. -/
  titled : Bool := false
  /-- Its state is already beside its condition. -/
  only : Bool := false
  state : Option (Json × String) := none
  result : Json := .null
  common : List String := []
  /-- The table normal execution is stated about. -/
  run : Option String := none
  /-- The condition it belongs to. -/
  condition : H := []

def useWord : String → String
  | "needingOutsideConfirmation" => "外部で確認する前提"
  | "unusedInThisRun" => "この検証の証明では使われていない"
  | "undetermined" => "証明に使われたかどうかを確定できない"
  | u => u

/-- The premises a proposition is stated under: the common ones of its system and its own, each by its title and its reading. -/
def Ctx.premisesOf (c : Ctx) (k : String) (q : PropOf) : H :=
  let own := (q.prop.map fun p => J.strs (J.get p "assumptions")).getD []
  let all := q.common.map (·, true) ++ own.map (·, false)
  let uses := (q.state.map fun s => J.l s.1 "assumptions").getD []
  when (q.prop.isSome && !all.isEmpty) [el .div [h5 "前提", meta' ["この命題は、次の前提がすべて成り立つ入力についてだけ述べています。"],
    el .ul (all.zipIdx.map fun ((name, shared), i) =>
      el .li ([c.premiseTitle name] ++ when shared [el .span ["　（全命題に共通）"] "meta"]
        ++ (match uses[i]? with
          | some u => when (J.s u "name" == name && J.has u "use") [el .span ["　" ++ useWord (J.s u "use")] "meta"]
          | none => [])
        ++ wait do
          let some R ← c.reading name | return []
          return when R.read [el .div [c.readingView s!"{k}/pr{i}" { src := .decl name, R, decl := name }] "premrd" [] { group := some s!"{k}/pr{i}" }]))
      "premlist"] "pprem"]

def propKind : String → String
  | "post" => "事後条件（実行が成功したときの出力についての条件）" | "success" => "成功の保証" | k => k

/-- The definitions a proposition refers to and what is technical about it. -/
def Ctx.techView (c : Ctx) (d : Json) (prop : Option Json) : H :=
  let name := J.s d "name"
  let refs := ((J.l d "references").map (J.ats · 0)).filter (· != name)
  let vars := J.l (J.get d "about") "vars"
  let ofProp : List (String × H) := match prop with
    | some p => [("命題の識別子", [code (J.s p "id")]), ("命題の種類", [propKind (J.s p "kind")])] | none => []
  [el .div (refsNote d
    ++ when (!refs.isEmpty) [el .div [h5 "直接参照している宣言", el .ul (refs.map fun (x : String) => el .li [termBtn (.decl x) [x] "code"]) "refs"]]
    ++ when (!vars.isEmpty) [el .div [h5 "著者が書いた変数の説明", table' "dt small" ["Lean での名前", "意味", "例"] (vars.map fun v =>
        el .tr [el .td [J.ats v 0] "code", el .td (textOr (J.ats v 1) ++ problemsOf c.P [name] (some (J.ats v 0))), el .td (textOr (J.ats v 2))])]]
    ++ [dl ([kv "Lean の名前" [termBtn (.decl name) [name] "code"]] ++ ofProp ++ [kv "宣言の種類" [kindWord (J.s d "kind")],
        kv "使っている公理" [if (J.l d "axioms").isEmpty then "無い" else "、".intercalate (J.strs (J.get d "axioms"))],
        kv "識別値" [code (if J.has d "digest" then J.s d "digest" else "—") "small"]]),
      meta' [link (.project c.P.id (.decl name)) ["宣言のページ（原文・完全な形・依存）"]]]) "tech"]

/-- The text in the file, with what a reader has to know of it. -/
def Ctx.sourceText (c : Ctx) (name : String) (d : Json) : Get H := do
  let note ← c.sourceNote name
  return if J.has d "source" then [el .div (h5 "ファイルに書かれた原文" :: note ++ [el .pre [J.s d "source"] "lean src"])] else note

/-- A proposition: its title, the reading, its premises and results, then on demand the rest. Normal execution is read as the
statement about this pipeline; the definition of the notion, the same for every pipeline, opens below it. -/
def Ctx.propBlock (c : Ctx) (k name : String) (q : PropOf) : Node :=
  el .div (wait do
    let some d ← c.decl name | return [warn ["この命題の宣言がカタログにありません: ", code name]]
    let r ← c.reading name
    let run : Option Reading := q.run.map fun t => (c.P.runs[t]?).getD
      { (default : Reading) with raw := .obj [("extent", .str "none"), ("why", .str "the catalog has no statement for this table")] }
    let R := run <|> r
    let o : Of := { src := match q.run with | some t => .run t | none => .decl name, R := R.getD default, decl := name }
    let def' : Of := { src := .decl name, R := r.getD default, decl := name }
    let math := J.has (J.get d "views") "math"
    let sig ← c.leanSegs (J.get (J.get d "pp") "signature")
    return when (!q.titled) [el .div (propTitle name d
          :: (match q.state with | some (s, of') => when (!q.only) [stWord (signOf s) of'] | none => [])
          ++ (match c.P.declMark? name with | some m => [markSpan m] | none => [])) "ph"]
      ++ problemsOf c.P [name]
      ++ (if o.R.read then c.readingView (k ++ "/rd") o :: unreadList c.P o.R
          else if J.s o.R.raw "extent" == "none" then
            [warn [label c.P "none" "読み下しは示さない。", " ", el .span [J.s o.R.raw "why"] "diag" [.english]]]
          else [warn ["この命題には読み下しがありません。Lean の原文を見てください。"]])
      ++ c.premisesOf k q
      ++ (match q.state, q.prop with | some _, some p => [c.propResult k (el .span q.condition) q.result (J.s p "id")] | _, _ => [])
      ++ when (J.has o.R.raw "table" || J.has o.R.raw "fields") [c.fold (k ++ "/table") ["構造の表"] fun _ => [c.structTable k o]]
      ++ when (math && run.isNone) [c.fold (k ++ "/math") ["数式"] fun _ => wait do return [← c.formulaView (k ++ "/fm") d]]
      ++ [c.fold (k ++ "/lean") ["Lean の原文"] fun _ => wait do
          let own ← if run.isSome then pure [] else c.sourceText name d
          let ln ← c.leanView (k ++ "/ln") o.R
          return [el .div ((if J.has o.R.raw "lean" then [el .div [h5 "Lean の標準の表記", ln]]
            else when (!sig.isEmpty) [el .div [h5 "Lean の標準の表記", el .pre sig "lean"]]) ++ own)]]
      ++ when run.isSome [c.fold (k ++ "/def") ["正常実行の定義（どのパイプラインにも共通）"] fun _ => wait do
          let f ← c.formulaView (k ++ "/dfm") d
          return when def'.R.read [c.readingView (k ++ "/drd") def'] ++ when math [el .div [h5 "数式", f]] ++ (← c.sourceText name d)]
      ++ [c.fold (k ++ "/tech") ["関連する定義と技術的な詳細"] fun _ => c.techView d q.prop])
    "prop" (.mark .prop name :: match q.run with | some t => [.mark .run t] | none => []) { group := some k }

/-! ## What the author wrote about a requirement as a whole -/

def GIST : List String := ["summary", "unstructured"]
def BOUNDS : List String := ["scope", "outOfScope", "limits", "confirm"]

def lengthOf (s : Json) : Nat := ((J.l s "blocks").map fun b => match J.at' b 1 with
  | .arr xs => (xs.map fun x => (J.text x).length).sum | x => (J.text x).length).sum

/-- Its scope, what it does not cover and its limits are named in view: a short text in place, a long one under its name. -/
def Ctx.boundPart (c : Ctx) (k : String) (s : Json) : Node :=
  let role := J.s s "role"
  if role == "confirm" || lengthOf s ≤ SHORT then section' c.P s [.mark .role role]
  else c.fold s!"{k}/{role}" [word c.P role] (fun _ => [el .div (blocks (J.get s "blocks")) "ds"]) "sm" false [.mark .role role]

def Ctx.itemText (c : Ctx) (it : Json) : H :=
  let desc := J.l it "description"
  let role (s : Json) := J.s s "role"
  let rest := desc.filter fun s => !GIST.contains (role s) && !BOUNDS.contains (role s)
  let xs := ((desc.filter fun s => GIST.contains (role s)).map fun s => el .div (blocks (J.get s "blocks")) "summary" [.mark .role (role s)])
    ++ BOUNDS.flatMap (fun b => (desc.filter fun s => role s == b).map (c.boundPart "item"))
    ++ when (!rest.isEmpty) [c.fold "item/tech" ["要件の技術的な説明"] (fun _ => rest.map fun s => section' c.P s) "sm" false
        [.mark .role (" ".intercalate (rest.map role))]]
  when (!xs.isEmpty) [el .div xs "bounds"]

/-- A proof about the output speaks of runs that succeed: said where such proofs are shown and normal execution is not proved. -/
def normalNote (P : Project) (target : String) : H :=
  match P.targetStatus[target]?, normalOf P target with
  | some ts, some q => when (J.has ts "normalExecution") [warn [link (.project P.id (.req q.n none)) ["正常実行"], " は ",
      stWord (.of (J.s ts "normalExecution")) (ofReq q.item), " です。「証明済み」の条件は、形式モデルで成功する実行の出力についての保証です。"]]
  | _, _ => []

/-- What an old saved result recorded about a requirement: never as a present state, folded under what is wrong with it. -/
def Ctx.pastView (c : Ctx) (r : Req) (ts sr : Json) : Node :=
  let it := r.item
  el .section (warn [J.s ts "headlineJa"] :: match c.P.recStatus[stKey it]? with
    | none => []
    | some rec => [c.fold "past" ["過去の検証結果の記録"] (fun _ =>
        [el .p ["保存した時点の検証対象についての記録です。現在の証明状況ではありません。"],
          el .table (el .tr [el .th ["条件"], el .th ["保存時の記録"]] :: (J.l rec "conditions").map fun x =>
            let ps := J.l x "propositions"
            let i := J.n x "index" - 1
            el .tr [el .td [if J.has x "text" then J.s x "text" else J.s x "condition"], el .td (stWord (signOf x) (ofCond it i) true
              :: when (ps.length > 1) [el .ul (ps.map fun q => el .li [code (J.s q "id"), " ", stWord (signOf q) (ofProp it i (J.n q "position" - 1)) true]) "plain"])]) "st"]
        ++ (counterexamples sr fun x => J.s x "requirement" == J.s it "id").map fun (x, i) => c.cxView s!"past/cx{i}" (jaInline sr (J.s x "condition")) x sr i) "sm"]) "past"

/-! ## The page -/

/-- With more conditions than this a requirement page is first the list of its conditions: each one opens in its place. -/
def MANY : Nat := 3

def condKey (i : Nat) : String := s!"c{i + 1}d"
def propKey (i j : Nat) : String := s!"c{i + 1}p{j + 1}"

/-- The assumptions every proposition of the requirement system is stated under: a note of the system. -/
def COMMON : String := "Flowtract.Spec.System.commonAssumptions"
def commonOf (it : Json) : List String := ((J.l it "notes").find? fun n => J.ats n 0 == COMMON).elim [] fun n => J.strs (J.at' n 1)

def Ctx.titleEl (c : Ctx) (name : String) : Node := el .span (wait do return [propTitle name (← c.decl name)])

/-- What changed around a condition after its result was saved. -/
def changedCondition (ts cs : Option Json) (x : Json) : H :=
  match cs, ts with
  | some _, some ts =>
    match (J.l ts "changes").find? fun m => J.s m "change" != "position" && (J.l x "propositions").any fun q => J.s q "id" == J.s m "id" with
    | some m => [warn (.text (match J.s m "change" with
        | "words" => "検証結果を保存した後に、この条件の文が変わりました。形式命題は同じです。保存時の文: "
        | "unread" => "検証結果を保存した後に、この条件の位置が変わりました。条件の文を読めないので、同じ条件かどうかは分かりません。保存時の文: "
        | _ => "検証結果を保存したとき、この形式命題は別の条件に属していました。保存時の条件の文: ") :: textOr (J.s m "recordedText") "記録なし")]
    | none => []
  | _, _ => []

/-- The propositions of a condition: one or two in place, more as a list whose entries open; the first entry of an open
condition is open. -/
def Ctx.propositions (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded opened : Bool) (common : List String) (sr : Json) : H :=
  let it := r.item
  let items := condStatements r x
  let many := items.length > 2
  let known := items.zipIdx.filterMap fun ((_, s), j) => s.bind fun s => if J.has s "available" then some (j, J.s s "name") else none
  let here : Route := .project c.P.id (.req r.n (some (i + 1)))
  when many [el .div [meta' [s!"形式命題（{items.length} 件）"],
      el .ol (known.map fun (j, name) => el .li [.el .a [.href here] { click := [.jump [propKey i j] (propKey i j)], own := true } [c.titleEl name]]) "plist",
      button [.put (known.map fun (j, _) => propKey i j) true] ["すべて開く"] "pbtn"] "pindex"]
    ++ items.zipIdx.map fun ((dg, s), j) =>
      match known.find? (·.1 == j) with
      | none => warn ["命題 ", code ((s.map (J.s · "name")).getD dg), " の宣言がカタログにありません。"]
      | some (_, name) =>
        let state := propStatus c.P r i j
        let q : PropOf := { prop := propOf x j, titled := many || folded, only := items.length == 1, result := sr, common := common
                            state := state.map fun s => (s, ofProp it i j), run := if isCommon it then some (J.s it "target") else none
                            condition := tx (J.s x "title") }
        if !many && !folded then c.propBlock (propKey i j) name q
        else block (propKey i j) (c.isOpen (propKey i j) (opened && j == 0)) false
          ([el .span (wait do return [propTitle name (← c.decl name)]) "pt", " "] ++ match state with
            | some s => [stWord (signOf s) (ofProp it i j)] | none => [])
          (fun _ => [c.propBlock (propKey i j) name q]) "pw" [.id (propKey i j)]

/-- A condition: its text and its state first. `folded`: it opens in its place. -/
def Ctx.condition (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded : Bool) (chosen : Option Nat) (common : List String) (sr : Json)
    (ts : Option Json) : Node :=
  let P := c.P
  let it := r.item
  let desc := J.l x "description"
  let role (s : Json) := J.s s "role"
  let roles (p : String → Bool) : H := (desc.filter fun s => p (role s)).map fun s => section' P s
  let formal := formal? x
  let cs := condStatus P r i
  let num := s!"条件 {i + 1}"
  let inplace := ["notFormal", "outOfScope", "limits", "confirm"]
  let head := el .h2 (el .span ([if folded then link (.project P.id (.req r.n (some (i + 1)))) [num] else .text num, " "]
      ++ if formal then (match cs with | some s => [stWord (signOf s) (ofCond it i)] | none => []) else [factMark true]) "cn" :: tx (J.s x "title"))
    "" (if folded then [] else [.tab false])
  let notes := problemsOf P [J.s it "group", J.s it "target", J.s it "id", toString (i + 1)] ++ changedCondition ts cs x
  let gist : H := if desc.isEmpty then when (J.has x "about") [el .p [J.s x "about"] "summary pre"]
    else (desc.filter fun s => GIST.contains (role s)).map fun s => el .div (blocks (J.get s "blocks")) "summary"
  let missing : H := when (J.has x "missing") [warn (tn "挙げられた形式命題の宣言が見つかりません: "
    :: commas ((J.strs (J.get x "missing")).map fun n => [code n]) ++ [tn "。名前を確かめてください。"])]
  let unproved : H := when (!formal) (when (J.has it "target") [el .p ["形式命題がないため、この条件は検証では保証されません。"]]
    ++ roles (· == "notFormal") ++ roles (· == "confirm"))
  let opened := !folded || c.isOpen (condKey i) (chosen == some (i + 1))
  let rest := desc.filter fun s => !inplace.contains (role s) && role s != "scene" && !GIST.contains (role s)
  let main (_ : Unit) : H := gist ++ roles (· == "scene") ++ unproved ++ c.propositions r i x folded opened common sr
  let tech : H := when (!rest.isEmpty) [c.fold s!"c{i + 1}/tech" ["技術的な説明"] fun _ => rest.map fun s => section' P s]
  let own := ((J.l x "propositions").flatMap fun q => J.strs (J.get q "assumptions")).eraseDups
  let narrow : H := when (folded && !own.isEmpty) [el .p ("前提: " :: commas (own.map fun n => [c.premiseTitle n])) "narrow own"]
  let bounds : H := (desc.filter fun s => inplace.contains (role s) && role s != "notFormal" && (formal || role s != "confirm")).map fun s =>
    if folded then c.boundPart s!"c{i + 1}" s else section' P s
  let as : List Attr := [.id s!"c{i + 1}", .tab false]
  if folded then
    el .section (block (condKey i) opened false [head] (fun _ => main () ++ tech) "cbody" [.id (condKey i)] true
      :: notes ++ missing ++ narrow ++ bounds) "cond cl" as
  else el .section (head :: notes ++ missing ++ main () ++ bounds ++ tech) "cond" as

/-- What a condition says of itself in the list of conditions: its state, or that it has no proposition. -/
def condMark (P : Project) (r : Req) (i : Nat) (x : Json) : H :=
  if formal? x then (match condStatus P r i with | some s => [stIcon (signOf s) (ofCond r.item i)] | none => []) else [factMark true]

/-- The way to a requirement: the project, the list, the verification target. -/
def crumb (P : Project) (more : H) : Node :=
  el .p (link (.project P.id (.overview .top)) [projectTitle P] :: more) "crumb"
where
  projectTitle (P : Project) : String := let t := J.s (J.get P.cat "project") "title"; if t = "" then P.id else t

def Ctx.reqPage (c : Ctx) (r : Req) (chosen : Option Nat) : Node :=
  let P := c.P
  let it := r.item
  let target := J.s it "target"
  let tt := J.s (targetOf P target) "title"
  let ts := if target = "" then none else P.targetStatus[target]?
  let sr := resultFor P target
  let conds := parts r
  let common := commonOf it
  let notes := (J.l it "notes").filter fun n => J.ats n 0 != COMMON
  let folded := conds.length > MANY
  let noteName (n : Json) : String := word P (J.ats n 0) (word P (short (J.ats n 0)))
  let note (n : Json) : Node := el .section [el .h4 [noteName n], el .ul ((J.strs (J.at' n 1)).map fun x => el .li (tx x))] "ds"
  let near := notes.filter fun n => BOUNDS.contains (short (J.ats n 0))
  let far := notes.filter fun n => !BOUNDS.contains (short (J.ats n 0))
  let nearEl : H := when (!near.isEmpty) [el .div (near.map note) "bounds"]
  let bounds := c.itemText it
  let direct := conds.flatMap fun x => J.strs (J.get x "statements")
  let sup := r.statements.filter fun x => !direct.contains (J.s x "digest")
  let paths := goalsOf P r
  let about : H := match ts with
    | none => []
    | some t =>
      if !corresponds t then [c.pastView r t sr]
      else if !isPresent ts then [warn [link (.project P.id (.overview (.target target))) [J.s t "headlineJa"]]]
      else when (J.s t "normalExecution" != "proved" && (normalOf P target).map (·.n) != some r.n && J.n (reqCounts P r) "proved" != 0) (normalNote P target)
  let index : H :=
    if folded then when (!common.isEmpty) [el .p ("どの条件も、次の前提がすべて成り立つ入力についてだけ述べています: " :: commas (common.map fun n => [c.premiseTitle n])) "narrow"]
      ++ [el .div [meta' [s!"条件（{conds.length} 件）"], button [.put ((List.range conds.length).map condKey) true] ["すべて開く"] "pbtn"] "clhead"]
    else if conds.length > 1 then [el .nav [meta' [s!"条件（{conds.length} 件）"], el .ol (conds.zipIdx.map fun (x, i) =>
        el .li (link (.project P.id (.req r.n (some (i + 1)))) (tx (J.s x "title")) :: " " :: condMark P r i x))] "cindex" [.label "条件の一覧"]]
    else when conds.isEmpty [warn ["条件は書かれていません。"]]
  el .article ([crumb P ([tn " › ", link (.project P.id .reqs) ["要件一覧"]]
        ++ when (target != "") (tn " › " :: when (tt != "") [tn (tt ++ " ")] ++ [code target]) ++ when (J.has it "category") [tn (" › " ++ J.s it "category")]),
      el .h1 (when (!isCommon it) [el .span [J.s it "id"] "rid"] ++ orNone (tx (J.s it "title")) "題名が書かれていない" ++ commonMark it)]
    ++ (match P.mark? it with
      | some m => [el .p [markSpan m, " ", link (.project P.id (.change r.n)) ["比較対象との違いを見る"]]] | none => [])
    ++ when (J.has it "purpose") [el .p [J.s it "purpose"] "purpose"]
    ++ when (J.has it "subject") [meta' ["対象: ", J.s it "subject"]]
    ++ problemsOf P [J.s it "group", target, J.s it "id"]
    ++ when (!paths.isEmpty) [el .div (paths.map fun g => el .div (commas ((goalPath P (J.s g "id")).map fun x =>
        [el .span [goalWord (J.s x "kind")] "gk", " ", link (.project P.id (.overview (.goal (J.s x "id")))) [J.s x "title"]]) " › ")) "gpath"]
    ++ contractNote P target
    ++ (if bounds.isEmpty then about ++ nearEl else nearEl ++ bounds ++ about)
    ++ index
    ++ conds.zipIdx.map (fun (x, i) => c.condition r i x folded chosen common sr ts)
    ++ when (!sup.isEmpty) [block "sup" (c.isOpen "sup") false [(if conds.isEmpty then "要件が挙げる命題（" else "補助的な定理（") ++ toString sup.length ++ " 件）"]
        (fun _ => [el .div (sup.zipIdx.map fun (x, j) =>
          let name := J.s x "name"
          if !J.has x "available" || name = "" then warn ["表示できません: ", code (if name = "" then J.s x "digest" else name)] else
          let k := s!"s{j + 1}"
          block k (c.isOpen k) false [el .span (wait do return [propTitle name (← c.decl name)]) "pt"]
            (fun _ => [c.propBlock k name { titled := true }]) "pw" [.id k])]) "fold sup" [] true]
    ++ when (!far.isEmpty) [c.fold "notes" ["要件全体の補足"] fun _ => far.map note]
    ++ when (!(J.l it "attributes").isEmpty && !isCommon it) [c.fold "attributes" ["作成者が付けた属性"] fun _ =>
        [el .ul ((J.l it "attributes").map fun a => el .li [code (short (J.ats a 0)), "：", code (short (J.ats a 1))])]]) "req"

end Flowtract.Viewer
