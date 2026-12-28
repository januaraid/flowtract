import Flowtract.Viewer.Only

/-!
# Flowtract.Viewer.Overview — the projects, the overview of one with its purpose tree, the list of its requirements
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

def homePage (list : List Json) : Node :=
  let samples := list.filter (J.has · "displaySample")
  el .article (when (!samples.isEmpty) [el .p [tn s!"【表示確認用の人工データ】このページの {samples.length} 件のプロジェクトは、画面の確認のために手で書き換えたデータで、実際の検証結果ではない。"] "warn banner"]
    ++ [el .h1 ["要件カタログ"], el .p ["形式仕様に書かれた要件を、目的から条件、形式命題、検証結果までたどって読みます。"] "lead",
      el .ul (list.map fun p => el .li [link (.project (J.s p "id") (.overview .top)) [if J.has p "title" then J.s p "title" else J.s p "id"],
        el .div [J.s p "about"] "meta",
        el .div ["要件 " ++ J.s p "requirements" ++ " 件" ++ (if J.has p "goals" then "・目的と目標 " ++ J.s p "goals" ++ " 件" else "")
          ++ (if J.has p "compared" then "・比較対象あり" else "") ++ if J.has p "revision" then "・版 " ++ ((J.s p "revision").take 12).toString else ""] "meta"]) "projects"]) "home"

/-! ## The purpose tree: purpose › goal › means › requirement › condition › proposition -/

/-- How deep a level of the tree is; a button opens every row above its level and closes the rest. -/
def Level.depth : Level → Nat
  | .none => 0 | .goal => 1 | .means => 2 | .req => 3 | .cond => 4 | .prop => 5

def goalLevel (g : Json) : String := match J.s g "kind" with | "means" => "means" | "goal" => "goal" | _ => "purpose"
def goalDepth (g : Json) : Nat := match J.s g "kind" with | "means" => 2 | "goal" => 1 | _ => 0

def goalKey (id : String) : String := "g:" ++ id
def reqKey (gid : String) (it : Json) : String := s!"r:{gid}:{J.s it "id"}:{J.s it "target"}"
def treeCondKey (gid : String) (it : Json) (i : Nat) : String := s!"c:{gid}:{J.s it "id"}:{J.s it "target"}:{i}"

def reqsBelow (P : Project) (id : String) : List Req :=
  (J.list (P.goalItems.getD id .null)).filterMap fun k => P.byKey[joined k]?.bind fun n => P.reqs[n]?

/-- Every row of the tree that opens, with its depth. -/
def treeRows (P : Project) : List (String × Nat) :=
  (J.l P.cat "goals").flatMap fun g => (goalKey (J.s g "id"), goalDepth g) :: (reqsBelow P (J.s g "id")).flatMap fun r =>
    (reqKey (J.s g "id") r.item, 3) :: ((parts r).zipIdx.filter fun x => formal? x.1).map fun x => (treeCondKey (J.s g "id") r.item x.2, 4)

/-- What a level button makes of the tree: open exactly the rows above the level. -/
def openTo (P : Project) (l : Level) : List (String × Bool) := (treeRows P).map fun x => (x.1, x.2 < l.depth)

def LEVELS : List (Level × String) :=
  [(.goal, "目標まで"), (.means, "手段まで"), (.req, "要件まで"), (.cond, "条件まで"), (.prop, "形式命題まで"), (.none, "すべて閉じる")]

def row (key : String) (isOpen : Bool) (level : String) (summary : H) (content : Unit → H) : Node :=
  block key isOpen true summary content ("tn lv-" ++ level) [.mark .block key]

def Ctx.condRow (c : Ctx) (gid : String) (r : Req) (x : Json) (i : Nat) : Node :=
  let P := c.P
  let it := r.item
  let here : Route := .project P.id (.req r.n (some (i + 1)))
  let mark : H := if formal? x then (match condStatus P r i with
      | some s => [stIcon (signOf s) (ofCond it i)]
      | none => [el .span [Sign.formalized.glyph] "ic fo" [.mark .fact "formalization", .role "img", .title Sign.formalized.word, .label Sign.formalized.word]])
    else [factMark false]
  let summary : H := el .span ["条件"] "gk" :: link here (tx (J.s x "title")) "gtt" :: mark
  let items := condStatements r x
  if items.isEmpty then el .div [el .div summary "leafs"] "tn leaf lv-cond" else
  let key := treeCondKey gid it i
  row key (c.kept key) "cond" summary fun _ => [el .ul (items.zipIdx.map fun ((_, s), j) =>
    let name : H := match s with
      | some s => if J.has s "available" then wait do return [propTitle (J.s s "name") (← c.decl (J.s s "name"))] else ["…"]
      | none => ["…"]
    el .li (el .span ["命題"] "gk" :: link here [el .span name "pt"] :: match propStatus P r i j with
      | some s => [stIcon (signOf s) (ofProp it i j)] | none => [])) "tprops"]

def Ctx.reqRow (c : Ctx) (gid : String) (r : Req) : Node :=
  let P := c.P
  let it := r.item
  let key := reqKey gid it
  row key (c.kept key) "req" (el .span ["要件"] "gk" :: link (.project P.id (.req r.n none))
      (el .span [J.s it "id"] "rid" :: " " :: if J.has it "title" then tx (J.s it "title") else ["（題名なし）"]) "gtt"
      :: counts (reqCounts P r) s!"q|{r.n}" ++ staleMark P it ++ (match P.mark? it with | some m => [markSpan m] | none => []))
    fun _ => (parts r).zipIdx.map fun (x, i) => c.condRow gid r x i

/-- The row of a purpose, goal or means with everything below it. The number bounds the depth: no way down is longer than the list
of them, unless an identifier stands in it twice. -/
def Ctx.goalRow (c : Ctx) : Nat → Json → Node
  | 0, _ => warn ["同じ識別子の項目が重なっているため、この先を示せません。"]
  | n + 1, g =>
    let P := c.P
    let id := J.s g "id"
    let kids := (J.l P.cat "goals").filter fun x => J.s x "parent" == id
    let rs := reqsBelow P id
    let word := goalWord (J.s g "kind")
    let left := (P.goalStatus[id]?.map fun s => J.n s "notCounted").getD 0
    row (goalKey id) (c.kept (goalKey id) (J.s g "parent" == "")) (goalLevel g)
      (when (word != "") [el .span [word] "gk"] ++ [el .span (tx (J.s g "title")) "gtt" [.title id]] ++ when (goalDepth g != 0) [el .span [.text id] "gid"] ++ counts (goalCounts P id) ("g|" ++ id)
        ++ when (left != 0) [el .span [tn s!"（数に入れていない要件 {left}）"] "meta"]
        ++ when (kids.isEmpty && rs.isEmpty) [el .span ["要件が挙がっていない"] "warn-i"])
      fun _ =>
        (if !(J.l g "description").isEmpty then
            [el .div ((J.l g "description").flatMap fun s => if J.s s "role" == "summary" then blocks (J.get s "blocks") else [section' P s]) "meta gab"]
          else when (J.has g "about") [el .p [J.s g "about"] "meta gab"])
        ++ rs.map (c.reqRow id) ++ kids.map (Ctx.goalRow c n)

def Ctx.treeView (c : Ctx) : H :=
  [el .div (el .span ["段ごとに開く: "] "meta" :: LEVELS.map fun (l, w) => button [.level l] [w] "pbtn") "tbar",
    el .div (((J.l c.P.cat "goals").filter fun g => J.s g "parent" == "").map (c.goalRow (J.l c.P.cat "goals").length)) "gt" [.role "tree"]]

/-! ## A verification target: what is guaranteed, what is not, what is to be confirmed -/

/-- The output columns the specification states for a target: there with and without a result. -/
def Ctx.outputColumns (c : Ctx) (name : String) : H :=
  let t := targetOf c.P name
  let cs := cols (J.get t "columns")
  let bad := J.strs (J.get t "columnProblems")
  when (!bad.isEmpty) [el .ul (bad.map fun (x : String) => el .li [x]) "warn"]
    ++ when (!cs.isEmpty) [c.kfold ("cols|" ++ name) [tn (s!"出力の列（{cs.length}）: " ++ "、".intercalate (cs.map (·.1)))] fun _ => [columnsTable cs name]]

/-- The sign of the first sentence about a result; any other sentence is marked as something to look at. -/
def headSign : String → Option Sign
  | "allProved" => some .proved | "notProved" => some .notProved | "counterexample" => some .counterexample
  | "nothingFormalized" => some .unformalized | _ => none

/-- The sign of the first sentence about the target of `ts`: the one of the headline, marked where the result rests on contracts. -/
def headlineSign (ts : Json) : Option Sign :=
  (headSign (J.s ts "headline")).map fun s => if (J.l ts "contracts").isEmpty then s else s.under

/-- A link to a place of the same page. -/
def hereLink (P : Project) (anchor text : String) : Node :=
  .el .a [.cls "here" false false, .href (.project P.id (.overview (.part anchor)))] { click := [.jump [] anchor], own := true } [text]

/-- The conditions of a target in one state, except those of normal execution, each as a link. -/
def withState (P : Project) (target : String) (s : Sign) : H :=
  let cq := (normalOf P target).map (·.n)
  commas (P.reqs.toList.flatMap fun r => if J.s r.item "target" != target || some r.n == cq then [] else
    (parts r).zipIdx.filterMap fun (_, i) => match condStatus P r i with
      | some x => if signOf x == s then some [link (.project P.id (.req r.n (some (i + 1))))
          [if isCommon r.item then J.s r.item "title" else s!"{J.s r.item "id"} 条件 {i + 1}"]] else none
      | none => none)

def Ctx.targetBlock (c : Ctx) (name title : String) (confirm : List PremiseRow) : Node :=
  let P := c.P
  let sr := resultFor P name
  let ts := P.targetStatus.getD name .null
  let headline := J.s ts "headline"
  let sign := headlineSign ts
  let nth := P.results.findIdx fun x => J.s x "target" == name
  let ds := sqlDifferences sr
  let present := isPresent (some ts)
  let record := c.kfold ("rec|" ++ name) [if present then "検証の記録" else "保存された検証の記録"] fun _ => c.recordView ts sr
  el .section ([sect (when (title != "") [tn title, " "] ++ [code name]),
      el .p [match sign with | some s => icon s | none => el .span ["⚠"] "ic" [.silent], " ", .text (J.s ts "headlineJa")]
        ("hline " ++ (sign.map (·.cls)).getD "ng") [.mark .of ("e|" ++ name), .mark .st headline]]
    ++ when (corresponds ts && !ds.isEmpty) [columnDifferences ds "仕様" "SQL"]
    ++ c.outputColumns name
    ++ (if !present then conflictsView sr else
      let b := J.get ts "breakdown"
      let ne : Sign := .of (J.s ts "normalExecution")
      let nl : Node := match normalOf P name with | some q => link (.project P.id (.req q.n none)) ["正常実行"] | none => "正常実行"
      let ms := J.l ts "modelConditions"
      let rests := contractsOf sr
      let open' := rowsUnconfirmed sr
      let mine := (confirm.filter (·.target == name)).length
      let proved := J.n b "proved"
      let done := ne == .proved
      let not : H := when (J.n b "counterexample" != 0) [el .li (icon .counterexample :: " 反例あり: " :: withState P name .counterexample)]
        ++ when (!done) [el .li [icon ne, " ", nl, .text (": " ++ (if J.has ts "normalExecution" then ne.word else "結果なし") ++ "。"
            ++ if proved != 0 then "証明済みの条件は、形式モデルで成功する実行の出力についての保証です。" else "")]]
        ++ when (J.n b "notProved" != 0) [el .li (icon .notProved :: " 未証明: " :: withState P name .notProved)]
        ++ when (J.n b "unformalized" != 0) [el .li [icon .unformalized, " ", hereLink P "unf" s!"形式化していない条件 {J.n b "unformalized"} 件"]]
      let x := resOf sr
      let agree := match J.get (J.get x "outputColumns") "agree" with | .bool true => true | _ => false
      let guaranteed : H := if proved == 0 && !done then ["なし"] else
        when (!rests.isEmpty) [el .span ["外部の処理の契約のもとで、"] "" [.mark .role "contracts"]] ++ when (proved != 0) ["証明済みの条件 ", el .span [toString proved] "" [.mark .cnt ("t|" ++ name)], " 件"]
          ++ when done (when (proved != 0) ["と、"] ++ [nl]) ++ when agree ["と、出力の列の名前・型・順序"]
      [dl ([kv "保証されていること" guaranteed] ++ (if not.isEmpty then [] else [kv "保証されていないこと" [el .ul not "plain"]])
        ++ if mine == 0 && ms.isEmpty && open'.isEmpty then [] else [kv "別途確認すること" [el .ul (when (mine != 0) [el .li [hereLink P "prem" s!"外部で確認する前提 {mine} 件"]]
          ++ open'.map (fun (t, ids) => el .li [jaInline sr t, el .div (commas (ids.map fun i => [code i])) "meta"] "" [.mark .role "rows"])
          ++ when (!ms.isEmpty) [el .li [c.kfold ("model|" ++ name) [tn (s!"実行環境について確認すること（{ms.length} 件）: " ++ "、".intercalate (ms.map (J.s · "name")))]
              (fun _ => c.modelView ("model|" ++ name) ts sr) [.id s!"mc{nth}"]]]) "plain"]]) "kv sum"]
      ++ (when (J.has x "targetScope") [c.kfold ("scope|" ++ name) ["ビューについて、検証していることと、していないこと"] fun _ => [el .p [jaInline sr (J.s x "targetScope")]]]
        ++ when (J.has x "trustBoundary") [c.kfold ("trust|" ++ name) ["検証が信頼しているもの（一般）"] fun _ =>
          c.headList ("trust|" ++ name) sr ((J.l x "trustBoundary").map textOf)]))
    ++ [record]) "otr" [.mark .target name]

/-! ## Conditions without a proposition, and premises -/

def described (x : Json) (role : String) : Option Json := (J.l x "description").find? fun s => J.s s "role" == role

/-- The conditions without a proposition, each once: why, and, where a result is there that does not speak of it, what the
author asks to confirm. -/
def Ctx.unformalizedView (c : Ctx) (un : List (Req × Nat × Json)) : Node :=
  let P := c.P
  let checks (x : Req × Nat × Json) : List Json :=
    if isPresent P.targetStatus[J.s x.1.item "target"]? then ((described x.2.2 "confirm").map (J.l · "checks")).getD [] else []
  let why := un.any fun x => (described x.2.2 "notFormal").isSome
  let conf := un.any fun x => !(checks x).isEmpty
  let line (x : Req × Nat × Json) : Node :=
    let r := x.1
    let mine := un.filter fun y => y.1.n == r.n
    let first := (mine.head?.map (·.2.1)) == some x.2.1
    el .tr (when first [el .td (link (.project P.id (.req r.n none)) [el .span [J.s r.item "id"] "rid"] :: " " :: tx (J.s r.item "title")) "" [.rowspan mine.length]]
      ++ [el .td [link (.project P.id (.req r.n (some (x.2.1 + 1)))) (tx (J.s x.2.2 "title"))]]
      ++ when why [el .td (match described x.2.2 "notFormal" with | some s => blocks (J.get s "blocks") | none => [none'])]
      ++ when conf [el .td (orNone ((checks x).map fun k => el .div (tx (J.s k "what") ++ when (J.has k "how") [el .div ("確認方法: " :: tx (J.s k "how")) "meta"])))])
  let t := table' "st unf" (["要件", "条件"] ++ (if why then ["形式化していない理由"] else []) ++ if conf then ["確認すること"] else []) (un.map line)
  if un.length > LONG then c.kfold "unf" ["一覧を開く"] fun _ => [t] else t

/-- What the premises are for: said of the result as a whole only where everything formalized is proved. -/
def premiseSay (P : Project) (rows : List PremiseRow) : String :=
  let ts := rows.filterMap fun r => P.targetStatus[r.target]?
  let rest := "以下の前提と、検証対象ごとに示す「実行環境について確認すること」が、すべて満たされていることを確認してください。"
  if !ts.isEmpty && ts.all (J.s · "headline" == "allProved") then "検証結果全体を保証として利用するには、" ++ rest
  else if ts.any (fun t => J.n (J.get t "breakdown") "proved" != 0 && isPresent (some t)) then "「証明済み」の条件を保証として利用するには、" ++ rest
  else "検証では確かめていない前提です。"

def projectTitle (P : Project) : String := let t := J.s (J.get P.cat "project") "title"; if t = "" then P.id else t

/-- The contracts of external processing a project declares, where a verification target has no present result: the premises of a
present result name the contracts themselves. -/
def Ctx.declaredContracts (c : Ctx) : H :=
  let s := J.get c.P.cat "contracts"
  let xs := J.l s "contracts"
  let title := sect ["宣言した外部の処理の契約"] "" [.id "contracts"]
  if J.has s "why" then [title, warn ["宣言した契約を読み取れませんでした。", tn (J.s s "why")]]
  else when (!xs.isEmpty) [title,
    el .p ["これらの処理を呼び出す検証対象の前提です。どの検証対象が呼び出すかは SQL で決まり、検証結果に示されます。実際の処理が契約を満たすことは、外部で確認します。"],
    el .ul (xs.map fun x => el .li (code (calleeText (J.get x "callee")) :: "　" :: c.nameOr (J.s x "name") [termBtn (.decl (J.s x "name")) [J.s x "name"] "code"])) "plain"]

def Ctx.projectPage (c : Ctx) : Node :=
  let P := c.P
  let pj := J.get P.cat "project"
  let un := unformalized P
  let (confirm, unused) := c.premiseRows
  let about := J.s pj "about"
  let old := J.strs (J.get pj "notCurrent")
  let status := J.get P.cat "status"
  let lost := J.l status "unusable"
  let declared := (J.l P.cat "targets").map fun t => (J.s t "name", J.s t "title")
  let more := (((P.results ++ lost).map (J.s · "target")).filter fun t => t != "" && !declared.any (·.1 == t)).eraseDups.map (·, "")
  let names := declared ++ more
  let hasResult (n : String) : Bool := J.some? (resultFor P n) && P.targetStatus.contains n
  let bare := names.filter fun n => !hasResult n.1 && !lost.any (J.s · "target" == n.1)
  let goals := J.l P.cat "goals"
  let marks := legend (goals.map fun g => goalCounts P (J.s g "id"))
  el .article ([el .h1 [projectTitle P]]
    ++ (if about = "" then [] else match firstSentence about with
        | some (a, b) => [el .p [a] "lead", c.fold "about" ["説明の続き"] (fun _ => [meta' [b]]) "sm"]
        | none => [el .p [about] "lead"])
    ++ when (old.contains "project") [warn ["このカタログの内容は、現在の Lean のソースより古い可能性があります。"]]
    ++ when (old.contains "baseline") [warn ["比較元の内容は、比較元の現在の Lean のソースと違う可能性があります。"]]
    ++ (names.filter (hasResult ·.1)).map (fun n => c.targetBlock n.1 n.2 confirm)
    ++ when (!lost.isEmpty) [el .section [sect ["使えない検証結果のファイル"], el .ul (lost.map fun u =>
        el .li (code (J.s u "file") :: when (J.has u "target") ["（", code (J.s u "target"), "）"] ++ [tn ": ", tn (J.s u "textJa"),
          c.fold ("lost/" ++ J.s u "file") ["英語の原文"] (fun _ => [el .p [J.s u "text"] "meta" [.english]]) "sm"]))] "otr"]
    ++ when (!bare.isEmpty) [el .section [sect ["検証結果のない検証対象"], el .ul (bare.map fun n =>
        el .li (when (n.2 != "") [tn (n.2 ++ " ")] ++ code n.1 :: c.outputColumns n.1)) "plain"] "otr"]
    ++ when (!confirm.isEmpty) [sect ["外部で確認する前提"] "" [.id "prem"], el .p [premiseSay P confirm], premiseTable confirm]
    ++ when (!unused.isEmpty) [sect ["証明に使用されなかった前提"], el .p ["この前提が必要か、関連する要件に不足がないかを確認してください。"], premiseTable unused]
    ++ when (names.isEmpty || names.any fun n => !isPresent P.targetStatus[n.1]?) c.declaredContracts
    ++ when (!goals.isEmpty) (sect ["目的ツリー"] "" [.id "tree"] :: (if marks.isEmpty then [el .p []] else marks)
        ++ when (J.has status "goalsUnread") [warn [J.s (J.get status "goalsUnread") "textJa"]]
        ++ (J.l status "targets").flatMap (fun t => when (isPresent (some t) && J.s t "normalExecution" != "proved") (normalNote P (J.s t "target")))
        ++ c.treeView)
    ++ (when (!un.isEmpty) [sect [tn s!"形式化していない条件（{un.length} 件）"] "" [.id "unf"], c.unformalizedView un]
    ++ [c.kfold "made" ["カタログを作った環境"] fun _ => [dl [kv "Lean の版" (textOr (J.s pj "lean") "記録されていない")]]])) "over"

/-! ## The list of requirements -/

/-- The list; with `only`, of the requirements the difference names. -/
def reqsPage (P : Project) (only : Bool := false) : Node :=
  let goals := !(J.l P.cat "goals").isEmpty
  let shown := P.listed only
  let line (r : Req) (before : Option String) : H :=
    let it := r.item
    let here : Route := .project P.id (.req r.n none)
    let target := J.s it "target"
    let gs := goalsOf P r
    when (before != some target && (target != "" || before.isSome))
        [el .tr [el .td (if target = "" then ["対象を持たない要件"] else [tn "検証対象 ", code target, " "] ++ staleMark P it) "" [.colspan 5]] "catrow"]
    ++ [el .tr ([el .td [if isCommon it then "共通" else link here [J.s it "id"]] "rid",
        el .td (link here (if J.has it "title" then tx (J.s it "title") else ["（題名なし）"]) :: commonMark it)]
      ++ when goals [el .td (if gs.isEmpty then ["—"] else gs.map fun g => el .div [el .span [goalWord (J.s g "kind")] "gk", " ",
            link (.project P.id (.overview (.goal (J.s g "id")))) [if J.has g "title" then J.s g "title" else J.s g "id"]] "" [.title (J.s g "id")]) "meta glist"]
      ++ [el .td (orNone (counts (reqCounts P r) s!"q|{r.n}") "なし")]
      ++ when P.delta.isSome [el .td (match P.mark? it with | some m => [markSpan m] | none => []) "mk"])]
  el .article (crumb P [" › 要件一覧"] :: el .h1 ["要件一覧"] :: legend (P.reqs.toList.map (reqCounts P))
    ++ (P.results.map (J.s · "target")).flatMap (contractNote P)
    ++ onlyBar P only
    ++ [table' "st reqs" (["要件", "題名"] ++ (if goals then ["関連する目的・目標・手段"] else []) ++ ["条件"] ++ if P.delta.isSome then ["差分"] else [])
      ((shown.zip (none :: shown.map fun q => some (J.s q.item "target"))).flatMap fun x => line x.1 x.2)])

end Flowtract.Viewer
