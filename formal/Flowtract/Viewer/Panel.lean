import Flowtract.Viewer.Read

/-!
# Flowtract.Viewer.Panel — the explanation of a term

A word, a sign, a variable, a column or a definition of what is being read, explained beside it; from one explanation the
reader goes on to the next and back.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

def dl (rows : List (String × H)) (cls : String := "kv") : Node :=
  el .dl (rows.flatMap fun r => [el .dt [r.1], el .dd r.2]) cls

/-- A row of a list of facts. -/
def kv (name : String) (value : H) : String × H := (name, value)

def h3 (s : String) : Node := el .h3 [s]
def h5 (s : String) : Node := el .h5 [s]

/-- The table of the values of a definition, or why there is none, and its data structure. -/
def Ctx.viewsOf (c : Ctx) (k : String) (d : Json) : H :=
  let v := J.get d "views"
  let t := J.get v "table"
  let why := noTable (J.s t "none")
  when (J.has t "none" && why != "") [meta' ["入力ごとの値の表は作れなかった: " ++ why ++ "。"]]
    ++ when (J.some? t && !J.has t "none") [c.fold (k ++ "/table") ["表（すべての入力について評価した値）"] fun _ => [c.tableDecl k d]]
    ++ when (J.has v "fields") [c.fold (k ++ "/fields") ["データ構造"] fun _ => wait do return [← c.fieldsDecl d]]

/-- A module of the Lean distribution (`Catalog.ofDistribution`). -/
def ofLean (m : String) : Bool := Flowtract.Catalog.ofDistribution m

/-- References as the catalog gives them, each a name and whether the catalog has its declaration. -/
def refsList (refs : List Json) : H := [el .ul (refs.map fun r =>
  let x := J.ats r 0
  el .li (if J.at' r 1 matches .bool false then [code x, " ", none' "このカタログに無い"] else [termBtn (.decl x) [x] "code"])) "refs"]

/-- The definitions whose bodies refer to a declaration Lean set apart. -/
def compiledList (d : Json) (head : String → Node) : H :=
  let xs := J.strs (J.get d "compiled")
  when (!xs.isEmpty) [head "この宣言を本体で使う定義（この宣言は、Lean が定義の本体を書き直して、別に置いたもの）", el .ul (xs.map fun (x : String) => el .li [termBtn (.decl x) [x] "code"]) "refs"]

/-- Where a declaration stands in the source; for one without a text of its own, where the one it was made for stands. -/
def placeOf (d : Json) : H :=
  let ls := J.get d "lines"
  [code (J.s d "module")] ++ when (J.some? ls) [s!" の {J.text (J.at' ls 0)}〜{J.text (J.at' ls 1)} 行"]
    ++ when (J.has d "parent") ["（元の宣言の場所）"]

/-- What a declaration refers to only through declarations shown by name. -/
def throughList (d : Json) (head : String → Node) : H :=
  match J.get d "through" with
  | .null => when (J.s d "shown" = "content") [warn ["名前だけを示す宣言を通して参照している宣言を、すべてはたどれませんでした。"]]
  | _ => when (!(J.l d "through").isEmpty) (head "名前だけを示す宣言を通して参照している宣言" :: refsList (J.l d "through"))

/-- Why a declaration has no content of its own on the page, and the one to read instead. -/
def nameOnly (d : Json) : H :=
  let source := J.s d "from"
  let to := termBtn (.decl source) [short source] "code"
  match Flowtract.Catalog.Form.all.find? (·.key == J.s d "form") with
  | some f => [el .p [.text f.says], el .p ["元の宣言: ", to, if f == .branches then "。それぞれの場合に何を返すかは、その完全な形に書かれている。" else "。この宣言の述べることは、そこを読めば分かる。"],
      meta' ["この種類の宣言であることは、Lean がその種類の宣言に付ける名前か、宣言の作りから見分けた。"]]
  | none => [el .p [to, " から Lean が自動で作った宣言。コンパイルされた形では、要件の命題と前提、宣言した契約とスキーマのどれからも参照されていないので、名前だけを示す。"]]

/-- What the catalog knows of a declaration: its heading and what is below it. `aside` is the explanation beside a text. -/
def Ctx.declView (c : Ctx) (k name : String) (aside : Bool) : Get (H × H) := do
  let some d ← c.decl name
    | return ([short name], [el .p [code name], meta' ["このカタログの索引に無い名前。説明を表示できない。"]])
  let r ← c.reading name
  let title := titleOf d
  let human := ((c.P.vocabulary.bind fun v => v.byHead[name]?).getD []).map fun i =>
    J.ats ((c.P.vocabulary.bind fun v => v.phrases[i]?).getD .null) 1
  let about := J.get d "about"
  let sig := J.get (J.get d "pp") "signature"
  let read := r.any (·.read)
  let o : Of := { src := .decl name, R := r.getD default, decl := name }
  let external := J.has d "external"
  let refs := (J.l d "references").filter (J.ats · 0 != name)
  let shown := J.s d "shown"
  let kind := kindWord (J.s d "kind") ++ (if external then "（ライブラリ " ++ J.s d "module" ++ "）" else "")
    ++ if J.has d "parent" then "（Lean が自動で作った宣言）" else ""
  let math := J.get (J.get d "views") "math"
  let note ← c.sourceNote name
  let said ← c.leanSegs sig
  let value := J.get (J.get d "pp") "value"
  let body ← c.leanSegs value
  return ([if title = "" then short name else title],
    [dl (when' (title != "") ("題名（著者）", [title]) ++ [("識別子", [code name]), ("種類", [kind])] ++ when' (!external && J.has d "module") ("場所", placeOf d)
      ++ match human with | [h] => [("読み下しでの言葉", [el .span [h] "tmpl"])] | _ => [])]
    ++ when (human.length > 1) [c.fold (k ++ "/words") [s!"この定義を先頭に持つ語句（{human.length} 件）"] fun _ =>
        [el .ul (human.map fun (h : String) => el .li [h] "tmpl")]]
    ++ (if J.has about "mean" || J.has about "ex" then
          [h3 "意味（著者が書いたもの）", el .p (textOr (J.s about "mean"))]
            ++ when (J.has about "ex") [h3 "例（著者が書いたもの）", el .p [J.s about "ex"]]
        else if J.has d "doc" then [h3 "説明文（著者が書いたもの）", el .p [J.s d "doc"] "pre"]
        else if shown = "name" then []
        else [meta' ["この宣言が何を表すかは、書かれていない。"]])
    ++ when (shown = "name") (nameOnly d)
    ++ when (shown = "texts") [meta' ["コンパイルされた形では、要件の命題と前提、宣言した契約とスキーマのどれからも参照されていない宣言。書かれた文だけを示す。"]]
    ++ when (J.some? sig) [h3 (if J.s d "kind" == "theorem" then "命題（Lean の表記）" else "型（Lean の表記）"), el .pre said "lean small"]
    ++ when (J.some? value) [h3 "内容（Lean の表記）", meta' ["原文に内容が書かれていないので、Lean が作った内容を Lean に書き出させた。証明の部分は ⋯ で示す。"], el .pre body "lean small"]
    ++ when (J.has (J.get d "pp") "unprinted") [meta' [if external then "原文に内容が書かれておらず、書き出すこともできなかった。" else "原文に内容が書かれておらず、内容が大きいので、宣言のページの「完全な形」だけで示す。"]]
    ++ (if read && !J.has o.R.raw "same" then
          [h3 (if J.s o.R.raw "of" == "definition" then "定義の読み下し" else "読み下し"), c.readingView (k ++ "/rd") o] ++ unreadList c.P o.R
        else when (r.any fun r => J.s r.raw "extent" == "none")
          [meta' [label c.P "none" "読み下しは示さない。", " ", el .span [J.s o.R.raw "why"] "diag" [.english]]])
    ++ c.viewsOf k d
    ++ when (J.some? math && !J.has math "none" && !read)
        [c.fold (k ++ "/math") [if J.s math "of" == "body" then "定義の内容を数式で見る" else "数式で見る"] fun _ => wait do return [← c.formulaView (k ++ "/fm") d]]
    ++ (if J.has d "source" then [c.fold (k ++ "/source") ["ファイルに書かれた原文"] fun _ => note ++ [el .pre [J.s d "source"] "lean small"]] else
        note ++ when (shown = "content" && external && !ofLean (J.s d "module")) [meta' ["このパッケージの原文は、読み取れなかったか、コンパイルされたものと同じであることを確かめられなかった。"]])
    ++ refsNote d
    ++ when (!refs.isEmpty) (h3 "参照している宣言" :: refsList refs)
    ++ throughList d h3 ++ compiledList d h3
    ++ when (aside && shown = "content") [meta' [link (.project c.P.id (.decl name)) ["宣言のページを開く（原文・完全な形・依存）"]]])
where
  when' (b : Bool) (x : String × H) : List (String × H) := if b then [x] else []

def placedWord : String → String
  | "all" => "「すべての…について」で導入された変数"
  | "allIn" => "「…に含まれるすべての…について」で導入された変数"
  | "exists" => "「…が存在する」で導入された変数"
  | "branch" => "場合分けの形の中で導入された変数"
  | "alias" => "読み下しが付けた呼び名（式の一部に付けた名前）"
  | "introduced" => "値があることを述べる文の中で、その値に付けた名前"
  | "function" => "関数の引数"
  | "let" => "「…と置く」で導入された値"
  | w => w

/-- What the author wrote about a variable of a declaration. -/
def aboutVar (d : Option Json) (name : String) : Option Json :=
  d.bind fun d => (J.l (J.get d "about") "vars").find? fun x => J.ats x 0 == name

/-- The reading a term belongs to. -/
def Ctx.source (c : Ctx) : Src → Get (Option Reading)
  | .decl n => c.reading n
  | .run t => .ok c.P.runs[t]?

/-- A variable or an alias of a reading: its names, how it is placed, its type, and what the author wrote about it. -/
def Ctx.nameView (c : Ctx) (src : Src) (ref : Nat) (decl : String) : Get (H × H) := do
  let some R ← c.source src | return (["?"], [])
  let d ← c.decl decl
  let o : Of := { src, R, decl }
  let n := (R.names[ref]?).getD .null
  let lean := J.ats n 1
  let node := J.nat (J.at' n 4)
  let alias' := J.ats n 2 == "alias"
  let v := if lean = "" then none else aboutVar d lean
  let line := R.lineOf (· == node)
  let place := (R.nodes[node]?).map (·.place)
  let said := (J.l R.raw "lean").toArray
  let at' (s : Json) : Bool := match place with
    | some p => p != "" && !(J.at' s 1).isNull && (J.ats s 1).startsWith p
    | none => false
  let first := said.findIdx? at'
  let last := said.size - ((said.reverse.findIdx? at').getD said.size)
  let times := (R.nodes.filter fun x => (x.kind == "var" || x.kind == "name") && J.text x.ref == toString ref).size
  return ([J.ats n 0],
    [dl [("読み下しでの名前", [J.ats n 0]),
      ("Lean での名前", if lean = "" then [none' "無い（読み下しが付けた呼び名で、Lean の命題には名前が無い）"] else [code lean]),
      ("置かれ方", textOr (placedWord (J.ats n 2)) "記録されていない"), ("型", textOr (J.ats n 3) "記録されていない")]]
    ++ (match v with
      | some v => [h3 "著者が書いた変数の説明", dl [("意味", textOr (J.ats v 1)), ("例", textOr (J.ats v 2))]] ++ problemsOf c.P [decl] lean
      | none => when (!alias') [meta' ["この変数の意味は、著者が書いていない。"]])
    ++ (match line with
      | some i => [h3 (if alias' then "呼び名を決めている行" else "導入している行"), el .div (lineText c.P o i) "quote"]
      | none => [])
    ++ when (alias' && place.isSome && J.has R.raw "lean") [h3 "呼び名が指す Lean の式",
        match first with
        | some a => el .pre [String.join ((said.toList.drop a).take (last - a) |>.map (J.ats · 0))] "lean small"
        | none => none' "この場所の Lean の表記は渡されていない"]
    ++ [meta' [s!"読み下しの中で、この{if alias' then "呼び名" else "変数"}は {times} か所に出てくる（読み下しでは印が付いている）。印は、読み下しの生成器が記録した変数の対応（どの束縛の変数か）によるもので、文字の一致によるものではない。同じ名前でも束縛の違う変数には付かない。"],
      meta' ["人向けの名前の付け違いは、読み戻しの照合では見つからない。Lean での名前と型で確かめる。"]])

/-- A variable of a formula: its name, how it is bound, its type. -/
def Ctx.fvarView (c : Ctx) (decl : String) (i : Nat) : Get (H × H) := do
  let d ← c.decl decl
  let x := (J.l (J.get (J.get (d.getD .null) "views") "math") "vars").getD i .null
  let by' := match J.s x "by" with
    | "all" => "∀（すべての）で導入" | "ex" => "∃（存在する）で導入" | "lam" => "関数の引数" | "" => "—" | w => w
  let name := J.s x "n"
  let ty ← c.leanSegs (J.get x "ty")
  return ([name], [dl ([("名前", [code name]), ("置かれ方", [by']), ("型", [el .code ty])] ++ match aboutVar d name with
      | some w => [("意味（著者）", textOr (J.ats w 1)), ("例（著者）", textOr (J.ats w 2))]
      | none => [("意味", [none' "著者は書いていない"])]),
    meta' ["数式の中で同じ変数（同じ束縛）が使われている所に印が付く。同じ名前でも束縛が違えば別の変数で、番号を付けて区別している。"]])

def helpBody (list : List Json) : H := [
  h3 "何が載っているか",
  el .p ["仕様の Lean のコードから Flowtract が機械的に作ったデータを表示する。要件と条件、著者が書いた説明と題名、形式命題の読み下し、構造の表、数式、Lean の表記、そして与えられていれば保存された検証結果。AI は使っていない。"],
  h3 "読み下しとは",
  el .p ["形式命題から、決まった規則と語彙で作った日本語の文である。生成のたびに、画面に出す文字列と文法だけから論理の構造を読み戻し（その文字列になる構造がちょうど 1 つであることは定理で裏づけられている）、読み戻した構造と語彙の辞書から Lean の項を組み立て直して元の命題と比べる（生成器のプログラムによる照合）。どちらかに通らなければ、その部分は Lean の表記のまま示す。"],
  el .p ["照合で分かるのは、どの定義のどの引数の話か、論理がどう入れ子になっているかを取り違えていないことである。語句の日本語や題名が正しいか、人がどう理解するかは、照合では確かめられない。正本は Lean の命題である。"],
  h3 "著者が書いたもの",
  el .p ["題名、要約、利用シーン、対象外、外部で確認すること、変数と定義の意味と例は、仕様の作者が書いた文である。命題と一致しているかは、機械的には保証されない。題名や説明は検証の判定に影響しない。"],
  h3 "検証結果",
  el .p ["検証結果は、verify --save-result で保存され、docs --results で渡されたときだけ表示する。カタログを作ったときに現在の検証対象と照合し、一致するときだけ、現在の証明状況として示す。照合は検証のやり直しではない。反例は形式モデルの上で確認されたもので、BigQuery で観測されたデータではない。"],
  el .p ["目的ツリーと要件一覧の数は、条件の件数である。条件がすべて証明済みでも、目的や目標が達成されたことは意味しない。「形式化済み」は形式命題があることだけを表し、現在の検証対象についての検証結果は無い。"],
  h3 "見方と操作",
  el .ul [
    el .li ["目的ツリーは、段ごと（「目標まで」など）にも、枝ごとにも開閉できる。要件のページから戻ると、開いた状態と位置が戻る。"],
    el .li ["行頭の字下げは論理の入れ子を表す。行の左の三角で、その行の下の入れ子を畳める。"],
    el .li ["変数は色と太さで示す。変数を選ぶと、同じ変数（生成器が記録した同じ束縛）の所すべてに印が付き、型と意味が開く。同じ名前でも束縛の違う変数には付かない。"],
    el .li ["斜体で下線の英字の名前（x2 など）は、同じ名前の変数を区別するために生成器が作った名前である。"],
    el .li ["読み下し、構造の表、数式、Lean の表記は、命題の同じ部分に同じ場所を持つ。どれかに触れると、ほかの表示の同じ部分に印が付く。"],
    el .li ["語句・名前・記号を選ぶと、説明が開く（広い画面では右、狭い画面では下）。説明の中から別の定義へ進め、「戻る」で戻れる。Escape で閉じると、元の場所に戻る。"],
    el .li ["原文の差分では、「前の変更」「次の変更」で、違いのある所へ順に移れる。"],
    el .li ["キーボード: Tab で表示ごとに移り、矢印キーで部分を移る。Enter で説明を開く。"]],
  h3 "データ",
  el .p (commas (list.map fun p => [(if J.has p "title" then J.s p "title" else J.s p "id")
    ++ if J.has p "revision" then "（版 " ++ J.s p "revision" ++ "）" else ""])),
  meta' ["このページは 1 つの HTML ファイルで、データを圧縮して内蔵し、外部に接続しない。ページに入れたものは、折りたたんだ詳細も含めて、ページを取得できる人がすべて取り出せる。"]]

/-- The explanation of a term: its heading and its text. -/
def Ctx.termView (c : Ctx) (k : String) : Term → Get (H × H)
  | .help => .ok (["このページについて"], helpBody c.list)
  | .word id =>
    let w := ((c.P.vocabulary.bind fun v => v.say[id]?)).getD (.arr [.str id])
    .ok (["論理の言い方"], [el .p [J.ats w 1] "tmpl",
      if J.some? (J.at' w 2) then el .p [J.ats w 2] else meta' ["この言い方の説明は書かれていない。"],
      meta' ["{…} は、そこに部品（文、語句、名前）が入ることを表す。この言い方は、Lean の論理の記号ごとに決まっている（識別子 ", code (J.ats w 0), "）。"]])
  | .sym id => .ok <| match c.P.sym[id]? with
    | some r =>
      let lean : List (String × H) := if J.has r "lean" then [("Lean の表記", [code (J.s r "lean")])] else []
      let rows : List (String × H) := [("読み方", [J.s r "read"]), ("意味", [J.s r "mean"])]
      (["記号 " ++ J.s r "sym"], [dl (rows ++ lean ++ [kv "分類" [J.s r "group"]]),
        meta' ["記号の説明は、変換の規則 1 つにつき 1 つの固定の文で、人が書いたもの。同じ記号でも型が違えば別の規則になる。"]])
    | none => (["記号 " ++ id], [meta' ["この記号の説明は無い。"]])
  | .phrase n => do
    let x := (c.P.vocabulary.bind fun v => v.phrases[n]?).getD .null
    let head := J.ats x 4
    let from' := J.ats x 0
    let term ← c.leanSegs (J.at' x 3)
    let own := (← c.origin head) == some 0
    let known ← c.hasName head
    let below ← if own then (·.2) <$> c.declView (k ++ "/head") head true
      else pure [el .p [if known then termBtn (.decl head) [head] "code" else code head,
        el .span ["（ライブラリまたは自動生成の宣言）"] "meta"]]
    let fromEl : H := if (← c.hasName from') then [termBtn (.decl from') [from'] "code"] else [code from']
    return (["語句"], [el .p [J.ats x 1] "tmpl"] ++ when (J.some? (J.at' x 2)) [el .p [J.ats x 2]]
      ++ [dl [("対応する Lean の項", [el .code term "lean"]), ("言葉を書いた宣言", fromEl),
          ("書いたのは", [if J.some? (J.at' x 5) then "この仕様の作者（利用者側の言葉）" else "Flowtract に付属の言葉"])],
        meta' ["{…} には、読み下しの中で、その引数の文や名前が入る。この言葉が定義の意味を正しく述べているかは、読み戻しの照合では確かめられない。"],
        h3 "先頭の定義"] ++ below)
  | .name src ref d => c.nameView src ref d
  | .fvar d v => c.fvarView d v
  | .column src ref => do
    let x := (((← c.source src).map (·.columns)).bind fun cs => cs[ref]?).getD .null
    return ([J.ats x 0], [dl [("テーブル", [code (J.ats x 1)]), ("カラム", [code (J.ats x 0)]), ("位置", [J.ats x 2 ++ "（先頭が 0）"])]])
  | .decl name => c.declView k name true

end Flowtract.Viewer
