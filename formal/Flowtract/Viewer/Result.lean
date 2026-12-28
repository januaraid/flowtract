import Flowtract.Viewer.Panel
import Flowtract.NameLetters

/-!
# Flowtract.Viewer.Result — saved verification results, counterexamples and premises

A saved result is a document `verify --save-result` wrote and `docs --results` compared with the present object
(`Flowtract.Verify.Saved`). Whether it is about the present object, its first sentence and every state arrive as data. What the
kernel confirmed is kept apart from auxiliary output, and nothing is inferred.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

def table' (cls : String) (heads : List String) (rows : H) (as : List Attr := []) : Node :=
  el .div [el .table (el .tr (heads.map fun (x : String) => el .th [x]) :: rows) cls as] "scroll"

/-- A long text is short enough to be read in place. -/
def SHORT : Nat := 160
/-- A longer list opens on demand. -/
def LONG : Nat := 10

def textOf : Json → String
  | .str s => s
  | x => if J.has x "text" then J.s x "text" else if J.has x "name" then J.s x "name" else if J.has x "id" then J.s x "id" else x.render

/-! ## Texts of a report: English, with the Japanese Lean paired with exactly that text -/

def japanese (sr : Json) (t : String) : Option String := ((J.l sr "textsJa").reverse.find? fun x => J.ats x 0 == t).map (J.ats · 1)

def jaText (sr : Json) (t : String) : H :=
  if t = "" then [] else match japanese sr t with | some j => [el .p [j]] | none => [el .p [t] "" [.english]]
def jaInline (sr : Json) (t : String) : Node :=
  match japanese sr t with | some j => el .span [j] "" [.title t] | none => el .span [t] "" [.english]

/-- The English originals of texts shown in Japanese, together and on demand. -/
def Ctx.originals (c : Ctx) (k : String) (sr : Json) (ts : List String) : H :=
  let xs := ts.filter fun t => t != "" && (japanese sr t).isSome
  when (!xs.isEmpty) [c.fold (k ++ "/en") ["英語の原文"] (fun _ => xs.map fun (t : String) => el .p [t] "meta" [.english]) "sm"]

def Ctx.textList (c : Ctx) (k : String) (sr : Json) (ts : List String) : H :=
  el .ul (ts.map fun t => el .li [jaInline sr t]) "tb" :: c.originals k sr ts

/-- A text up to the end of its first sentence, and the rest, if it is long and has more than one. -/
def firstSentence (s : String) : Option (String × String) :=
  if s.length ≤ SHORT then none else
  match s.splitOn "。" with
  | a :: b :: rest => let r := "。".intercalate (b :: rest); if a = "" || r = "" then none else some (a ++ "。", r)
  | _ => none

/-- Long entries by their first sentence; the rest on demand. -/
def Ctx.headList (c : Ctx) (k : String) (sr : Json) (ts : List String) : H :=
  el .ul (ts.zipIdx.map fun (t, i) => el .li [match (japanese sr t).bind firstSentence with
    | some (a, b) => c.fold s!"{k}/{i}" [a] (fun _ => [el .p [b]]) "sm"
    | none => jaInline sr t]) "tb" :: c.originals k sr ts

/-! ## Tables of rows -/

def resOf (sr : Json) : Json := J.get sr "result"

/-- The text of a value, to the depth `n` of arrays and STRUCTs; what lies deeper is shown as it was recorded. -/
def valueText : Nat → Json → String
  | _, .null => "NULL"
  | 0, j => j.render
  | n + 1, .obj fs =>
    let kind := J.s (.obj fs) "type"
    match fs.lookup "value" with
    | some (.arr xs) => let t := ", ".intercalate (xs.map (valueText n)); if kind == "STRUCT" then "(" ++ t ++ ")" else "[" ++ t ++ "]"
    | some .null => "NULL"
    | some v => if kind == "STRING" then Json.quote (J.text v) else J.text v
    | none => (Json.obj fs).render
  | _ + 1, j => J.text j
/-- A value of the value model: a text in quotation marks, an array in brackets, a STRUCT in parentheses. -/
def valText : Json → String := valueText 32
def rowKey (r : Json) : String := sep.intercalate ((J.list r).map valText)

/-- Rows of the value model; those equal to the row a confirmed cause names are marked. -/
def rowsTable (cols types rows : List Json) (marked : Option String) : Node :=
  el .div [el .table (el .tr (el .th ["行番号"] "meta" :: cols.zipIdx.map fun (c, j) =>
      el .th (.text (J.text c) :: match types[j]? with | some t => when (J.some? t) [el .div [J.text t] "meta"] | none => []))
    :: (rows.zipIdx.map fun (r, i) =>
        let hit := marked == some (rowKey r)
        el .tr (el .td [toString (i + 1) ++ if hit then " ◀" else ""] "meta" :: (J.list r).map fun v => el .td [valText v]) (if hit then "cxrow" else ""))
    ++ when rows.isEmpty [el .tr [el .td ["行なし（空のテーブル）"] "meta" [.colspan (cols.length + 1)]]]) "dt cx"] "scroll"

/-- Where two lists of output columns differ, by position. -/
def columnDifferences (ds : List (Nat × Option (String × String × String) × Option (String × String × String))) (a b : String) : Node :=
  let side (c : Option (String × String × String)) : Node := match c with
    | some (n, t, odd) => el .td ([code n, " ", t] ++ when (odd != "") [el .div [odd] "meta"])
    | none => el .td [none' "なし"]
  table' "dt small" ["順", a, b] (ds.map fun d => el .tr [el .td [toString (d.1 + 1)], side d.2.1, side d.2.2]) [.mark .columns "output-columns"]

/-- `character n: ` of the list of characters that cannot be seen or told from others, in Japanese. -/
def oddText (s : String) : String :=
  "、".intercalate ((s.splitOn ", ").map fun x =>
    if x.startsWith "character " then
      match (x.drop 10).toString.splitOn ": " with
      | n :: rest => if n.all Char.isDigit && !rest.isEmpty then n ++ " 文字目: " ++ ": ".intercalate rest else x
      | [] => x
    else x)

/-- Where the output columns of the SQL differ from the stated ones, as the result records it. Which characters of a name may escape
the eye is computed from the two names shown (`unusualCharacters`) and not taken from the document: the reading of a saved result does not
compare what it says about them. -/
def sqlDifferences (sr : Json) : List (Nat × Option (String × String × String) × Option (String × String × String)) :=
  let side (c other : Json) := if J.some? c then
      let odd := if J.some? other then unusualCharacters (J.s c "name") (J.s other "name") else ""
      some (J.s c "name", J.s c "type", if odd == "" then "" else "名前の中の、見えないか見分けにくい文字: " ++ oddText odd)
    else none
  (J.l (J.get (resOf sr) "outputColumns") "differences").map fun d =>
    (J.n d "position", side (J.get d "stated") (J.get d "sql"), side (J.get d "sql") (J.get d "stated"))

/-! ## A counterexample -/

/-- What a place of a query does. -/
def placeWord : String → String
  | "scan" => "テーブルの読み取り" | "values" => "書かれた行の並び" | "filter" => "行の条件（WHERE、HAVING、QUALIFY、または結合条件の片側についての部分）"
  | "project" => "SELECT の列の計算" | "join" => "結合の条件" | "aggregate" => "グループ化と集計" | "window" => "ウィンドウ関数" | "unnest" => "UNNEST"
  | "union" => "UNION ALL" | "distinct" => "重複の除去（DISTINCT）" | "limit" => "ORDER BY と LIMIT" | "recursion" => "再帰の問い合わせ（WITH RECURSIVE）" | "subquery" => "式の中の副問合せ"
  | "externalCall" => "外部の処理の呼び出し" | "merge" => "MERGE" | w => w

/-- The step of the SQL a cause names. -/
def stepText (cause : Json) : H :=
  let q := J.get cause "place"
  if J.has cause "merge" then [code (J.s (J.get cause "merge") "table"), " への MERGE"] else
  if J.has q "outputColumn" then ["SELECT の列 ", code (J.s q "outputColumn")] else [.text (placeWord (J.s q "operator"))]

/-- The cells of the row a cause names, as values; a column the step had not computed yet says so. -/
def causeRow (cause : Json) : Json := .arr ((J.l cause "row").map fun x => match x with | .obj [("value", v)] => v | _ => .str "（まだ計算していない）")

/-- The row of a cause: under the columns of its table where that is known, and by the positions the expression names. -/
def causeRowTable (cause : Json) : Node :=
  let names := J.strs (J.get cause "rowColumns")
  rowsTable ((J.l cause "row").zipIdx.map fun (_, i) => .str (match names[i]? with | some n => s!"{n}（column {i}）" | none => s!"column {i}"))
    (J.l cause "rowColumnTypes") [causeRow cause] none

/-- The values the operands of the failing call had, except of an operand written as its value. -/
def operandsText (cause : Json) : H :=
  let xs := (J.l cause "operands").filter fun o => valText (J.get o "value") != J.s o "text"
  if xs.isEmpty then [] else .text "（値: " :: commas (xs.map fun o => [code (J.s o "text"), " = ", code (valText (J.get o "value"))]) ++ [.text "）"]

/-- The external processing something is about: its function and the model it is given. -/
def calleeText (f : Json) : String := J.s f "function" ++ if J.has f "model" then "（モデル " ++ J.s f "model" ++ "）" else ""

/-- The tables of a counterexample that keep their content between the runs, each with the case of the run. -/
def caseTables (ct : Json) : List Json := J.l (J.get ct "case") "tablesThatKeepTheirContent"

/-- Whether the rows listed for a table are its content before the run, and not an input of the run. -/
def isBefore (ct t : Json) : Bool := (caseTables ct).any fun s => J.s s "table" == J.s t "table"

/-- What the run does with a table that keeps its content. -/
def caseWord (s : Json) : String :=
  let refresh := J.has s "fullRefresh"
  match J.s s "beforeTheRun" with
  | "present" => if refresh then "全件更新で作り直す" else "既に在るテーブルを更新する"
  | "absent" => (if refresh then "全件更新で作り直す" else "初回の作成") ++ "（実行の前に、このテーブルは無い）"
  | _ => (if refresh then "全件更新で作り直す" else "") ++ "（実行の前にこのテーブルが在ったかどうかの記録が無い）"

/-- Whether the statements of a script that stand under a condition were run, where the result records it. -/
def branchView (ct : Json) : H :=
  let bs := J.l (J.get ct "branches") "conditions"
  let word (b : Json) : String :=
    let other := J.has b "otherSide"
    "　スクリプトの条件 " ++ toString (J.n b "condition") ++ (if other then " の ELSE の側：" else "：") ++
      if J.null? b "taken" then "実行がここまで進まなかった"
      else if J.has b "taken" then (if other then "文を実行した（条件は FALSE か NULL）" else "文を実行した（条件は TRUE）")
      else if other then "文を実行しなかった（条件が TRUE か、囲む分岐が選ばれなかった）" else "文を実行しなかった（条件が FALSE か NULL か、囲む分岐が選ばれなかった）"
  when (J.some? (J.get ct "branches")) (h5 "スクリプトの分岐"
    :: (if bs.isEmpty then [el .p ["どの分岐が選ばれたかは分かりません。"]] else
      [el .p ["Flowtract がデータから計算したもので、カーネルが確認した事実ではありません。条件は、文を実行するかどうかを決める IF、ELSEIF、WHEN を、書かれた順に数えます。"] "meta",
        el .ul (bs.map fun b => el .li [code (J.s b "node"), .text (word b)]) "plain"]))

/-- The case of the run, and the moments and values of functions a counterexample assumes. -/
def caseView (ct : Json) : H :=
  let times := J.l ct "times"
  let values := J.l (J.get ct "assumedFunctionValues") "values"
  when (!(caseTables ct).isEmpty) [h5 "実行の種類", el .ul ((caseTables ct).map fun s => el .li [code (J.s s "table"), .text ("　" ++ caseWord s)]) "plain"]
    ++ when (!times.isEmpty) [h5 "仮定した実行の開始時刻", el .ul (times.map fun d => el .li [code (J.s d "node"), .text (" " ++ J.s d "time")]) "plain"]
    ++ when (!values.isEmpty) [h5 "仮定した関数の値", el .p ["観測した値ではありません。Flowtract が値を定めていない関数について、分かっていることに合う値を仮定したものです。"],
      el .ul (values.map fun d => el .li [code (J.s d "text")]) "plain"]
    ++ branchView ct

/-- What the run did to the rows of the final table, where the result records it. -/
def changeView (sr out : Json) : H :=
  let ch := J.get out "change"
  let part (rows : List Json) : Node := if rows.isEmpty then el .p ["なし"] else rowsTable (J.l out "columns") (J.l out "columnTypes") rows none
  when (J.some? ch) (h5 "この実行で変わった行"
    :: el .div [.text s!"現れた行（ほかに、残った行が {J.n ch "keptRows"} 行）"] "meta" :: part (J.l ch "added")
    :: el .div [.text "無くなった行"] "meta" :: part (J.l ch "removed") :: jaText sr (J.s ch "text"))

/-- What a counterexample assumes about the run: the day, and the answers of external processing, which nobody observed. -/
def assumedView (ct : Json) : H :=
  let days := J.l ct "days"
  let answers := J.l (J.get ct "assumedAnswers") "answers"
  let row (t : Json) : Node := rowsTable (((J.l t "rows").head?.map J.list).getD [] |>.zipIdx.map fun (_, i) => .str s!"{i + 1} 番目") [] (J.l t "rows") none
  when (!days.isEmpty) [h5 "仮定した実行日", el .ul (days.map fun d => el .li [code (J.s d "node"), " ", J.s d "day"]) "plain"]
    ++ when (!answers.isEmpty) (h5 "仮定した外部の処理の答え" :: el .p ["観測した値ではありません。契約が許す答えの 1 つとして仮定したもので、実際の処理がこう答えるとは限りません。"]
      :: answers.flatMap fun a =>
        let ans := J.get a "answer"
        [el .div (code (calleeText (J.get a "callee")) :: "　" :: code (J.s a "node")
            :: when (!(J.l a "constants").isEmpty) [tn ("　定数の引数: " ++ "、".intercalate ((J.l a "constants").map valText))]) "meta",
          el .div ["渡した行"] "meta", row (.obj [("rows", .arr (J.l a "input"))]), el .div ["答え"] "meta",
          if J.s ans "kind" == "failure" then el .p ["失敗"] else row ans])

/-- Whether a cause is a failure of external processing: an answer the counterexample assumes, since the contract permits it, and
no error of a computation that was confirmed. -/
def assumedFailure (cause : Json) : Bool := J.s (J.get cause "error") "code" == "externalFailure"

/-- Whether a row of an input table of a counterexample is marked as the row of the cause. -/
def rowMarked (ct cause : Json) : Bool :=
  (J.l ct "inputs").any fun t => J.s t "table" == J.s cause "sourceTable" && (J.l t "rows").any fun r => rowKey r == rowKey (causeRow cause)

/-- Whether a counterexample assumes something about the run that its input does not fix: an answer of external processing, a day, a
moment, or the value of a function. -/
def assumesRun (ct : Json) : Bool := !(J.l (J.get ct "assumedAnswers") "answers").isEmpty || !(J.l ct "days").isEmpty
  || !(J.l ct "times").isEmpty || !(J.l (J.get ct "assumedFunctionValues") "values").isEmpty

/-- What the confirmed cause of an error in the order of the analyzed query does not say about BigQuery; shown beside the cause. -/
def orderNote : String := "これは、SQL を解析した結果の順に計算した場合です。HAVING、QUALIFY、LIMIT などが除く行やグループについては、BigQuery がこの計算をせず、エラーにならないことがあります。"

/-- Whether a cause is the failure of a MERGE in which several rows of the source match one row of the table. -/
def isMerge (cause : Json) : Bool := J.has cause "merge"

/-- Whether a counterexample may rest on an evaluation that is earlier than the SQL has it, or on what the documentation leaves open. The data of a
failing MERGE always claim the first. The kernel confirms that a statement can fail, also where the rows that were computed leave no choice. -/
def mayFail (ct : Json) : Bool :=
  J.s (J.get ct "evaluation") "reference" == "earlyEvaluation"

/-- The rows that make a MERGE fail: a row of the table and the rows of the source that match it. Computed, not confirmed by the kernel. -/
def mergeView (cause : Json) : H :=
  let x := J.get cause "merge"
  let keys := J.l x "keys"
  when (isMerge cause) ([el .p ["テーブルの 1 行に、ソースの複数の行が対応します。",
      if J.null? x "certain" then "失敗が確かなものかどうかは分かりません。" else if J.has x "certain" then "次の行については、句の当てはまる行が 2 行以上あり、テーブルの行を書きます。公式の文書では、このとき MERGE は失敗します。"
        else "この場合に BigQuery が失敗するかどうかは、公式の文書からは決まりません。"] "" [.mark .role "merge"]]
    ++ if J.null? x "row" then [el .p ["どの行が失敗させるかは分かりません。"]] else
      [el .p ["次の行は、Flowtract がデータから計算したもので、カーネルが確認した事実ではありません。"] "meta"]
      ++ when (!keys.isEmpty) [el .p ("対応を決めた値: " :: commas (keys.map fun k => [code (J.s k "column"), " = ", code (valText (J.get k "value"))]))]
      ++ [el .div [code (J.s x "table"), .text "（MERGE の前の行）"] "meta", rowsTable (J.l x "columns") (J.l x "columnTypes") [J.get x "row"] none,
        el .div [.text "対応するソースの行"] "meta", rowsTable (J.l x "sourceColumns") (J.l x "sourceColumnTypes") (J.l x "sourceRows") none])

/-- What was confirmed about a violation: the step and the row of an error the model confirmed, that a contract permits an assumed
failure, or only that the condition is violated. -/
def causeView (ct : Json) (early : Bool) : H :=
  let out := J.get ct "outcome"
  let cause := J.get out "cause"
  let place := J.get cause "place"
  let row : H := when (!(J.l cause "row").isEmpty) [causeRowTable cause]
  if J.has cause "confirmedByKernel" && assumedFailure cause then
    [h5 "契約が許す失敗", el .div (el .p (Node.text "仮定した応答です。" :: stepText cause
      ++ [.text " の契約は失敗を許しているため、この入力に対して実行が失敗し得ます。実際の処理が失敗したことを観測したものではありません。"]) :: row)]
  else if J.has cause "confirmedByKernel" then
    let keyed := J.s (J.get cause "error") "code" == "declaredKeyBroken"
    let may := early || assumesRun ct
    let end' := if keyed then (if may then "宣言されたキーを破る行が見つかり得ます。文のエラーではありません。" else "宣言されたキーを破る行が見つかります。文のエラーではありません。") else if may then "このエラーになり得ます。" else "このエラーになります。"
    [h5 "確認された原因", el .div ([el .p (Node.text (if rowMarked ct cause then "印（◀）の行から " else if (J.l cause "row").isEmpty then "処理の途中で、" else "処理の途中の次の行から ")
            :: stepText cause ++ (if J.has place "callText" then
          .text " を計算するとき、" :: code (J.s place "callText") "cxval" :: operandsText cause ++ [.text ((if keyed then " で、" else " が") ++ end')] else [.text (" を計算するときに、" ++ end')] : H))]
        ++ row)] ++ when (!early && !keyed && !isMerge cause) [el .p [orderNote] "" [.mark .role "order"]] ++ mergeView cause
  else [h5 "確認された違反",
    if J.s out "kind" == "success" then el .p ["この入力に対して、上の出力は許される結果で、条件を満たしません。どの行が違反したか、SQL のどの処理が原因かは、この検証では特定できません。"]
    else el .p ["この入力に対して、実行が失敗し得ます。失敗する箇所は特定していません。"]]

def SQLLINES : Nat := 20

def blank (s : String) : Bool := s.all Char.isWhitespace
def trimLines (ls : List String) : List String := ((ls.dropWhile blank).reverse.dropWhile blank).reverse

/-- The compiled SQL of the nodes the saved result is about; the node an error was determined in is open, else the final one. -/
def Ctx.sqlView (c : Ctx) (k : String) (sr : Json) (node : String) : H :=
  let im := J.get (resOf sr) "implementation"
  let cl := (J.l im "closure").filter fun n => !(J.l n "sql").isEmpty
  let target := J.s im "target"
  let first := if node != "" && cl.any (fun n => J.s n "node" == node) then node else target
  if cl.isEmpty then [h5 "処理（SQL）", el .p ["この検証結果には SQL が記録されていません。"]] else
  let ordered := cl.filter (fun n => J.s n "node" == first) ++ (cl.filter fun n => J.s n "node" != first).reverse
  h5 "処理（SQL）" :: ordered.map fun n =>
    let ls := trimLines (J.strs (J.get n "sql"))
    let name := J.s n "node"
    c.fold s!"{k}/sql/{name}" (code name :: when (name == target) ["（最終テーブル）"]) (fun _ => [el .pre ["\n".intercalate ls] "lean src sql"])
      "sm" (name == first && ls.length ≤ SQLLINES) [.mark .sql name]

/-- A confirmed counterexample: what is violated, the input, the output or the run-time error, what was confirmed about it;
then, on demand, why the input is admissible, the step and the values, the proof. `condition`: the text of the condition whose
proposition is violated. The caller knows it: on the page of a present result it is the condition the block stands in, never one
looked up by the position a result recorded, since the conditions may have moved since then. -/
def Ctx.cxView (c : Ctx) (k : String) (condition : Node) (x sr : Json) (i : Nat) : Node :=
  let P := c.P
  let ct := J.get x "content"
  let out := J.get ct "outcome"
  let cause := J.get out "cause"
  let has := J.some? cause
  let known := J.has cause "confirmedByKernel"
  let left := J.list (J.at' (J.get sr "leftOut") i)
  let marked := if known then some (rowKey (causeRow cause)) else none
  let kind := J.s out "kind"
  let error := J.get cause "error"
  let source := J.s cause "sourceTable"
  let early := J.s (J.get ct "evaluation") "reference" == "earlyEvaluation" && !isMerge cause
  let ds := sqlDifferences sr
  let holds := J.get x "premisesThatHold"
  let confirmed := J.get x "confirmed"
  let detailTexts := (if has then [J.s cause "text"] else [J.s out "causeText"]) ++ [J.s (J.get x "executionContext") "text", J.s (J.get ct "evaluation") "text", J.s (J.get ct "assumedAnswers") "text"]
  let groundTexts := [J.s x "scopeText", J.s (J.get x "realizability") "text", J.s x "reason", J.s x "expected", J.s holds "text"]
  el .div ([el .p [el .b ["反例"], "　形式モデル上の反例で、本番のデータではありません。"] "cxh",
      h5 "違反した条件", el .p [condition], h5 "入力データ"]
    ++ (J.l ct "inputs").flatMap (fun t => [el .div (code (J.s t "table") :: when (isBefore ct t) [.text "（実行の前の内容）"]) "meta",
        rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") (if has && source == J.s t "table" then marked else none)])
    ++ (caseView ct ++ assumedView ct)
    ++ (if kind == "success" then
          [h5 "出力データ", el .div [code (J.s out "table")] "meta"]
          ++ when (!ds.isEmpty) [el .p ["列の名前は仕様のものです。SQL の出力の列は、次の位置で仕様と違います。"], columnDifferences ds "仕様" "SQL"]
          ++ [rowsTable (J.l out "columns") (J.l out "columnTypes") (J.l out "rows") none] ++ changeView sr out
        else if J.some? (J.get out "keyCheck") && known then h5 "宣言されたキーを破る行" :: jaText sr (J.s (J.get out "keyCheck") "text")
        else [h5 "実行時エラー", el .p [if known && J.some? error then jaInline sr (J.s error "text")
          else if kind == "failure" then "許される実行の 1 つが失敗し、その実行に成功した結果はありません。失敗した文より前の文が書いたものは、残ることがあります（取り消されるトランザクションの中を除く）。" else jaInline sr (if J.has out "text" then J.s out "text" else kind)]]
          ++ when (J.some? (J.get out "keyCheck")) (jaText sr (J.s (J.get out "keyCheck") "text")))
    ++ causeView ct (mayFail ct)
    ++ when early (el .p ["この実行は、行の条件や式を、SQL に書かれた位置より早く評価することに頼っている可能性があります。実際の BigQuery がそう評価するとは限りません。"] "" [.mark .role "early"]
      :: when (J.some? (J.get out "ownCheck")) (jaText sr (J.s (J.get out "ownCheck") "text")))
    ++ c.sqlView k sr (if known then J.s cause "node" else "")
    ++ [c.fold (k ++ "/why") ["この入力が許される理由（スキーマと前提）"] (fun _ =>
        (J.l ct "inputs").flatMap (fun t =>
          let name := J.s t "table"
          let gone := J.strs (J.get ((left.find? fun y => J.s y "table" == name).getD .null) "leftOut")
          [match P.schemas[name]? with | some sc => columnsTable (cols sc) name | none => el .p [code name]]
          ++ when (!gone.isEmpty) [el .p ("値を示していないカラム（形式モデルは値を扱わない）: " :: commas (gone.map fun n => [code n])) "meta"])
        ++ [el .p ["入力は、このスキーマに合うことを確認済みです（型、NULL の無いカラムに NULL が無いこと）。"]]
        ++ (let as := J.l holds "statedAssumptions"
          if as.isEmpty then [el .p ["この条件に明示された前提はありません。"]] else
          [el .p ["入力は、次の前提をすべて満たすことを確認済みです。"], el .ul (as.map fun a => el .li [c.premiseTitle (textOf a)])])) "sm",
      c.fold (k ++ "/detail") [if has then "値と処理の詳細" else "実行の詳細"] (fun _ =>
        when has [dl ([("ノード", ([code (J.s cause "node")] : H)), ("処理", stepText cause),
            ("式", [if J.has (J.get cause "place") "expressionText" then code (J.s (J.get cause "place") "expressionText") else "—"]), ("行", [if (J.l cause "row").isEmpty then "記録された行はありません" else causeRowTable cause])]
          ++ (if J.some? error then [("エラー", [jaInline sr (J.s error "text"), " ", code (J.s error "code")])] else []))]
        ++ when (J.has cause "namesText") (jaText sr (J.s cause "namesText"))
        ++ when (has && !known) [el .p ["この原因は作成者が述べたもので、確認されていません。"]]
        ++ (detailTexts.take 4).flatMap (jaText sr)
        ++ when (J.has (J.get ct "authorNote") "text") [el .p [el .span ["反例の作成者の覚え書き: "] "meta", J.s (J.get ct "authorNote") "text"]]) "sm",
      c.fold (k ++ "/ground") ["確認の根拠"] (fun _ =>
        when (J.some? confirmed) [dl [("確認した定理", [code (J.s confirmed "theorem")]), ("示したこと", [code (J.s confirmed "proves")]),
          ("確認", [jaInline sr (J.s confirmed "by")])]]
        ++ groundTexts.flatMap (jaText sr) ++ c.originals (k ++ "/ground") sr (detailTexts ++ J.s cause "namesText" :: J.s (J.get out "change") "text" :: groundTexts)) "sm"]) "cxb"

/-- The counterexamples of a saved result that satisfy a test, each with its place in the result. -/
def counterexamples (sr : Json) (f : Json → Bool) : List (Json × Nat) := (J.l (resOf sr) "counterexamples").zipIdx.filter fun x => f x.1

/-- What a saved result says about one proposition of the condition with the text `condition`, where a state of that result is shown for it. -/
def Ctx.propResult (c : Ctx) (k : String) (condition : Node) (sr : Json) (id : String) : Node :=
  let x := resOf sr
  let ne := J.get x "normalExecution"
  let qs := (J.l x "propositions" ++ if J.some? ne then [ne] else []).filter fun q => J.s q "id" == id
  el .div (qs.flatMap fun q =>
    let rs := J.l q "reasons"
    let ps := J.l q "passedOver"
    when (J.has q "momentOfRun") [el .p [jaInline sr (J.s q "momentOfRun")] "meta"]
      ++ when (!ps.isEmpty) [c.fold (k ++ "/passed") [.text "この結果が成功を保証しない文"] (fun _ =>
        [el .ul (ps.map fun p => el .li [code (J.s p "table"), ": ", jaInline sr (J.s p "text")])]) "sm"]
      ++ when (!rs.isEmpty) [el .div ["証明されていない理由", el .ul (rs.map fun t => el .li [jaInline sr (textOf t)])]]
      ++ (counterexamples sr fun y => J.s y "proposition" == id).map fun (y, i) => c.cxView s!"{k}/cx{i}" condition y sr i) "pres"

/-! ## The record of a saved result -/

/-- Whether an identification is a hash: hexadecimal digits, perhaps after `sha256:`. -/
def isHash (s : String) : Bool :=
  let t := if s.startsWith "sha256:" then (s.drop 7).toString else s
  t.length ≥ 24 && t.all fun c => c.isDigit || (c ≥ 'a' && c ≤ 'f')
/-- A hash is shortened, with the whole value as its title; any other identification is shown in full. -/
def idShort (s : String) : String := if isHash s then (s.take 16).toString ++ "…" else s

def Ctx.recordView (c : Ctx) (ts sr : Json) : H :=
  let x := resOf sr
  let same (r : String) := match r with | "equal" => "一致する" | "different" => "一致しない" | "missing" => "比べられない" | r => r
  let value (v : Json) : Node := code' (J.text v)
  let changes := J.l ts "changes"
  let revision := J.s (J.get c.P.cat "project") "revision"
  let reason := J.s (J.get x "reason") "code"
  [el .p [J.s ts "provenanceTextJa"]]
  ++ when (J.has ts "provenanceDetailJa") [el .p [J.s ts "provenanceDetailJa"]]
  ++ when (!changes.isEmpty) [el .div [el .p ["保存した後に、属する条件が変わった命題"], el .ul (changes.map fun m =>
      el .li [code (J.s m "id"), .text (": " ++ J.s m "textJa"
        ++ if J.s m "recorded" != J.s m "present" then "（" ++ J.s m "recorded" ++ " → " ++ J.s m "present" ++ "）" else "")])]]
  ++ when (J.s ts "run" != Verify.Status.RunKind.normal.name) [el .p [J.s ts "runTextJa"]]
  ++ [table' "dt small cmp" ["比べたもの", "結果", "保存された値", "現在の値"] ((J.l sr "comparisons").map fun y =>
      el .tr [el .td [if J.has y "aboutJa" then J.s y "aboutJa" else if J.has y "about" then J.s y "about" else J.s y "identification"],
        el .td [same (J.s y "result")], el .td [if J.null? y "saved" then none' "なし" else value (J.get y "saved")],
        el .td (if J.null? y "current" then none' "なし" :: when (J.has y "whyNotAvailable") [el .div [J.s y "whyNotAvailable"] "meta" [.english]]
          else [value (J.get y "current")])] (if J.s y "result" == "equal" then "" else "cdiff")),
    dl ([("保存した実行の終了コード", ([J.s x "exit" ++ if reason != "" then "（" ++ reason ++ "）" else ""] : H)), ("保存したファイル", [code (J.s sr "file")])]
      ++ if revision != "" then [("カタログの版", [code revision])] else [])]
  ++ when (J.has x "message") [meta' [.text ("保存した実行が表示したメッセージ" ++ if corresponds ts then "" else "（この結果は、現在の検証結果としては示しません）")],
      el .p [J.s x "message"] "msg" [.english]]
  ++ when (J.has sr "messageComputed") [meta' ["上のメッセージは、保存された結果の事実からこの版の Flowtract が作る次の文と違います。別の版の言い回しか、保存した後に書き換えられた文です。事実としては、次の文を読んでください。"],
      el .p [J.s sr "messageComputed"] "msg" [.english]]
where
  code' (s : String) : Node := el .code [idShort s] "small" [.title s]

/-- The propositions a saved report gives the reason of conflicting evidence, with the evidence it lists for them. -/
def conflictsView (sr : Json) : H :=
  let x := resOf sr
  let ne := J.get x "normalExecution"
  let conflict (r : Json) : Bool := J.s r "code" == "conflictingEvidence"
  let rows := (J.l x "propositions" ++ if J.some? ne then [ne] else []).filter fun q => (J.l q "reasons").any conflict
  let role (r : String) := match r with | "proof" => "証明" | "counterexampleCandidate" => "反例の候補" | "" => "証拠" | r => r
  when (!rows.isEmpty) [el .div [h3 "食い違った証拠（検証の仕組みの異常。要件についての結果ではない）",
    el .ul (rows.map fun q => el .li ([code (J.s q "id"), " "]
      ++ ((J.l q "reasons").filter conflict).map (fun r => el .span [jaInline sr (if J.has r "text" then J.s r "text" else J.s r "code")] "meta")
      ++ [el .ul ((J.l q "evidence").map fun e =>
        let cx := J.get e "counterexample"
        el .li [Node.text (role (J.s e "role") ++ ": "), code (J.s e "proof"),
          match J.get e "accepted" with | .bool true => "（受理された）" | .bool false => "（受理されなかった）" | _ => "",
          if J.some? cx then (if J.has cx "confirmed" then "（反例として確認された）" else "（反例として確認されなかった）") else ""])]))] "conf"]

/-! ## Premises -/

/-- A premise of a present result: the places it is about, what is to be confirmed, the verification target. -/
structure PremiseRow where
  places : List (String × H)
  what : H
  target : String
  /-- Where the premise comes from, by the name the report gives it (`Flowtract.Verify.originName`). -/
  origin : String

/-- Where a premise comes from: who has to answer for it. An origin this page has no word for is shown by its recorded name. -/
def originWord : String → String
  | "author" => "要件の作成者" | "inputSchema" => "入力テーブルのスキーマの宣言" | "externalContract" => "外部の処理の契約"
  | "existingSchema" => "SQL から決まる、既にあるテーブルの列" | "executionEnvironment" => "実行環境の容量" | "currentTime" => "実行の時点"
  | "reading" => "成果物の読み取り" | "" => "記録なし" | w => "この画面が知らない出どころ: " ++ w

def sizeWord : String → String
  | "count" => "行数" | "rowNumber" => "行の番号" | "length" => "文字列や配列の長さ" | w => w

/-- A type as SQL writes it, to the depth `n`. -/
def typeWord : Nat → Json → String
  | 0, t => t.render
  | n + 1, t => match J.s t "kind" with
    | "" => textOf t
    | "STRUCT" => "STRUCT<" ++ ", ".intercalate ((J.l t "fields").map fun f => J.s f "name" ++ " " ++ typeWord n (J.get f "type")
        ++ if J.has f "mode" && J.s f "mode" != "NULLABLE" then " " ++ J.s f "mode" else "") ++ ">"
    | "RANGE" => "RANGE<" ++ typeWord n (J.get t "element") ++ ">"
    | "ARRAY" => "ARRAY<" ++ typeWord n (J.get t "element") ++ ">"
    | "OTHER" => J.s t "name"
    | k => k

def whole : H := ["テーブル全体"]

/-- The places a premise is about, from the formal model as far as they could be determined; otherwise the tables the author
declared for it. -/
def placesOf (P : Project) (p : Json) : List (String × H) :=
  let name := textOf p
  let all : H := whole ++ match P.premiseWhy[name]? with | some w => [el .div [J.text w ++ "。"] "meta"] | none => []
  match P.premises[name]? with
  | some e => (J.list e).map fun x => (J.ats x 0, if (J.list (J.at' x 1)).isEmpty then all else commas ((J.list (J.at' x 1)).map fun c =>
      [if (J.at' c 0).isNull then "位置 " ++ J.ats c 1 ++ "（先頭が 0）" else code (J.ats c 0)]))
  | none => (match J.strs (J.get p "tables") with | [] => ["特定できない"] | ts => ts).map fun t => (t, all)

/-- The places a row is drawn with: a premise that names none is drawn all the same. -/
def PremiseRow.drawn (r : PremiseRow) : List (String × H) := if r.places.isEmpty then [("特定できない", [none' "—"])] else r.places

def premiseTable (rows : List PremiseRow) : Node :=
  table' "st prem" ["対象", "対象カラム", "確認内容", "前提の出どころ"] (rows.flatMap fun r => r.drawn.zipIdx.map fun (x, i) =>
    el .tr ([el .td [if x.1 == "特定できない" then x.1 else code x.1], el .td x.2] ++ when (i == 0) [el .td r.what "" [.rowspan r.drawn.length],
      el .td [originWord r.origin] "meta" [.rowspan r.drawn.length]]))

/-- The results shown as present ones. -/
def presentResults (P : Project) : List Json := P.results.filter fun sr => isPresent P.targetStatus[J.s sr "target"]?

/-- The contracts of external processing a result rests on, by name. -/
def contractsOf (sr : Json) : List String := J.strs (J.get (J.get (resOf sr) "contracts") "used")

/-- A premise that comes from the declared schema of an input table. -/
def Ctx.schemaRow (c : Ctx) (sr p : Json) : PremiseRow :=
  let cs := J.l p "columns"
  let t := J.s p "table"
  { places := [(t, whole)], target := J.s sr "target", origin := "inputSchema",
    what := ["宣言したスキーマと一致する", c.fold s!"schema|{J.s sr "target"}|{t}" [s!"期待するカラム（{cs.length}）"] (fun _ =>
      [columnsTable (cs.map fun x => (J.s x "name", typeWord 32 (J.get x "type") ++
          (if J.s x "collation" = "" then "" else " COLLATE '" ++ J.s x "collation" ++ "'"), J.s x "mode" ++ (if J.some? (J.get x "pseudo") then "（疑似列）" else "")))]
        ++ jaText sr (J.s p "text")) "sm"] }

/-- A contract of external processing as something to confirm: the real processing has to do what the project declared. -/
def Ctx.contractRow (c : Ctx) (sr p : Json) : PremiseRow :=
  { places := [(calleeText (J.get p "callee"), ["すべての呼び出し"])], target := J.s sr "target", origin := "externalContract",
    what := [.text (if J.has p "made" then "実際の処理が、参照文書の述べるとおりに振る舞う" else "実際の処理が、宣言した契約のとおりに振る舞う"), c.fold s!"contract|{J.s sr "target"}|{J.s p "name"}" ["契約"] (fun _ =>
      (if J.has p "made" then [el .p [.text "プロジェクトの宣言ではなく、BigQuery の参照文書の述べることから、Flowtract が作った"]] else
        [el .p (Node.text s!"契約の一覧の {J.n p "position"} 番目の項目（先頭が 0）: " :: c.nameOr (J.s p "constant") [termBtn (.decl (J.s p "constant")) [J.s p "constant"] "code"])])
        ++ jaText sr (J.s p "text")) "sm"] }

/-- A premise about the capacity of the execution environment, which Flowtract added because of what the SQL counts or measures. -/
def capacityRow (sr p : Json) : PremiseRow :=
  { places := (J.strs (J.get p "nodes")).map fun n => (n, [.text (sizeWord (J.s p "size"))]), target := J.s sr "target", origin := "executionEnvironment",
    what := [jaInline sr (J.s p "text")] }

/-- The premise about the moment of the run, which Flowtract added because the SQL uses the current date or time. -/
def clockRow (sr p : Json) : PremiseRow :=
  { places := (J.strs (J.get p "nodes")).map fun n => (n, ["現在の日付と時刻"]), target := J.s sr "target", origin := "currentTime",
    what := [jaInline sr (J.s p "text")] }

/-- The columns a table that keeps its content has, where it is there before the run. -/
def Ctx.existingRow (c : Ctx) (sr p : Json) : PremiseRow :=
  let cs := J.l p "columns"
  let t := J.s p "table"
  { places := [(t, whole)], target := J.s sr "target", origin := "existingSchema",
    what := ["実行の前からあるなら、期待するカラムを、その順序と型で持つ", c.fold s!"existing|{J.s sr "target"}|{t}" [s!"期待するカラム（{cs.length}）"] (fun _ =>
      columnsTable (cs.map fun x => (J.s x "name", typeWord 32 (J.get x "type"), "")) :: jaText sr (J.s p "text")) "sm"] }

/-- A premise of a kind this page has no form for: its sentence, or the whole record where it has none, the tables, nodes and columns it
names, and the kind as it is recorded. -/
def otherRow (sr p : Json) : PremiseRow :=
  let cs := J.l p "columns"
  let columns : H := if cs.isEmpty then [none' "—"] else commas (cs.map fun x => [code (textOf x)])
  { places := ((J.strs (J.get p "tables") ++ J.s p "table" :: J.strs (J.get p "nodes") ++ [J.s p "node"]).filter (· != "")).eraseDups.map (·, columns)
    target := J.s sr "target", origin := J.s p "origin",
    what := [jaInline sr (textOf p), el .div [.text (if J.s p "kind" = "" then "種類の記録が無い前提" else "この画面が知らない種類の前提: " ++ J.s p "kind")] "meta"] }

/-- The row of an outside premise, whatever its kind. -/
def Ctx.outsideRow (c : Ctx) (sr p : Json) : PremiseRow :=
  match J.s p "kind" with
  | "contract" => c.contractRow sr p
  | "inputSchema" => c.schemaRow sr p
  | "existingSchema" => c.existingRow sr p
  | "executionEnvironment" => capacityRow sr p
  | "currentTime" => clockRow sr p
  | _ => otherRow sr p

/-- The outside premises that have a row each: all but the conditions of the model as a whole, which `environment` puts together. -/
def rowed (sr : Json) : List Json := (J.l (resOf sr) "outsidePremises").filter fun p => !Verify.ModelConditions.general p

/-- What the reading of the artifacts asks to confirm (macros, settings, versions, input tables that something else fills): each sentence
once, with everything it is said of. -/
def readingRows (sr : Json) : List PremiseRow :=
  let ws := J.l (resOf sr) "warnings"
  (ws.map (J.s · "confirm")).eraseDups.map fun t =>
    { places := (ws.filter (J.s · "confirm" == t)).map fun w => (if J.s w "subject" = "" then "特定できない" else J.s w "subject", [match J.get w "inClosure" with
        | .bool true => "検証対象の依存閉包にある" | .bool false => "検証対象の依存閉包の外にある" | _ => none' "—"])
      what := [jaInline sr t], target := J.s sr "target", origin := "reading" }

/-- What the report says beside an assumption: that it is about rows before the run, or about the moment of the run. -/
def saidOf (p : Json) : List String := [J.s (J.get p "stateBeforeRun") "text", J.s p "momentOfRun"].filter (· != "")

/-- Whether an assumption of a report stands in the table already, as an outside premise of the same origin. -/
def Ctx.placed (c : Ctx) (sr p : Json) : Bool :=
  !["author", ""].contains (J.s p "origin") && (rowed sr).any fun q => (c.outsideRow sr q).origin == J.s p "origin"

/-- The row of an assumption of a report, with what the report says beside it. -/
def Ctx.statedRow (c : Ctx) (sr : Json) (note : String) (p : Json) : PremiseRow :=
  { places := placesOf c.P p, target := J.s sr "target", origin := J.s p "origin"
    what := c.premiseTitle (textOf p) :: when (note != "") [el .span ["　" ++ note] "meta"] ++ (saidOf p).map fun t => el .div [jaInline sr t] "meta" }

/-- The premises of the present results: those to confirm outside, and those no proof used. -/
def Ctx.premiseRows (c : Ctx) : List PremiseRow × List PremiseRow :=
  let present := presentResults c.P
  let outside (sr : Json) (f : String → Bool) := ((rowed sr).filter fun p => f (J.s p "kind")).map (c.outsideRow sr)
  let stated (sr : Json) (k : String) := (J.l (J.get (resOf sr) "assumptions") k).filter fun p => !c.placed sr p
  (present.flatMap fun sr =>
      outside sr (· == "contract") ++ outside sr (· == "inputSchema")
      ++ (stated sr "needingOutsideConfirmation").map (c.statedRow sr "")
      ++ (stated sr "undetermined").map (c.statedRow sr "証明に使われたかどうかを確定できない")
      ++ outside sr (fun k => !(k == "contract" || k == "inputSchema"))
      ++ readingRows sr,
    present.flatMap fun sr => (stated sr "unusedInThisRun").map (c.statedRow sr "")
      ++ (J.l (J.get (resOf sr) "contracts") "notCalled").map fun p =>
        { places := [(J.s p "name", ["この検証対象の SQL は呼び出さない"])], what := ["宣言した契約"], target := J.s sr "target", origin := "externalContract" })

/-- What the proofs that the premises can hold together left open about rows, each sentence once, with the propositions it is said of.
Nothing is said where every such proof has rows in every input table. -/
def rowsUnconfirmed (sr : Json) : List (String × List String) :=
  let x := resOf sr
  let ne := J.get x "normalExecution"
  let said := (J.l x "propositions" ++ if J.some? ne then [ne] else []).flatMap fun q => (J.l q "evidence").filterMap fun e =>
    let w := J.get e "witnessRows"
    if J.some? w && J.s w "code" != "nonEmptyTables" then some (J.s w "text", J.s q "id") else none
  (said.map (·.1)).eraseDups.map fun t => (t, ((said.filter (·.1 == t)).map (·.2)).eraseDups)

/-- Whether a result proved a proposition, or normal execution. -/
def provedAny (sr : Json) : Bool :=
  (J.l (resOf sr) "propositions" ++ [J.get (resOf sr) "normalExecution"]).any (J.s · "result" == Verify.Status.State.proved.name)

/-- What a reader of a proved state has to know where the results rest on contracts: they are no unconditional guarantee. Nothing
is said where nothing is proved. -/
def contractNote (P : Project) (target : String) : H :=
  let sr := resultFor P target
  let cs := contractsOf sr
  when (isPresent P.targetStatus[target]? && !cs.isEmpty && provedAny sr) [el .p (Node.text "「証明済み」は、外部の処理の契約のもとでの保証です。実際の処理が契約を満たすことは、外部で確認します。契約: "
    :: commas (cs.map fun n => [code n])) "" [.mark .role "contracts"]]

/-- What has to be confirmed of the real environment, each fact once (`Flowtract.Verify.ModelConditions`). -/
def Ctx.modelView (c : Ctx) (k : String) (ts sr : Json) : H :=
  let ms := J.l ts "modelConditions"
  [el .ul (ms.map fun m =>
    let tables := J.strs (J.get m "tables")
    let cand := J.strs (J.get m "candidates")
    el .li ([el .b [J.s m "name"], "　", if J.has m "known" then .text (J.s m "textJa") else jaInline sr (J.s m "textJa")]
      ++ when (!tables.isEmpty) [el .div ("対象: " :: commas (tables.map fun t => [code t])) "meta"]
      ++ when (!cand.isEmpty) [c.fold s!"{k}/cand/{J.s m "name"}" [s!"検証対象に含まれない処理 {cand.length} 件（SQL は解析していない）"] (fun _ =>
          [el .ul (cand.map fun x => el .li [code x])]) "sm"]) "" [.mark .condition (J.s m "name")]) "mc",
    c.fold (k ++ "/texts") ["検証の報告の文"] (fun _ => c.textList (k ++ "/texts") sr (ms.flatMap fun m => (J.l m "sources").map textOf)) "sm"]

end Flowtract.Viewer
