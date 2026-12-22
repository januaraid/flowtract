import Flowtract.Viewer.Panel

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

def valText : Json → String
  | .null => "NULL"
  | .obj fs => match fs.lookup "value" with | some .null => "NULL" | some v => J.text v | none => (Json.obj fs).render
  | j => J.text j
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

/-- Where the output columns of the SQL differ from the stated ones, as the result records it. -/
def sqlDifferences (sr : Json) : List (Nat × Option (String × String × String) × Option (String × String × String)) :=
  let side (c : Json) := if J.some? c then some (J.s c "name", J.s c "type", oddText (J.s c "characters")) else none
  (J.l (J.get (resOf sr) "outputColumns") "differences").map fun d => (J.n d "position", side (J.get d "stated"), side (J.get d "sql"))

/-! ## A counterexample -/

/-- A call as SQL writes it where the function is an operator; the recorded name stays beside it. -/
def callText (call : Json) : String :=
  let args := (J.l call "arguments").map valText
  let f := J.s call "function"
  let safe := J.has call "safe"
  let op := [("$add", "+"), ("$equal", "="), ("$less", "<"), ("$and", "AND"), ("$or", "OR")].lookup f
  match op, args, safe with
  | some op, [a, b], false => a ++ " " ++ op ++ " " ++ b
  | _, _, _ => match f, args with
    | "$not", [a] => "NOT " ++ a
    | "$is_null", [a] => a ++ " IS NULL"
    | _, _ => (if safe then "SAFE." else "") ++ f ++ "(" ++ ", ".intercalate args ++ ")"

/-- The step of the SQL a cause names. -/
def stepText (cause : Json) : H :=
  let q := J.get cause "part"
  match J.s q "kind" with
  | "select" => ["SELECT の列 ", code (if J.has q "columnName" then J.s q "columnName" else J.s q "column")]
  | "filter" | "filterNotBool" => ["WHERE の条件"]
  | k => [if J.has cause "partText" then J.s cause "partText" else k]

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
then, on demand, why the input is admissible, the step and the values, the proof. -/
def Ctx.cxView (c : Ctx) (k : String) (x sr : Json) (i : Nat) : Node :=
  let P := c.P
  let ct := J.get x "content"
  let out := J.get ct "outcome"
  let cause := J.get out "cause"
  let has := J.some? cause
  let known := J.has cause "confirmedByKernel"
  let left := J.list (J.at' (J.get sr "leftOut") i)
  let r := P.reqs.toList.find? fun q => J.s q.item "target" == J.s sr "target" && J.s q.item "id" == J.s x "requirement"
  let pos := (((J.s x "conditionLabel").splitOn "#").getLastD "").toNat?.getD 0
  let condition : String := match r.bind fun r => if pos = 0 then none else (parts r)[pos - 1]? with
    | some p => J.s p "title" | none => J.s x "condition"
  let marked := if known then some (rowKey (J.get cause "row")) else none
  let kind := J.s out "kind"
  let error := J.get cause "error"
  let call := J.get cause "call"
  let ds := sqlDifferences sr
  let holds := J.get x "premisesThatHold"
  let aux := J.get out "auxiliary"
  let confirmed := J.get x "confirmed"
  let detailTexts := (if has then [J.s cause "text"] else [J.s out "causeText"]) ++ [J.s call "text", J.s (J.get x "executionContext") "text", J.s aux "computedNote"]
  let groundTexts := [J.s x "scopeText", J.s (J.get x "realizability") "text", J.s x "reason", J.s x "expected", J.s holds "text"]
  el .div ([el .p [el .b ["反例"], "　形式モデル上の反例で、本番のデータではありません。"] "cxh",
      h5 "違反した条件", el .p [.text condition], h5 "入力データ"]
    ++ (J.l ct "inputs").flatMap (fun t => [el .div [code (J.s t "table")] "meta",
        rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") (if has && J.s cause "sourceTable" == J.s t "table" then marked else none)])
    ++ (if kind == "success" then
          [h5 "出力データ", el .div [code (J.s out "table")] "meta"]
          ++ when (!ds.isEmpty) [el .p ["列の名前は仕様のものです。SQL の出力の列は、次の位置で仕様と違います。"], columnDifferences ds "仕様" "SQL"]
          ++ [rowsTable (J.l out "columns") (J.l out "columnTypes") (J.l out "rows") none]
        else [h5 "実行時エラー", el .p [if known && J.some? error then jaInline sr (J.s error "text")
          else if kind == "failure" then "実行は失敗し、結果は書かれません。" else jaInline sr (if J.has out "text" then J.s out "text" else kind)]])
    ++ [h5 (if known then "確認された原因" else "確認された違反"),
      if known then el .p (Node.text "印（◀）の行から " :: stepText cause ++ (if J.some? call then
          [" を計算するとき、", code (callText call) "cxval", " がこのエラーになります。"] else [" を計算するときに、このエラーになります。"] : H))
      else if kind == "success" then el .p ["この入力に対して、上の出力は許される結果で、条件を満たしません。どの行が違反したか、SQL のどの処理が原因かは、この検証では特定できません。"]
      else el .p ["この入力に対して、実行が失敗し得ます。失敗する箇所は特定していません。"]]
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
            ("行", [rowsTable (J.l cause "rowColumns") (J.l cause "rowColumnTypes") [J.get cause "row"] none])]
          ++ (if J.some? call then [("計算", [code (callText call), el .span ["（" ++ J.s call "function"
              ++ (if J.has call "argumentTypes" then "、引数の型 " ++ "、".intercalate (J.strs (J.get call "argumentTypes")) else "") ++ "）"] "meta"])] else [])
          ++ (if J.some? error then [("エラー", [jaInline sr (J.s error "text"), " ", code (J.s error "code")])] else []))]
        ++ when (has && !known) [el .p ["この原因は作成者が述べたもので、確認されていません。"]]
        ++ (detailTexts.take 3).flatMap (jaText sr)
        ++ when (J.some? aux) [el .div ([el .b ["補助の情報（確認されていない計算結果）"]] ++ jaText sr (J.s aux "computedNote")
            ++ (J.l aux "computedDetail").map fun d => el .div [code (J.s d "node"), " ", jaInline sr (J.s d "error")]) "aux"]
        ++ when (J.has (J.get ct "authorNote") "text") [el .p [el .span ["反例の作成者の覚え書き: "] "meta", J.s (J.get ct "authorNote") "text"]]) "sm",
      c.fold (k ++ "/ground") ["確認の根拠"] (fun _ =>
        when (J.some? confirmed) [dl [("確認した定理", [code (J.s confirmed "theorem")]), ("示したこと", [code (J.s confirmed "proves")]),
          ("確認", [jaInline sr (J.s confirmed "by")])]]
        ++ groundTexts.flatMap (jaText sr) ++ c.originals (k ++ "/ground") sr (detailTexts ++ groundTexts)) "sm"]) "cxb"

/-- The counterexamples of a saved result that satisfy a test, each with its place in the result. -/
def counterexamples (sr : Json) (f : Json → Bool) : List (Json × Nat) := (J.l (resOf sr) "counterexamples").zipIdx.filter fun x => f x.1

/-- What a saved result says about one proposition, where a state of that result is shown for it. -/
def Ctx.propResult (c : Ctx) (k : String) (sr : Json) (id : String) : Node :=
  let x := resOf sr
  let ne := J.get x "normalExecution"
  let qs := (J.l x "propositions" ++ if J.some? ne then [ne] else []).filter fun q => J.s q "id" == id
  el .div (qs.flatMap fun q =>
    let rs := J.l q "reasons"
    when (!rs.isEmpty) [el .div ["証明されていない理由", el .ul (rs.map fun t => el .li [jaInline sr (textOf t)])]]
      ++ (counterexamples sr fun y => J.s y "proposition" == id).map fun (y, i) => c.cxView s!"{k}/cx{i}" y sr i) "pres"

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
  ++ when (J.has x "message") [meta' [.text ("保存した実行が表示したメッセージ" ++ if corresponds ts then "" else "（現在の検証対象についての結果ではありません）")],
      el .p [J.s x "message"] "msg" [.english]]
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

def premiseTable (rows : List PremiseRow) : Node :=
  table' "st prem" ["対象テーブル", "対象カラム", "確認内容"] (rows.flatMap fun r => r.places.zipIdx.map fun (x, i) =>
    el .tr ([el .td [if x.1 == "特定できない" then x.1 else code x.1], el .td x.2] ++ when (i == 0) [el .td r.what "" [.rowspan r.places.length]]))

/-- The premises of the present results: those to confirm outside, and those no proof used. -/
def Ctx.premiseRows (c : Ctx) : List PremiseRow × List PremiseRow :=
  let present := c.P.results.filter fun sr => isPresent c.P.targetStatus[J.s sr "target"]?
  let row (sr : Json) (note : String) (p : Json) : PremiseRow :=
    { places := placesOf c.P p, what := c.premiseTitle (textOf p) :: when (note != "") [el .span ["　" ++ note] "meta"], target := J.s sr "target" }
  -- the declared schemas are rows of their own
  let stated (sr : Json) (k : String) := (J.l (J.get (resOf sr) "assumptions") k).filter fun p => J.s p "scope" != "declaredSchema"
  (present.flatMap fun sr =>
      ((J.l (resOf sr) "outsidePremises").filter fun p => J.s p "kind" == "inputSchema").map (fun p =>
        let cs := J.l p "columns"
        let t := J.s p "table"
        { places := [(t, whole)], target := J.s sr "target",
          what := ["宣言したスキーマと一致する", c.fold s!"schema|{J.s sr "target"}|{t}" [s!"期待するカラム（{cs.length}）"] (fun _ =>
            [columnsTable (cs.map fun x => (J.s x "name", if J.has (J.get x "type") "kind" then J.s (J.get x "type") "kind" else textOf (J.get x "type"), J.s x "mode"))]) "sm"] })
      ++ (stated sr "needingOutsideConfirmation").map (row sr "")
      ++ (stated sr "undetermined").map (row sr "証明に使われたかどうかを確定できない"),
    present.flatMap fun sr => (stated sr "unusedInThisRun").map (row sr ""))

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
