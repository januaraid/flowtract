import Flowtract.GoogleSql.Tree.Script.Blind

/-!
# Flowtract.GoogleSql.Tree.Script.Zoned — the time zone a statement runs in

`SET @@time_zone = 'Asia/Tokyo'` changes the default time zone for the statements behind it, up to the end of the script (documentation: "System
variables"). The analyzer knows nothing of it: it is always asked with UTC, and it computes constants in UTC. So the answer for a statement is
rewritten before the rules read it:

* `stated` takes back what the analyzer computed where that is not certain to be right: a TIMESTAMP constant written as one text becomes a call with this text.
  It is used for a text that names a zone without known rules at that time, and, where the zone is not UTC or not known yet, for a text that names none. The time of
  `FOR SYSTEM_TIME AS OF` is always written so, because this clause has a default of its own (`pastZone`);
* it also writes UTC into the expression of `PARTITION BY` of CREATE TABLE, which goes by UTC whatever the default is (`partitionZone`);
* it gives the columns whose values the model does not have a type of their own (`blinded`);
* `inZone z` writes the zone `z` into every call and every cast that names none and depends on it, and in the place of `@@time_zone`.

What still depends on the default after this (`leftOpen`) is refused: a function for which it is not known how it uses the zone, a cast of a STRUCT with a TIMESTAMP, an array of constants.
With no `SET` before it a statement keeps the short forms, which the model reads in UTC, and the premise `zonePremise` is shown.

A function, temporary or one that stays, uses the zone at its call and not the one at its definition (observed for both; the documents do not say it), so its body is stored without a zone and
the zone is written in where the body replaces the call. The places of the constants are those of the request, so `stated` comes first.

For the body of a function that is put in the place of a call, `Script.UnderZone` compares what is written here with that documentation.

Trusted: that the calls written here mean what the short forms mean in this zone. It is the documentation of each function: "if no time zone is
specified, the default time zone is used", with the same function and the zone as the last argument.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-! ## Writing messages -/

/-- 意味: 名前のある、引数を取らない型。 -/
def simpleMsg (t : String) : Msg := ty.write (.simple t)

/-- 意味: 種類が 1 つの式。 -/
def exprMsg (arm : String) (x : Msg) : Msg := .mk "googlesql.AnyResolvedExprProto" [(arm, [.msg x])]

/-- 意味: 型 `t` の式に共通の部分。 -/
def typedMsg (t : Msg) : Msg := .mk "googlesql.ResolvedExprProto" [("type", [.msg t])]

/-- 意味: 文字列の定数。文の中での場所は無い。 -/
def textMsg (s : String) : Msg :=
  exprMsg "resolved_literal_node" (.mk "googlesql.ResolvedLiteralProto" [("parent", [.msg (typedMsg (simpleMsg "STRING"))]),
    ("value", [.msg (.mk "googlesql.ValueWithTypeProto" [("type", [.msg (simpleMsg "STRING")]),
      ("value", [.msg (.mk "googlesql.ValueProto" [("string_value", [.str s])])])])])])

/-- 意味: シグネチャの、型 `t` の引数。 -/
def argumentMsg (t : Msg) : Val :=
  .msg (.mk "googlesql.FunctionArgumentTypeProto" [("kind", [.enum "ARG_KIND_EXPR_FIXED"]), ("type", [.msg t]), ("num_occurrences", [.int 1])])

/-- 意味: 関数 `name` の、型 `ts` の引数 `as` での呼び出し。結果の型は `t`。`safe` なら `SAFE.` が付く。`context` は、シグネチャの番号。 -/
def callMsg (name : String) (ts as : List Msg) (t : Msg) (safe : Bool) (context : Int := 0) : Msg :=
  exprMsg "resolved_function_call_base_node" (.mk "googlesql.AnyResolvedFunctionCallBaseProto" [("resolved_function_call_node",
    [.msg (.mk "googlesql.ResolvedFunctionCallProto" [("parent", [.msg (.mk "googlesql.ResolvedFunctionCallBaseProto"
      ([("parent", [.msg (typedMsg t)]), ("function", [.msg (.mk "googlesql.FunctionRefProto" [("name", [.str name])])]),
       ("signature", [.msg (.mk "googlesql.FunctionSignatureProto" ((if ts.isEmpty then [] else [("argument", ts.map argumentMsg)]) ++
        [("return_type", [argumentMsg t]), ("context_id", [.int context])]))])] ++
       (if as.isEmpty then [] else [("argument_list", as.map .msg)]) ++
       [("error_mode", [.enum (if safe then "SAFE_ERROR_MODE" else "DEFAULT_ERROR_MODE")])]))])])])])

/-! ## Constants -/

/-- 意味: 文字列か日付の定数 1 つを TIMESTAMP にする書き方の、文字列と、失敗を NULL にする変換（`SAFE_CAST`）かどうか。日付の始まりは、同じ文字列を TIMESTAMP として読んだ時点である。 -/
def stampTokens : List Token → Option (List Char × Bool)
  | [.quoted b] | [.word "TIMESTAMP", .quoted b] => some (b, false)
  | .word c :: .sign '(' :: rest =>
    if c = "CAST" || c = "SAFE_CAST" then
      match rest with
      | [.quoted b, .word "AS", .word "TIMESTAMP", .sign ')'] | [.word "DATE", .quoted b, .word "AS", .word "TIMESTAMP", .sign ')']
      | [.word "DATETIME", .quoted b, .word "AS", .word "TIMESTAMP", .sign ')'] => some (b, c = "SAFE_CAST")
      | _ => none
    else none
  | _ => none

/-- 意味: TIMESTAMP の定数の、書かれた文字列と、`SAFE_CAST` かどうか（`stampTokens`）。読めない書き方なら「なし」。 -/
def stampText (sql : String) (l : Msg) : Option (List Char × Bool) := do
  let t ← (oneMsg l "value").bind (oneMsg · "type")
  guard (enumsIn t == ["TYPE_TIMESTAMP"])
  let s ← (placeOf l).bind (textAt sql)
  let b ← stampTokens (← textTokens s.toList)
  guard (!b.1.contains '\\')
  some b

/-- **A constant that is computed by the model instead of the analyzer.** `free`: the zone is not UTC, or is not known here.

意味: 式が TIMESTAMP の定数で、解析器の計算が確かでないなら、書かれた文字列を引数とする呼び出しにしたもの。文字列が名指すタイムゾーンの規則がその時刻について
分かっていないときと、`free`（既定のタイムゾーンが UTC と限らない）で、文字列にタイムゾーンが無いときである。既定の UTC で動く文（`free` でない）では、`@@time_zone` を、その値にする。 -/
def statedExpr (sql : String) (free : Bool) (m : Msg) : Msg :=
  match m with
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_literal_node", [.msg l])] =>
    match stampText sql l with
    | some (b, safe) =>
      let t := simpleMsg "TIMESTAMP"
      if free && !endsInZone b then callMsg "GoogleSQL:timestamp" [simpleMsg "STRING"] [textMsg (String.ofList b)] t safe
      else if !harmless b && (Core.namedText (String.ofList b)).any (fun x => Core.isZone x.2) then
        callMsg zonedText [simpleMsg "STRING", simpleMsg "STRING"] [textMsg (String.ofList b), textMsg "UTC"] t safe
      else m
    | none => m
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", _)] => if free then m else textMsg "UTC"
  | _ => m

/-! ## Calls and casts -/

/-- 意味: 名前のある型 1 つだけの型の、名前。 -/
def kindOf (t : Option Msg) : String := match t.map enumsIn with
  | some [k] => k
  | _ => ""

/-- 意味: タイムゾーン `z` での 1950-01-01 の始まり。`TIMESTAMP_BUCKET` が、起点を省いたときに使う時点である。 -/
def originIn (z : Msg) : Msg :=
  callMsg zonedText [simpleMsg "STRING", simpleMsg "STRING"] [textMsg "1950-01-01 00:00:00", z] (simpleMsg "TIMESTAMP") false

/-- 意味: 組み込みの関数の呼び出し `c` に、最後の引数としてタイムゾーン `z` を加えたもの。起点を省いた `TIMESTAMP_BUCKET` には、`z` での起点（`originIn`）を加える。
知らない項目があれば、そのまま。 -/
def callIn (z : Msg) (c : Msg) : Msg :=
  match c, calledName c with
  | .mk t fs, some (n, _) =>
    if ((zoneForms.lookup n).isSome || n == bucketName) && callDepends c && fs.all (fun x => ["parent", "function", "signature", "argument_list", "error_mode"].contains x.1) then
      let text := n == "GoogleSQL:timestamp" && (argumentTypes c).map enumsIn == [["TYPE_STRING"]]
      let field (f : String) : List (String × List Val) := (c.get? f).toList.map (f, ·)
      let sig : List (String × List Val) := match oneMsg c "signature" with
        | some (.mk u gs) => [("signature", [.msg (.mk u (("argument", (((Msg.mk u gs).get? "argument").getD []) ++ [argumentMsg (simpleMsg (if n = bucketName then "TIMESTAMP" else "STRING"))]) ::
            gs.filter (·.1 != "argument")))])]
        | none => []
      .mk t (field "parent" ++ (if text then [("function", [.msg (.mk "googlesql.FunctionRefProto" [("name", [.str zonedText])])])] else field "function") ++ sig ++
        [("argument_list", ((c.get? "argument_list").getD []) ++ [.msg (if n = bucketName then originIn z else z)])] ++ field "error_mode")
    else c
  | _, none => c

/-- 意味: 型の変換 `c` を、タイムゾーン `z` での変換にしたもの。書式のある変換には `AT TIME ZONE` を加える。書式の無い変換は、TIMESTAMP と DATE、DATETIME、TIME、文字列の間のものを、
タイムゾーンを引数に取る関数の呼び出しにする。それ以外は「なし」。 -/
def castIn (z : Msg) (c : Msg) : Option Msg := do
  guard (c.type == "googlesql.ResolvedCastProto" && (oneMsg c "time_zone").isNone && castStamped c)
  let .mk t fs := c
  let e ← oneMsg c "expr"
  let safe := c.get? "return_null_on_error" == some [.bool true]
  let to ← (oneMsg c "parent").bind (oneMsg · "type")
  let source ← typeOf 8 e
  match c.get? "format" with
  | some _ =>
    guard (!fs.any (·.1 == "type_modifiers") || (oneMsg c "type_modifiers").any fun | .mk _ gs => gs.isEmpty)
    some (exprMsg "resolved_cast_node" (.mk t (fs.filter (·.1 != "type_modifiers") ++ [("time_zone", [.msg z])])))
  | none => do
    guard ((oneMsg c "type_modifiers").all fun | .mk _ gs => gs.isEmpty)
    let name ← match kindOf source, kindOf to with
      | "TYPE_TIMESTAMP", "TYPE_DATE" => some "GoogleSQL:date"
      | "TYPE_TIMESTAMP", "TYPE_DATETIME" => some "GoogleSQL:datetime"
      | "TYPE_TIMESTAMP", "TYPE_TIME" => some "GoogleSQL:time"
      | "TYPE_TIMESTAMP", "TYPE_STRING" => some "GoogleSQL:string"
      | "TYPE_DATE", "TYPE_TIMESTAMP" | "TYPE_DATETIME", "TYPE_TIMESTAMP" => some "GoogleSQL:timestamp"
      | "TYPE_STRING", "TYPE_TIMESTAMP" => some zonedText
      | _, _ => none
    some (callMsg name [source, simpleMsg "STRING"] [e, z] to safe)

/-- 意味: 式 1 つを、既定のタイムゾーンが `z` のときのものにする。 -/
def exprIn (z : Msg) (m : Msg) : Msg :=
  match m with
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_cast_node", [.msg c])] => (castIn z c).getD m
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", [.msg (.mk "googlesql.ResolvedSystemVariableProto" _)])] => z
  | .mk "googlesql.ResolvedFunctionCallBaseProto" _ => callIn z m
  | _ => m

/-- The default value of a column is evaluated by a later statement, and an option is not a value of the model.

意味: 文が動くときのタイムゾーンで計算されるのではない部分。列の既定の値と、設定（OPTIONS）の値。 -/
def notNow (m : Msg) : Bool := ["googlesql.ResolvedColumnDefaultValueProto", "googlesql.ResolvedOptionProto"].contains m.type

/-- **The answer in the zone the script set.** `z` is an expression: a constant, or the variable that holds the zone.

意味: 文の答え `m` を、既定のタイムゾーンが `z` のときのものにする。 -/
def inZone (z : Msg) (m : Msg) : Msg := mapUnless notNow (exprIn z) m

/-! ## The time of an earlier version -/

/-- `OPTIONS` and `FOR SYSTEM_TIME AS OF` have a default of their own, "for backward compatibility"; `SET @@time_zone` changes it like the other (documentation:
"System variables"). No time of a day in `OPTIONS` is read, so only the clause needs it.

意味: `SET @@time_zone` が無いときに、`FOR SYSTEM_TIME AS OF` の時刻が従うタイムゾーン。 -/
def pastZone : String := "America/Los_Angeles"

/-- 意味: `FOR SYSTEM_TIME AS OF` の時点の式 `e` を、書かれたとおりのものにする。文字列か TIMESTAMP の定数なら、書かれた文字列の呼び出しにする。スクリプトが既定のタイムゾーンを決めていなければ
（`free` でない）、`pastZone` を書き入れる。決めていれば、`inZone` が後で書き入れる。 -/
def pastExpr (sql : String) (free : Bool) (e : Msg) : Msg :=
  let e := match e with
    | .mk "googlesql.AnyResolvedExprProto" [("resolved_literal_node", [.msg l])] =>
      match stampText sql l with
      | some (b, safe) => callMsg "GoogleSQL:timestamp" [simpleMsg "STRING"] [textMsg (String.ofList b)] (simpleMsg "TIMESTAMP") safe
      | none => e
    | _ => e
  if free then e else inZone (textMsg pastZone) (mapUnless (fun _ => false) (statedExpr sql true) e)

/-! ## Partitions -/

/-- **`PARTITION BY` goes by UTC, whatever the default time zone is.** Ground: "Partition boundaries are based on UTC time" (documentation: "Introduction to
partitioned tables", for the partitions of a column and for those of the time of ingestion). That `SET @@time_zone` does not change this either was observed for
`DATE(ts)` and `TIMESTAMP_TRUNC(ts, DAY)` in CREATE TABLE (2026-12-26; finite); the page does not speak of the variable. The range is the expression of `PARTITION BY` in
CREATE TABLE, with or without a query. `DATE(ts)` in a query or a condition of the same statement or script goes by the default as before, also where it stands to
pick partitions; so does `DATE(_PARTITIONTIME)`. `CLUSTER BY` takes columns only (documentation: "Data definition language"), so no zone enters it.

意味: CREATE TABLE の `PARTITION BY` の式が従うタイムゾーン。 -/
def partitionZone : String := "UTC"

/-- 意味: CREATE TABLE の文の答えの種類。問い合わせの無いものと、あるもの。 -/
def createTableTypes : List String := ["googlesql.ResolvedCreateTableStmtProto", "googlesql.ResolvedCreateTableAsSelectStmtBaseProto"]

/-- 意味: CREATE TABLE の文の項目のうち、`PARTITION BY` の式に、`partitionZone` を書き入れたもの。 -/
def partitionedIn (fs : List (String × List Val)) : List (String × List Val) :=
  fs.map fun f => if f.1 = "partition_by_list" then (f.1, f.2.map fun | .msg e => .msg (inZone (textMsg partitionZone) e) | v => v) else f

/-- 意味: メッセージ 1 つを、書かれたとおりのものにする。テーブルの走査なら時点の式を（`pastExpr`）、CREATE TABLE の文なら `PARTITION BY` の式を（`partitionedIn`）、
式なら定数を（`statedExpr`）。 -/
def statedMsg (sql : String) (free : Bool) (m : Msg) : Msg :=
  match m with
  | .mk "googlesql.ResolvedTableScanProto" fs => .mk "googlesql.ResolvedTableScanProto" (fs.map fun f =>
      if f.1 = "for_system_time_expr" then (f.1, f.2.map fun | .msg e => .msg (pastExpr sql free e) | v => v) else f)
  | .mk t fs => if createTableTypes.contains t then .mk t (partitionedIn fs) else statedExpr sql free (.mk t fs)

/-- 意味: 答え `m` から、添えた構文木を除いたもの。 -/
def withoutSyntax (m : Msg) : Msg := .mk m.type (m.fields.filter (·.1 != syntaxField))

/-- 意味: `x` に、答え `m` に添えてある構文木を添えたもの。 -/
def withSyntaxOf (m x : Msg) : Msg := .mk x.type (x.fields ++ (m.get? syntaxField).toList.map (syntaxField, ·))

/-- 意味: 文 `sql` の答え `m` の、確かでない定数と、過去の時点を、書かれた文字列の呼び出しにし、CREATE TABLE の `PARTITION BY` の式に UTC を書き入れたもの（`statedMsg`）。テーブルの名前が書かれたとおりでない答えは、
変えない。読み取りが、その名前のために断る（`tableReasons`）。`STRUCT(…)` の中の定数のために断る答え（`structReasons`）も、変えない。書かれた文字列に戻すと、STRUCT の型の変換が
途中で変えた値（日付への切り捨てなど）も、断る理由も、失われるからである。`blind` は、テーブルの、値の意味を持たない列の位置で、その列の型も書き直す（`blinded`）。添えた構文木は、書き直さずに残す。 -/
def stated (blind : String → List Nat) (sql : String) (free : Bool) (m : Msg) : Msg :=
  if tableReasons sql m = [] ∧ structReasons sql m = [] then withSyntaxOf m (blinded blind (mapUnless (fun _ => false) (statedMsg sql free) (withoutSyntax m))) else m

/-- 題名: 定数と時点を書き直した答えに、テーブルの名前のために断る理由が無ければ、解析器の答えそのものにも無い

変数:
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `free` — 既定のタイムゾーンが UTC と限らないか
* `m` — 解析器の答え -/
theorem stated_tables {blind : String → List Nat} {sql : String} {free : Bool} {m : Msg} (h : ∀ c ∈ tablesOf (stated blind sql free m), TableNamed sql (stated blind sql free m) c) :
    ∀ c ∈ tablesOf m, TableNamed sql m c := by
  unfold stated at h
  split at h
  · rename_i hr
    exact tables_ok hr.1
  · exact h

/-- 題名: 定数と時点を書き直した答えに、`STRUCT(…)` の中の定数のために断る理由が無ければ、解析器の答えそのものにも無い

変数:
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `free` — 既定のタイムゾーンが UTC と限らないか
* `m` — 解析器の答え -/
theorem stated_structs {blind : String → List Nat} {sql : String} {free : Bool} {m : Msg} (h : structReasons sql (stated blind sql free m) = []) : structReasons sql m = [] := by
  unfold stated at h
  split at h
  · rename_i hr
    exact hr.2
  · exact h

/-- 題名: 答えが名前で挙げるテーブルの、値の意味を持たない列が同じなら、書き直した答えも同じである

変数:
* `T`、`T'` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `free` — 既定のタイムゾーンが UTC と限らないか
* `m` — 解析器の答え -/
theorem stated_congr {T T' : String → List Nat} {sql : String} {free : Bool} {m : Msg}
    (h : ∀ n ∈ scannedNames (mapUnless (fun _ => false) (statedMsg sql free) (withoutSyntax m)), T n = T' n) : stated T sql free m = stated T' sql free m := by
  unfold stated
  rw [blinded_congr h]

/-! ## What does not change -/

/-- 意味: `codeDepends` の、項目の並びについてのもの。 -/
def codeDependsF (fs : List (String × List Val)) : Bool := (callsOfF fs).any callDepends || (castsOfF fs).any castDepends || readsZoneF fs

/-- 意味: `codeDepends` の、値の並びについてのもの。 -/
def codeDependsV (vs : List Val) : Bool := (callsOfV vs).any callDepends || (castsOfV vs).any castDepends || readsZoneV vs

theorem castIn_none {z c : Msg} (h : codeDepends c = false) : castIn z c = none := by
  unfold castIn
  cases hg : (c.type == "googlesql.ResolvedCastProto" && (oneMsg c "time_zone").isNone && castStamped c) with
  | false => rfl
  | true =>
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨t, fs⟩ := c
    simp only [codeDepends, Bool.or_eq_false_iff, List.any_eq_false] at h
    refine h.1.2 (.mk t fs) ?_ ?_
    · rw [castsOf, ite_eq_left (show t = "googlesql.ResolvedCastProto" from hg.1.1)]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
    · simp [castDepends, hg.1.2, hg.2]

theorem exprIn_same {z m : Msg} (h : codeDepends m = false) : exprIn z m = m := by
  unfold exprIn
  split
  · rename_i c
    have h' : codeDepends c = false := by
      simpa [codeDepends, callsOf, callsOfF, callsOfV, castsOf, castsOfF, castsOfV, readsZone, readsZoneF, readsZoneV] using h
    rw [castIn_none h']; rfl
  · simp [codeDepends, readsZone, readsZoneF, readsZoneV] at h
  · rename_i fs
    unfold callIn
    have h' : callDepends (.mk "googlesql.ResolvedFunctionCallBaseProto" fs) = false := by
      simp only [codeDepends, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
      exact h.1.1 _ (by rw [callsOf, ite_eq_left (.inl rfl)]; exact List.mem_append_left _ (List.mem_singleton.2 rfl))
    split
    · rename_i e _
      rw [← e] at *
      simp [h']
    · rfl
  · rfl

mutual
theorem mapUnless_same {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, codeDepends m = false → f m = m) : ∀ m : Msg, codeDepends m = false → mapUnless skip f m = m
  | .mk t fs, h => by
    unfold mapUnless
    split
    · rfl
    · have h' : codeDependsF fs = false := by
        simp only [codeDepends, callsOf, castsOf, readsZone, List.any_append, Bool.or_eq_false_iff] at h
        simp only [codeDependsF, Bool.or_eq_false_iff]
        exact ⟨⟨h.1.1.2, h.1.2.2⟩, h.2.2⟩
      rw [mapUnlessF_same hf fs h', hf _ h]
theorem mapUnlessF_same {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, codeDepends m = false → f m = m) :
    ∀ fs : List (String × List Val), codeDependsF fs = false → mapUnlessF skip f fs = fs
  | [], _ => rfl
  | (g, vs) :: rest, h => by
    simp only [codeDependsF, callsOfF, castsOfF, readsZoneF, List.any_append, Bool.or_eq_false_iff] at h
    rw [mapUnlessF, mapUnlessV_same hf vs (by simp only [codeDependsV, Bool.or_eq_false_iff]; exact ⟨⟨h.1.1.1, h.1.2.1⟩, h.2.1⟩),
      mapUnlessF_same hf rest (by simp only [codeDependsF, Bool.or_eq_false_iff]; exact ⟨⟨h.1.1.2, h.1.2.2⟩, h.2.2⟩)]
theorem mapUnlessV_same {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, codeDepends m = false → f m = m) :
    ∀ vs : List Val, codeDependsV vs = false → mapUnlessV skip f vs = vs
  | [], _ => rfl
  | .msg m :: vs, h => by
    simp only [codeDependsV, callsOfV, castsOfV, readsZoneV, List.any_append, Bool.or_eq_false_iff] at h
    rw [mapUnlessV, mapUnless_same hf m (by simp only [codeDepends, Bool.or_eq_false_iff]; exact ⟨⟨h.1.1.1, h.1.2.1⟩, h.2.1⟩),
      mapUnlessV_same hf vs (by simp only [codeDependsV, Bool.or_eq_false_iff]; exact ⟨⟨h.1.1.2, h.1.2.2⟩, h.2.2⟩)]
  | .int _ :: vs, h | .nat _ :: vs, h | .str _ :: vs, h | .bool _ :: vs, h | .enum _ :: vs, h | .bytes _ :: vs, h | .double _ :: vs, h | .float _ :: vs, h => by
    rw [mapUnlessV, mapUnlessV_same hf vs (by simpa [codeDependsV, callsOfV, castsOfV, readsZoneV] using h)]
    all_goals simp
end

/-- 題名: 既定のタイムゾーンの前提が挙がらない文には、どのタイムゾーンを書き入れても、変わるところが無い

書き入れるところは、タイムゾーンを書いていない、それに従う関数の呼び出しと型の変換、`@@time_zone` である。定数には、既定のタイムゾーンで読まれるものが無い。

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `z` — 書き入れるタイムゾーンの式 -/
theorem inZone_unnoted {sql : String} {m : Msg} (h : zonePremise ∉ environmentNotes sql m) (z : Msg) :
    inZone z m = m ∧ (∀ l ∈ literals m, literalDepends sql l = false) ∧ structDepends sql m = false := by
  obtain ⟨h1, h2, h3, h4⟩ := unnoted h
  refine ⟨mapUnless_same (fun _ => exprIn_same) m ?_, h4⟩
  unfold codeDepends
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- 題名: タイムゾーンを書き入れた関数の呼び出しでは、それか、それでの 1950-01-01 の始まりが最後の引数になり、ほかの引数は変わらない

変数:
* `z` — 書き入れるタイムゾーンの式
* `c` — 関数の呼び出し -/
theorem callIn_last (z c : Msg) : callIn z c = c ∨ ∃ x, (x = z ∨ x = originIn z) ∧ (callIn z c).get? "argument_list" = some (((c.get? "argument_list").getD []) ++ [.msg x]) := by
  unfold callIn
  split
  · rename_i t fs n _ _
    dsimp only
    split
    · right
      refine ⟨if n = bucketName then originIn z else z, by split <;> simp, ?_⟩
      generalize (if n = bucketName then originIn z else z) = x
      cases Msg.get? _ "parent" <;> cases Msg.get? _ "error_mode" <;> cases Msg.get? _ "function" <;> (repeat' split) <;>
        simp_all [Msg.get?, Msg.fields, List.lookup_cons]
    · exact .inl rfl
  · exact .inl rfl

/-- 意味: 答えから、`notNow` の部分を除いたもの。 -/
def nowOnly (m : Msg) : Msg := (swap (fun _ => false) (fun _ x => if notNow x then some (.mk x.type []) else none) m 0).1

/-- A constant is computed when the statement is analysed, so one in the default value of a column carries the zone of the analysis wherever it is used.

意味: 答えから、設定（OPTIONS）の値だけを除いたもの。列の既定の値は残る。 -/
def withoutOptions (m : Msg) : Msg := (swap (fun _ => false) (fun _ x => if x.type == "googlesql.ResolvedOptionProto" then some (.mk x.type []) else none) m 0).1

/-- 意味: 組み込みの関数の呼び出しであること。 -/
def isBuiltIn (c : Msg) : Bool := (calledName c).all fun x => "GoogleSQL:".toList.isPrefixOf x.1.toList

/-- 意味: `inZone` の後にも、既定のタイムゾーンによりうるまま残った、組み込みの関数の呼び出しか型の変換があること。契約のある関数の結果は、契約が述べる。書式から DATE や DATETIME を作る変換は、
今の日付を取りうるので、値を決めていない。 -/
def leftOpen (m : Msg) : Bool :=
  (callsOf (nowOnly m)).any (fun c => isBuiltIn c && callDepends c) || (castsOf (nowOnly m)).any (fun c => (oneMsg c "time_zone").isNone && castStamped c)

/-- 題名: `SET @@time_zone` の後の文として受け入れた答えでは、組み込みの関数の呼び出しにも型の変換にも、既定のタイムゾーンによりうるものが無い

変数:
* `m` — タイムゾーンを書き入れた答え
* `c` — その中の、どの深さかにある、呼び出しか型の変換 -/
theorem leftOpen_none {m : Msg} (h : leftOpen m = false) :
    (∀ c ∈ callsOf (nowOnly m), isBuiltIn c = true → callDepends c = false) ∧
      ∀ c ∈ castsOf (nowOnly m), castStamped c = true → (oneMsg c "time_zone").isSome = true := by
  unfold leftOpen at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, not_and, Bool.not_eq_true] at h
  refine ⟨h.1, fun c hc ht => ?_⟩
  cases hz : oneMsg c "time_zone" with
  | some _ => rfl
  | none => rw [h.2 c hc (by rw [hz]; rfl)] at ht; cases ht

/-! ## The zone as a part of what a statement sees -/

/-- 意味: スクリプトが `SET @@time_zone` で決めた、既定のタイムゾーン。

* `named` — 名前が文に書かれている
* `held` — 計算した値か、確かでない名前か、条件によって変わるもの。値は、変数 `zoneVariable` のテーブルが持つ -/
inductive ZoneSet where
  | named (z : String)
  | held
  deriving DecidableEq, Repr

/-- The variable that holds the zone. No variable of a script has such a name.

意味: タイムゾーンの値を持つ変数の名前。 -/
def zoneVariable : String := "@@time_zone"

/-- 意味: タイムゾーンを表す式。 -/
def ZoneSet.msg : ZoneSet → Msg
  | .named z => textMsg z
  | .held => exprMsg "resolved_constant_node" (.mk "googlesql.ResolvedConstantProto"
      [("parent", [.msg (typedMsg (simpleMsg "STRING"))]), ("constant", [.msg (.mk "googlesql.ConstantRefProto" [("name", [.str zoneVariable])])])])

/-- 意味: 文が、関数を作る文（CREATE FUNCTION）であること。本体は、呼び出しのときのタイムゾーンで計算される。 -/
def makesFunction (m : Msg) : Bool := tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedCreateFunctionStmtProto") m != 0

end Flowtract.GoogleSql.Tree
