import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Script.Control

/-!
# Flowtract.GoogleSql.Tree.Script.Items — the statements of a script, one by one

The analyzer resolves one statement at a time and knows no script variable. It also parses a whole script
(`Analyzer.scriptRequest`); the answer is the syntax tree, with the place of every node in the text, in bytes. `Script.items`
cuts the text at these places. The text of a statement goes to the analyzer as it is written; for DECLARE and SET a SELECT is
written that computes the value.

* `DECLARE x T DEFAULT e` and `SET x = e` become `SELECT CAST(e AS T)`. The documents say that the value is coerced to the type of
  the variable. CAST converts more than coercion does; a script in which only CAST would convert is not valid in BigQuery, and
  that it is valid is a premise outside Flowtract. Where both convert, they give the same value.
* A length, a precision or a scale in T limits every value that is assigned: a value that is too long or too large is an error, and decimals are
  rounded. CAST to T does the same. BigQuery takes no such type in a CAST, but the analyzer does, and this SELECT is made for the
  analyzer. `SET (a, b) = e` is computed without a CAST and is refused for such a variable.
* `DECLARE x T` gives NULL; the SELECT is asked for the type only.
* `DECLARE x, y T DEFAULT e` computes `e` once for every variable. The documents do not say how often it is computed; for an
  expression with an open value (RAND) this permits also different values, which is the safe side.
* **IF, CASE, RAISE and blocks with a handler** become a list of statements by `Control.Flow.flat`, whose outcomes are proved to be those of the script
  (`Control.flat_ok`). A condition is written as `ASSERT (c) IS NOT TRUE` before a branch that ends with RAISE, and otherwise as two variables,
  `flowtract_if_<n>` for THEN and `flowtract_if_<n+1>` for ELSE. Under such a variable g, `SET x = e` becomes `SELECT IF(g, CAST(e AS T), x)`, the
  value of a DECLARE and the `x` of `CASE x` become NULL where g is FALSE (nothing that is run there reads them), and
  `DELETE … WHERE p` gets `WHERE IF(g, (p), FALSE)`; every other statement is refused there, because errors of a query do not stay away behind an IF inside the SQL. A
  column named like such a variable would hide it in a DELETE; `Script.Item.read` refuses that (`hidesFlag`). The message of RAISE is not computed: the script
  fails with it or without it.
* `CASE x WHEN v THEN …` computes `x` once, into the variable `flowtract_case_<n>`, and then `v`, in the order of the clauses, as long as none was equal.
* **A part that never belongs to a successful run is not read** (a branch or a handler that ends with RAISE): the text is an item without effect, and `skippedNote` says so.
* RETURN is accepted where nothing stands behind it that it would skip; there it does nothing.
* `BEGIN … END` without a handler is the same as its statements. The variables of a block end with it (`Shape.close`), so that a later
  block can declare the name again. A second declaration in the same block or in one inside it is refused, as in BigQuery, so that no
  name ever stands for two variables at one place. That no expression reads a variable behind the END of its block is not checked: such a
  script is not valid.

**What is proved and what is trusted.** The statements and conditions occur in the script in their order, and nothing but white space, comments,
`;` and the words BEGIN, END, IF, THEN, ELSE, CASE, EXCEPTION, WHEN, ERROR stands before, between and behind them (`items_cover`). A lost word of these
would not be noticed there: the structure they write is taken from the syntax tree. That the places in the answer
are the ends of the statements, that the kind of a node and the structure are right, that BigQuery divides the text in the same way, and that
the queries written above mean the statement they stand for is trusted.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-! ## The syntax tree -/

/-- 意味: 構文木の節の、文字列の中での場所（バイト）。親の節に書かれている。`fuel` は、たどる親の数。 -/
def spanOf : (fuel : Nat) → Msg → V (Nat × Nat)
  | 0, m => refuse (.inconsistent m.type "no place in the text")
  | n + 1, m =>
    match oneMsg m "parse_location_range", oneMsg m "parent" with
    | some r, _ =>
      match r.get? "start", r.get? "end" with
      | some [.int a], some [.int b] =>
        if 0 ≤ a ∧ a ≤ b then .ok (a.toNat, b.toNat) else refuse (.inconsistent m.type "a place with its end before its start")
      | _, _ => refuse (.inconsistent m.type "no place in the text")
    | none, some p => spanOf n p
    | none, none => refuse (.inconsistent m.type "no place in the text")

/-- The place of the only node in a choice of node kinds, which may be nested. -/
def spanIn : (fuel : Nat) → Msg → V (Nat × Nat)
  | 0, m => refuse (.inconsistent m.type "no node")
  | n + 1, .mk t fs =>
    match fs with
    | [(f, [.msg x])] => if f = "parent" then spanOf 16 (.mk t fs) else spanIn n x
    | _ => spanOf 16 (.mk t fs)

/-- 意味: 文の種類。`declare` の `type` は書かれた型の場所、`value` は DEFAULT の式の場所。`fields` は `SET (a, b) = e`。

* `remove` — WHERE のある DELETE。`condition` は、条件の式の場所
* `other` — 読まない種類の文。`arm` は、構文木での種類
* `leave` — 後ろに何も無い RETURN。何もしない
* `subject` — `CASE x` の `x`。`value` は、式の場所
* `test` — IF、ELSEIF、WHEN の条件。`subject` は、`CASE x` の `x` の場所の始まり。`x` が無ければ「なし」
* `close` — ブロックの終わり。`names` は、そこで終わる変数
* `region` — 文の並びの全体 -/
inductive Shape where
  | statement (ddl : Bool)
  | remove (condition : Nat × Nat)
  | declare (names : List String) (type value : Option (Nat × Nat))
  | set (name : String) (value : Nat × Nat)
  | fields (names : List String) (value : Nat × Nat)
  | other (arm : String)
  | leave
  | subject (value : Nat × Nat)
  | test (subject : Option Nat) (value : Nat × Nat)
  | close (names : List String)
  | region

/-- 意味: 構文木から取り出した部分 1 つ。`span` は、文の全体の場所。条件では、IF、ELSEIF、WHEN の語から条件の式の終わりまで。 -/
structure Part where
  shape : Shape
  span : Nat × Nat

/-- 意味: 文 1 つだけのスクリプト。 -/
def onePart (s : Shape) (span : Nat × Nat) : Control.Flow Part := .stmt ⟨s, span⟩ .done

/-- 意味: 文の並び `p` が、外側の分岐でない所で宣言する変数の名前。 -/
def declaredBy : Control.Flow Part → List String
  | .done => []
  | .stmt p r => (match p.shape with
    | .declare names _ _ => names
    | _ => []) ++ declaredBy r
  | .raise _ r => declaredBy r
  | .ifs _ _ _ _ _ r => declaredBy r
  | .guarded _ _ _ r => declaredBy r

/-- 意味: 1 つのブロックの文の並びの後に、そこで宣言した変数の終わりを加えたもの。 -/
def blockEnd (p : Control.Flow Part) : Control.Flow Part := p.append (onePart (.close (declaredBy p)) (0, 0))

/-- The kinds of statements that are given to the analyzer. -/
def plainStatements : List String :=
  ["ast_query_statement_node", "ast_ddl_statement_node", "ast_assert_statement_node", "ast_delete_statement_node", "ast_insert_statement_node",
    "ast_update_statement_node", "ast_truncate_statement_node", "ast_merge_statement_node", "ast_grant_statement_node", "ast_revoke_statement_node"]

def identifier (m : Msg) : V String :=
  match m.get? "id_string" with
  | some [.str s] => .ok s
  | _ => refuse (.inconsistent m.type "a name without its text")

def identifiers (m : Option Msg) : V (List String) :=
  match m.bind (·.get? "identifier_list") with
  | some vs => mapV (fun | .msg x => identifier x | _ => refuse (.inconsistent "ASTIdentifierListProto" "a name that is no message")) vs
  | none => refuse (.inconsistent "ASTIdentifierListProto" "no names")

def spanIf (m : Option Msg) : V (Option (Nat × Nat)) :=
  match m with
  | some x => (spanIn 8 x).map some
  | none => .ok none

/-- 意味: 節 `m` の項目 `field` にある、文の並び。項目が無ければ、答えの不整合として断る。 -/
def bodyOf (m : Msg) (field : String) : V (List Val) :=
  match oneMsg m field with
  | some l => .ok ((l.get? "statement_list").getD [])
  | none => refuse (.inconsistent m.type "no statements")

/-- 意味: 文の並びを、`read` で 1 つずつ読んで、つないだもの。`read` には、その文の後に何も実行されないかどうかも渡す。`last` は、並びの後に何も
実行されないこと。 -/
def listFlow (read : Bool → Msg → V (Control.Flow Part)) (last : Bool) : List Val → V (Control.Flow Part)
  | [] => .ok .done
  | .msg z :: vs => (both (read (last && vs.isEmpty) z) (listFlow read last vs)).map fun x => x.1.append x.2
  | _ :: _ => refuse (.inconsistent "ASTStatementListProto" "a statement that is no message")

/-- The place of a list of statements, from the first to the last. An empty list has none; its place is never used, because an empty list does not fail.

意味: 文の並びの、最初の文の始まりから最後の文の終わりまで。 -/
def regionOf (vs : List Val) : V Part :=
  match vs.head?, vs.getLast? with
  | some (.msg a), some (.msg b) => do .ok ⟨.region, ((← spanIn 8 a).1, (← spanIn 8 b).2)⟩
  | _, _ => .ok ⟨.region, (0, 0)⟩

/-- 意味: 条件 1 つと、それが成り立つときに実行する文。`place` は、IF、ELSEIF、WHEN の語から始まる節。 -/
structure Branch where
  place : Msg
  condition : Msg
  body : List Val

def clauseOf (body : String) : Val → V Branch
  | .msg m =>
    match oneMsg m "condition" with
    | some c => (bodyOf m body).map fun b => (⟨m, c, b⟩ : Branch)
    | none => refuse (.inconsistent m.type "no condition")
  | _ => refuse (.inconsistent "ASTScriptStatementProto" "a clause that is no message")

/-- 意味: 条件を順に調べ、最初に成り立ったものの文を実行するスクリプト。どれも成り立たなければ `els` を実行する。2 つ目の結果は、その全体の場所。 -/
def ladder (read : Bool → Msg → V (Control.Flow Part)) (last : Bool) (subject : Option Nat) (els : List Val) : List Branch → V (Control.Flow Part × Part)
  | [] => both (listFlow read last els) (regionOf els)
  | c :: cs => do
    let start ← spanOf 16 c.place
    let value ← spanIn 8 c.condition
    let y ← regionOf c.body
    let x ← both (listFlow read last c.body) (ladder read last subject els cs)
    .ok (.ifs ⟨.test subject value, (start.1, value.2)⟩ y x.2.2 x.1 x.2.1 .done,
      ⟨.region, (start.1, max value.2 (max y.span.2 x.2.2.span.2))⟩)

/-- 意味: 節 `m` の項目 `list` の中の、項目 `clauses` の並び。項目が無ければ、空。 -/
def clausesIn (m : Msg) (list clauses : String) : List Val := ((oneMsg m list).bind (·.get? clauses)).getD []

/-- 意味: 構文木の文 1 つを、分岐とハンドラーのあるスクリプトにする。繰り返しは断る。ほかの扱わない種類の文は `Shape.other` にし、実行される所に
あれば `Cut.allowed` が断る。`fuel` は入れ子の深さ。`last` は、この文の後に何も実行されないこと。RETURN は、そのときだけ受け付ける。 -/
def statementFlow : (fuel : Nat) → (last : Bool) → Msg → V (Control.Flow Part)
  | 0, _, m => refuse (.inconsistent m.type "blocks nested too deeply")
  | n + 1, last, m => armOf "AnyASTStatementProto" m >>= fun (a, x) =>
    if a = "ast_script_statement_node" then armOf "AnyASTScriptStatementProto" x >>= fun (b, y) =>
      if b = "ast_begin_end_block_node" then do
        let body ← listFlow (statementFlow n) last (← bodyOf y "statement_list_node")
        match oneMsg y "handler_list" with
        | none => .ok (blockEnd body)
        | some l =>
          match l.get? "exception_handler_list" with
          | some [.msg h] => do
            let vs ← bodyOf h "statement_list"
            .ok (.guarded (blockEnd body) (← regionOf vs) (← listFlow (statementFlow n) false vs) .done)
          | _ => refuse (.inconsistent l.type "not exactly one handler")
      else if b = "ast_if_statement_node" then do
        let first ← clauseOf "then_list" (.msg y)
        let more ← mapV (clauseOf "body") (clausesIn y "elseif_clauses" "elseif_clauses")
        .ok (← ladder (statementFlow n) last none (clausesIn y "else_list" "statement_list") (first :: more)).1
      else if b = "ast_case_statement_node" then do
        let cs ← mapV (clauseOf "body") (clausesIn y "when_then_clauses" "when_then_clauses")
        match oneMsg y "expression" with
        | none => .ok (← ladder (statementFlow n) last none (clausesIn y "else_list" "statement_list") cs).1
        | some e => do
          let v ← spanIn 8 e
          .ok (.stmt ⟨.subject v, ((← spanOf 16 y).1, v.2)⟩ (← ladder (statementFlow n) last (some v.1) (clausesIn y "else_list" "statement_list") cs).1)
      else if b = "ast_raise_statement_node" then do .ok (.raise ⟨.region, ← spanOf 16 y⟩ .done)
      else if b = "ast_return_statement_node" then
        if last then do .ok (onePart .leave (← spanOf 16 y))
        else refuse (.value "script" "RETURN" "a RETURN with statements behind it that it would skip" "RETURN as the last statement that is run")
      else if b = "ast_variable_declaration_node" then do
        let names ← identifiers (oneMsg y "variable_list")
        .ok (onePart (.declare names (← spanIf (oneMsg y "type")) (← spanIf (oneMsg y "default_value"))) (← spanOf 16 y))
      else if b = "ast_single_assignment_node" then
        match oneMsg y "variable", oneMsg y "expression" with
        | some v, some e => do .ok (onePart (.set (← identifier v) (← spanIn 8 e)) (← spanOf 16 y))
        | _, _ => refuse (.inconsistent y.type "no variable or no expression")
      else if b = "ast_assignment_from_struct_node" then
        match oneMsg y "struct_expression" with
        | some e => do .ok (onePart (.fields (← identifiers (oneMsg y "variables")) (← spanIn 8 e)) (← spanOf 16 y))
        | none => refuse (.inconsistent y.type "no expression")
      else refuse (.node "AnyASTScriptStatementProto" b)
    else do
      let p ← spanIn 8 x
      match a, oneMsg x "where" with
      | "ast_delete_statement_node", some w => .ok (onePart (.remove (← spanIn 8 w)) p)
      | _, _ => .ok (onePart (if plainStatements.contains a then .statement (a == "ast_ddl_statement_node") else .other a) p)

/-- 意味: スクリプトの構文木（`ft_parse_script` の答え）の表すスクリプト。 -/
def scriptFlow (m : Msg) : V (Control.Flow Part) :=
  match (oneMsg m "parsed_script").bind (oneMsg · "statement_list_node") with
  | some l => listFlow (statementFlow 64) true ((l.get? "statement_list").getD [])
  | none => refuse (.inconsistent m.type "no script")

/-! ## The pieces to cut -/

/-- 意味: 切り出す文字列でどんな文を作るか。

* `plain` — 書かれた文
* `ask` — 条件が TRUE かどうかが `want` と違えば失敗する ASSERT
* `flag` — 条件が TRUE かどうかを、変数 `openName k` に入れる
* `otherwise` — その否定を、変数 `openName (k + 1)` に入れる
* `raise` — いつも失敗する ASSERT
* `skip` — 何もしない -/
inductive Duty where
  | plain (s : Shape)
  | ask (subject : Option Nat) (value : Nat × Nat) (want : Bool)
  | flag (subject : Option Nat) (value : Nat × Nat) (k : Nat)
  | otherwise (k : Nat)
  | raise
  | skip

/-- 意味: 切り出すもの 1 つ。`gate` は、`Control.Op` と同じ。`span` が「なし」なら、対応する文字列は無い。 -/
structure Cut where
  gate : Option Nat
  duty : Duty
  span : Option (Nat × Nat)

/-- 意味: 並びの文 1 つのために切り出すもの。 -/
def cutsOf : Control.Op Part → V (List Cut)
  | .run g p => .ok [⟨g, .plain p.shape, some p.span⟩]
  | .raise g p => .ok [⟨g, .raise, some p.span⟩]
  | .skip p => .ok [⟨none, .skip, some p.span⟩]
  | .ask g p want =>
    match p.shape with
    | .test x v => .ok [⟨g, .ask x v want, some p.span⟩]
    | _ => refuse (.inconsistent "script" "a condition that is none")
  | .flag g k p =>
    match p.shape with
    | .test x v => .ok [⟨g, .flag x v k, some p.span⟩, ⟨g, .otherwise k, none⟩]
    | _ => refuse (.inconsistent "script" "a condition that is none")

/-- 意味: 扱わない種類の文と、条件によって実行されたりされなかったりする所では扱えない文を断る。 -/
def Cut.allowed (c : Cut) : V Unit :=
  let needsChoice (what : String) : V Unit :=
    refuse (.value "script" "IF or CASE" (what ++ " that is run on some paths only") "DECLARE, SET of one variable, DELETE with WHERE, RAISE, IF and CASE; or a branch that ends with RAISE")
  match c.duty, c.gate with
  | .plain (.other arm), _ => refuse (.node "AnyASTStatementProto" arm)
  | .plain (.statement true), some _ => needsChoice "CREATE, DROP or ALTER"
  | .plain (.statement false), some _ => needsChoice "a statement of another kind"
  | .plain (.fields ..), some _ => needsChoice "SET of several variables"
  | _, _ => .ok ()

/-! ## Cutting the text -/

/-- 意味: 文字の並びを、先頭の `n` バイトと残りに分ける。文字の途中なら「なし」。 -/
def takeBytes : Nat → List Char → Option (List Char × List Char)
  | 0, cs => some ([], cs)
  | _ + 1, [] => none
  | n + 1, c :: cs => if c.utf8Size ≤ n + 1 then (takeBytes (n + 1 - c.utf8Size) cs).map fun x => (c :: x.1, x.2) else none

theorem takeBytes_append : ∀ {cs : List Char} {n : Nat} {x : List Char × List Char}, takeBytes n cs = some x → cs = x.1 ++ x.2
  | cs, 0, x, h => by simp only [takeBytes, Option.some.injEq] at h; subst h; rfl
  | [], n + 1, x, h => by simp [takeBytes] at h
  | c :: cs, n + 1, x, h => by
    simp only [takeBytes] at h
    split at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [← takeBytes_append hy]
    · cases h

/-- Where a text between two statements is read. -/
inductive GapMode where
  | code | line | block

/-- 意味: 文字の並びから注釈を除いたもの。注釈の場所には空白を置く。 -/
def withoutComments : GapMode → List Char → List Char
  | _, [] => []
  | .line, c :: r => if c == '\n' || c == '\r' then ' ' :: withoutComments .code r else withoutComments .line r
  | .block, '*' :: '/' :: r => ' ' :: withoutComments .code r
  | .block, _ :: r => withoutComments .block r
  | .code, '-' :: '-' :: r => withoutComments .line r
  | .code, '#' :: r => withoutComments .line r
  | .code, '/' :: '*' :: r => withoutComments .block r
  | .code, c :: r => c :: withoutComments .code r

/-- 意味: スクリプトの構造を書く語のうち、どの文にも条件にも含まれないもの。 -/
def structureWords : List String := ["BEGIN", "END", "IF", "THEN", "ELSE", "CASE", "EXCEPTION", "WHEN", "ERROR"]

/-- 意味: 文の間に書いてあってよい文字列であること。空白、注釈、`;` と、構造を書く語（`structureWords`）だけから成る。 -/
def silent (cs : List Char) : Bool :=
  ((withoutComments .code cs).splitOnP fun c => c.isWhitespace || c == ';').all fun w =>
    w == [] || structureWords.contains (String.ofList (w.map Char.toUpper))

/-- 意味: スクリプトの文 1 つの種類。`statement` の `ddl` は、テーブルを作るか消す文かどうか。`declare` の `value` は、DEFAULT があるかどうか。`passed` は、
何もしない文。`unread` は、成功する実行では実行されないので、読まずに飛ばした部分であること。 -/
inductive ItemKind where
  | statement (ddl : Bool)
  | declare (names : List String) (value : Bool)
  | set (name : String)
  | fields (names : List String)
  | passed (unread : Bool)
  deriving DecidableEq, Repr

/-- **One statement of a script.**

意味: スクリプトの文か条件 1 つ。`whole` は、書かれたままの文。`sql` は、解析器に渡す文字列。DECLARE と SET では、値を計算する SELECT。条件では、
変数に値を入れる SELECT か、ASSERT。`guarded` は、`sql` の式の一部を、変数の値によって計算したりしなかったりすること。 -/
structure Script.Item where
  kind : ItemKind
  whole : String
  sql : String
  guarded : Bool
  deriving DecidableEq, Repr

/-- 意味: 文の後に、見えるテーブルか変数が変わりうること。変わらない文が続く間は、同じ `Scope` で、まとめて解析を求めてよい。 -/
def Script.Item.changesScope (it : Script.Item) : Bool :=
  match it.kind with
  | .statement ddl => ddl
  | .declare .. => true
  | .set _ | .fields _ | .passed _ => false

/-- 意味: 変数の名前は、大文字と小文字を区別しない。 -/
def variableKey (n : String) : String := n.map Char.toLower

/-- The variables that exist at a place, with the type as it is written. -/
abbrev Declared := List (String × Option String)

/-- 意味: 書かれた型 `t` の変数に入れる、式 `e` の値を計算する文字列。型が書かれていなければ、式のまま。 -/
def valueText (t : Option String) (e : String) : String :=
  match t with
  | some t => "CAST(" ++ e ++ " AS " ++ t ++ ")"
  | none => "(" ++ e ++ ")"

/-- 意味: 書かれた型に、長さか桁数の制限があること。 -/
def limitedType (t : String) : Bool := t.toList.contains '('

/-- The text at a place, or a refusal. -/
def spanText (sql : String) (p : Nat × Nat) : V String :=
  match textAt sql p with
  | some s => .ok s
  | none => refuse (.inconsistent "script" "a place that is not in the text")

/-- 意味: 条件が成り立ったかどうかを持つ変数の名前。`k` は、`Control.Op.flag` の番号。 -/
def openName (k : Nat) : String := "flowtract_if_" ++ toString k

/-- 意味: `CASE x` の `x` の値を持つ変数の名前。`n` は、`x` の始まりのバイト。 -/
def caseName (n : Nat) : String := "flowtract_case_" ++ toString n

/-- 意味: フラグ `gate` が立っているときだけ `x` を計算し、立っていなければ `y` になる式の文字列。 -/
def whenOpen (gate : Option Nat) (x y : String) : String :=
  match gate with
  | none => x
  | some k => "IF(" ++ openName k ++ ", " ++ x ++ ", " ++ y ++ ")"

/-- 意味: 場所 `v` の条件の文字列。`subject` があれば、その変数の値と `v` の式を `=` で比べる。 -/
def conditionText (sql : String) (subject : Option Nat) (v : Nat × Nat) : V String :=
  (spanText sql v).map fun e => match subject with
    | none => "(" ++ e ++ ")"
    | some n => "(" ++ caseName n ++ " = (" ++ e ++ "))"

/-- 意味: Flowtract が作る変数 `name` を加えた、宣言された変数。スクリプトが同じ名前を使っていれば断る。 -/
def Declared.withOwn (known : Declared) (name : String) (type : Option String) : V Declared :=
  if (known.lookup (variableKey name)).isSome then refuse (.value "script" "DECLARE" ("the variable " ++ name) "another name; Flowtract uses this one for a condition")
  else .ok ((variableKey name, type) :: known)

/-- 意味: 書かれた文 1 つの種類と、解析器に渡す文字列と、宣言された変数。`gate` は、文を実行するかどうかを決めるフラグ。フラグがあるときに書けない種類の文は、
`Cut.allowed` が先に断る。 -/
def itemOf (sql whole : String) (known : Declared) (gate : Option Nat) (span : Nat × Nat) : Shape → V (ItemKind × String × Declared)
  | .statement ddl => .ok (.statement ddl, whole, known)
  | .remove p =>
    match gate with
    | none => .ok (.statement false, whole, known)
    | some _ => do
      .ok (.statement false, (← spanText sql (span.1, p.1)) ++ whenOpen gate ("(" ++ (← spanText sql p) ++ ")") "FALSE" ++ (← spanText sql (p.2, span.2)), known)
  | .leave | .close _ => .ok (.passed false, "SELECT 1", known)
  | .region => .ok (.passed true, "SELECT 1", known)
  | .subject v => do
    .ok (.declare [caseName v.1] true, "SELECT " ++ whenOpen gate ("(" ++ (← spanText sql v) ++ ")") "NULL", ← known.withOwn (caseName v.1) none)
  | .other arm => refuse (.node "AnyASTStatementProto" arm)
  | .test .. => refuse (.inconsistent "script" "a condition without a use")
  | .declare names type value =>
    let keys := names.map variableKey
    if keys.any (fun k => (known.lookup k).isSome) || !decide keys.Nodup then
      refuse (.value "script" "DECLARE" ("a second variable with the name of an earlier one: " ++ ", ".intercalate names) "one variable of a name")
    else match type, value with
      | none, none => refuse (.inconsistent "ASTVariableDeclarationProto" "neither a type nor a value")
      | some t, v => do
        let t ← spanText sql t
        let e ← match v with
          | some v => spanText sql v
          | none => .ok "NULL"
        .ok (.declare names v.isSome, "SELECT " ++ ", ".intercalate (names.map fun _ => whenOpen gate (valueText (some t) e) "NULL"), keys.map (·, some t) ++ known)
      | none, some v => do
        let e ← spanText sql v
        .ok (.declare names true, "SELECT " ++ ", ".intercalate (names.map fun _ => whenOpen gate (valueText none e) "NULL"), keys.map (·, none) ++ known)
  | .set name v =>
    match known.lookup (variableKey name) with
    | none => refuse (.value "script" "SET" name "a variable that the script declares")
    | some t => do .ok (.set name, "SELECT " ++ whenOpen gate (valueText t (← spanText sql v)) ("`" ++ name ++ "`"), known)
  | .fields names v =>
    match names.find? fun n => (known.lookup (variableKey n)).isNone with
    | some n => refuse (.value "script" "SET" n "a variable that the script declares")
    | none =>
      match names.find? fun n => (known.lookup (variableKey n)).any fun t => t.any limitedType with
      | some n => refuse (.value "script" "SET" ("several variables at once, one of them " ++ n ++ ", whose type has a length or a precision") "SET of this variable alone")
      | none => do .ok (.fields names, "SELECT " ++ valueText none (← spanText sql v), known)

/-- 意味: 切り出すもの 1 つの種類と、解析器に渡す文字列と、その後に宣言されている変数。 -/
def Cut.item (sql whole : String) (known : Declared) (span : Nat × Nat) (c : Cut) : V (ItemKind × String × Declared) :=
  c.allowed >>= fun _ =>
    match c.duty with
    | .plain s => itemOf sql whole known c.gate span s
    | .skip => .ok (.passed true, "SELECT 1", known)
    | .raise => .ok (.statement false, "ASSERT " ++ (match c.gate with
      | none => "FALSE"
      | some g => "NOT " ++ openName g), known)
    | .ask x v want => do
      .ok (.statement false, "ASSERT " ++ whenOpen c.gate ((← conditionText sql x v) ++ if want then " IS TRUE" else " IS NOT TRUE") "TRUE", known)
    | .flag x v k => do
      .ok (.declare [openName k] true, "SELECT " ++ whenOpen c.gate (← conditionText sql x v) "FALSE" ++ " IS TRUE", ← known.withOwn (openName k) (some "BOOL"))
    | .otherwise k => do
      .ok (.declare [openName (k + 1)] true, "SELECT " ++ (match c.gate with
        | none => ""
        | some g => openName g ++ " AND ") ++ "NOT " ++ openName k, ← known.withOwn (openName (k + 1)) (some "BOOL"))

/-- 意味: 条件と、`CASE x` の `x` であること。 -/
def Duty.isCondition : Duty → Bool
  | .ask .. | .flag .. | .plain (.subject _) => true
  | _ => false

/-- The parser leaves the brackets around an expression out of its place (`googlesql.tm`, `parenthesized_expression_not_a_query`). Those
behind a condition belong to it.

意味: 条件の後ろの、空白と閉じ括弧と、残り。条件でなければ、残りだけ。 -/
def closing (d : Duty) (cs : List Char) : List Char × List Char :=
  if d.isCondition then (cs.takeWhile fun c => c.isWhitespace || c == ')', cs.dropWhile fun c => c.isWhitespace || c == ')') else ([], cs)

theorem closing_append (d : Duty) (cs : List Char) : (closing d cs).1 ++ (closing d cs).2 = cs := by
  unfold closing
  split
  · exact List.takeWhile_append_dropWhile
  · rfl

/-- 意味: ブロックの終わりなら、そこで終わる変数。 -/
def Cut.closes (c : Cut) : Option (List String) :=
  match c.duty with
  | .plain (.close names) => some names
  | _ => none

/-- 意味: 文字の並び `cs`（`pos` バイト目から後ろ）から、文と条件を順に切り出す。ブロックの終わりでは、何も切り出さず、変数の名前を除く。 -/
def cutItems (sql : String) : Declared → Nat → List Char → List Cut → V (List Script.Item)
  | _, _, cs, [] =>
    if silent cs then .ok [] else refuse (.inconsistent "script" "text behind the last statement")
  | known, pos, cs, c :: rest =>
    match c.closes with
    | some names => cutItems sql (known.filter fun k => !names.any fun n => variableKey n == k.1) pos cs rest
    | none =>
      let span := c.span.getD (pos, pos)
      if span.1 < pos then refuse (.inconsistent "script" "statements out of order")
      else match takeBytes (span.1 - pos) cs with
        | none => refuse (.inconsistent "script" "a place that is not in the text")
        | some (gap, cs) =>
          if !silent gap then refuse (.value "script" "text between two statements" (String.ofList gap) "white space, comments and the words of IF, CASE and blocks")
          else match takeBytes (span.2 - span.1) cs with
            | none => refuse (.inconsistent "script" "a place that is not in the text")
            | some (whole, cs) => do
              let x := closing c.duty cs
              let y ← c.item sql (String.ofList whole) known span
              let its ← cutItems sql y.2.2 (span.2 + x.1.length) x.2 rest
              .ok (⟨y.1, String.ofList (whole ++ x.1), y.2.1, c.gate.isSome⟩ :: its)

/-- **The statements of a script.** `m` is the answer to `Analyzer.scriptRequest` for the text `sql`. The refusals of all statements are collected before
the text is cut.

意味: スクリプトの文字列 `sql` と、その構文木 `m` から作る、文の並び。扱わない文があれば、理由をつけて断る。 -/
def Script.items (sql : String) (m : Msg) : V (List Script.Item) := do
  let p ← scriptFlow m
  let x ← p.flat none 0
  let cs ← mapV cutsOf x.1
  let _ ← mapV Cut.allowed cs.flatten
  cutItems sql [] 0 sql.toList cs.flatten

/-! ## No text is skipped -/

/-- 意味: 文字の並びが、文と条件 `its` を順に含み、その前後と間に、空白、注釈、`;` と、構造を書く語（`structureWords`）しか無いこと。 -/
inductive Covers : List Char → List Script.Item → Prop
  | nil {cs} : silent cs = true → Covers cs []
  | cons {gap cs it its} : silent gap = true → Covers cs its → Covers (gap ++ it.whole.toList ++ cs) (it :: its)

theorem cutItems_cover {sql : String} : ∀ {ps : List Cut} {known : Declared} {pos : Nat} {cs : List Char} {its : List Script.Item},
    cutItems sql known pos cs ps = .ok its → Covers cs its
  | [], known, pos, cs, its, h => by
    simp only [cutItems] at h
    split at h
    · cases h; exact .nil ‹_›
    · cases h
  | c :: ps, known, pos, cs, its, h => by
    simp only [cutItems] at h
    split at h
    · exact cutItems_cover h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i gap cs1 h1
          split at h
          · cases h
          · rename_i hg
            split at h
            · cases h
            · rename_i whole cs2 h2
              obtain ⟨y, _, h⟩ := bind_ok.1 h
              obtain ⟨rest, h3, h⟩ := bind_ok.1 h
              cases h
              have e1 := takeBytes_append h1
              have e2 := takeBytes_append h2
              simp only at e1 e2
              have e : cs = gap ++ (whole ++ (closing c.duty cs2).1) ++ (closing c.duty cs2).2 := by
                rw [e1, e2, List.append_assoc, List.append_assoc, closing_append]
              have := Covers.cons (it := ⟨y.1, String.ofList (whole ++ (closing c.duty cs2).1), y.2.1, c.gate.isSome⟩) (gap := gap)
                (by simpa using hg) (cutItems_cover h3)
              rw [e]
              simpa using this

/-- 題名: スクリプトから取り出した文と条件は、スクリプトの文字列を順に覆う。その外にあるのは、空白、注釈、`;` と、BEGIN、END、IF、THEN、ELSE、CASE、EXCEPTION、WHEN、ERROR の語だけである

変数:
* `sql` — スクリプトの文字列
* `m` — その構文木
* `its` — 取り出した文と条件 -/
theorem items_cover {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items sql m = .ok its) : Covers sql.toList its := by
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  exact cutItems_cover h

/-- Said once for every node with a part of a script that is not read. -/
def skippedNote : String :=
  "A part of a script that runs only in a run that ends with an error (a branch that ends with RAISE, or the handler of a block) was not read: it changes nothing in a run that succeeds. What a failed run leaves in the tables is outside the model."

end Flowtract.GoogleSql.Tree
