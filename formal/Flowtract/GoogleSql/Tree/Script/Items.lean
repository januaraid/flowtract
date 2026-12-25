import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Tree.Constant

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
* `BEGIN … END` without a handler is the same as its statements. The variables of a block end with it (`Part.ends`), so that a later
  block can declare the name again. A second declaration in the same block or in one inside it is refused, as in BigQuery, so that no
  name ever stands for two variables at one place. That no expression reads a variable behind the END of its block is not checked: such a
  script is not valid.

**What is proved and what is trusted.** The statements occur in the script in their order, and nothing but white space, comments,
`;`, BEGIN and END stands before, between and behind them (`items_cover`): no text is skipped. That the places in the answer
are the ends of the statements, that the kind of a node is right, and that BigQuery divides the text in the same way is trusted.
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

/-- 意味: 文の種類。`declare` の `type` は書かれた型の場所、`value` は DEFAULT の式の場所。`fields` は `SET (a, b) = e`。 -/
inductive Shape where
  | statement (ddl : Bool)
  | declare (names : List String) (type value : Option (Nat × Nat))
  | set (name : String) (value : Nat × Nat)
  | fields (names : List String) (value : Nat × Nat)

/-- 意味: 構文木から取り出した文 1 つ。`span` は、文全体の場所。`ends` は、この文の後で終わるブロックで宣言された変数の名前。 -/
structure Part where
  shape : Shape
  span : Nat × Nat
  ends : List String

/-- 意味: 1 つのブロックの文の並び `ps` の最後の文に、ブロックで宣言した変数の名前を、そこで終わるものとして加えたもの。 -/
def blockEnd (ps : List Part) : List Part :=
  let names := ps.flatMap fun p => match p.shape with
    | .declare names _ _ => names
    | _ => []
  match ps.getLast? with
  | some p => ps.dropLast ++ [{ p with ends := p.ends ++ names }]
  | none => []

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

/-- 意味: 構文木の文 1 つを、文の並びにする。`BEGIN … END` は中の文の並びになる。扱わない種類の文は断る。`fuel` はブロックの深さ。 -/
def blockParts : (fuel : Nat) → Msg → V (List Part)
  | 0, m => refuse (.inconsistent m.type "blocks nested too deeply")
  | n + 1, m => armOf "AnyASTStatementProto" m >>= fun (a, x) =>
    if a = "ast_script_statement_node" then armOf "AnyASTScriptStatementProto" x >>= fun (b, y) =>
      if b = "ast_begin_end_block_node" then
        if (y.get? "handler_list").isSome then refuse (.value "script" "BEGIN" "a block with EXCEPTION WHEN ERROR" "a block without a handler")
        else match (oneMsg y "statement_list_node").map (·.get? "statement_list") with
          | some (some vs) =>
            (mapV (fun | .msg z => blockParts n z | _ => refuse (.inconsistent "ASTStatementListProto" "a statement that is no message")) vs).map fun pss => blockEnd pss.flatten
          | some none => .ok []
          | none => refuse (.inconsistent y.type "no statements")
      else if b = "ast_variable_declaration_node" then do
        let names ← identifiers (oneMsg y "variable_list")
        .ok [⟨.declare names (← spanIf (oneMsg y "type")) (← spanIf (oneMsg y "default_value")), ← spanOf 16 y, []⟩]
      else if b = "ast_single_assignment_node" then
        match oneMsg y "variable", oneMsg y "expression" with
        | some v, some e => do .ok [⟨.set (← identifier v) (← spanIn 8 e), ← spanOf 16 y, []⟩]
        | _, _ => refuse (.inconsistent y.type "no variable or no expression")
      else if b = "ast_assignment_from_struct_node" then
        match oneMsg y "struct_expression" with
        | some e => do .ok [⟨.fields (← identifiers (oneMsg y "variables")) (← spanIn 8 e), ← spanOf 16 y, []⟩]
        | none => refuse (.inconsistent y.type "no expression")
      else refuse (.node "AnyASTScriptStatementProto" b)
    else if plainStatements.contains a then do .ok [⟨.statement (a == "ast_ddl_statement_node"), ← spanIn 8 x, []⟩]
    else refuse (.node "AnyASTStatementProto" a)

/-- 意味: スクリプトの構文木（`ft_parse_script` の答え）の、文の並び。 -/
def scriptParts (m : Msg) : V (List Part) :=
  match (oneMsg m "parsed_script").bind (oneMsg · "statement_list_node") with
  | some l =>
    match l.get? "statement_list" with
    | some vs => (mapV (fun | .msg z => blockParts 64 z | _ => refuse (.inconsistent "ASTStatementListProto" "a statement that is no message")) vs).map List.flatten
    | none => .ok []
  | none => refuse (.inconsistent m.type "no script")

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

/-- 意味: 文の間に書いてあってよい文字列であること。空白、注釈、`;`、BEGIN、END だけから成る。 -/
def silent (cs : List Char) : Bool :=
  ((withoutComments .code cs).splitOnP fun c => c.isWhitespace || c == ';').all fun w =>
    w == [] || w.map Char.toUpper == "BEGIN".toList || w.map Char.toUpper == "END".toList

/-- 意味: スクリプトの文 1 つの種類。`statement` の `ddl` は、テーブルを作るか消す文かどうか。`declare` の `value` は、DEFAULT があるかどうか。 -/
inductive ItemKind where
  | statement (ddl : Bool)
  | declare (names : List String) (value : Bool)
  | set (name : String)
  | fields (names : List String)
  deriving DecidableEq, Repr

/-- **One statement of a script.**

意味: スクリプトの文 1 つ。`whole` は、書かれたままの文。`sql` は、解析器に渡す文字列。DECLARE と SET では、値を計算する SELECT。 -/
structure Script.Item where
  kind : ItemKind
  whole : String
  sql : String
  deriving DecidableEq, Repr

/-- 意味: 文の後に、見えるテーブルか変数が変わりうること。変わらない文が続く間は、同じ `Scope` で、まとめて解析を求めてよい。 -/
def Script.Item.changesScope (it : Script.Item) : Bool :=
  match it.kind with
  | .statement ddl => ddl
  | .declare .. => true
  | .set _ | .fields _ => false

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

/-- 意味: 文 1 つの種類と、解析器に渡す文字列と、宣言された変数。 -/
def itemOf (sql whole : String) (known : Declared) : Shape → V (ItemKind × String × Declared)
  | .statement ddl => .ok (.statement ddl, whole, known)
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
        .ok (.declare names v.isSome, "SELECT " ++ ", ".intercalate (names.map fun _ => valueText (some t) e), keys.map (·, some t) ++ known)
      | none, some v => do
        let e ← spanText sql v
        .ok (.declare names true, "SELECT " ++ ", ".intercalate (names.map fun _ => valueText none e), keys.map (·, none) ++ known)
  | .set name v =>
    match known.lookup (variableKey name) with
    | none => refuse (.value "script" "SET" name "a variable that the script declares")
    | some t => do .ok (.set name, "SELECT " ++ valueText t (← spanText sql v), known)
  | .fields names v =>
    match names.find? fun n => (known.lookup (variableKey n)).isNone with
    | some n => refuse (.value "script" "SET" n "a variable that the script declares")
    | none =>
      match names.find? fun n => (known.lookup (variableKey n)).any fun t => t.any limitedType with
      | some n => refuse (.value "script" "SET" ("several variables at once, one of them " ++ n ++ ", whose type has a length or a precision") "SET of this variable alone")
      | none => do .ok (.fields names, "SELECT " ++ valueText none (← spanText sql v), known)

/-- 意味: 文字の並び `cs`（`pos` バイト目から後ろ）から、文を順に切り出す。 -/
def cutItems (sql : String) : Declared → Nat → List Char → List Part → V (List Script.Item)
  | _, _, cs, [] =>
    if silent cs then .ok [] else refuse (.inconsistent "script" "text behind the last statement")
  | known, pos, cs, p :: ps =>
    if p.span.1 < pos then refuse (.inconsistent "script" "statements out of order")
    else match takeBytes (p.span.1 - pos) cs with
      | none => refuse (.inconsistent "script" "a place that is not in the text")
      | some (gap, cs) =>
        if !silent gap then refuse (.value "script" "text between two statements" (String.ofList gap) "white space, comments, BEGIN and END")
        else match takeBytes (p.span.2 - p.span.1) cs with
          | none => refuse (.inconsistent "script" "a place that is not in the text")
          | some (whole, cs) => do
            let (k, q, known) ← itemOf sql (String.ofList whole) known p.shape
            let rest ← cutItems sql (known.filter fun k => !p.ends.any fun n => variableKey n == k.1) p.span.2 cs ps
            .ok (⟨k, String.ofList whole, q⟩ :: rest)

/-- **The statements of a script.** `m` is the answer to `Analyzer.scriptRequest` for the text `sql`.

意味: スクリプトの文字列 `sql` と、その構文木 `m` から作る、文の並び。扱わない文があれば、理由をつけて断る。 -/
def Script.items (sql : String) (m : Msg) : V (List Script.Item) := do
  cutItems sql [] 0 sql.toList (← scriptParts m)

/-! ## No text is skipped -/

/-- 意味: 文字の並びが、文 `its` を順に含み、その前後と間に、空白、注釈、`;`、BEGIN、END しか無いこと。 -/
inductive Covers : List Char → List Script.Item → Prop
  | nil {cs} : silent cs = true → Covers cs []
  | cons {gap cs it its} : silent gap = true → Covers cs its → Covers (gap ++ it.whole.toList ++ cs) (it :: its)

theorem cutItems_cover {sql : String} : ∀ {ps : List Part} {known : Declared} {pos : Nat} {cs : List Char} {its : List Script.Item},
    cutItems sql known pos cs ps = .ok its → Covers cs its
  | [], known, pos, cs, its, h => by
    simp only [cutItems] at h
    split at h
    · cases h; exact .nil ‹_›
    · cases h
  | p :: ps, known, pos, cs, its, h => by
    simp only [cutItems] at h
    split at h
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
            obtain ⟨⟨k, q, known'⟩, _, h⟩ := bind_ok.1 h
            obtain ⟨rest, h3, h⟩ := bind_ok.1 h
            cases h
            have e1 := takeBytes_append h1
            have e2 := takeBytes_append h2
            simp only at e1 e2
            rw [e1, e2, ← List.append_assoc]
            have := Covers.cons (it := ⟨k, String.ofList whole, q⟩) (gap := gap) (by simpa using hg) (cutItems_cover h3)
            simpa using this

/-- 題名: スクリプトから取り出した文は、スクリプトの文字列をもれなく順に覆う。文の外にあるのは、空白、注釈、`;`、BEGIN、END だけである

変数:
* `sql` — スクリプトの文字列
* `m` — その構文木
* `its` — 取り出した文 -/
theorem items_cover {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items sql m = .ok its) : Covers sql.toList its := by
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  exact cutItems_cover h

end Flowtract.GoogleSql.Tree
