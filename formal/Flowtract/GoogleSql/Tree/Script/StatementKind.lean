import Flowtract.GoogleSql.Tree.Marks
import Flowtract.GoogleSql.Tree.Script.Syntax
import Flowtract.LetterCase

/-!
# Flowtract.GoogleSql.Tree.Script.StatementKind — what a written statement is, by the syntax tree alone

A script is read by asking the analyzer for one statement after the other. What such an answer is read as (`Command`) is compared here with what the author wrote: the syntax tree of the whole script says of every statement whether it is an INSERT, a CREATE
TABLE and so on, and which table it is about. So a statement that is lost on the way, or read as one about another table, is noticed.

`statementKind` reads only the syntax tree, in the names of the messages of the official parser, and uses nothing of the reader of statements. It says nothing of the expressions of a statement: that what is read of an answer is what the answer says is shown elsewhere, for
the answer to the text of this place.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-- 意味: テーブルの行を変える文の種類。 -/
inductive ChangeVerb where
  | insert | update | delete | merge | truncate
  deriving DecidableEq, Repr

/-- 意味: 書かれた文が何の文かを、構文木だけから言ったもの。

* `asks` — 問い合わせだけの文
* `asserts` — ASSERT
* `changes` — テーブル `table` の行を変える文
* `creates` — テーブル `table` を作る文。`mode` は OR REPLACE と IF NOT EXISTS、`temp` は TEMP
* `drops` — テーブル `table` を消す文。`quiet` は IF EXISTS
* `defines` — 関数を作る文
* `declares` — DECLARE。`type` は、書かれた型と、その長さか桁数の制限。型を書いていなければ「なし」
* `passes` — 行も列も変えない文。GRANT、REVOKE と、設定、キー、NOT NULL、既定の値だけを変える ALTER
* `other` — ほかの文か、読めない文 -/
inductive StatementKind where
  | asks
  | asserts
  | changes (verb : ChangeVerb) (table : String)
  | creates (mode : CreateMode) (temp : Bool) (table : String)
  | drops (quiet : Bool) (table : String)
  | defines (function : String)
  | declares (type : Option (Ty × Core.Conv))
  | passes
  | other (arm : String)
  deriving DecidableEq

namespace StatementKind

/-- 意味: 節 `m` から、項目 `fs` を順に 1 つずつたどった先の節。 -/
def down (m : Msg) : List String → Option Msg
  | [] => some m
  | f :: fs => (oneMsg m f).bind (down · fs)

/-- 意味: 名前の節に書かれた名前。部分は点でつなぐ。 -/
def pathIn (m : Msg) : Option String :=
  (((m.get? "names").getD []).mapM fun (v : Val) => match v with
    | .msg x => (match x.get? "id_string" with
      | some [.str s] => some s
      | _ => none)
    | _ => none).bind fun ns => if ns.isEmpty then none else some (".".intercalate ns)

/-- 意味: 文の節の、対象のテーブルの名前。式を書ける所でも、名前だけのものに限る。 -/
def targetIn (m : Msg) : Option String := (oneMsg m "target_path").bind fun t => pathIn ((oneMsg t "ast_path_expression_node").getD t)

/-- 意味: 節 `m` の項目 `f` が、真と書かれていること。 -/
def flagIn (m : Msg) (f : String) : Bool := (m.get? f) matches some [.bool true]

/-- 意味: 1 つの語で書く型の名前と、木での名前。 -/
def typeNames : List (String × String) :=
  [("INT64", "INT64"), ("INT", "INT64"), ("SMALLINT", "INT64"), ("INTEGER", "INT64"), ("BIGINT", "INT64"), ("TINYINT", "INT64"), ("BYTEINT", "INT64"), ("NUMERIC", "NUMERIC"), ("DECIMAL", "NUMERIC"),
    ("BIGNUMERIC", "BIGNUMERIC"), ("BIGDECIMAL", "BIGNUMERIC"), ("FLOAT64", "DOUBLE"), ("BOOL", "BOOL"), ("BOOLEAN", "BOOL"), ("STRING", "STRING"), ("BYTES", "BYTES"), ("DATE", "DATE"), ("TIME", "TIME"),
    ("DATETIME", "DATETIME"), ("TIMESTAMP", "TIMESTAMP"), ("INTERVAL", "INTERVAL"), ("JSON", "JSON"), ("GEOGRAPHY", "GEOGRAPHY")]

/-- 意味: 型の節に書かれた、長さか桁数。整数の定数でないものがあれば「なし」。 -/
def sizesIn (m : Msg) : Option (List Nat) := match oneMsg m "type_parameters" with
  | none => some []
  | some ps => ((ps.get? "parameters").getD []).mapM fun (v : Val) => match v with
    | .msg x => (down x ["ast_printable_leaf_node", "ast_int_literal_node", "parent"]).bind fun l => match l.get? "image" with
      | some [.str s] => s.toNat?
      | _ => none
    | _ => none

/-- 意味: 型 `t` に書かれた長さか桁数 `ns` の、値に当てはめる制限。 -/
def limitFor (t : String) : List Nat → Option Core.Conv
  | [] => some .keep
  | [n] => if t = "STRING" then some (.limited .chars false n 0) else if t = "BYTES" then some (.limited .octets false n 0)
      else if t = "NUMERIC" then some (.limited (.digits false) false n 0) else if t = "BIGNUMERIC" then some (.limited (.digits true) false n 0) else none
  | [n, s] => if t = "NUMERIC" then some (.limited (.digits false) false n s) else if t = "BIGNUMERIC" then some (.limited (.digits true) false n s) else none
  | _ => none

/-- 意味: 型の節に書かれた型と、その長さか桁数の制限。`fuel` は、たどる深さ。配列、範囲、STRUCT の中に長さか桁数のある型と、照合順序のある型は「なし」。 -/
def typeIn : (fuel : Nat) → Msg → Option (Ty × Core.Conv)
  | 0, _ => none
  | n + 1, m =>
    let inner (x : Msg) : Option Ty := (typeIn n x).bind fun y => if y.2 = .keep then some y.1 else none
    if let some x := oneMsg m "ast_simple_type_node" then
      if (x.get? "collate").isSome then none else do
        let t ← typeNames.lookup (String.ofList ((← (oneMsg x "type_name").bind pathIn).toList.map Char.toUpper))
        some (.simple t, ← limitFor t (← sizesIn x))
    else if let some x := oneMsg m "ast_array_type_node" then
      if (x.get? "collate").isSome || (x.get? "type_parameters").isSome then none else ((oneMsg x "element_type").bind inner).map fun t => (.array t, .keep)
    else if let some x := oneMsg m "ast_range_type_node" then
      if (x.get? "collate").isSome || (x.get? "type_parameters").isSome then none else ((oneMsg x "element_type").bind inner).map fun t => (.range t, .keep)
    else if let some x := oneMsg m "ast_struct_type_node" then
      if (x.get? "collate").isSome || (x.get? "type_parameters").isSome then none else (((x.get? "struct_fields").getD []).mapM fun (v : Val) => match v with
        | .msg f => do
          let t ← (oneMsg f "type").bind inner
          let name ← match f.get? "name" with
            | none => some ""
            | some [.msg i] => (match i.get? "id_string" with
              | some [.str s] => some s
              | _ => none)
            | some _ => none
          some (name, t)
        | _ => none).map fun fs => (.struct fs, .keep)
    else none

/-- 意味: ALTER の操作のうち、行も列の並びも名前も型も変えないものの種類。 -/
def idleActions : List String :=
  ["ast_set_options_action_node", "ast_alter_column_options_action_node", "ast_add_constraint_action_node", "ast_drop_constraint_action_node", "ast_drop_primary_key_action_node", "ast_alter_column_drop_not_null_action_node",
    "ast_alter_column_set_default_action_node", "ast_alter_column_drop_default_action_node"]

/-- 意味: ALTER の節の操作が、どれも `idleActions` のものであること。 -/
def idleAlter (m : Msg) : Bool := match (oneMsg m "action_list").bind (·.get? "actions") with
  | some vs => vs.all fun (v : Val) => match v with
    | .msg (.mk _ [(a, _)]) => idleActions.contains a
    | _ => false
  | none => false

/-- 意味: DDL の文の節 `m` が何の文か。 -/
def ddl (m : Msg) : StatementKind :=
  if let some x := down m ["ast_create_statement_node", "ast_create_table_stmt_base_node", "ast_create_table_statement_node", "parent"] then
    match oneMsg x "parent", (oneMsg x "name").bind pathIn with
    | some c, some n =>
      if flagIn c "is_or_replace" && flagIn c "is_if_not_exists" then .other "CREATE TABLE"
      else .creates (if flagIn c "is_or_replace" then .replace else if flagIn c "is_if_not_exists" then .keep else .new) ((c.get? "scope") matches some [.enum "TEMPORARY"]) n
    | _, _ => .other "CREATE TABLE"
  else if let some x := down m ["ast_create_statement_node", "ast_create_function_stmt_base_node", "ast_create_function_statement_node", "parent", "function_declaration", "name"] then
    ((pathIn x).map .defines).getD (.other "CREATE FUNCTION")
  else if let some x := oneMsg m "ast_drop_statement_node" then
    match x.get? "schema_object_kind", (oneMsg x "name").bind pathIn with
    | some [.enum "kTable"], some n => .drops (flagIn x "is_if_exists") n
    | _, _ => .other "DROP"
  else if let some x := oneMsg m "ast_alter_statement_base_node" then
    if (["ast_alter_table_statement_node", "ast_alter_view_statement_node", "ast_alter_materialized_view_statement_node"].findSome? fun f => down x [f, "parent"]).any idleAlter then .passes else .other "ALTER"
  else .other "DDL"

end StatementKind

/-- **What a statement is, by its node in the syntax tree.**

意味: 種類が `arm` の文の節 `m` が、何の文か。 -/
def statementKind (arm : String) (m : Msg) : StatementKind :=
  let change (v : ChangeVerb) : StatementKind := ((StatementKind.targetIn m).map (.changes v)).getD (.other arm)
  if arm = "ast_query_statement_node" then .asks
  else if arm = "ast_assert_statement_node" then .asserts
  else if arm = "ast_insert_statement_node" then change .insert
  else if arm = "ast_update_statement_node" then change .update
  else if arm = "ast_delete_statement_node" then change .delete
  else if arm = "ast_merge_statement_node" then change .merge
  else if arm = "ast_truncate_statement_node" then change .truncate
  else if arm = "ast_grant_statement_node" ∨ arm = "ast_revoke_statement_node" then .passes
  else if arm = "ast_ddl_statement_node" then .ddl m
  else .other arm

/-- 意味: DECLARE の節 `m` が書く型。 -/
def declaredKind (m : Msg) : StatementKind := match oneMsg m "type" with
  | none => .declares none
  | some t => ((StatementKind.typeIn 64 t).map fun y => .declares (some y)).getD (.other "a type in a DECLARE")

/-- 意味: 関数を作る文なら、書かれた関数の名前。 -/
def StatementKind.function? : StatementKind → Option String
  | .defines f => some f
  | _ => none

theorem StatementKind.function?_ok {κ : StatementKind} {f : String} (h : κ.function? = some f) : κ = .defines f := by
  cases κ <;> cases h; rfl

/-! ## What was read, compared with the kind -/

/-- 意味: 変更 `d` が、`v` の文を読んだものでありうること。スクリプトの変数を読む UPDATE と DELETE、FROM のある UPDATE は、MERGE の形で読む。 -/
def ChangeVerb.reads : ChangeVerb → Dml → Bool
  | .insert, .insert _ | .update, .update .. | .update, .merge .. | .delete, .delete _ | .delete, .merge .. | .merge, .merge .. | .truncate, .truncate => true
  | _, _ => false

/-- 意味: 2 つの名前が、大文字と小文字の違いを除いて同じであること。 -/
def sameTable (a b : String) : Bool := decide (LetterCase.letterKey a = LetterCase.letterKey b)

/-- 意味: 読んだ文 `c` が、書かれた文の種類 `κ` の、同じテーブルについての文であること。 -/
def StatementKind.is : StatementKind → Command → Bool
  | .asks, .query false _ | .asserts, .assert _ => true
  | .changes v n, .dml t d => sameTable n t.name && v.reads d
  | .creates m p n, .create n' m' p' _ | .creates m p n, .empty n' m' p' _ => sameTable n n' && decide (m = m') && p == p'
  | .drops q n, .drop n' q' => sameTable n n' && q == q'
  | _, _ => false

/-- 意味: 読んだ文 `c` が、書かれた文そのものではなく、その前に置くものであること。落とす行の上の計算（`Command.query true`）と、前のジョブとともに終わったテーブルを消す文。 -/
def StatementKind.beside : StatementKind → Command → Bool
  | _, .query true _ => true
  | .drops _ n, .drop n' true => sameTable n n'
  | _, _ => false

/-- 意味: 最後の文 `c` と、その前の文 `ds`（近い順）が、テーブルを作る文 `κ` を、空のテーブルを作る文と、そこへの INSERT に分けて読んだものであること。IF NOT EXISTS は除く。在るテーブルにも、INSERT が行を足すからである。 -/
def StatementKind.filled (κ : StatementKind) (c : Command) (ds : List Command) : Bool := match κ, c, ds with
  | .creates m _ n, .dml t (.insert [_]), .empty n' m' p' cols :: ds => decide (m ≠ .keep) && κ.is (.empty n' m' p' cols) && sameTable n t.name && decide (t.name = n') && ds.all κ.beside
  | _, _, _ => false

/-- **The statement that was read is the one that is written, as far as its kind and its table go.**

意味: 読んだ文の並び `cs` の最後が、書かれた文の種類 `κ` の、同じテーブルについての文で、その前にあるのが、文に添えるものだけであること。問い合わせからテーブルを作る文は、列に NOT NULL か長さがあると、空のテーブルを作る文と、そこへの INSERT の 2 つに読む。 -/
def StatementKind.fits (κ : StatementKind) (cs : List Command) : Bool := match cs.reverse with
  | c :: ds => (κ.is c && ds.all κ.beside) || κ.filled c ds
  | [] => false

/-- 題名: 読んだ文が 1 つも無ければ、書かれたどの種類の文とも合わない

変数:
* `κ` — 書かれた文の種類 -/
theorem StatementKind.lost (κ : StatementKind) : κ.fits [] = false := rfl

/-- 題名: 書かれた文が行を変える文なら、読んだものは、同じテーブルの行を変える文でしかない

変数:
* `v` — 文の種類。例: INSERT
* `n` — 書かれたテーブルの名前
* `cs` — 読んだ文の並び -/
theorem StatementKind.changes_fits {v : ChangeVerb} {n : String} {cs : List Command} (h : (StatementKind.changes v n).fits cs = true) :
    ∃ ds t d, cs = ds ++ [.dml t d] ∧ sameTable n t.name = true ∧ v.reads d = true ∧ ∀ c ∈ ds, ∃ q, c = .query true q := by
  unfold StatementKind.fits at h
  split at h
  · rename_i c ds e
    have h : (StatementKind.is (.changes v n) c && ds.all (StatementKind.changes v n).beside) = true := (Bool.or_eq_true_iff.1 h).resolve_right nofun
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    cases c with
    | dml t d =>
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h1
      refine ⟨ds.reverse, t, d, by rw [← List.reverse_reverse cs, e, List.reverse_cons], h3, h4, fun c hc => ?_⟩
      have := List.all_eq_true.1 h2 c (List.mem_reverse.1 hc)
      unfold StatementKind.beside at this
      split at this
      · exact ⟨_, rfl⟩
      · rename_i e; cases e
      · cases this
    | _ => cases h1
  · cases h

end Flowtract.GoogleSql.Tree
