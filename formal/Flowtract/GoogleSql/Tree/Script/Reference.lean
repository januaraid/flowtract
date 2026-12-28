import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.Reference — the meaning of a script as it is written

`Code` is a script as its author wrote it, `Code.Run` what it may do. Nothing here knows how Flowtract rewrites a script: no flags for conditions, no rounds that are
counted beforehand, no body of a procedure in the place of its CALL, no guess of a computed text. The files that rewrite are compared with this one; this one is compared
with the documentation only. A statement on tables has the meaning of `Step.Ev`, an expression that of `Expr.Ev`: those are about one statement and are the same everywhere.

**Sources.** [PL] GoogleSQL, "Procedural language" (googlesql/docs/procedural-language.md). [DDL] "Data definition language", CREATE PROCEDURE. [DBG] "Debugging
statements". [EX] the public script executor (googlesql/scripting/script_executor_impl.cc, control_flow_graph.cc), which is used where the text is silent and only where it
is named below. The pages of BigQuery itself could not be opened when this file was written; [PL] is the text of the open source project for the same language.

| Form | Rule | Ground |
|---|---|---|
| sequence | the next statement runs only if the one before ended normally | [PL] |
| DECLARE | DEFAULT, otherwise NULL; a visible name cannot be declared again | [PL] DECLARE |
| SET | one value, or the fields of a STRUCT "at the same time": all values are computed before any is assigned | [PL] SET; a NULL STRUCT gives NULLs [EX] |
| IF, ELSEIF, CASE | the first list whose condition is TRUE; FALSE and NULL are not | [PL] IF, CASE |
| CASE x | x is evaluated once (`hold`) | [PL] CASE search_expression |
| LOOP, WHILE, REPEAT | WHILE tests before every round, REPEAT behind it, "until the condition is TRUE" | [PL] |
| FOR | the query is evaluated once at the start; the variable is a STRUCT of the columns and lives in the body; its name must not be visible already | [PL] FOR...IN; the name: [EX] |
| BREAK, CONTINUE | leave the loop; go on with the next round | [PL] |
| BEGIN...END | the variables end with the block | [PL] BEGIN |
| EXCEPTION | the rest of the block is passed over, and the handler runs without the variables of the block | [PL] BEGIN...EXCEPTION |
| RAISE | always fails | [PL] RAISE |
| RETURN | ends the script; in a procedure it ends the procedure, and OUT arguments are given back | [PL] RETURN; the procedure: [EX] |
| CALL | the body sees its parameters and not the variables of the caller; OUT begins as NULL; OUT and INOUT are written when it ends without an error | [DDL]; [EX] |
| EXECUTE IMMEDIATE | the text sees the values of USING and no variable; NULL fails; INTO: no row NULL, one row its values, more an error | [PL]; NULL: [EX] |
| transactions | ROLLBACK, and an end without COMMIT, bring the tables back; COMMIT and ROLLBACK without BEGIN fail | [PL] |
| ASSERT | FALSE and NULL fail | [DBG]; `Command.Ev` |

**Where the sources are silent, everything is permitted.**
* The order of the rows of FOR, unless the query fixes it ([PL]: "isn't defined, unless").
* The conversion of an assigned value: every result, and every error, that the meaning of the cast permits (`Converts`).
* An array with a NULL element in a variable: it may be kept or be an error.
* How often the DEFAULT of `DECLARE a, b` is computed: each variable may have a value of its own.
* What variables hold after an assignment that failed (`Touched`); only a handler could see it.
* What ROLLBACK does to a variable: the value of now or that of BEGIN.
* CONTINUE in REPEAT: [PL] says "the start of the loop", [EX] tests the condition first.
* Whether a temporary function made in a procedure or a computed text is there behind it.
* The time of a statement, except that a transaction has one time of its beginning.
* What external processing did before it failed, within what its contract names.

**Runs that do not end.** `Code.Run n` follows a script for `n` rounds, calls and computed texts deep; what is still running then has the outcome `going`. `Code.Ends` is a run
that ends, `Code.Forever` one that never does. **What has no meaning**: where the meaning of an expression or statement permits no outcome at all (a column that does not exist),
the outcome is `unknown`. It is neither success nor failure, and no handler catches it.

**Left out**, because the reader refuses it: labels, `@@row_count`, `@@error`. RAISE without a text is a failure like any other: the kind of an error is not kept.
Failures of the environment (quota, rights, a conflict at COMMIT) are not here, as everywhere in the model.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-! ## Scripts as they are written -/

/-- 意味: 手続きの引数の宣言。`type` が「なし」なら ANY TYPE。`reads` は値を受け取ること（IN と INOUT）、`gives` は値を返すこと（OUT と INOUT）。 -/
structure Param where
  name : String
  type : Option Ty
  reads : Bool
  gives : Bool

/-- 意味: CALL の引数。値の式か、値を返す引数に渡す変数。 -/
inductive Argument where
  | value (e : Expr)
  | variable (name : String)

/-- 意味: FOR の行。問い合わせの結果か、配列の要素（`UNNEST`）。問い合わせでは、`sorted` のとき（一番外側に ORDER BY があるとき）だけ順序が決まる。配列では、要素の順である。 -/
inductive Rows where
  | query (q : Stmt) (sorted : Bool)
  | elements (e : Expr) (fields : List (String × Ty))

/-- **A script as it is written.** A name of a variable is the written name in small letters (names do not depend on the case, [PL] DECLARE). An expression reads a variable by
this name (`Fn.variable?`).

意味: 書かれたままのスクリプト。

* `tables` — テーブルについての文 1 つ（問い合わせ、DML、DDL、ASSERT）。1 つの文が複数の働きを持つときは、その並び
* `function` — 一時的な関数を作る文
* `declare` — `type` は書かれた型。無ければ値の型になる
* `set`、`fields` — `SET x = e` と `SET (x, y) = e`
* `ifs` — ELSEIF と、値の無い CASE は、`no` の中の `ifs` になる
* `hold` — `CASE x`。`x` の値を 1 度だけ計算し、`body` の間、名前 `name` で読めるようにする
* `block`、`guarded` — `BEGIN … END` と、`EXCEPTION WHEN ERROR THEN` のあるもの
* `whilst`、`repeats`、`loop`、`each` — WHILE、REPEAT、LOOP、FOR
* `leave`、`next`、`return` — BREAK、CONTINUE、RETURN
* `procedure`、`call` — 手続きを作る文と、呼び出す文
* `execute` — `EXECUTE IMMEDIATE text INTO into USING values`。名前の無い値は、順番で使う
* `outside` — スクリプトの外の処理。`tables` と `vars` は、契約が、書くと述べるテーブルと変数
* `start`、`commit`、`rollback` — トランザクション
* `zone` — `SET @@time_zone = e` -/
inductive Code where
  | skip
  | seq (p q : Code)
  | tables (cs : List Command)
  | function (name : String) (d : FunDef)
  | declare (names : List String) (type : Option Ty) (value : Option Expr)
  | set (name : String) (e : Expr)
  | fields (names : List String) (e : Expr)
  | ifs (c : Expr) (yes no : Code)
  | hold (name : String) (e : Expr) (body : Code)
  | raise (message : Option Expr)
  | block (body : Code)
  | guarded (body handler : Code)
  | whilst (c : Expr) (body : Code)
  | repeats (body : Code) (c : Expr)
  | loop (body : Code)
  | each (name : String) (rows : Rows) (body : Code)
  | leave
  | next
  | return
  | procedure (name : String) (params : List Param) (body : Code)
  | call (name : String) (args : List Argument)
  | execute (text : Expr) (into : List String) (values : List (Option String × Expr))
  | outside (name : String) (args : List Expr) (tables vars : List String)
  | start
  | commit
  | rollback
  | zone (e : Expr)

/-! ## The state of a run -/

/-- 意味: 変数 1 つ。 -/
structure Var where
  name : String
  type : Ty
  value : Value

/-- 意味: 手続き。 -/
structure Procedure where
  params : List Param
  body : Code

/-- 意味: トランザクションの始まりのもの。`time` は、始まった時刻の番号。 -/
structure Saved where
  tables : State
  vars : List Var
  time : Nat

/-- 意味: 実行の途中の状態。`tables` は、スクリプトが書いたテーブル。`vars` は、見える変数で、新しいものが先。`funs` と `procs` は、作った関数と手続き。`zone` は、既定の
時間帯。`saved` は、開いているトランザクション。`depth` は、呼び出しの深さ。 -/
structure Memory where
  tables : State := []
  vars : List Var := []
  funs : List (String × FunDef) := []
  procs : List (String × Procedure) := []
  zone : Value := none
  saved : Option Saved := none
  depth : Nat := 0

/-- 意味: 見える変数のうち、名前が `n` のもの。 -/
def Memory.var? (m : Memory) (n : String) : Option Var := m.vars.find? (·.name = n)

/-- 意味: 式が読む、変数の値と関数の定義。 -/
def Memory.values (m : Memory) : Values := ⟨fun n => (m.var? n).map fun v => (v.type, v.value), m.funs⟩

/-- 意味: 名前 `n` の変数のうち、一番新しいものの値を `v` にした並び。 -/
def assign (n : String) (v : Value) : List Var → List Var
  | [] => []
  | x :: xs => if x.name = n then { x with value := v } :: xs else x :: assign n v xs

/-- 意味: 変数の値を、並びの順に入れた状態。 -/
def Memory.put (m : Memory) (l : List (String × Value)) : Memory := { m with vars := l.foldl (fun vs x => assign x.1 x.2 vs) m.vars }

/-- 意味: ブロックに入ったとき変数が `k` 個だった状態に戻すこと。後から宣言した変数が終わる。 -/
def Memory.within (k : Nat) (m : Memory) : Memory := { m with vars := m.vars.drop (m.vars.length - k) }

/-- 意味: `m'` が `m` から、`ns` の名前の変数の値だけで違いうること。 -/
def Touched (ns : List String) (m m' : Memory) : Prop :=
  ∃ vs, m' = { m with vars := vs } ∧ Each (fun a b => b.name = a.name ∧ b.type = a.type ∧ (a.name ∉ ns → b.value = a.value)) m.vars vs

/-- 意味: 実行の終わり方。

* `on` — 普通に終わり、次の文に続く
* `failed` — エラー
* `returned`、`broke`、`again` — RETURN、BREAK、CONTINUE に行き着いた
* `unknown` — 式か文の意味が、どの結果も許さない
* `going` — 見た範囲では、まだ終わっていない -/
inductive Outcome where
  | on (m : Memory)
  | failed (m : Memory)
  | returned (m : Memory)
  | broke (m : Memory)
  | again (m : Memory)
  | unknown
  | going

/-- 意味: 終わり方はそのままで、状態を `f` で変えたもの。 -/
def Outcome.map (f : Memory → Memory) : Outcome → Outcome
  | .on m => .on (f m)
  | .failed m => .failed (f m)
  | .returned m => .returned (f m)
  | .broke m => .broke (f m)
  | .again m => .again (f m)
  | .unknown => .unknown
  | .going => .going

/-- 意味: 普通に終わったのではないこと。 -/
def Outcome.stops : Outcome → Prop
  | .on _ => False
  | _ => True

/-- 意味: 繰り返しも抜ける終わり方であること。 -/
def Outcome.escapes : Outcome → Prop
  | .on _ | .broke _ | .again _ => False
  | _ => True

/-- 意味: 失敗でも、普通の終わりでもなく、BREAK や CONTINUE が手続きや文字列の外へ出ることも無い、呼び出しの途中の終わり方。 -/
def Outcome.open : Outcome → Prop
  | .unknown | .going => True
  | _ => False

/-! ## The world around a script -/

/-- 意味: 計算した文字列を、文として読んだもの。結果の列を持つ問い合わせか、ほかの文。 -/
inductive Read where
  | query (q : Stmt)
  | other (p : Code)

/-- 意味: スクリプトの周り。

* `there` — テーブルが前からあるか（分からなければ「なし」）
* `before` — 前からあるテーブルの内容。ビューは読む文の意味で決まる
* `meaning` — 関数の意味。トランザクションの始まりの時刻、文の始まりの時刻、既定の時間帯で決まる
* `isZone` — 時間帯の名前であること
* `read` — 計算した文字列を、BigQuery が、そのときの状態で何の文として読むか。読めなければ「なし」
* `outside` — 外の処理が、引数の値と、始まる前のテーブルの内容から、してよいこと。テーブルごとの新しい内容（消すなら「なし」）と変数ごとの値か、失敗 -/
structure World where
  there : String → Option Bool
  before : Meaning → Tables
  meaning : (transaction statement : Nat) → Value → Meaning
  isZone : Value → Prop
  read : Memory → String → Option Read
  outside : String → List Value → Tables → Except Err (List (Option (List (List Value))) × List Value) → Prop

variable (W : World)

/-- 意味: 状態 `m` で始まる文の、関数の意味でありうるもの。トランザクションの中では、始まりの時刻は 1 つに決まっている。 -/
def World.At (m : Memory) (M : Meaning) : Prop := ∃ t s, (∀ x, m.saved = some x → t = x.time) ∧ M = W.meaning t s m.zone

/-- 意味: 状態 `m` で、式 `e` に許される結果。 -/
def World.Eval (M : Meaning) (m : Memory) (e : Expr) (r : Except Err Value) : Prop :=
  Expr.Ev (M.reading m.values) (.mk (m.tables.tables (W.before M)) []) .empty .empty e r

/-- 意味: 状態 `m` で、問い合わせ `q` に許される結果。 -/
def World.Query (M : Meaning) (m : Memory) (q : Stmt) (r : Except Err (List (List Value))) : Prop :=
  Stmt.Ev (M.reading m.values) (m.tables.tables (W.before M)) q r

/-- 意味: 結果が決まるものは、その結果。どの結果も許されなければ `unknown`。 -/
def answered {β : Type} (R : β → Prop) (Q : β → Outcome → Prop) (o : Outcome) : Prop := (∃ b, R b ∧ Q b o) ∨ ((¬ ∃ b, R b) ∧ o = .unknown)

/-- **The conversion of a value that is assigned.** [PL]: the value must be coercible to the type of the variable. Which cast the engine carries out is not said.

意味: 型 `t` の値 `v` を、型 `u` の変数に入れるときの、許される値かエラー。型が同じなら、そのままの値。型が違えば、型変換に許される結果。配列に NULL の要素があれば、
エラーになってもよい。 -/
def Converts (M : Meaning) (t u : Ty) (v : Value) (r : Except Err Value) : Prop :=
  (t = u ∧ r = .ok v) ∨ (t ≠ u ∧ M.cast t u false v r) ∨ (t = u ∧ (heldIn u).sql?.any (fun s => (Core.Row.write [heldAs u v] [s]).isNone) = true ∧ r = .error .nullElement)

/-- 意味: 式 `e` の値を、型 `u` の変数に入れるときの、許される値かエラー。 -/
def World.Given (M : Meaning) (m : Memory) (u : Ty) (e : Expr) (r : Except Err Value) : Prop :=
  (∃ v, W.Eval M m e (.ok v) ∧ Converts M e.type u v r) ∨ ∃ x, W.Eval M m e (.error x) ∧ r = .error x

/-- 意味: 1 つの文の中で、並びのどれにも許される値を選んだものか、どれかのエラー。 -/
def All {α β : Type} (R : α → Except Err β → Prop) (l : List α) (r : Except Err (List β)) : Prop :=
  (∃ vs, Each (fun a v => R a (.ok v)) l vs ∧ r = .ok vs) ∨ ∃ a ∈ l, ∃ x, R a (.error x) ∧ r = .error x

/-! ## Statements without other statements inside -/

/-- 意味: 書かれた文 1 つの、テーブルについての働きを順に行った結果。どれかが失敗すれば、文の全体が何も変えない。 -/
def World.Steps (M : Meaning) (m : Memory) : List Command → State → Except Err State → Prop
  | [], st, r => r = .ok st
  | c :: cs, st, r => (∃ t, Step.Ev (M.reading m.values) W.there (W.before M) st c (.ok t) ∧ World.Steps M m cs t r) ∨
      ∃ e, Step.Ev (M.reading m.values) W.there (W.before M) st c (.error e) ∧ r = .error e

/-- 意味: テーブルについての結果から、文の終わり方。 -/
def wrote (m : Memory) : Except Err State → Outcome
  | .ok st => .on { m with tables := st }
  | .error _ => .failed m

/-- 意味: 変数 `ns` に入れる値が `r` のときの、文の終わり方。失敗したとき `ns` の変数が何を持つかは、決めない。 -/
def Assigned (m : Memory) (ns : List String) : Except Err (List Value) → Outcome → Prop
  | .ok vs, o => o = .on (m.put (ns.zip vs))
  | .error _, o => ∃ t, Touched ns m t ∧ o = .failed t

/-- 意味: STRUCT の値 `v` の、`n` 個のフィールドの値。NULL の STRUCT では、どれも NULL。 -/
def fieldValues (n : Nat) (v : Value) : Option (List Value) := match v with
  | none => some (List.replicate n none)
  | some (.struct vs) => if vs.length = n then some vs else none
  | some _ => none

/-- 意味: STRUCT の型の、フィールドの型。 -/
def fieldTypes : Ty → List Ty
  | .struct fs => fs.map (·.2)
  | _ => []

/-- 意味: `ns` の名前の変数が、どれも見えて、`xs` であること。 -/
def Memory.found (m : Memory) (ns : List String) : Option (List Var) := ns.mapM m.var?

/-- 意味: 型 `ts` の値 `vs` を、変数 `xs` に入れるときの、許される値の並びかエラー。 -/
def AllConvert (M : Meaning) (ts : List Ty) (vs : List Value) (xs : List Var) (r : Except Err (List Value)) : Prop :=
  All (fun (a : (Ty × Value) × Var) => Converts M a.1.1 a.2.type a.1.2) ((ts.zip vs).zip xs) r

/-- 意味: `SET (x, y) = e` の、変数ごとの値かエラー。値は、どの変数にも入れないうちに、すべて計算する。 -/
def World.Fields (m : Memory) (ns : List String) (e : Expr) (r : Except Err (List Value)) : Prop := ∃ M, W.At m M ∧
  ((∃ x, W.Eval M m e (.error x) ∧ r = .error x) ∨
    ∃ v vs xs, W.Eval M m e (.ok v) ∧ fieldValues ns.length v = some vs ∧ m.found ns = some xs ∧ AllConvert M (fieldTypes e.type) vs xs r)

/-- 意味: 条件 `e` の値を、条件として見たもの。TRUE なら真、FALSE か NULL なら偽、エラーなら「なし」。BOOL でない値の条件は無い。 -/
def World.Test (m : Memory) (e : Expr) (b : Option Bool) : Prop := ∃ M, W.At m M ∧
  ((∃ v, W.Eval M m e (.ok v) ∧ v.isBoolish = true ∧ b = some (decide (v = some (.bool true)))) ∨ ∃ x, W.Eval M m e (.error x) ∧ b = none)

/-- 意味: 条件 `e` が真なら `Y`、偽なら `N`、エラーなら失敗。 -/
def World.Choice (m : Memory) (e : Expr) (Y N : Outcome → Prop) : Outcome → Prop := answered (W.Test m e) fun b o => match b with
  | some true => Y o
  | some false => N o
  | none => o = .failed m

/-- 意味: DECLARE の、変数ごとの型と値かエラー。DEFAULT が無ければ NULL。 -/
def World.Declared (m : Memory) (ns : List String) (type : Option Ty) (value : Option Expr) (r : Except Err (List Value)) : Prop := match value with
  | none => r = .ok (ns.map fun _ => none)
  | some e => ∃ M, W.At m M ∧ All (fun (_ : String) => W.Given M m (type.getD e.type) e) ns r

/-- 意味: DECLARE の後の状態。 -/
def Memory.declare (m : Memory) (t : Ty) (l : List (String × Value)) : Memory := { m with vars := (l.map fun x => ⟨x.1, t, x.2⟩).reverse ++ m.vars }

/-- 意味: 配列の要素を、`UNNEST` の行の値にしたもの。`one` は、要素が STRUCT でなく、行の列が 1 つであること。 -/
def elementRow (one : Bool) (n : Nat) (v : Value) : Option (List Value) := if one then some [v] else fieldValues n v

/-- 意味: FOR の行の並びでありうるものか、エラー。順序が決まっていない問い合わせでは、どの順の並びも許す。 -/
def World.Listed (m : Memory) (rows : Rows) (r : Except Err (List (List Value))) : Prop := ∃ M, W.At m M ∧ match rows with
  | .query q false => W.Query M m q r
  | .query q true =>
    (∃ l vs, Scan.Ev (M.reading m.values) (.mk (m.tables.tables (W.before M)) []) .empty q.scan (.ok l) ∧ l.mapM (Asn.vals · (q.output.map (·.2.id))) = some vs ∧ r = .ok vs) ∨
      ∃ e, W.Query M m q (.error e) ∧ r = .error e
  | .elements e fs => (∃ x, W.Eval M m e (.error x) ∧ r = .error x) ∨ (W.Eval M m e (.ok none) ∧ r = .ok []) ∨
      ∃ xs vs, W.Eval M m e (.ok (some (.arr xs))) ∧ xs.mapM (elementRow (match e.type with | .array (.struct _) => false | _ => true) fs.length) = some vs ∧ r = .ok vs

/-- 意味: FOR の行の、項目の名前と型。 -/
def Rows.fields : Rows → List (String × Ty)
  | .query q _ => q.output.map fun c => (c.1, c.2.type)
  | .elements _ fs => fs

/-- 意味: `ROLLBACK` の後の変数 `y` の値として許されるもの。いまの値か、トランザクションの始まりの値。 -/
def Undone (l : List Var) (x y : Var) : Prop := y.name = x.name ∧ y.type = x.type ∧
  (y.value = x.value ∨ ∃ z ∈ l, z.name = x.name ∧ z.type = x.type ∧ y.value = z.value)

/-- 意味: `ROLLBACK` の終わり方。開いているトランザクションが無ければ、失敗。 -/
def RolledBack (m : Memory) (o : Outcome) : Prop := match m.saved with
  | none => o = .failed m
  | some s => ∃ vs, Each (Undone s.vars) m.vars vs ∧ o = .on { m with tables := s.tables, vars := vs, saved := none }

/-- 意味: `BEGIN TRANSACTION` の終わり方。開いているものがあれば、失敗。始まりの時刻は、どれでもよい。 -/
def Started (m : Memory) (o : Outcome) : Prop := match m.saved with
  | some _ => o = .failed m
  | none => ∃ t, o = .on { m with saved := some ⟨m.tables, m.vars, t⟩ }

/-- 意味: 外の処理の終わり方。結果は、始まる前の内容から決まり、すべて一緒に書かれる。失敗したときは、契約が述べるテーブルと変数の内容を決めない。 -/
def World.Outside (m : Memory) (name : String) (args : List Expr) (ts ns : List String) : Outcome → Prop :=
  answered (fun r => ∃ M, W.At m M ∧ ((∃ e, All (W.Eval M m) args (.error e) ∧ r = .error (some e)) ∨
      ∃ vs x, All (W.Eval M m) args (.ok vs) ∧ W.outside name vs (m.tables.tables (W.before M)) x ∧ r = x.mapError fun _ => none)) fun r o =>
    match r with
    | .ok x => o = .on ({ m with tables := ts.zip x.1 ++ m.tables }.put (ns.zip x.2))
    | .error (some _) => o = .failed m
    | .error none => ∃ (cs : List (Option (List (List Value)))) (t : Memory), Touched ns m t ∧ o = .failed { t with tables := ts.zip cs ++ m.tables }

/-! ## Procedures and computed texts -/

/-- 意味: 引数 1 つの、手続きの始まりの値かエラー。OUT は NULL。変数を渡した INOUT は、その変数の値を、引数の型にしたもの。 -/
def World.Passes (M : Meaning) (m : Memory) (a : Param × Argument) (r : Except Err Var) : Prop := match a.2 with
  | .value e => a.1.gives = false ∧ ((∃ v, W.Given M m (a.1.type.getD e.type) e (.ok v) ∧ r = .ok ⟨a.1.name, a.1.type.getD e.type, v⟩) ∨
      ∃ x, W.Given M m (a.1.type.getD e.type) e (.error x) ∧ r = .error x)
  | .variable n => ∃ y, m.var? n = some y ∧
      if a.1.reads then (∃ v, Converts M y.type (a.1.type.getD y.type) y.value (.ok v) ∧ r = .ok ⟨a.1.name, a.1.type.getD y.type, v⟩) ∨
        ∃ x, Converts M y.type (a.1.type.getD y.type) y.value (.error x) ∧ r = .error x
      else r = .ok ⟨a.1.name, a.1.type.getD y.type, none⟩

/-- 意味: 手続きが値を返す引数と、受け取る変数の名前。 -/
def givesBack (ps : List Param) (as : List Argument) : List (String × String) := (ps.zip as).filterMap fun a => match a.2 with
  | .variable n => if a.1.gives then some (a.1.name, n) else none
  | .value _ => none

/-- 意味: 手続きが状態 `t` で終わった後、呼び出した側 `m` に戻った状態。変数は呼び出した側のもの。手続きの中で作った一時的な関数は、`k` が真なら残り、偽なら終わる。 -/
def Memory.back (k : Bool) (m t : Memory) : Memory := { t with vars := m.vars, funs := if k then t.funs else m.funs, depth := m.depth }

/-- 意味: 手続きの引数の終わりの値を、呼び出した側の変数に入れるときの、許される値の並びかエラー。 -/
def World.Outs (m t : Memory) (l : List (String × String)) (r : Except Err (List Value)) : Prop := ∃ M xs ys, W.At t M ∧
  t.found (l.map (·.1)) = some xs ∧ m.found (l.map (·.2)) = some ys ∧ AllConvert M (xs.map (·.type)) (xs.map (·.value)) ys r

/-- 意味: 手続きの本体が `R` のように終わるときの、CALL の終わり方。RETURN は、普通の終わりと同じ。失敗したときは、値を返さない。中で作った関数が後に残るかどうかは、
決めない。 -/
def World.Returns (m : Memory) (l : List (String × String)) (R : Outcome → Prop) (o : Outcome) : Prop :=
  ∃ k, (∃ t, (R (.on t) ∨ R (.returned t)) ∧ answered (W.Outs m t l) (Assigned (m.back k t) (l.map (·.2))) o) ∨ (∃ t, R (.failed t) ∧ o = .failed (m.back k t)) ∨
    (∃ t, (R (.broke t) ∨ R (.again t)) ∧ o = .unknown) ∨ (R o ∧ o.open)

/-- 意味: 呼び出しの深さの上限。[PL] CALL: 50。 -/
def depthLimit : Nat := 50

/-- 意味: CALL の終わり方。`below` は、本体のすること。無い手続きと、深すぎる呼び出しは、失敗する。一番外側を数えるかどうかは書かれていないので、上限の 1 つ手前では、どちらも許す。 -/
def World.Calls (below : Code → Memory → Outcome → Prop) (m : Memory) (name : String) (args : List Argument) (o : Outcome) : Prop :=
  (depthLimit ≤ m.depth + 1 ∧ o = .failed m) ∨ (m.depth < depthLimit ∧ match m.procs.lookup name with
    | none => o = .failed m
    | some p => if p.params.length = args.length then
        answered (fun r => ∃ M, W.At m M ∧ All (W.Passes M m) (p.params.zip args) r) (fun r o => match r with
          | .ok vs => W.Returns m (givesBack p.params args) (below p.body { m with vars := vs, depth := m.depth + 1 }) o
          | .error _ => o = .failed m) o
      else o = .failed m)

/-- 意味: USING の値を読む名前。名前の無い値は、順番で読む。 -/
def usingName (i : Nat) : Option String → String
  | some n => "@" ++ n
  | none => "?" ++ toString i

/-- 意味: `EXECUTE IMMEDIATE` の、文字列と USING の値かエラー。文字列が NULL なら「なし」。 -/
def World.Text (m : Memory) (e : Expr) (us : List (Option String × Expr)) (r : Except Err (Option String × List Var)) : Prop := ∃ M, W.At m M ∧
  ((∃ x, W.Eval M m e (.error x) ∧ r = .error x) ∨ (∃ x, All (fun (u : Option String × Expr) => W.Eval M m u.2) us (.error x) ∧ r = .error x) ∨
    ∃ s vs, All (fun (u : Option String × Expr) => W.Eval M m u.2) us (.ok vs) ∧ (W.Eval M m e (.ok none) ∧ s = none ∨ ∃ t, W.Eval M m e (.ok (some (.str t))) ∧ s = some t) ∧
      r = .ok (s, (us.zipIdx.zip vs).map fun u => ⟨usingName (u.1.2 + 1) u.1.1.1, u.1.1.2.type, u.2⟩))

/-- 意味: INTO のある `EXECUTE IMMEDIATE` の問い合わせの、変数ごとの値かエラー。`f` は、文字列から見える状態。行が無ければ NULL、1 行ならその値、2 行以上はエラー。 -/
def World.Into (m f : Memory) (q : Stmt) (ns : List String) (r : Except Err (List Value)) : Prop := ∃ M, W.At f M ∧
  ((∃ e, W.Query M f q (.error e) ∧ r = .error e) ∨ (W.Query M f q (.ok []) ∧ r = .ok (ns.map fun _ => none)) ∨
    (∃ vs xs, W.Query M f q (.ok [vs]) ∧ m.found ns = some xs ∧ AllConvert M (q.output.map (·.2.type)) vs xs r) ∨
    ∃ rows, W.Query M f q (.ok rows) ∧ 2 ≤ rows.length ∧ r = .error .manyRows)

/-- 意味: `EXECUTE IMMEDIATE` の終わり方。文字列は、USING の値と一時テーブルだけを見て、変数を見ない。NULL と、読めない文字列は、失敗する。INTO があるのに問い合わせでなければ、失敗する。 -/
def World.Executes (below : Code → Memory → Outcome → Prop) (m : Memory) (e : Expr) (ns : List String) (us : List (Option String × Expr)) : Outcome → Prop :=
  answered (W.Text m e us) fun r o => match r with
    | .error _ => o = .failed m
    | .ok (none, _) => o = .failed m
    | .ok (some s, vs) =>
      let f := { m with vars := vs }
      match W.read f s with
      | none => o = .failed m
      | some (.query q) => if ns.length = 0 then answered (fun r => ∃ M, W.At f M ∧ W.Query M f q r) (fun r o => o = match r with
            | .ok _ => .on m
            | .error _ => .failed m) o
          else if ns.length = q.output.length then answered (W.Into m f q ns) (Assigned m ns) o
          else o = .failed m
      | some (.other p) => if ns.length = 0 then W.Returns m [] (below p f) o else o = .failed m

/-! ## Statements with other statements inside -/

/-- 意味: `R` が普通に終われば `Q` を続ける。ほかの終わり方なら、そこで終わる。 -/
def andThen (R : Outcome → Prop) (Q : Memory → Outcome → Prop) (o : Outcome) : Prop := (∃ t, R (.on t) ∧ Q t o) ∨ (R o ∧ o.stops)

/-- 意味: 失敗したら `H` を続ける。失敗のほかは、そのまま。 -/
def caught (R : Outcome → Prop) (H : Memory → Outcome → Prop) (o : Outcome) : Prop := (∃ t, R (.failed t) ∧ H t o) ∨ (R o ∧ ∀ t, o ≠ .failed t)

/-- 意味: 繰り返しの 1 回が `R` のように終わるときの、続き。普通に終わるか CONTINUE なら `Q`。BREAK なら、繰り返しが普通に終わる。 -/
def turn (R : Outcome → Prop) (Q : Memory → Outcome → Prop) (o : Outcome) : Prop :=
  (∃ t, (R (.on t) ∨ R (.again t)) ∧ Q t o) ∨ (∃ t, R (.broke t) ∧ o = .on t) ∨ (R o ∧ o.escapes)

/-- 意味: `R` の終わり方の、状態を `f` で変えたもの。 -/
def after (f : Memory → Memory) (R : Outcome → Prop) (o : Outcome) : Prop := ∃ x, R x ∧ o = x.map f

/-- 意味: 行 `l` の 1 つずつについて、`R` を順に行うこと。 -/
def rounds (R : List Value → Memory → Outcome → Prop) : List (List Value) → Memory → Outcome → Prop
  | [], m, o => o = .on m
  | r :: rs, m, o => turn (R r m) (rounds R rs) o

/-- 意味: 変数 `x` が見える間だけ `R` を行うこと。 -/
def withVar (R : Memory → Outcome → Prop) (x : Var) (m : Memory) : Outcome → Prop := after (Memory.within m.vars.length) (R { m with vars := x :: m.vars })

/-- **What a script may do from the state `m`.** `below`: what is said of a further round of a loop, of the body of a procedure and of a computed text.

意味: スクリプトを状態 `m` から実行した終わり方として、許されるもの。 -/
def Code.Step (below : Code → Memory → Outcome → Prop) : Code → Memory → Outcome → Prop
  | .skip, m => fun o => o = .on m
  | .seq p q, m => andThen (Code.Step below p m) fun t => Code.Step below q t
  | .tables cs, m => answered (fun r => ∃ M, W.At m M ∧ W.Steps M m cs m.tables r) fun r o => o = wrote m r
  | .function n d, m => fun o => o = .on { m with funs := (n, d) :: m.funs }
  | .declare ns t v, m => fun o => if ns.any (fun n => (m.var? n).isSome) then o = .failed m else
      answered (W.Declared m ns t v) (fun r o => match r with
        | .ok vs => o = .on (m.declare ((t.or (v.map (·.type))).getD default) (ns.zip vs))
        | .error _ => o = .failed m) o
  | .set n e, m => fun o => match m.var? n with
      | none => o = .failed m
      | some x => answered (fun r => ∃ M, W.At m M ∧ W.Given M m x.type e r) (fun r => Assigned m [n] (r.map fun v => [v])) o
  | .fields ns e, m => fun o => if ns.Nodup then answered (W.Fields m ns e) (Assigned m ns) o else o = .failed m
  | .ifs c yes no, m => W.Choice m c (Code.Step below yes m) (Code.Step below no m)
  | .hold n e p, m => answered (fun r => ∃ M, W.At m M ∧ W.Eval M m e r) fun r o => match r with
      | .ok v => withVar (fun t => Code.Step below p t) ⟨n, e.type, v⟩ m o
      | .error _ => o = .failed m
  | .raise _, m => fun o => o = .failed m
  | .block p, m => after (Memory.within m.vars.length) (Code.Step below p m)
  | .guarded p h, m => after (Memory.within m.vars.length) (caught (after (Memory.within m.vars.length) (Code.Step below p m)) fun t => Code.Step below h t)
  | .whilst c p, m => W.Choice m c (turn (after (Memory.within m.vars.length) (Code.Step below p m)) (below (.whilst c p))) fun o => o = .on m
  | .repeats p c, m => fun o => turn (after (Memory.within m.vars.length) (Code.Step below p m)) (fun t => W.Choice t c (fun o => o = .on t) (below (.repeats p c) t)) o ∨
      ∃ t, after (Memory.within m.vars.length) (Code.Step below p m) (.again t) ∧ below (.repeats p c) t o
  | .loop p, m => turn (after (Memory.within m.vars.length) (Code.Step below p m)) (below (.loop p))
  | .each n rows p, m => fun o => if (m.var? n).isSome then o = .failed m else answered (W.Listed m rows) (fun r o => match r with
      | .ok l => rounds (fun vs t => withVar (fun u => Code.Step below p u) ⟨n, .struct rows.fields, some (.struct vs)⟩ t) l m o
      | .error _ => o = .failed m) o
  | .leave, m => fun o => o = .broke m
  | .next, m => fun o => o = .again m
  | .return, m => fun o => o = .returned m
  | .procedure n ps p, m => fun o => o = .on { m with procs := (n, ⟨ps, p⟩) :: m.procs }
  | .call n as, m => W.Calls below m n as
  | .execute e ns us, m => W.Executes below m e ns us
  | .outside n as ts ns, m => W.Outside m n as ts ns
  | .start, m => Started m
  | .commit, m => fun o => o = if m.saved.isSome then .on { m with saved := none } else .failed m
  | .rollback, m => RolledBack m
  | .zone e, m => answered (fun r => ∃ M, W.At m M ∧ W.Eval M m e r) fun r o => match r with
      | .ok v => (W.isZone v ∧ o = .on { m with zone := v }) ∨ (¬ W.isZone v ∧ o = .failed m)
      | .error _ => o = .failed m

/-- **The meaning of a script, followed `n` deep.**

意味: 繰り返しの回数と、呼び出しと、計算した文字列を、合わせて `n` 段まで追ったときの終わり方。その先は `going`。 -/
def Code.Run : Nat → Code → Memory → Outcome → Prop
  | 0 => Code.Step W fun _ _ o => o = .going
  | n + 1 => Code.Step W (Code.Run n)

/-! ## The end of a whole script -/

/-- 意味: スクリプト全体の結果。成功か失敗の、後のテーブル。`unknown` は、意味が結果を述べないこと。 -/
inductive Result where
  | ok (tables : State)
  | error (tables : State)
  | unknown

/-- 意味: スクリプトが終わったときのテーブル。開いたままのトランザクションは、元に戻る。 -/
def Memory.settled (m : Memory) : State := match m.saved with
  | some s => s.tables
  | none => m.tables

/-- 意味: 一番外側での終わり方から、スクリプトの結果。RETURN は成功である。まだ終わっていなければ「なし」。 -/
def Outcome.result : Outcome → Option Result
  | .on m | .returned m => some (.ok m.settled)
  | .failed m => some (.error m.settled)
  | .broke _ | .again _ | .unknown => some .unknown
  | .going => none

/-- **A run that ends.**

意味: スクリプトが、状態 `m` から始めて、結果 `r` で終わりうること。 -/
def Code.Ends (p : Code) (m : Memory) (r : Result) : Prop := ∃ n o, p.Run W n m o ∧ o.result = some r

/-- 意味: どれだけ追っても終わらない実行が許されること。 -/
def Code.Forever (p : Code) (m : Memory) : Prop := ∀ n, p.Run W n m .going

end Flowtract.GoogleSql.Tree.Reference
