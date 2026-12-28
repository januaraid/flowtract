import Flowtract.GoogleSql.Core.Fn

/-!
# Flowtract.GoogleSql.Core.Contract — external calls and what a project declares about them

A function without a rigorous meaning in Flowtract (`Core.Fn`) — a machine learning or AI
function, a remote function, a user-defined function — is an **external call**. What it returns
is not defined here but is part of the run: `World.ext` gives, for every call, an outcome. A
call is identified by its place (`Site`: node, place in the plan, number of the row, group or
partition), the callee and its arguments (`Args`). So by itself nothing is known: two calls
with equal arguments may give different results, and any call may fail.

A project may **declare** a contract (`Contract`): the types of the call, and clauses that say
what is known. A goal speaks about every world that conforms to the declared contracts
(`World.Conforms`). What a contract does not say is not available to a proof. For `VECTOR_SEARCH` alone, where the project declares nothing, two properties
taken from the documentation of BigQuery stand in the same form (`Clause.searched`, `Translate.withSearches`).

**One shape for every form.** The arguments of a call are constants and a table, the result is
a table:

* scalar function: one row of arguments, one row with one value;
* aggregate function: the argument rows of a group, one row with one value;
* window function: the argument rows of a partition in their order, one value per row;
* table function computed row by row: one input row, the new columns of its output rows;
* table function in general: the input table, the output table;
* table function of several tables, or of none: the rows of all input tables, each with the number of
  its table (`Form.unite`), and the output table.

**A contract that nothing can satisfy, or two contracts for one callee that contradict each
other,** make every goal true, and nothing in a goal shows it. So a proof of the goal is not an
established verification: `Closure.Established` also requires that every contract is
`Contract.Realizable` and that the callees are distinct (`Decls.Sound`), and one world and input
that meet all premises together. `World.exists_conforming` proves that contracts declared so have
a conforming world.

Flowtract adds no contract by itself. That a contract is true of the real function is never
proved here: it has to be confirmed outside.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 外部呼び出しの相手。関数の名前と、モデルを引数に取る関数ではそのモデルの名前。

1 つの関数に、引数の型や名前の違う契約を 2 つ以上書くときは、契約ごとに別の `variant` を付けて見分ける。`variant` は書いた人が決める
目印で、関数の名前ではない。別の目印の契約どうしの間には、同じ引数なら同じ結果という約束も及ばない。ノードのスクリプトが作る
JavaScript の一時的な関数（`temp:p.d.t:f`）では、目印は、読み込むファイルの場所と、引数の名前と、関数のコードである（`Tree.codeKey?`）。
ジョブの後にも残る関数を、依存閉包の文が作るなら、目印は、`definition` の行と、その後の、関数を作る文である（`Translate.definitionOf?`）。

例: `ML.PREDICT` をモデル `ml.churn` で呼ぶなら `{ fn := "ML.PREDICT", model := some "ml.churn" }`。 -/
structure Callee where
  fn : String
  model : Option String := none
  variant : String := ""
  deriving DecidableEq, Repr

/-- 意味: 実行計画の中の場所。外部呼び出しは、起こる場所ごとに見分ける。ノードの名前と、計画の中の位置（行・グループ・区画の番号を
含む）。`above` は、その場所の行を、上にある条件や結合が落としうること（`Site.under`）。 -/
structure Site where
  node : String
  place : List Nat
  above : Bool
  deriving DecidableEq, Repr

/-- 意味: ノードの問い合わせの、いちばん上の場所。上には何も無い。 -/
abbrev Site.top (node : String) : Site := ⟨node, [], false⟩

def Site.at (s : Site) (i : Nat) : Site := { s with place := i :: s.place }

/-- 意味: 同じ場所。`b` なら、その行を上の条件や結合が落としうる。 -/
def Site.under (s : Site) (b : Bool) : Site := { s with above := b || s.above }

@[simp] theorem Site.under_node (s : Site) (b : Bool) : (s.under b).node = s.node := rfl
@[simp] theorem Site.under_place (s : Site) (b : Bool) : (s.under b).place = s.place := rfl
@[simp] theorem Site.at_node (s : Site) (i : Nat) : (s.at i).node = s.node := rfl
@[simp] theorem Site.at_above (s : Site) (i : Nat) : (s.at i).above = s.above := rfl
@[simp] theorem Site.under_above (s : Site) (b : Bool) : (s.under b).above = (b || s.above) := rfl
@[simp] theorem Site.under_false (s : Site) : s.under false = s := rfl
theorem Site.under_at_comm (s : Site) (b : Bool) (i : Nat) : (s.under b).at i = (s.at i).under b := rfl
theorem Site.under_under (s : Site) (a b : Bool) : (s.under a).under b = s.under (b || a) := by
  simp only [Site.under, Bool.or_assoc]
theorem Site.under_of_above {s : Site} {b : Bool} (h : s.above = true) : s.under b = s := by
  cases s; cases h; simp [Site.under]

/-- 意味: 外部呼び出しの引数。定数の引数（オプションなど）と、引数の行の並び。 -/
structure Args where
  consts : Row
  rows : Table
  deriving DecidableEq

/-- **A world**: what a run does not determine by itself — the environment and the outcome of
every external call.

意味: 実行の環境と、すべての外部呼び出しの結果。どの呼び出しがどう答えるかは、場所ごとに自由である。 -/
structure World where
  env : Env
  ext : Site → Callee → Args → Except Err Table

/-! ## Declarations -/

/-- 意味: 外部呼び出しの形と型。`rowwise` は、入力の行ごとに出力の行を返す表関数で、`out` は入力の列に加わる
列。`table` は、入力のテーブル全体から出力のテーブルを返す表関数。`tables` は、2 つ以上の表を受け取るか、表を受け取らない表関数。表ごとに
列の型を並べる。 -/
inductive Form where
  | scalar (params : List SqlType) (ret : SqlType)
  | aggregate (params : List SqlType) (ret : SqlType)
  | window (params : List SqlType) (ret : SqlType)
  | rowwise (input : List SqlType) (out : List (String × SqlType))
  | table (input : List SqlType) (out : List (String × SqlType))
  | tables (inputs : List (List SqlType)) (out : List (String × SqlType))
  deriving DecidableEq, Repr

namespace Form

/-- 意味: 2 つ以上の表を 1 つの表として渡すときの、列の型。先頭は表の番号（0 から）で、その後に、すべての表の列が表の順に並ぶ。 -/
def united (inputs : List (List SqlType)) : List SqlType := .int64 :: inputs.flatten

/-- The types of an argument row. -/
def input : Form → List SqlType
  | scalar ps _ | aggregate ps _ | window ps _ => ps
  | rowwise i _ | table i _ => i
  | tables is _ => united is

/-- The types of a result row. -/
def output : Form → List SqlType
  | scalar _ t | aggregate _ t | window _ t => [t]
  | rowwise _ o | table _ o | tables _ o => o.map (·.2)

/-- One call has exactly one argument row. -/
def oneRow : Form → Bool
  | scalar .. | rowwise .. => true
  | _ => false

/-- 意味: 式の中で呼ぶ形（`scalar`、`aggregate`、`window`）であること。`input` は、呼び出しの引数の型である。表を受け取る形では、`input` は表の列の型である。 -/
def inExpression : Form → Bool
  | scalar .. | aggregate .. | window .. => true
  | _ => false

/-- The order of the argument rows matters. -/
def ordered : Form → Bool
  | window .. => true
  | _ => false

/-- 意味: 入力の全体に対する表関数（`table` と `tables`）の、受け取る表の列の型と、出力の列。ほかの形では「なし」。 -/
def whole? : Form → Option (List SqlType × List (String × SqlType))
  | table i o => some (i, o)
  | tables is o => some (united is, o)
  | _ => none

theorem whole_spec {f : Form} {i : List SqlType} {o : List (String × SqlType)} (h : f.whole? = some (i, o)) :
    f.input = i ∧ f.output = o.map (·.2) ∧ f.oneRow = false := by
  cases f <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

/-- 意味: 表 `ts` を 1 つにまとめた表。表 `i` の行は、番号 `i` と、その表の列を持ち、ほかの表の列は NULL になる。`b` は、前の表の列の数。 -/
def unite : (i b : Nat) → List (List SqlType) → List Table → Table
  | i, b, ts :: tss, t :: us =>
    t.map (fun r => some (.int i) :: (List.replicate b none ++ (r ++ List.replicate tss.flatten.length none))) ++ unite (i + 1) (b + ts.length) tss us
  | _, _, _, _ => []

/-- 意味: 呼び出しに渡された表 `ts` を、外部の処理が受け取る 1 つの表にしたもの。`tables` のほかの形は、表をちょうど 1 つ受け取る。 -/
def handed : Form → List Table → Option Table
  | tables is _, ts => if ts.length = is.length then some (unite 0 0 is ts) else none
  | _, [t] => some t
  | _, _ => none

end Form

/-- Where equal arguments give equal results.

意味: 引数が同じなら結果も同じだと言える範囲。1 つの文（ノード）の中か、1 回の実行の全体か。別の実行との間は、
どちらでも言わない。対象が、テーブルを読むビューであるとき、実行の後にそのビューを読むことは、実行に含まれない。

* `apart` — `run` の約束から、実行の後の読み取りを除いたもの。ノード `reader` がその読み取りであり、約束は、ほかのノードの全体の中と、読み取りの中とで、
  別々に成り立つ。契約を書く人は使わない。対象がそのようなビューのとき、変換が、契約の `run` の代わりに証明目標に置く（`Same.apart`）。 -/
inductive Scope where
  | statement
  | run
  | apart (reader : String)
  deriving DecidableEq, Repr

def Scope.Covers : Scope → Site → Site → Prop
  | .statement, a, b => a.node = b.node
  | .run, _, _ => True
  | .apart n, a, b => a.node = n ↔ b.node = n

/-- The clause speaks of the nodes of two calls, not of their places in the plan. -/
theorem Scope.Covers.of_node {k : Scope} {s s' t t' : Site} (h : k.Covers s s') (e : t.node = s.node) (e' : t'.node = s'.node) : k.Covers t t' := by
  cases k with
  | statement => exact e.trans (Eq.trans h e'.symm)
  | run => trivial
  | apart n => show t.node = n ↔ t'.node = n; rw [e, e']; exact h

/-- The clause "same result for equal arguments". `columns`: the positions of the argument
columns that decide it (none: all of them). -/
structure Same where
  scope : Scope
  columns : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- **The clause where the node `n` is a reading after the run**: a promise about the run says nothing about that reading and the run together.

意味: ノード `n` が、実行の後の読み取りであるときの約束。1 つの文の中の約束は、そのままである。 -/
def Same.apart (n : String) (s : Same) : Same :=
  { s with scope := match s.scope with | .statement => .statement | .run | .apart _ => .apart n }

/-- The clause as the author wrote it. -/
def Same.declared (s : Same) : Same := { s with scope := match s.scope with | .apart _ => .run | k => k }

/-- 意味: 結果の行数の範囲。`max` が無ければ上限は無い。 -/
structure RowCount where
  min : Nat := 0
  max : Option Nat := none
  deriving DecidableEq, Repr

def RowCount.has (n : RowCount) (k : Nat) : Prop := n.min ≤ k ∧ ∀ m, n.max = some m → k ≤ m

/-- Where a row-by-row table function puts its new columns.

意味: 行ごとの表関数の結果で、新しい列が入力の表の列の前に来るか、後に来るか。 -/
inductive Placement where
  | before
  | after
  deriving DecidableEq, Repr

/-- 意味: スクリプトが呼び出す処理の結果の行き先。`table` は、処理が行だけを変えるテーブル `name` の、処理の後の行の全部。列、型、NOT NULL、長さ、桁数、既定の値、丸め方、分割、
クラスタ化、設定、キーは、処理の前のままである。`newTable` は、処理が作るか作り直すテーブル `name` の、処理の後の行の全部。処理の前の列や設定は、何も残らない。`result` は、`CALL` では引数、`EXECUTE IMMEDIATE … INTO`
では変数で、`place` は、その順番（先頭が 0）。`nothing` は、どのテーブルも変数も変えないこと。失敗しうることは、ほかと同じく契約の条項が述べる。 -/
inductive Gives where
  | table (name : String)
  | newTable (name : String)
  | result (place : Nat)
  | nothing
  deriving DecidableEq, Repr

/-- 意味: 処理が書くテーブル。変数に入れるか、何も書かないなら「なし」。 -/
def Gives.table? : Gives → Option String
  | .table t | .newTable t => some t
  | .result _ | .nothing => none

/-- 意味: 処理がテーブルを作るか、作り直すこと。 -/
def Gives.makes : Gives → Bool
  | .newTable _ => true
  | _ => false

/-- **One effect of processing that a script calls and whose text is not known** — a procedure made elsewhere, or a text of `EXECUTE IMMEDIATE` that cannot be
computed. The content is the result of the function of the contract, which is a name of the author's own. All contracts with the same `statement` together are the
declaration of **everything** the processing does; that nothing is missing is confirmed outside.

意味: 契約が述べる効果 1 つ。

* `statement` — 処理。手続きの名前か、書かれたままの `EXECUTE IMMEDIATE` の文
* `reads` — 契約の関数の入力になるテーブル。引数だけから決まるなら、書かない
* `gives` — 結果の行き先

契約の関数の入力は、`reads` のテーブルを順に、最後に、処理に渡した引数を列とする 1 行のテーブル（引数が無ければ、そのテーブルも無い）。形は `Form.tables`。読むテーブルが 1 つ以下なら
`Form.table` でもよく、そのときは 1 つのテーブルの中で、読むテーブルの列の後に引数を並べる。どちらでも `Contract.inputs` は、列と引数の名前を、同じ順に並べたもの。 -/
structure OutsideEffect where
  statement : String
  reads : List String := []
  gives : Gives
  deriving DecidableEq, Repr

/-- 意味: 契約が定数の引数に述べる値。真偽、整数、文字列のどれか。 -/
inductive FixedValue where
  | bool (b : Bool)
  | int (i : Int)
  | text (s : String)
  deriving DecidableEq, Repr

/-- 意味: 契約が述べる、定数の引数 1 つの値。

* `arg` — `Contract.consts` の中での位置（先頭が 0）
* `field` — 引数が STRUCT のときの、項目の名前。引数そのものの値なら、空文字列
* `value` — 値

例: `top_k => 5` は、`top_k` が 2 番目の定数の引数なら `⟨1, "", .int 5⟩`。`STRUCT(TRUE AS flatten_json_output)` は `⟨0, "flatten_json_output", .bool true⟩`。 -/
structure Fixed where
  arg : Nat
  field : String := ""
  value : FixedValue
  deriving DecidableEq, Repr

def FixedValue.is : FixedValue → Value → Bool
  | .bool b, some (.bool a) => a = b
  | .int i, some (.int a) => a = i
  | .text s, some (.str a) => a = s
  | _, _ => false

/-- 意味: 型が `ts` である定数の引数の値 `vs` が、`x` の述べる値を持つこと。STRUCT の項目の名前は、大文字と小文字を区別しない。NULL は、どの値でもない。 -/
def Fixed.met (x : Fixed) (ts : List SqlType) (vs : Row) : Bool :=
  if x.field = "" then vs[x.arg]?.any x.value.is
  else match ts[x.arg]?, vs[x.arg]? with
    | some (.struct fs), some (some (.struct ws)) =>
      let here := (fs.zip ws).filter fun p => p.1.1.toLower = x.field.toLower
      !here.isEmpty && here.all fun p => x.value.is p.2
    | _, _ => false

/-- **A contract**: what a project declares about an external call. Only the types are
required. Every other clause has a default that says nothing.

意味: 外部呼び出しについて、プロジェクトが宣言する契約。型のほかは、書かなければ何も約束しない。

* `inputs` — 入力の表の列の名前。`form` の入力の型と同じ順に並べる。表を受け取る関数は列を名前で読むので、変換は、呼び出しに渡す表の
  列の名前と順序がこれと一致することを確かめる。同じ型の 2 つの列が入れ替わったまま、契約が別の列について読まれることを防ぐ。中核の
  意味には影響しない。行ごとの表関数（`rowwise`）では、契約が述べる列だけを並べる。呼び出しに渡す表がほかの列を持っていてもよく、
  それらの列は、そのまま結果に写る。
  表関数でない関数では、引数の名前を、関数の書き方の順に並べる（`AI.GENERATE` の `prompt`、`connection_id` など）。最初の引数は、名前を付けずに渡しても
  よい。ほかの名前のある引数は、名前を付けて渡す。名前の無い引数は、空文字列にする。すべての引数が名前を持たなければ、書かなくてよい。
* `placement` — 行ごとの表関数の結果で、新しい列が入力の表の列の前に来るか、後に来るか。参照文書が順序を定めていない関数では書かない。
  書かなければ、変換は、文が結果の列を名前で読むときだけ、呼び出しを受け付ける（`SELECT *` は断る）。中核の意味には影響せず、変換が
  列を並べるときに使う。
* `options` — 表関数の、定数の引数の名前。`consts` と同じ順に並べる。`top_k => 5` のように名前を付けて渡す引数がある関数で書く。名前の無い引数は、
  空文字列にする。変換は、ちょうどこれらの引数を渡す呼び出しだけに契約を使う。表関数でない関数では、引数の名前を `inputs` に書く。
  データセットの中の表関数では、`consts` を書かずに `options` を書くと、引数は定数でなくてよい。引数の値は、最後の入力の表のただ 1 行として渡る。`options` には、その表の列の
  名前を同じ順に書く。例: 引数 `n` だけの関数は、`form := .table [.int64] …`、`inputs := ["n"]`、`options := ["n"]`。
* `fixed` — 表関数の、定数の引数の値のうち、契約が前提とするもの。結果の列や行数を決める値（`flatten_json_output`、`top_k`）は、ここに書く。変換は、
  これらの値をそのまま渡す呼び出しだけに契約を使う。
* `rows` — 表関数の、1 回の呼び出しが返す行数の範囲。
* `same` — 引数が同じなら結果も同じこと。書かなければ、同じ引数でも結果は変わりうる。
* `allows` — 引数に対して返りうる結果。書かなければ、型の合うどんな値も（NULL も）返りうる。
* `fails` — 失敗しうる引数。書かなければ、どの引数でも失敗しうる。
* `effect` — 契約が、スクリプトが呼び出す処理（手続き、分からない文字列）の効果を述べるなら、それがどの文の、どんな効果か。関数の契約では書かない。
* `about` — 相手が、値を定めきっていない組み込み関数（`Fns`）なら、その関数（`Contract.knows`）。Flowtract が、相手の名前と引数の型から決めて、証明目標に置く。書く人は書かない。
  このとき契約は、外部の呼び出しでなく、その関数の値についての約束になる。分かっていることは、契約があってもすべてそのまま成り立つ。
  値でなく関数で持つのは、契約が 1 つも無いことの証明（`nofun`）で、Lean が関数の種類ごとに場合分けするのを避けるためである。 -/
structure Contract where
  callee : Callee
  form : Form
  consts : List SqlType := []
  options : List String := []
  fixed : List Fixed := []
  inputs : List String := []
  placement : Option Placement := none
  rows : RowCount := {}
  same : Option Same := none
  allows : Args → Table → Prop := fun _ _ => True
  fails : Args → Prop := fun _ => True
  effect : Option OutsideEffect := none
  about : Unit → Option BuiltinFn := fun _ => none

namespace Contract

/-- 意味: 契約の相手である、値を定めきっていない組み込み関数。相手が外部の処理なら「なし」。 -/
def knows (c : Contract) : Option BuiltinFn := c.about ()

/-- 意味: 変換が、行ごとの表関数の新しい列を並べる位置。契約が述べていなければ、入力の列の後とする。そのときは、文がこの順序に依らないことを、
変換が別に確かめる。 -/
def place (c : Contract) : Placement := c.placement.getD .after

/-- 意味: 定数の引数の値 `vs` が、契約の述べる値のすべてを持つこと。 -/
def meets (c : Contract) (vs : Row) : Bool := c.fixed.all (·.met c.consts vs)

/-- The arguments have the declared types. The analyzer resolves the call; that the
declaration agrees with it is checked by the product.

意味: 引数が、宣言した型と形に合っている。 -/
def TypedArgs (c : Contract) (a : Args) : Prop :=
  a.consts.Typed c.consts ∧ (∀ r ∈ a.rows, r.Typed c.form.input) ∧ (c.form.oneRow = true → a.rows.length = 1)

/-- The result has the declared types and number of rows.

意味: 結果が、宣言した型と行数に合っている。 -/
def Shape (c : Contract) (a : Args) (t : Table) : Prop :=
  (∀ r ∈ t, r.Typed c.form.output) ∧
  match c.form with
  | .scalar .. | .aggregate .. => t.length = 1
  | .window .. => t.length = a.rows.length
  | .rowwise .. | .table .. | .tables .. => c.rows.has t.length

/-- 意味: 契約が、この引数に対して許す結果。成功なら型と行数と `allows`、失敗なら `fails` を満たす。 -/
def Permits (c : Contract) (a : Args) : Except Err Table → Prop
  | .ok t => c.Shape a t ∧ c.allows a t
  | .error e => e = .external ∧ c.fails a

def _root_.Flowtract.GoogleSql.Core.Same.key (s : Same) (r : Row) : Row :=
  match s.columns with
  | none => r
  | some is => is.map fun i => r.getD i none

/-- The clause `same` speaks about these two calls. The rows of a group or of an input table
are a bag, those of a window partition a list. -/
def Alike (c : Contract) (s : Same) (a b : Args) : Prop :=
  a.consts = b.consts ∧
    if c.form.ordered then a.rows.map s.key = b.rows.map s.key else (a.rows.map s.key).Perm (b.rows.map s.key)

/-- Two results count as the same: equal lists for a window, equal bags otherwise. -/
def SameResult (c : Contract) (t u : Table) : Prop := if c.form.ordered then t = u else t.Perm u

theorem alike_refl (c : Contract) (s : Same) (a : Args) : c.Alike s a a := by
  unfold Alike; split <;> simp

theorem alike_symm {c : Contract} {s : Same} {a b : Args} (h : c.Alike s a b) : c.Alike s b a := by
  unfold Alike at *; split at h
  · rename_i ho; simp only [ho, ↓reduceIte]; exact ⟨h.1.symm, h.2.symm⟩
  · rename_i ho; simp only [ho]; exact ⟨h.1.symm, h.2.symm⟩

theorem alike_trans {c : Contract} {s : Same} {a b d : Args} (h : c.Alike s a b) (h' : c.Alike s b d) :
    c.Alike s a d := by
  unfold Alike at *; split at h
  · rename_i ho; simp only [ho, ↓reduceIte] at h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  · rename_i ho; simp only [ho] at h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem sameResult_refl (c : Contract) (t : Table) : c.SameResult t t := by
  unfold SameResult; split <;> simp

/-- 意味: 値を 1 つ返す組み込み関数の結果を、契約の述べる形（1 行 1 列の表か、失敗）にしたもの。どの失敗も、ただ失敗とする。 -/
def _root_.Flowtract.GoogleSql.Core.answered : Except Err Value → Except Err Table
  | .ok v => .ok [[v]]
  | .error _ => .error .external

/-- **What a contract adds to the facts of a function of `BuiltinFn`.** The facts are part of `Fns` and hold with every contract.

意味: 引数 `vs` に対する、契約の相手の関数の結果 `r` が、契約に合うこと。契約の引数の型に合わない引数については、何も述べない。 -/
def Suits (c : Contract) (vs : Row) (r : Except Err Value) : Prop :=
  ∀ ps u, c.form = .scalar ps u → vs.Typed ps → c.Permits ⟨[], [vs]⟩ (answered r)

/-- **What a world must do to conform to a contract.**

意味: 世界が契約に従うこと。型の合うどの呼び出しの結果も契約が許すもので、`same` を宣言していれば、その範囲で
引数が同じ 2 つの呼び出しがどちらも成功したとき、結果は同じである。相手が、値を定めきっていない組み込み関数（`knows`）なら、その関数の、型の合う
どの引数での値も、契約が許すものである。 -/
structure Holds (c : Contract) (w : World) : Prop where
  permits : ∀ s a, c.TypedArgs a → c.Permits a (w.ext s c.callee a)
  same : ∀ k, c.same = some k → ∀ s s' a b t u, k.scope.Covers s s' → c.TypedArgs a → c.TypedArgs b →
    c.Alike k a b → w.ext s c.callee a = .ok t → w.ext s' c.callee b = .ok u → c.SameResult t u
  known : ∀ f, c.knows = some f → ∀ vs, c.Suits vs (w.env.fns.value f vs)

/-- **The contract can be satisfied**: for every well-typed argument some outcome is permitted
— and, where equal arguments must give equal results, one outcome that is permitted for all
arguments that count as equal.

意味: 契約が満たせること。型の合うどの引数にも、許される結果（値か失敗）が少なくとも 1 つある。`same` を宣言して
いれば、同じとみなす引数のすべてに共通して許される結果がある。相手が、値を定めきっていない組み込み関数（`knows`）なら、契約の型は、その関数の型であり、
型の合うどの引数にも、分かっていることと契約の両方に合う結果がある。 -/
def Realizable (c : Contract) : Prop :=
  match c.knows with
  | some f => c.same = none ∧ c.consts = [] ∧ ∃ ps u, c.form = .scalar ps u ∧ f.sig ps = some u ∧ ∀ vs, Row.Typed vs ps →
      match f.entry.known vs with
      | some r => c.Permits ⟨[], [vs]⟩ (answered r)
      | none => ∃ r, f.entry.Allows vs r ∧ c.Permits ⟨[], [vs]⟩ (answered r)
  | none => match c.same with
    | none => ∀ a, c.TypedArgs a → ∃ o, c.Permits a o
    | some k => ∀ a, c.TypedArgs a → ∃ o, ∀ b, c.TypedArgs b → c.Alike k a b → c.Permits b o

/-- 意味: 満たせる契約では、型の合うどの引数にも、許される結果がある。`same` を宣言していれば、同じとみなす引数のすべてに共通して許される結果がある。 -/
theorem Realizable.answers {c : Contract} (h : c.Realizable) :
    match c.same with
    | none => ∀ a, c.TypedArgs a → ∃ o, c.Permits a o
    | some k => ∀ a, c.TypedArgs a → ∃ o, ∀ b, c.TypedArgs b → c.Alike k a b → c.Permits b o := by
  unfold Realizable at h
  split at h
  · obtain ⟨h1, h2, ps, u, h3, -, h4⟩ := h
    simp only [h1]
    rintro ⟨cs, rows⟩ ⟨t1, t2, t3⟩
    simp only [h2, h3, Form.input, Form.oneRow, forall_const] at t1 t2 t3
    obtain ⟨vs, rfl⟩ := List.length_eq_one_iff.1 t3
    have : cs = [] := by cases cs with | nil => rfl | cons => cases t1
    subst this
    have h := h4 vs (t2 vs (List.mem_singleton.2 rfl))
    split at h
    · exact ⟨_, h⟩
    · obtain ⟨r, -, h⟩ := h; exact ⟨_, h⟩
  · exact h

/-- `c'` promises no more than `c`. -/
structure Weaker (c' c : Contract) : Prop where
  callee : c'.callee = c.callee
  typed : ∀ a, c'.TypedArgs a → c.TypedArgs a
  permits : ∀ a o, c'.TypedArgs a → c.Permits a o → c'.Permits a o
  same : ∀ k, c'.same = some k → c.same = some k ∧ c'.form = c.form
  knows : ∀ f, c'.knows = some f → c.knows = some f ∧ ∀ vs r, c.Suits vs r → c'.Suits vs r

end Contract

/-- 意味: 契約 `c` のうち、1 回の実行の全体についての約束から、実行の後の読み取りであるノード `n` を除いたもの。ほかの条項は、そのままである。 -/
def Contract.apart (n : String) (c : Contract) : Contract := { c with same := c.same.map (·.apart n) }

/-- 意味: `SAFE.` を付けて呼ぶ関数 `f` を、付けない呼び出しと見分ける相手。 -/
def Callee.guarded (f : Callee) : Callee := { f with variant := "SAFE." ++ f.variant }

/-- 意味: `SAFE.` を付けた呼び出しの答え。付けない呼び出しが失敗すれば、値が NULL の 1 行 1 列。成功すれば、その答えのまま。 -/
def Answer.guarded : Except Err Table → Except Err Table
  | .ok t => .ok t
  | .error _ => .ok [[none]]

/-- **The contract of a call written with `SAFE.`**, made from the contract of the function: NULL exactly where the contract permits a failure, and otherwise what it permits. The function
without `SAFE.` and with it are two callees; that both give the same value for the same argument is not said, which only makes a goal ask for more.

意味: 値を 1 つ返す関数の契約 `c` から作った、`SAFE.` を付けた呼び出しの契約。`c` が失敗を許す引数では、結果が NULL でもよい。そのほかに返りうるのは、`c` が許す値だけである。
この呼び出しは失敗しない。 -/
def Contract.guarded (c : Contract) : Contract :=
  { c with
    callee := c.callee.guarded
    allows := fun a t => c.allows a t ∨ (c.fails a ∧ t = [[none]])
    fails := fun _ => False }

/-- 題名: `SAFE.` を付けた呼び出しの契約は、付けない呼び出しの答えの、失敗だけを NULL に替えたものを許し、それだけを許す

**Exactly in place of a permitted failure**: the made contract permits what a permitted answer becomes when its failure is NULL, and nothing else.

変数:
* `c` — 値を 1 つ返す関数の契約
* `a` — 引数
* `o` — 付けない呼び出しの答え
* `o'` — `SAFE.` を付けた呼び出しの答え -/
theorem Contract.guarded_permits {c : Contract} (hf : ∃ ps t, c.form = .scalar ps t) (a : Args) (o' : Except Err Table) :
    c.guarded.Permits a o' ↔ ∃ o, c.Permits a o ∧ o' = Answer.guarded o := by
  obtain ⟨ps, u, hf⟩ := hf
  have hs : c.Shape a [[none]] := by
    unfold Contract.Shape
    rw [hf]
    exact ⟨fun r hr => by cases List.mem_singleton.1 hr; exact ⟨trivial, trivial⟩, rfl⟩
  constructor
  · intro h
    match o', h with
    | .error _, h => exact h.2.elim
    | .ok t, ⟨h1, .inl h2⟩ => exact ⟨.ok t, ⟨h1, h2⟩, rfl⟩
    | .ok _, ⟨_, .inr ⟨h2, h3⟩⟩ => exact ⟨.error .external, ⟨rfl, h2⟩, by rw [h3]; rfl⟩
  · rintro ⟨o, h, rfl⟩
    match o, h with
    | .ok t, ⟨h1, h2⟩ => exact ⟨h1, .inl h2⟩
    | .error _, ⟨_, h2⟩ => exact ⟨hs, .inr ⟨h2, rfl⟩⟩

/-- 題名: `SAFE.` を付けた呼び出しの契約に従う世界では、その呼び出しは失敗せず、結果は、関数の契約が許す値か、関数の契約が失敗を許す引数での NULL である

変数:
* `c` — 値を 1 つ返す関数の契約
* `w` — 外部の処理の世界
* `s` — 呼び出しの場所
* `a` — 引数 -/
theorem Contract.guarded_answers {c : Contract} {w : World} (h : c.guarded.Holds w) (s : Site) {a : Args} (ha : c.TypedArgs a) :
    ∃ t, w.ext s c.callee.guarded a = .ok t ∧ (c.Permits a (.ok t) ∨ (c.fails a ∧ t = [[none]])) := by
  have h := h.permits s a ha
  change c.guarded.Permits a (w.ext s c.callee.guarded a) at h
  cases hr : w.ext s c.callee.guarded a with
  | error e => rw [hr] at h; exact h.2.elim
  | ok t => rw [hr] at h; exact ⟨t, rfl, h.2.imp_left fun x => ⟨h.1, x⟩⟩

/-- 題名: 関数の契約が満たせるなら、`SAFE.` を付けた呼び出しの契約も満たせる

変数:
* `c` — 値を 1 つ返す関数の契約 -/
theorem Contract.guarded_realizable {c : Contract} (hf : ∃ ps t, c.form = .scalar ps t) (hk : c.knows = none) (h : c.Realizable) : c.guarded.Realizable := by
  have hk' : c.guarded.knows = none := hk
  unfold Contract.Realizable at h ⊢
  rw [hk] at h
  rw [hk']
  have go : ∀ {a o}, c.Permits a o → c.guarded.Permits a (Answer.guarded o) := fun h => (guarded_permits hf _ _).2 ⟨_, h, rfl⟩
  have hs : c.guarded.same = c.same := rfl
  dsimp only at h ⊢
  rw [hs]
  split at h
  · exact fun a ha => let ⟨o, ho⟩ := h a ha; ⟨_, go ho⟩
  · exact fun a ha => let ⟨o, ho⟩ := h a ha; ⟨_, fun b hb hab => go (ho b hb hab)⟩

/-- 意味: 世界が、宣言されたすべての契約に従うこと。 -/
def World.Conforms (w : World) (cs : List Contract) : Prop := ∀ c ∈ cs, c.Holds w

/-! ## What the declarations guarantee, and what they do not -/

/-- 題名: 契約がどれも満たせ、値を定めきっていない組み込み関数ごとに 1 つまでなら、分かっていることのすべてに合い、契約のすべてにも合う関数の値がある

**Facts and contracts have functions that fit both.**

意味: 値を定めきっていない組み込み関数ごとに 1 つの、満たせる契約なら、分かっていることのすべてに合い、契約のすべてにも合う関数の値がある。分かっていることに合うことは、`Fns` の定義の一部である。

変数:
* `F` — 元の関数の値。そのような契約が 1 つも無ければ、これを変えない
* `cs` — 契約
* `c` — 契約の 1 つ
* `f` — 契約の相手の関数
* `vs` — 引数 -/
theorem Fns.exists_suiting (F : Fns) {cs : List Contract} (hk : (cs.filterMap (·.knows)).Nodup) (hr : ∀ c ∈ cs, c.Realizable) :
    ∃ G : Fns, ((∀ c ∈ cs, c.knows = none) → G = F) ∧ ∀ c ∈ cs, ∀ f, c.knows = some f → ∀ vs, c.Suits vs (G.value f vs) := by
  classical
  let good (f : BuiltinFn) (vs : List Value) (r : Except Err Value) : Prop :=
    f.entry.Allows vs r ∧ ∀ c ∈ cs, c.knows = some f → c.Suits vs r
  have one : ∀ {f : BuiltinFn} {c d : Contract}, c ∈ cs → d ∈ cs → c.knows = some f → d.knows = some f → c = d := by
    clear hr good
    intro f c d hc hd h1 h2
    induction cs with
    | nil => cases hc
    | cons x xs ih =>
      have there : ∀ {y : Contract}, y ∈ xs → y.knows = some f → f ∈ xs.filterMap (·.knows) := fun hy e => List.mem_filterMap.2 ⟨_, hy, e⟩
      have rest : (xs.filterMap (·.knows)).Nodup := by
        cases hx : x.knows with
        | none => simpa [hx] using hk
        | some g => simp only [List.filterMap_cons, hx, List.nodup_cons] at hk; exact hk.2
      rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
      · rfl
      · simp only [List.filterMap_cons, h1, List.nodup_cons] at hk; exact absurd (there hd' h2) hk.1
      · simp only [List.filterMap_cons, h2, List.nodup_cons] at hk; exact absurd (there hc' h1) hk.1
      · exact ih rest hc' hd'
  let app (f : BuiltinFn) (vs : List Value) : Except Err Value := if h : ∃ r, good f vs r then (if (∀ c ∈ cs, c.knows ≠ some f) then F.app f vs else h.choose) else F.app f vs
  refine ⟨⟨app, fun f ts u vs hs ht => ?_, fun f vs x h => ?_⟩, fun hn => ?_, fun c hc f hf vs => ?_⟩
  · simp only [app]; repeat' split
    · exact F.allowed f ts u vs hs ht
    · rename_i h _; exact h.choose_spec.1
    · exact F.allowed f ts u vs hs ht
  · simp only [app] at h; repeat' split at h
    · exact F.error f vs x h
    · rename_i h' _; exact (h ▸ h'.choose_spec.1).error
    · exact F.error f vs x h
  · have : app = F.app := by
      funext f vs
      have : ∀ c ∈ cs, c.knows ≠ some f := fun c hc e => by rw [hn c hc] at e; cases e
      simp only [app]; repeat' split
      all_goals first | rfl | contradiction
    cases F; simp only [Fns.mk.injEq]; exact this
  · have h := hr c hc
    simp only [Contract.Realizable, hf] at h
    obtain ⟨-, -, ps, u, h1, h2, h3⟩ := h
    intro ps' u' e ht
    rw [h1] at e; cases e
    have h := h3 vs ht
    unfold Fns.value
    split at h
    · rename_i r hr'; simp only [hr']; exact h
    · rename_i hr'
      obtain ⟨r, h4, h5⟩ := h
      have hg : ∃ r, good f vs r := ⟨r, h4, fun d hd e => by
        cases one hc hd hf e
        intro qs v e' _; rw [h1] at e'; cases e'; exact h5⟩
      have : ¬ ∀ c ∈ cs, c.knows ≠ some f := fun hn => hn c hc hf
      simp only [hr', app, hg, this, ↓reduceDIte, ↓reduceIte]
      exact hg.choose_spec.2 c hc hf _ _ h1 ht

/-- 題名: 相手ごとに 1 つの、満たせる契約だけなら、すべてに従う世界がどの実行環境にもある

**Realizable contracts have a conforming world**: a goal about all conforming worlds is
never true for want of one.

**満たせる契約だけを、呼び出しの相手ごとに 1 つ宣言したなら、どの時刻にも、すべての契約に従う世界がある。**
組み込み関数の値についての契約が無ければ、関数の値も、選んだとおりである。 -/
theorem World.exists_conforming (env : Env) {cs : List Contract} (hn : (cs.map (·.callee)).Nodup)
    (hr : ∀ c ∈ cs, c.Realizable) (hk : (cs.filterMap (·.knows)).Nodup) :
    ∃ w : World, w.env.toClock = env.toClock ∧ ((∀ c ∈ cs, c.knows = none) → w.env = env) ∧ w.Conforms cs := by
  classical
  -- one outcome per contract and class of arguments
  have pick : ∀ c ∈ cs, ∃ f : Args → Except Err Table, (∀ a, c.TypedArgs a → c.Permits a (f a)) ∧
      ∀ k, c.same = some k → ∀ a b, c.TypedArgs a → c.TypedArgs b → c.Alike k a b → f a = f b := by
    intro c hc
    have h := (hr c hc).answers
    cases hs : c.same with
    | none =>
      simp only [hs] at h
      refine ⟨fun a => if ha : c.TypedArgs a then (h a ha).choose else .error .external, fun a ha => ?_, nofun⟩
      simp only [ha, ↓reduceDIte]; exact (h a ha).choose_spec
    | some k =>
      simp only [hs] at h
      -- the outcomes that suit a whole class; equal for the members of a class
      let good : Args → Except Err Table → Prop := fun a o => ∀ b, c.TypedArgs b → c.Alike k a b → c.Permits b o
      refine ⟨fun a => if ha : ∃ o, good a o then ha.choose else .error .external, fun a ha => ?_, ?_⟩
      · have : ∃ o, good a o := h a ha
        simp only [this, ↓reduceDIte]
        exact this.choose_spec a ha (c.alike_refl k a)
      · rintro k' hk a b ha hb hab
        cases hk
        have : good a = good b := by
          funext o
          exact propext ⟨fun h b' hb' h' => h b' hb' (Contract.alike_trans hab h'),
            fun h b' hb' h' => h b' hb' (Contract.alike_trans (Contract.alike_symm hab) h')⟩
        simp only [this]
  let f : Contract → Args → Except Err Table := fun c =>
    if hc : c ∈ cs then (pick c hc).choose else fun _ => .error .external
  have hf : ∀ c ∈ cs, (∀ a, c.TypedArgs a → c.Permits a (f c a)) ∧
      ∀ k, c.same = some k → ∀ a b, c.TypedArgs a → c.TypedArgs b → c.Alike k a b → f c a = f c b := by
    intro c hc
    simp only [f, hc, ↓reduceDIte]
    exact (pick c hc).choose_spec
  obtain ⟨G, hG, hS⟩ := env.fns.exists_suiting hk hr
  refine ⟨⟨{ env with fns := G }, fun _ g a => match cs.find? (fun c => c.callee = g) with
    | some c => f c a
    | none => .error .external⟩, rfl, fun h => by rw [hG h], fun c hc => ?_⟩
  have hfind : cs.find? (fun d => d.callee = c.callee) = some c := by
    clear hf f pick hr hS hG hk
    induction cs with
    | nil => cases hc
    | cons d ds ih =>
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · have : d.callee ≠ c.callee := fun h => hn.1 (h ▸ List.mem_map_of_mem hc)
        simp [this, ih hn.2 hc]
  constructor
  · intro s a ha; simp only [hfind]; exact (hf c hc).1 a ha
  · intro k hk s s' a b t u _ ha hb hab ht hu
    simp only [hfind] at ht hu
    rw [(hf c hc).2 k hk a b ha hb hab, hu] at ht
    cases ht; exact c.sameResult_refl _
  · exact hS c hc

/-- The world with another outcome of one call. -/
def World.answer (w : World) (s : Site) (g : Callee) (a : Args) (o : Except Err Table) : World :=
  { w with ext := fun s' g' a' => if s' = s ∧ g' = g ∧ a' = a then o else w.ext s' g' a' }

/-- 題名: 同じ引数についての約束が無い契約では、許されるどの答えも、ある 1 回の呼び出しの答えになりうる

**Every permitted behaviour is covered.** Without a clause about equal arguments, any
outcome the contract permits for a call occurs in a conforming world in which every other call
is as before — also when a call with the same arguments elsewhere gives something else.

**引数が同じなら結果も同じという約束の無い契約では、契約が許すどの結果も、ほかの呼び出しを変えずに、ある 1 回の
呼び出しの結果になりうる。** -/
theorem World.Conforms.answer {w : World} {cs : List Contract} (h : w.Conforms cs) {g : Callee} {a : Args}
    {o : Except Err Table} (s : Site) (ho : ∀ c ∈ cs, c.callee = g → c.same = none ∧ (c.TypedArgs a → c.Permits a o)) :
    (w.answer s g a o).Conforms cs := by
  intro c hc
  constructor
  · intro s' a' ha
    simp only [World.answer]
    split
    · rename_i he; obtain ⟨-, hg, rfl⟩ := he; exact (ho c hc hg).2 ha
    · exact (h c hc).permits s' a' ha
  · intro k hk s1 s2 a1 a2 t u hs h1 h2 hab ht hu
    by_cases hg : c.callee = g
    · rw [(ho c hc hg).1] at hk; cases hk
    · simp only [World.answer, hg, false_and, and_false] at ht hu
      exact (h c hc).same k hk s1 s2 a1 a2 t u hs h1 h2 hab ht hu
  · exact (h c hc).known

/-- **A weaker contract only makes a goal harder**: every world of the stronger contracts is a
world of the weaker ones, so what holds in all worlds of the weaker contracts holds in all of
the stronger. In particular dropping a contract loses nothing but proofs.

**弱い契約のもとで証明できたことは、強い契約のもとでも成り立つ。** -/
theorem World.Conforms.weaken {w : World} {cs cs' : List Contract} (h : w.Conforms cs)
    (hw : ∀ c' ∈ cs', ∃ c ∈ cs, c'.Weaker c) : w.Conforms cs' := by
  intro c' hc'
  obtain ⟨c, hc, hk⟩ := hw c' hc'
  constructor
  · intro s a ha
    rw [hk.callee]; exact hk.permits a _ ha ((h c hc).permits s a (hk.typed a ha))
  · intro k hs s1 s2 a1 a2 t u hsc h1 h2 hab ht hu
    obtain ⟨hs', hform⟩ := hk.same k hs
    rw [hk.callee] at ht hu
    have := (h c hc).same k hs' s1 s2 a1 a2 t u hsc (hk.typed _ h1) (hk.typed _ h2)
      (by simpa only [Contract.Alike, hform] using hab) ht hu
    simpa only [Contract.SameResult, hform] using this
  · intro f hf vs
    obtain ⟨h1, h2⟩ := hk.knows f hf
    exact h2 _ _ ((h c hc).known f h1 vs)

/-- 題名: どの引数でも失敗を許す契約は、満たすことができる

A contract without clauses is realizable: the declared types alone never make a goal
vacuous. (A minimum number of rows is a clause.) -/
theorem Contract.realizable_of_fails {c : Contract} (h : ∀ a, c.TypedArgs a → c.fails a) (hk : c.knows = none := by rfl) : c.Realizable := by
  simp only [Contract.Realizable, hk]
  cases c.same with
  | none => exact fun a ha => ⟨.error .external, rfl, h a ha⟩
  | some k => exact fun a _ => ⟨.error .external, fun b hb _ => ⟨rfl, h b hb⟩⟩

/-- 題名: どの引数にも許される結果を 1 つずつ示せる契約は、満たすことができる

**One result for every argument.** `f a` is a permitted result of `a`, and the same for arguments
that count as equal.

**どの引数にも許される結果を 1 つ示せば、契約は満たせる。** -/
theorem Contract.realizable_of_output {c : Contract} (f : Args → Table)
    (h : ∀ a, c.TypedArgs a → c.Shape a (f a) ∧ c.allows a (f a))
    (hs : ∀ k, c.same = some k → ∀ a b, c.TypedArgs a → c.TypedArgs b → c.Alike k a b → f a = f b)
    (hk : c.knows = none := by rfl) : c.Realizable := by
  simp only [Contract.Realizable, hk]
  cases hk : c.same with
  | none => exact fun a ha => ⟨.ok (f a), h a ha⟩
  | some k => exact fun a ha => ⟨.ok (f a), fun b hb hab => hs k hk a b ha hb hab ▸ h b hb⟩

/-- 題名: 値を定めきっていない組み込み関数の契約は、分かっている値が契約に合い、ほかの引数で、分かっていることにも契約にも合う結果を 1 つ示せれば、満たすことができる

The clauses `hk` to `hg` are closed by `rfl`.

変数:
* `c` — 契約。例: LOWER の結果に、大文字は残らない
* `f` — 契約の相手の関数。例: LOWER
* `ps`、`u` — 引数の型と結果の型
* `vs` — 引数
* `r` — 結果 -/
theorem Contract.realizable_of_known {c : Contract} {f : BuiltinFn} {ps : List SqlType} {u : SqlType} (hk : c.knows = some f) (hs : c.same = none)
    (hc : c.consts = []) (hf : c.form = .scalar ps u) (hg : f.sig ps = some u)
    (h : ∀ vs, Row.Typed vs ps → (∀ r, f.entry.known vs = some r → c.Permits ⟨[], [vs]⟩ (answered r)) ∧
      (f.entry.known vs = none → ∃ r, f.entry.Allows vs r ∧ c.Permits ⟨[], [vs]⟩ (answered r))) : c.Realizable := by
  unfold Contract.Realizable
  simp only [hk]
  refine ⟨hs, hc, ps, u, hf, hg, fun vs ht => ?_⟩
  split
  · rename_i r hr; exact (h vs ht).1 r hr
  · rename_i hr; exact (h vs ht).2 hr

/-- 題名: 世界が契約に従うなら、契約の相手である、値を定めきっていない組み込み関数の値は、分かっていることと契約の両方に合う

変数:
* `w` — 世界
* `c` — 契約
* `f` — 契約の相手の関数
* `ps`、`u` — 引数の型と結果の型
* `vs` — 引数 -/
theorem Contract.Holds.value {w : World} {c : Contract} (h : c.Holds w) {f : BuiltinFn} (hk : c.knows = some f) {ps : List SqlType} {u : SqlType}
    (hf : c.form = .scalar ps u) (hg : f.sig ps = some u) {vs : Row} (ht : vs.Typed ps) :
    f.entry.Allows vs (w.env.fns.value f vs) ∧ c.Permits ⟨[], [vs]⟩ (answered (w.env.fns.value f vs)) :=
  ⟨w.env.fns.value_allowed hg ht, h.known f hk vs ps u hf ht⟩

/-- 題名: 結果の行ごとの約束だけの契約は、許される行を 1 つ示せれば、満たすことができる

**One result row is enough** where the clause `allows` asks something of every result row by
itself (`Clause.eachRow`), or nothing: the row is repeated as often as the form of the call needs.
`ht` and `hn` are closed by `by decide` and `by simp`.

**結果の行ごとの約束だけの契約なら、許される行を 1 つ示せばよい。**

変数:
* `c` — 契約。例: スコアは 0 以上 1 以下、行ごとに 1 行を返す
* `r` — 許される結果の行。例: スコアが 0 の行 -/
theorem Contract.realizable_of_row {c : Contract} (r : Row) (ht : r.Typed c.form.output)
    (hn : ∀ m, c.rows.max = some m → c.rows.min ≤ m) (ha : ∀ a n, c.allows a (List.replicate n r))
    (hk : c.knows = none := by rfl) : c.Realizable := by
  refine c.realizable_of_output (fun a => List.replicate (match c.form with
    | .scalar .. | .aggregate .. => 1
    | .window .. => a.rows.length
    | .rowwise .. | .table .. | .tables .. => c.rows.min) r) (fun a _ => ⟨⟨fun x hx => ?_, ?_⟩, ha _ _⟩) (fun k _ a b _ _ hab => ?_) hk
  · rw [(List.mem_replicate.1 hx).2]; exact ht
  · cases hf : c.form <;> simp [RowCount.has] <;> exact hn
  · have : a.rows.length = b.rows.length := by
      have h := hab.2
      split at h
      · simpa using congrArg List.length h
      · simpa using h.length_eq
    simp only [this]

/-! ## Common clauses -/

namespace Clause

/-- For a scalar, aggregate or row-wise call: every result row satisfies `p`.

意味: 結果のどの行も条件 `p` を満たす。 -/
def eachRow (p : Row → Prop) : Args → Table → Prop := fun _ t => ∀ r ∈ t, p r

/-- The value at position `i` is not NULL. -/
def notNull (i : Nat) (r : Row) : Prop := ∃ d, r[i]? = some (some d)

/-- The value at position `i`, if not NULL, is a FLOAT64 in the range (so not NaN). -/
def floatBetween (i : Nat) (lo hi : Float.Model) (r : Row) : Prop :=
  ∀ d, r[i]? = some (some d) → ∃ x, d = .float x ∧ lo.le x = true ∧ x.le hi = true

def intBetween (i : Nat) (lo hi : Int) (r : Row) : Prop :=
  ∀ d, r[i]? = some (some d) → ∃ x, d = .int x ∧ lo ≤ x ∧ x ≤ hi

/-- The value at position `i`, if it is an array, has no NULL among its elements. A statement that stores or returns an
array with a NULL element fails. -/
def noNullElement (i : Nat) (r : Row) : Prop := ∀ xs, r[i]? = some (some (.arr xs)) → none ∉ xs

/-- The call never fails. -/
def never : Args → Prop := fun _ => False

/-- A value at one of the positions of an argument row is NULL. -/
def anyNull (is : List Nat) : Args → Prop := fun a => ∃ r ∈ a.rows, ∃ i ∈ is, r[i]? = some none

end Clause

end Flowtract.GoogleSql.Core
