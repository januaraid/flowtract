import Flowtract.GoogleSql.Core.NameEq
import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Core.Tables

/-!
# Flowtract.GoogleSql.Tree.Pipeline — a pipeline of statements, its meaning and its conversion

The nodes come in the order of their dependencies, each with the resolved tree of its query.

* `Pipeline.Ev`: what may be in the target after a run, said on the trees alone. A table holds the
  result of its query. A view is evaluated anew by every statement that reads it, at every place
  that reads it, with the functions of that statement.
* `Pipeline.conv`: the same pipeline in the core. It is the function the product runs.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Rel Views Closure)

/-! ## The meaning -/

/-- 意味: パイプラインの 1 つのノード。名前、論理ビューかどうか、問い合わせ文の解析木。`gate` は、一部の道でだけ実行する文の条件で、条件の無い
文では「なし」。 -/
structure Node where
  name : String
  isView : Bool
  stmt : Stmt
  gate : Option Core.Gate

/-- 意味: 文の読む名前（`f` による）と、条件のために読むもの。条件が成り立つかどうかによらない。文の読むものの一覧は、どれもここから作る。 -/
abbrev Node.readsBy (f : Stmt → List String) (x : Node) : List String := f x.stmt ++ x.gate.elim [] (·.reads)

/-- A stored row, read by position. -/
def store (r : List Value) : Stored := (r[·]?)

/-- 意味: 実行の途中で、名前に付いているもの。書き込んだ表の行か、ビューの問い合わせ。 -/
inductive Item where
  | table (rows : List (List Value))
  | view (s : Stmt)

/-- 意味: 文の出力の列の型。 -/
def Stmt.types (s : Stmt) : List SqlType := s.output.filterMap (·.2.type.sql?)

/-- 意味: 文の結果の行を、どう渡すか。 -/
def Stmt.delivery (s : Stmt) : Core.Delivery := ⟨s.types, s.asRead, none⟩

/-- 意味: ビューの問い合わせを、別の問い合わせが読むとき。値を変えずに渡す。 -/
def Stmt.read (s : Stmt) : Stmt := { s with asRead := true }

/-- 意味: 問い合わせの結果を、テーブルに保存するとき。 -/
def Stmt.saved (s : Stmt) : Stmt := { s with asRead := false }

/-- 意味: 文の結果を渡すとき（`Core.Row.give`）。保存するなら、NULL の配列は空の配列になる。読まれるだけなら、値は変わらない。どちらでも、NULL の要素を持つ
配列があればエラーになる。 -/
def Stmt.written (s : Stmt) (rows : List (List Value)) : Except Err (List (List Value)) :=
  match rows.mapM (Core.Row.give · s.delivery) with
  | some rows => .ok rows
  | none => .error .nullElement

/-- 意味: 関数の意味 `M` を持つ文が名前を読んだときに許される結果。`T` は外部の入力テーブル。ビューの問い合わせは、それより前の
ものだけを読む。 -/
def seen (T : Tables) (M : Meaning) : List (String × Item) → Tables
  | [], n, r => T n r
  | (m, i) :: its, n, r => if n = m then
      match i with
      | .table rows => r = .ok (rows.map store)
      | .view s => ∃ res, Stmt.Ev M (seen T M its) s res ∧ r = res.map (·.map store)
    else seen T M its n r

/-- 意味: 文を実行して、結果を書き込む。 -/
def Written (T : Tables) (M : Meaning) (its : List (String × Item)) (s : Stmt) (r : Except Err (List (List Value))) : Prop :=
  ∃ res, Stmt.Ev M (seen T M its) s res ∧ r = res >>= s.written

/-- 意味: 1 列目の値が TRUE の、ちょうど 1 行だけを読んだこと。 -/
def Opened (l : List Stored) : Prop := l.map (· 0) = [some (some (.bool true))]

/-- **The statement whose result a node has that is not run**: the version before, unchanged. It is `SELECT * FROM b`, with the names and the types of
the columns of the node.

意味: ノードの文を実行しないときに、代わりにテーブル `b` のすべての行と列を、そのまま渡す文。 -/
def Stmt.keeps (s : Stmt) (b : String) : Stmt :=
  let cs := s.output.zipIdx.map fun (c, k) => (⟨k, "$before", c.1, c.2.type⟩ : Col)
  ⟨cs.map fun c => (c.name, c), .table ⟨cs, false, []⟩ b "" (List.range cs.length), s.asRead⟩

/-- **What a node of a statement that is run on some paths only gets.** The flag is read first. Where it is not the one value TRUE, no part of the statement
is computed: the node gets the version before, or no rows where there is none.

意味: ノードが得る内容か、エラー。条件が無ければ、文を実行して書き込んだもの（`Written`）。条件があれば、まず条件のテーブルを読む。読めなければ、
そのエラー。TRUE の 1 行だけなら、文を実行する。FALSE、NULL、または 1 行でなければ、文のどの部分も計算せず、文の直前の版の内容を得る。版が無ければ、
行は無い。 -/
def Ran (T : Tables) (M : Meaning) (its : List (String × Item)) (g : Option Core.Gate) (s : Stmt) (r : Except Err (List (List Value))) : Prop :=
  match g with
  | none => Written T M its s r
  | some g => ∃ res, seen T M its g.flag res ∧ match res with
    | .error e => r = .error e
    | .ok l => (Opened l ∧ Written T M its s r) ∨ ¬ Opened l ∧ match g.before with
      | some b => Written T M its (s.keeps b) r
      | none => r = .ok []

/-- How the rows are given changes nothing about the rows. -/
theorem Stmt.ev_read {M : Meaning} {T : Tables} {s : Stmt} {r} : Stmt.Ev M T s.read r ↔ Stmt.Ev M T s r :=
  ⟨fun h => by cases h with | rows a b c => exact .rows a b c | err a => exact .err a,
    fun h => by cases h with | rows a b c => exact .rows a b c | err a => exact .err a⟩

/-- 意味: 名前 `n` の内容として許される行の集まり。ビューなら、いま評価した結果を、読む問い合わせに見えるとおりに。 -/
def Content (T : Tables) (M : Meaning) : List (String × Item) → String → Except Err (List (List Value)) → Prop
  | [], _, _ => False
  | (m, i) :: its, n, r => if n = m then
      match i with
      | .table rows => r = .ok rows
      | .view s => Written T M its s.read r
    else Content T M its n r

/-- 意味: ノードを順に実行する。テーブルのノードが失敗したら、そこで終わる。`M n` は、ノード `n` の文が使う関数の意味。 -/
inductive Nodes.Ev (T : Tables) (M : String → Meaning) : List (String × Item) → List Node → Except Err (List (String × Item)) → Prop
  | nil {its} : Nodes.Ev T M its [] (.ok its)
  | view {its n s rest res} : Nodes.Ev T M ((n, .view s) :: its) rest res → Nodes.Ev T M its (⟨n, true, s, none⟩ :: rest) res
  | table {its n s g rest rows res} : Ran T (M n) its g s (.ok rows) → Nodes.Ev T M ((n, .table rows) :: its) rest res →
      Nodes.Ev T M its (⟨n, false, s, g⟩ :: rest) res
  | fail {its n s g rest e} : Ran T (M n) its g s (.error e) → Nodes.Ev T M its (⟨n, false, s, g⟩ :: rest) (.error e)

/-- **What may be in the target after a run**, on the trees of the statements.

意味: パイプラインを 1 回実行した後の、対象の行の集まりか、エラー。 -/
inductive Pipeline.Ev (T : Tables) (M : String → Meaning) (nodes : List Node) (target : String) : Except Err (List (List Value)) → Prop
  | content {its r} : Nodes.Ev T M [] nodes (.ok its) → Content T (M target) its target r → Pipeline.Ev T M nodes target r
  | fail {e} : Nodes.Ev T M [] nodes (.error e) → Pipeline.Ev T M nodes target (.error e)

/-! ## The conversion -/

/-- 意味: ノードの出力を、後のノードが読む表として加える。どの列も読める。 -/
def Decls.add (D : Decls) (n : String) (ns : List String) (ts : List SqlType) : Decls :=
  { D with tables := fun m => if m = n then some ⟨ns, ts, (List.range ts.length).map some⟩ else D.tables m }

/-- The same for the tables the core reads. -/
def addTable (C : Core.Decls) (n : String) (ts : List SqlType) : Core.Decls :=
  { C with tables := fun m => @ite _ (m = n) (Core.nameEq m n) (some ts) (C.tables m) }

/-- 意味: ノードの後で、形式モデルのテーブルとして読めるもの。保存されない結果は、加えない。 -/
def leaveTable (C : Core.Decls) (n : String) : Core.Delivery → Core.Decls
  | ⟨ts, false, _⟩ => addTable C n ts
  | ⟨_, true, _⟩ => C

/-- 意味: ノードの条件が読むものがそろっていること。条件のテーブルは、読める真偽値の 1 列を持つ。文の直前の版は、ノードと同じ型の列を持つテーブルで、
その全体を読む文（`Stmt.keeps`）は、テーブルをそのまま読む計画に変換される。ビューのノードには、条件が無い。 -/
def Node.gated (D : Decls) (C : Core.Decls) (vs : Views) (x : Node) (ts : List SqlType) : Bool := x.gate.all fun g =>
  !x.isView && decide (C.tables g.flag = some [.bool]) && (vs.lookup g.flag).isNone && decide ((D.tables g.flag).map (·.pos) = some [some 0]) &&
    g.before.all fun b => decide (C.tables b = some ts) && (vs.lookup b).isNone && decide (b ≠ Core.workName) && match (x.stmt.keeps b).conv D with
      | .ok (cols, .scan m) => decide (m = b ∧ cols.map (·.2) = ts)
      | _ => false

/-- 意味: ノードを順に変換する。`D` は文から見える名前、`C` は保存された表、`vs` はそれまでのビュー。同じ名前の 2 つのノード、
宣言された入力テーブルと同じ名前のノードを断る。再帰の作業テーブルの名前 `Core.workName` は、再帰の外では読めない。 -/
def nodesConv (D : Decls) (C : Core.Decls) (vs : Views) : List Node → V Closure
  | [] => .ok []
  | x :: rest => do
    if (D.tables x.name).isSome then bad "pipeline" s!"two tables have the name {x.name}"
    let (cols, r) ← x.stmt.conv D
    let ts := cols.map (·.2)
    let plan := vs.plan r
    if plan.type? C [] ≠ some ts then bad "pipeline" s!"the types of {x.name} differ with the views in place"
    if !plan.tables.all fun n => decide (n ≠ Core.workName) && (C.tables n).isSome then bad "pipeline" s!"{x.name} reads a table that is not there"
    if !x.gated D C vs ts then bad "pipeline" s!"the condition of {x.name}, or the table before it, is not there"
    if x.isView then do
      .ok ((x.name, .view r ts) :: (← nodesConv (D.add x.name (cols.map (·.1)) ts) C ((x.name, plan) :: vs) rest))
    else do
      .ok ((x.name, .result r ⟨ts, x.stmt.asRead, x.gate⟩) :: (← nodesConv (D.add x.name (cols.map (·.1)) ts) (leaveTable C x.name ⟨ts, x.stmt.asRead, x.gate⟩) vs rest))

/-- 意味: パイプラインの変換。対象は、閉包のノードの 1 つであること。ビューを対象にできるのは、ノードがすべてビューのときだけ。 -/
def Pipeline.conv (D : Decls) (nodes : List Node) (target : String) : V Closure := do
  match nodes.find? (·.name = target) with
  | none => bad "pipeline" s!"no node is {target}"
  | some x => if x.isView ∧ nodes.any (!·.isView) then refuse (.value "view" target "over a table" "over views")
  nodesConv D D.core [] nodes

end Flowtract.GoogleSql.Tree
