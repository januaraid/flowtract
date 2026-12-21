import Flowtract.Verify
import Flowtract.Spec

/-!
# Flowtract.Verify.Certificate — the model of a run, certified by the kernel

A proof is checked against a goal that contains **the model of the run** as a Lean term.
The verifier program builds that term from the value it computed. So that nothing has to
be trusted about that big term, this file gives the model — and the requirement systems
and the evidence the program reads from the compiled project — a second form that is
trivial to write down as a term, and proves that the second form determines the first:

* `Tree` — numbers, texts and lists, nothing else.
* `Model.toTree`, `Spec.systemsTree`, `Spec.evidenceTree` — the tree of a model, of a
  list of requirement systems, of a list of evidence items. Every field of every value
  they contain is in the tree — except the display data of a requirement system (titles,
  purposes, the words of conditions and the descriptions, `Flowtract.Describe`), which the
  verifier does not certify —, and every constructor of a
  type with several constructors has its own number. The functions are structural
  recursions: the Lean kernel computes them on closed terms by unfolding definitions.
* `Model.toTree_injective`, `Spec.evidenceTree_injective` — **the tree determines the
  value**: two values with the same tree are equal; `Spec.systemsTree_injective` — the
  same up to the display data: titles, purposes, words of conditions, descriptions
  (`System.withoutDisplay`).
* `certPost T rd as`, `certSuccess T rd as`, `certRun T as`, `certSat T as` — the
  **certified goals**: the goal for every model whose tree is `T`. By injectivity there is
  at most one such model, so `certPost m.toTree rd as` says exactly `postGoal m rd as`
  (`certPost_iff`, and likewise for the other three).

How the verifier uses this (program code, `Verifier.Certificate`): it writes the tree `T`
of the model of the run as a literal (numbers, texts, list constructors and the three
constructors of `Tree`), has the kernel accept one theorem `Model.toTree M = T` for the
model term `M` it built, and then asks the kernel for every theorem `t` the evidence
names whether `certPost_intro M T _ _ ‹that theorem› t` is a proof of
`certPost T s [as…]`. What the kernel answers is therefore about a proposition whose only
ingredients from the run are the tree literal and the names of the project's constants:
a wrong model term `M` cannot make the kernel accept a proof of the certified goal of
another model. The same is done for the reading of the requirement systems and of the
evidence: the kernel must find the tree of the project's constant equal to the tree
literal of what the program read.

What stays trusted is stated in `Flowtract.TrustBoundary` and in every report
(`Flowtract.Verify.trustStatements`): the kernel, the compiled code that computes the tree
of the run's model and writes it as a literal, the naming of a constant by its name, and
the code that puts the questions and records the answers.

The certified goals are roots of the semantics digest (`Flowtract.SemanticsDigest.roots`).
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql Flowtract.Pipeline

/-- A value written with numbers, texts and lists only.

意味: 数・文字列・並びだけで書いた値。モデルや要件体系を、Lean の項として書き下ろすのが自明な形に
写した先である（数のリテラル、文字列のリテラル、並びの構成子だけで書ける）。

例: `node [str "raw.orders", node [nat 0, nat 3]]`。 -/
inductive Tree where
  | nat (n : Nat)
  | str (s : String)
  | node (children : List Tree)

namespace Tree

/-- 意味: 真偽値の木。FALSE は 0、TRUE は 1。 -/
def ofBool : Bool → Tree
  | false => .nat 0
  | true => .nat 1

/-- 意味: 整数の木。0 以上の `n` は `[0, n]`、負の数 `-(n+1)` は `[1, n]`。 -/
def ofInt : Int → Tree
  | .ofNat n => .node [.nat 0, .nat n]
  | .negSucc n => .node [.nat 1, .nat n]

/-- 意味: 「なし」または値 1 つの木。「なし」は空の並び、値 `a` は `a` の木 1 つの並び。 -/
def ofOption {α : Type} (f : α → Tree) : Option α → Tree
  | none => .node []
  | some a => .node [f a]

/-- 意味: 並びの木。要素の木を順に並べたもの。 -/
def ofList {α : Type} (f : α → Tree) (xs : List α) : Tree := .node (xs.map f)

theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofInt_inj {a b : Int} : ofInt a = ofInt b ↔ a = b := by
  cases a <;> cases b <;> simp [ofInt, Int.ofNat_inj]

theorem ofOption_inj {α : Type} {f : α → Tree} (hf : ∀ a b, f a = f b ↔ a = b)
    {x y : Option α} : ofOption f x = ofOption f y ↔ x = y := by
  cases x <;> cases y <;> simp [ofOption, hf]

theorem map_inj {α : Type} {f : α → Tree} (hf : ∀ a b, f a = f b ↔ a = b) :
    ∀ {xs ys : List α}, xs.map f = ys.map f ↔ xs = ys
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simp [hf, map_inj hf (xs := xs) (ys := ys)]

theorem ofList_inj {α : Type} {f : α → Tree} (hf : ∀ a b, f a = f b ↔ a = b)
    {xs ys : List α} : ofList f xs = ofList f ys ↔ xs = ys := by
  simp [ofList, map_inj hf]

theorem nat_inj {a b : Nat} : Tree.nat a = Tree.nat b ↔ a = b := by simp

theorem str_inj {a b : String} : Tree.str a = Tree.str b ↔ a = b := by simp

end Tree

/-! ## The values of the SQL model -/

/-- 意味: 値の型の木。BOOL は 0、INT64 は 1。 -/
def sqlTypeTree : SqlType → Tree
  | .bool => .nat 0
  | .int64 => .nat 1

theorem sqlTypeTree_inj (a b : SqlType) : sqlTypeTree a = sqlTypeTree b ↔ a = b := by
  cases a <;> cases b <;> simp [sqlTypeTree]

/-- 意味: NULL でない値の木。真偽値は `[0, 値]`、整数は `[1, 値]`。 -/
def datumTree : Datum → Tree
  | .bool b => .node [.nat 0, Tree.ofBool b]
  | .int i => .node [.nat 1, Tree.ofInt i]

theorem datumTree_inj (a b : Datum) : datumTree a = datumTree b ↔ a = b := by
  cases a <;> cases b <;> simp [datumTree, Tree.ofBool_inj, Tree.ofInt_inj]

/-- 意味: シグネチャの木。引数の型の並びと、戻り値の型。 -/
def signatureTree (s : Signature) : Tree :=
  .node [Tree.ofList sqlTypeTree s.params, sqlTypeTree s.ret]

theorem signatureTree_inj (a b : Signature) : signatureTree a = signatureTree b ↔ a = b := by
  cases a; cases b
  simp [signatureTree, Tree.ofList_inj sqlTypeTree_inj, sqlTypeTree_inj]

/-- 意味: 関数の参照の木。関数の名前と、`SAFE.` つきかどうか。 -/
def fnRefTree (f : FnRef) : Tree := .node [.str f.id, Tree.ofBool f.safe]

theorem fnRefTree_inj (a b : FnRef) : fnRefTree a = fnRefTree b ↔ a = b := by
  cases a; cases b
  simp [fnRefTree, Tree.ofBool_inj]

mutual
/-- 意味: 式の木。列の参照は `[0, 位置]`、定数は `[1, 型, 値]`、関数の呼び出しは
`[2, 関数, シグネチャ, 引数の並び]`。 -/
def exprTree : Expr → Tree
  | .col i => .node [.nat 0, .nat i]
  | .lit t v => .node [.nat 1, sqlTypeTree t, Tree.ofOption datumTree v]
  | .call f sig args => .node [.nat 2, fnRefTree f, signatureTree sig, .node (exprsTree args)]
/-- 意味: 式の並びの、木の並び。 -/
def exprsTree : List Expr → List Tree
  | [] => []
  | e :: es => exprTree e :: exprsTree es
end

mutual
theorem exprTree_inj : ∀ a b : Expr, exprTree a = exprTree b ↔ a = b
  | .col i, b => by cases b <;> simp [exprTree]
  | .lit t v, b => by
    cases b <;> simp [exprTree, sqlTypeTree_inj, Tree.ofOption_inj datumTree_inj]
  | .call f sig as, b => by
    cases b with
    | call g sig' bs =>
      simp [exprTree, fnRefTree_inj, signatureTree_inj, exprsTree_inj as bs]
    | _ => simp [exprTree]
theorem exprsTree_inj : ∀ as bs : List Expr, exprsTree as = exprsTree bs ↔ as = bs
  | [], bs => by cases bs <;> simp [exprsTree]
  | a :: as, bs => by
    cases bs with
    | nil => simp [exprsTree]
    | cons b bs => simp [exprsTree, exprTree_inj a b, exprsTree_inj as bs]
end

/-- 意味: クエリの木。参照元のテーブル、SELECT の式、WHERE の条件、ORDER BY の式、LIMIT。 -/
def queryTree (q : Query) : Tree :=
  .node [.str q.source, .node (exprsTree q.select), exprTree q.filter, .node (exprsTree q.orderBy),
    Tree.ofOption Tree.nat q.limit]

theorem queryTree_inj (a b : Query) : queryTree a = queryTree b ↔ a = b := by
  cases a; cases b
  simp [queryTree, exprsTree_inj, exprTree_inj, Tree.ofOption_inj (f := Tree.nat) (by simp)]

/-! ## The nodes of a closure -/

/-- 意味: 更新方式の木。追加は `[0]`、キーによる更新と追加は `[1, キーの位置の並び]`、それ以外は
`[2, 名前]`。 -/
def updateMethodTree : UpdateMethod → Tree
  | .append => .node [.nat 0]
  | .mergeByKey keys => .node [.nat 1, Tree.ofList Tree.nat keys]
  | .other name => .node [.nat 2, .str name]

theorem updateMethodTree_inj (a b : UpdateMethod) :
    updateMethodTree a = updateMethodTree b ↔ a = b := by
  cases a <;> cases b <;> simp [updateMethodTree, Tree.ofList_inj (f := Tree.nat) (by simp)]

/-- 意味: 全件更新を許すかどうかの宣言の木。許されるは 0、作り直さないは 1。 -/
def fullRefreshTree : FullRefresh → Tree
  | .allowed => .nat 0
  | .never => .nat 1

theorem fullRefreshTree_inj (a b : FullRefresh) :
    fullRefreshTree a = fullRefreshTree b ↔ a = b := by
  cases a <;> cases b <;> simp [fullRefreshTree]

/-- 意味: 増分実行の宣言の木。増分クエリ、更新方式、全件更新の宣言、全件更新のクエリ（あれば）。 -/
def incrementalTree (x : Incremental Query) : Tree :=
  .node [queryTree x.query, updateMethodTree x.method, fullRefreshTree x.fullRefresh,
    Tree.ofOption queryTree x.refresh]

theorem incrementalTree_inj (a b : Incremental Query) :
    incrementalTree a = incrementalTree b ↔ a = b := by
  cases a; cases b
  simp [incrementalTree, queryTree_inj, updateMethodTree_inj, fullRefreshTree_inj,
    Tree.ofOption_inj queryTree_inj]

/-- 意味: ノードの定義の木。作成のクエリと、増分実行の宣言（あれば）。 -/
def programTree (P : NodeProgram Query) : Tree :=
  .node [queryTree P.create, Tree.ofOption incrementalTree P.incremental]

theorem programTree_inj (a b : NodeProgram Query) : programTree a = programTree b ↔ a = b := by
  cases a; cases b
  simp [programTree, queryTree_inj, Tree.ofOption_inj incrementalTree_inj]

/-- 意味: 閉包のノードの木。テーブルは `[0, 定義]`、論理ビューは `[1, クエリ]`。 -/
def closureNodeTree : ClosureNode Query → Tree
  | .table P => .node [.nat 0, programTree P]
  | .view q => .node [.nat 1, queryTree q]

theorem closureNodeTree_inj (a b : ClosureNode Query) :
    closureNodeTree a = closureNodeTree b ↔ a = b := by
  cases a <;> cases b <;> simp [closureNodeTree, programTree_inj, queryTree_inj]

/-- 意味: 名前つきのノードの木。名前と、ノード。 -/
def namedNodeTree (x : String × ClosureNode Query) : Tree :=
  .node [.str x.1, closureNodeTree x.2]

theorem namedNodeTree_inj (a b : String × ClosureNode Query) :
    namedNodeTree a = namedNodeTree b ↔ a = b := by
  cases a; cases b
  simp [namedNodeTree, closureNodeTree_inj]

/-! ## The declared schemas -/

/-- 意味: 列のモードの木。NULLABLE は 0、REQUIRED は 1、REPEATED は 2。 -/
def modeTree : Schema.Mode → Tree
  | .nullable => .nat 0
  | .required => .nat 1
  | .repeated => .nat 2

theorem modeTree_inj (a b : Schema.Mode) : modeTree a = modeTree b ↔ a = b := by
  cases a <;> cases b <;> simp [modeTree]

mutual
/-- 意味: 宣言された列の型の木。構成子ごとに番号を持ち、`RANGE` は要素の型、`STRUCT` は項目の
並び、知らない型は名前を続ける。 -/
def colTypeTree : Schema.ColType → Tree
  | .bool => .node [.nat 0]
  | .int64 => .node [.nat 1]
  | .float64 => .node [.nat 2]
  | .numeric => .node [.nat 3]
  | .bignumeric => .node [.nat 4]
  | .string => .node [.nat 5]
  | .bytes => .node [.nat 6]
  | .date => .node [.nat 7]
  | .time => .node [.nat 8]
  | .datetime => .node [.nat 9]
  | .timestamp => .node [.nat 10]
  | .interval => .node [.nat 11]
  | .json => .node [.nat 12]
  | .geography => .node [.nat 13]
  | .range e => .node [.nat 14, colTypeTree e]
  | .struct fs => .node [.nat 15, .node (fieldsTree fs)]
  | .other name => .node [.nat 16, .str name]
/-- 意味: STRUCT の項目の並びの、木の並び。項目は、名前・型・モード。 -/
def fieldsTree : List Schema.Field → List Tree
  | [] => []
  | .mk n t m :: rest => .node [.str n, colTypeTree t, modeTree m] :: fieldsTree rest
end

mutual
theorem colTypeTree_inj : ∀ a b : Schema.ColType, colTypeTree a = colTypeTree b ↔ a = b
  | .bool, b => by cases b <;> simp [colTypeTree]
  | .int64, b => by cases b <;> simp [colTypeTree]
  | .float64, b => by cases b <;> simp [colTypeTree]
  | .numeric, b => by cases b <;> simp [colTypeTree]
  | .bignumeric, b => by cases b <;> simp [colTypeTree]
  | .string, b => by cases b <;> simp [colTypeTree]
  | .bytes, b => by cases b <;> simp [colTypeTree]
  | .date, b => by cases b <;> simp [colTypeTree]
  | .time, b => by cases b <;> simp [colTypeTree]
  | .datetime, b => by cases b <;> simp [colTypeTree]
  | .timestamp, b => by cases b <;> simp [colTypeTree]
  | .interval, b => by cases b <;> simp [colTypeTree]
  | .json, b => by cases b <;> simp [colTypeTree]
  | .geography, b => by cases b <;> simp [colTypeTree]
  | .range a, b => by
    cases b with
    | range b => simp [colTypeTree, colTypeTree_inj a b]
    | _ => simp [colTypeTree]
  | .struct fs, b => by
    cases b with
    | struct gs => simp [colTypeTree, fieldsTree_inj fs gs]
    | _ => simp [colTypeTree]
  | .other n, b => by cases b <;> simp [colTypeTree]
theorem fieldsTree_inj : ∀ fs gs : List Schema.Field, fieldsTree fs = fieldsTree gs ↔ fs = gs
  | [], gs => by cases gs with
    | nil => simp [fieldsTree]
    | cons g gs => cases g; simp [fieldsTree]
  | .mk n t m :: fs, gs => by
    cases gs with
    | nil => simp [fieldsTree]
    | cons g gs =>
      cases g with
      | mk n' t' m' =>
        simp [fieldsTree, colTypeTree_inj t t', modeTree_inj, fieldsTree_inj fs gs, and_assoc]
end

/-- 意味: 宣言された列の木。名前、型、モード、型のパラメータ、照合順序（あれば）。 -/
def columnTree (c : Schema.Column) : Tree :=
  .node [.str c.name, colTypeTree c.type, modeTree c.mode, Tree.ofList Tree.nat c.params,
    Tree.ofOption Tree.str c.collation]

theorem columnTree_inj (a b : Schema.Column) : columnTree a = columnTree b ↔ a = b := by
  cases a; cases b
  simp [columnTree, colTypeTree_inj, modeTree_inj, Tree.ofList_inj (f := Tree.nat) (by simp),
    Tree.ofOption_inj (f := Tree.str) (by simp)]

/-- 意味: 宣言されたテーブルの木。名前と、列の並び。 -/
def tableTree (t : Schema.Table) : Tree :=
  .node [.str t.table, Tree.ofList columnTree t.columns]

theorem tableTree_inj (a b : Schema.Table) : tableTree a = tableTree b ↔ a = b := by
  cases a; cases b
  simp [tableTree, Tree.ofList_inj columnTree_inj]

/-! ## The model -/

/-- **The tree of a model**: the target, the declared input tables with every column, and
the nodes of the closure with every query, written with numbers, texts and lists. Every
field of everything a model contains is in the tree.

意味: モデルの木。対象の名前、宣言された外部入力テーブル（すべての列を含む）、依存閉包のノード
（すべてのクエリを含む）を、数・文字列・並びだけで書いたもの。モデルが持つどの項目も、木に入る。

例: 対象 `mart.valid_orders`、入力 `raw.orders`、ノード 1 つのモデルなら、
`node [str "mart.valid_orders", node [‹raw.orders の木›], node [‹ノードの木›]]`。 -/
def Model.toTree (m : Model) : Tree :=
  .node [.str m.target, Tree.ofList tableTree m.inputs, Tree.ofList namedNodeTree m.nodes]

/-- 題名: 検査で使う木が同じ 2 つの形式モデルは、同じモデルである

**The tree determines the model.** Two models with the same tree are the same model.

**木が同じ 2 つのモデルは、同じモデルである。** したがって、ある木を持つモデルは高々 1 つである。

変数:
* `m₁` — 形式モデル。例: `mart.valid_orders` のモデル
* `m₂` — 木が同じ、もう 1 つの形式モデル。例: 検査のプログラムが項として組み立てたモデル -/
theorem Model.toTree_injective {m₁ m₂ : Model} (h : m₁.toTree = m₂.toTree) : m₁ = m₂ := by
  cases m₁; cases m₂
  simpa [Model.toTree, Tree.ofList_inj tableTree_inj, Tree.ofList_inj namedNodeTree_inj] using h

/-! ## The certified goals -/

/-- **The certified postcondition goal**: the postcondition goal of every model whose tree
is `T`. For the tree of a model it is the postcondition goal of that model
(`certPost_iff`).

意味: 木 `T` で述べた事後条件の証明目標。木が `T` であるどのモデルについても、事後条件の証明目標
（`postGoal`）が成り立つこと。木が `T` のモデルは高々 1 つなので、モデル `m` の木について述べれば、
`m` の事後条件の証明目標そのものである。検査のプログラムがカーネルに問うのは、この形の命題である。

例: `certPost ‹mart.valid_orders のモデルの木› Shop.amountsPositive []`。 -/
def certPost (T : Tree) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ m : Model, m.toTree = T → postGoal m rd as

/-- 意味: 木 `T` で述べた成功の保証の証明目標。木が `T` であるどのモデルについても、成功の保証の
証明目標（`successGoal`）が成り立つこと。 -/
def certSuccess (T : Tree) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ m : Model, m.toTree = T → successGoal m rd as

/-- 意味: 木 `T` で述べた正常実行の証明目標。木が `T` であるどのモデルについても、正常実行の証明目標
（`runGoal`）が成り立つこと。 -/
def certRun (T : Tree) (as : List AssumptionDef) : Prop :=
  ∀ m : Model, m.toTree = T → runGoal m as

/-- 意味: 木 `T` で述べた充足可能性の証明目標。木が `T` であるどのモデルについても、充足可能性の
証明目標（`satGoal`）が成り立つこと。木が `T` のモデルが無ければ中身なく成り立つが、検査の
プログラムは、木が `T` であるモデルの項をカーネルが受理したときにだけ、この命題を問う。 -/
def certSat (T : Tree) (as : List AssumptionDef) : Prop :=
  ∀ m : Model, m.toTree = T → satGoal m as

/-- **A proof of the goal of a model whose tree is `T` is a proof of the certified goal for
`T`.** The verifier applies this theorem to the model term it built (`M`), the tree
literal (`T`), the theorem the kernel accepted for `M.toTree = T`, and the theorem the
evidence names.

**木が `T` であるモデルの証明目標の証明は、木 `T` で述べた目標の証明である。** 検査のプログラムは、
この定理を、組み立てたモデルの項 `M`、木のリテラル `T`、カーネルが受理した `M.toTree = T` の定理、
証拠が挙げた定理に適用した項を、カーネルに検査させる。

変数:
* `M` — 形式モデル。例: 検査のプログラムが項として組み立てたモデル
* `T` — その木。例: 今回の実行のモデルの木のリテラル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `h` — `M` の木が `T` であること。例: カーネルが受理した定理
* `hp` — `M` についての証明目標の証明。例: 証拠が挙げた定理 -/
theorem certPost_intro (M : Model) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (h : M.toTree = T) (hp : postGoal M rd as) : certPost T rd as := by
  intro m hm
  rw [Model.toTree_injective (hm.trans h.symm)]
  exact hp

theorem certSuccess_intro (M : Model) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (h : M.toTree = T) (hp : successGoal M rd as) : certSuccess T rd as := by
  intro m hm
  rw [Model.toTree_injective (hm.trans h.symm)]
  exact hp

theorem certRun_intro (M : Model) (T : Tree) (as : List AssumptionDef)
    (h : M.toTree = T) (hp : runGoal M as) : certRun T as := by
  intro m hm
  rw [Model.toTree_injective (hm.trans h.symm)]
  exact hp

theorem certSat_intro (M : Model) (T : Tree) (as : List AssumptionDef)
    (h : M.toTree = T) (hp : satGoal M as) : certSat T as := by
  intro m hm
  rw [Model.toTree_injective (hm.trans h.symm)]
  exact hp

/-- 題名: モデルの木で述べた事後条件の目標は、そのモデルの事後条件の目標と同値である

**The certified goal for the tree of a model is the goal of that model.**

**モデルの木で述べた事後条件の目標は、そのモデルの事後条件の目標と同じである。**

変数:
* `m` — 形式モデル。例: 今回の実行のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし -/
theorem certPost_iff (m : Model) (rd : ReqDef) (as : List AssumptionDef) :
    certPost m.toTree rd as ↔ postGoal m rd as :=
  ⟨fun h => h m rfl, certPost_intro m _ rd as rfl⟩

/-- 題名: モデルの木で述べた成功の保証の目標は、そのモデルの成功の保証の目標と同値である -/
theorem certSuccess_iff (m : Model) (rd : ReqDef) (as : List AssumptionDef) :
    certSuccess m.toTree rd as ↔ successGoal m rd as :=
  ⟨fun h => h m rfl, certSuccess_intro m _ rd as rfl⟩

/-- 題名: モデルの木で述べた正常実行の目標は、そのモデルの正常実行の目標と同値である -/
theorem certRun_iff (m : Model) (as : List AssumptionDef) :
    certRun m.toTree as ↔ runGoal m as :=
  ⟨fun h => h m rfl, certRun_intro m _ as rfl⟩

/-- 題名: モデルの木で述べた前提の充足可能性の目標は、そのモデルの充足可能性の目標と同値である -/
theorem certSat_iff (m : Model) (as : List AssumptionDef) :
    certSat m.toTree as ↔ satGoal m as :=
  ⟨fun h => h m rfl, certSat_intro m _ as rfl⟩

end Flowtract.Verify

/-! ## What is read from the project: requirement systems and evidence -/

namespace Flowtract.Spec

open Flowtract.Verify (Tree)

/-- 意味: Lean の名前の木。無名は `[0]`、文字列の成分は `[1, 前の部分, 文字列]`、数の成分は
`[2, 前の部分, 数]`。 -/
def nameTree : Lean.Name → Tree
  | .anonymous => .node [.nat 0]
  | .str p s => .node [.nat 1, nameTree p, .str s]
  | .num p n => .node [.nat 2, nameTree p, .nat n]

theorem nameTree_inj : ∀ a b : Lean.Name, nameTree a = nameTree b ↔ a = b
  | .anonymous, b => by cases b <;> simp [nameTree]
  | .str p s, b => by
    cases b with
    | str q t => simp [nameTree, nameTree_inj p q]
    | _ => simp [nameTree]
  | .num p n, b => by
    cases b with
    | num q k => simp [nameTree, nameTree_inj p q]
    | _ => simp [nameTree]

/-- 意味: 命題の種類の木。事後条件は 0、成功の保証は 1。 -/
def kindTree : ObligationKind → Tree
  | .post => .nat 0
  | .success => .nat 1

theorem kindTree_inj (a b : ObligationKind) : kindTree a = kindTree b ↔ a = b := by
  cases a <;> cases b <;> simp [kindTree]

/-- 意味: 形式命題の木。識別子、種類、文の定数の名前、前提の定数の名前の並び。 -/
def propositionTree (p : Proposition) : Tree :=
  .node [.str p.id, kindTree p.kind, nameTree p.statement, Tree.ofList nameTree p.assumptions]

theorem propositionTree_inj (a b : Proposition) : propositionTree a = propositionTree b ↔ a = b := by
  cases a; cases b
  simp [propositionTree, kindTree_inj, nameTree_inj, Tree.ofList_inj nameTree_inj]

/-! The display data — titles, purposes, the words of conditions and the descriptions
(`Flowtract.Describe`) — are **not** part of the tree: the verifier does not certify them (it
reads a description as the empty one and a title, purpose or condition text only where it is a
text literal, for its report), nothing a verification decides depends on them
(`Verify.outcome_display_irrelevant`), and so the form in which an author writes them — a
literal, a shared constant, a computed text — can neither change the verdict nor end a run.
The tree determines a requirement system up to its display data (`systemTree_eq_iff`,
`Spec.System.withoutDisplay`). Identifiers, the target, the propositions and the assumptions
are in the tree. -/

/-- 意味: 条件の木。形式命題の並び。言葉の文と説明（表示用の情報）は入らない。 -/
def conditionTree (c : Condition) : Tree :=
  .node [Tree.ofList propositionTree c.propositions]

/-- **The tree of a condition determines it up to its display data** (its words and its
description).

**木が同じ 2 つの条件は、表示用の情報（文と説明）を除けば同じ条件である。** -/
theorem conditionTree_inj (a b : Condition) :
    conditionTree a = conditionTree b ↔ a.withoutDisplay = b.withoutDisplay := by
  cases a; cases b
  simp [conditionTree, Condition.withoutDisplay, Tree.ofList_inj propositionTree_inj]

/-- 意味: 要件の木。識別子と条件の並び。題名、目的、説明（表示用の情報）は入らない。 -/
def requirementTree (r : Requirement) : Tree :=
  .node [.str r.id, Tree.ofList conditionTree r.conditions]

/-- The tree of a list, for a function that is injective up to a map. -/
private theorem ofList_inj_up_to {α : Type} (f : α → Tree) (g : α → α)
    (hf : ∀ a b, f a = f b ↔ g a = g b) {xs ys : List α} :
    Tree.ofList f xs = Tree.ofList f ys ↔ xs.map g = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Tree.ofList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Tree.ofList]
    | cons y ys =>
      have := @ih ys
      simp_all [Tree.ofList]

/-- **The tree of a requirement determines it up to its display data.**

**木が同じ 2 つの要件は、表示用の情報（題名、目的、説明、条件の文と説明）を除けば同じ要件である。** -/
theorem requirementTree_inj (a b : Requirement) :
    requirementTree a = requirementTree b ↔ a.withoutDisplay = b.withoutDisplay := by
  cases a; cases b
  simp [requirementTree, Requirement.withoutDisplay,
    ofList_inj_up_to conditionTree Condition.withoutDisplay conditionTree_inj]

/-- 意味: 要件体系の木。対象、要件の並び、共通の前提の定数の名前の並び。題名、目的、説明（表示用の
情報）は入らない。 -/
def systemTree (s : System) : Tree :=
  .node [.str s.target, Tree.ofList requirementTree s.requirements,
    Tree.ofList nameTree s.commonAssumptions]

/-- 題名: 2 つの要件体系の木が同じなのは、表示用の情報（題名、目的、条件の文、説明）を除いた要件体系が同じとき、かつそのときに限る

**The tree of a requirement system determines it up to its display data.**

**木が同じ 2 つの要件体系は、表示用の情報を除けば同じ要件体系である。**

変数:
* `a` — 要件体系。例: プロジェクトの定数が定める要件体系
* `b` — 木が同じ、もう 1 つの要件体系。例: 検査のプログラムが読み取った要件体系（説明は空、計算された題名は代わりの文） -/
theorem systemTree_eq_iff (a b : System) :
    systemTree a = systemTree b ↔ a.withoutDisplay = b.withoutDisplay := by
  cases a; cases b
  simp [systemTree, System.withoutDisplay, Tree.ofList_inj nameTree_inj,
    ofList_inj_up_to requirementTree Requirement.withoutDisplay requirementTree_inj]

/-- **The tree of a list of requirement systems**: every identifier, every name and every list
of what a project declares as its requirement systems; not the display data.

意味: 要件体系の一覧の木。プロジェクトが要件体系として宣言したものの、表示用の情報を除くすべての文・名前・並びを、
数・文字列・並びだけで書いたもの。検査のプログラムは、プロジェクトの定数の木（カーネルが計算する）と、
自分が読み取った値の木のリテラルが等しいことを、カーネルに確かめさせる。

例: 要件体系が 1 つなら、その木 1 つの並び。 -/
def systemsTree (ss : List System) : Tree := Tree.ofList systemTree ss

/-- 題名: 検査で使う木が同じ 2 つの要件体系の一覧は、表示用の情報を除けば同じ一覧である

**The tree determines the requirement systems up to their display data.** Titles, purposes,
the words of conditions and descriptions are not in the tree (above); everything else of every
system — target, every requirement identifier with its conditions in order, their
propositions, statements and assumptions, the common assumptions — is.

**木が同じ 2 つの要件体系の一覧は、表示用の情報を除けば同じ一覧である。** 表示用の情報が検証の結果を変えないことは
`Flowtract.Verify.outcome_display_irrelevant` と `Flowtract.Verify.outcome_of_systemTree`。

変数:
* `a` — 要件体系の一覧。例: プロジェクトの定数 `Shop.systems` の値
* `b` — 木が同じ、もう 1 つの一覧。例: 検査のプログラムが読み取った値 -/
theorem systemsTree_injective {a b : List System} (h : systemsTree a = systemsTree b) :
    a.map System.withoutDisplay = b.map System.withoutDisplay :=
  (ofList_inj_up_to systemTree System.withoutDisplay systemTree_eq_iff).1 h

/-- 意味: 証拠 1 件の木。命題の識別子、種類、証明の定理の名前、使う前提の名前の並び、充足可能性の
定理の名前、使う前提の充足可能性の定理の名前（あれば）、反例のデータの定数の名前（あれば）。 -/
def evidenceItemTree (e : Evidence) : Tree :=
  .node [.str e.proposition, kindTree e.kind, nameTree e.proof, Tree.ofList nameTree e.used,
    nameTree e.witness, Tree.ofOption nameTree e.usedWitness,
    Tree.ofOption nameTree e.counterexample]

theorem evidenceItemTree_inj (a b : Evidence) : evidenceItemTree a = evidenceItemTree b ↔ a = b := by
  cases a; cases b
  simp [evidenceItemTree, kindTree_inj, nameTree_inj, Tree.ofList_inj nameTree_inj,
    Tree.ofOption_inj nameTree_inj]

/-- **The tree of a list of evidence items.**

意味: 証拠の一覧の木。プロジェクトが証拠として宣言したものの、すべての文・名前・並びを、数・文字列・
並びだけで書いたもの。

例: 証拠が 3 件なら、その木 3 つの並び。 -/
def evidenceTree (es : List Evidence) : Tree := Tree.ofList evidenceItemTree es

/-- 題名: 検査で使う木が同じ 2 つの証拠の一覧は、同じ一覧である

**The tree determines the evidence.**

**木が同じ 2 つの証拠の一覧は、同じ一覧である。**

変数:
* `a` — 証拠の一覧。例: プロジェクトの定数 `Shop.evidence` の値
* `b` — 木が同じ、もう 1 つの一覧。例: 検査のプログラムが読み取った値 -/
theorem evidenceTree_injective {a b : List Evidence} (h : evidenceTree a = evidenceTree b) : a = b :=
  (Tree.ofList_inj evidenceItemTree_inj).1 h

end Flowtract.Spec
