import Flowtract.Verify.Cases
import Flowtract.Spec

/-!
# Flowtract.Verify.Certificate — the model of a run, certified by the kernel

A proof is checked against a goal that contains **the model of the run** as a Lean term.
The verifier program builds that term from the value it computed. So that nothing has to
be trusted about that big term, this file gives the model — and the requirement systems
and the evidence the program reads from the compiled project — a second form that is
trivial to write down as a term, and proves that the second form determines the first:

* `Tree` — numbers, texts and lists, nothing else.
* `Program.toTree`, `Spec.systemsTree`, `Spec.evidenceTree` — the tree of a model with all its cases (`Program`), of a
  list of requirement systems, of a list of evidence items. Every field of every value
  they contain is in the tree — except the display data of a requirement system (titles,
  purposes, the words of conditions and the descriptions, `Flowtract.Describe`), which the
  verifier does not certify —, and every constructor of a
  type with several constructors has its own number. The functions are structural
  recursions: the Lean kernel computes them on closed terms by unfolding definitions.
* `Program.toTree_injective`, `Spec.evidenceTree_injective` — **the tree determines the
  value**: two values with the same tree are equal; `Spec.systemsTree_injective` — the
  same up to the display data: titles, purposes, words of conditions, descriptions
  (`System.withoutDisplay`).
* `certPost all T rd as`, `certSuccess all T rd as`, `certRun all T as`, `certSat all T as`, `certDeclared all T` — the
  **certified goals** (`all`: the project's constant of contracts): the goal for every model whose tree is `T`. By injectivity there is
  at most one such model, so `certPost all P.toTree rd as` says exactly `P.postGoal all rd as`
  (`certPost_iff`, and likewise for the others).

How the verifier uses this (program code, `Verifier.Certificate`): it writes the tree `T`
of the model of the run as a literal (numbers, texts, list constructors and the three
constructors of `Tree`), has the kernel accept one theorem `Program.toTree M = T` for the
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

open Flowtract.GoogleSql.Core
open Flowtract.Translate (ContractDecl)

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

/-! ## The values and the queries of the core -/

/-- 意味: 列 1 つの木を作る関数の、組の木。 -/
def pairTree {α β : Type} (f : α → Tree) (g : β → Tree) (x : α × β) : Tree := .node [f x.1, g x.2]

theorem pairTree_inj {α β : Type} {f : α → Tree} {g : β → Tree} (hf : ∀ a b, f a = f b ↔ a = b)
    (hg : ∀ a b, g a = g b ↔ a = b) (x y : α × β) : pairTree f g x = pairTree f g y ↔ x = y := by
  cases x; cases y; simp [pairTree, hf, hg]

mutual
/-- 意味: 値の型の木。構成子ごとに番号を持ち、配列は要素の型、STRUCT は欄の並びを続ける。 -/
def sqlTypeTree : SqlType → Tree
  | .bool => .node [.nat 0]
  | .int64 => .node [.nat 1]
  | .float64 => .node [.nat 2]
  | .string => .node [.nat 3]
  | .date => .node [.nat 4]
  | .timestamp => .node [.nat 5]
  | .json => .node [.nat 6]
  | .array e => .node [.nat 7, sqlTypeTree e]
  | .struct fs => .node [.nat 8, .node (sqlFieldsTree fs)]
  | .numeric => .node [.nat 9]
  | .bignumeric => .node [.nat 10]
  | .bytes => .node [.nat 11]
  | .time => .node [.nat 12]
  | .datetime => .node [.nat 13]
  | .interval => .node [.nat 14]
  | .geography => .node [.nat 15]
  | .range r => .node [.nat 16, .str r.text]
/-- 意味: STRUCT の欄の並びの、木の並び。欄は、名前と型。 -/
def sqlFieldsTree : List (String × SqlType) → List Tree
  | [] => []
  | (n, t) :: rest => .node [.str n, sqlTypeTree t] :: sqlFieldsTree rest
end

theorem rangeText_inj (a b : RangeOf) : a.text = b.text ↔ a = b := by
  cases a <;> cases b <;> simp [RangeOf.text]

mutual
theorem sqlTypeTree_inj : ∀ a b : SqlType, sqlTypeTree a = sqlTypeTree b ↔ a = b
  | .bool, b => by cases b <;> simp [sqlTypeTree]
  | .int64, b => by cases b <;> simp [sqlTypeTree]
  | .float64, b => by cases b <;> simp [sqlTypeTree]
  | .string, b => by cases b <;> simp [sqlTypeTree]
  | .date, b => by cases b <;> simp [sqlTypeTree]
  | .timestamp, b => by cases b <;> simp [sqlTypeTree]
  | .json, b => by cases b <;> simp [sqlTypeTree]
  | .numeric, b => by cases b <;> simp [sqlTypeTree]
  | .bignumeric, b => by cases b <;> simp [sqlTypeTree]
  | .bytes, b => by cases b <;> simp [sqlTypeTree]
  | .time, b => by cases b <;> simp [sqlTypeTree]
  | .datetime, b => by cases b <;> simp [sqlTypeTree]
  | .interval, b => by cases b <;> simp [sqlTypeTree]
  | .geography, b => by cases b <;> simp [sqlTypeTree]
  | .range r, b => by cases b <;> simp [sqlTypeTree, rangeText_inj]
  | .array a, b => by
    cases b with
    | array b => simp [sqlTypeTree, sqlTypeTree_inj a b]
    | _ => simp [sqlTypeTree]
  | .struct fs, b => by
    cases b with
    | struct gs => simp [sqlTypeTree, sqlFieldsTree_inj fs gs]
    | _ => simp [sqlTypeTree]
theorem sqlFieldsTree_inj : ∀ fs gs : List (String × SqlType), sqlFieldsTree fs = sqlFieldsTree gs ↔ fs = gs
  | [], gs => by cases gs with
    | nil => simp [sqlFieldsTree]
    | cons g gs => cases g; simp [sqlFieldsTree]
  | (n, t) :: fs, gs => by
    cases gs with
    | nil => simp [sqlFieldsTree]
    | cons g gs =>
      cases g with
      | mk n' t' => simp [sqlFieldsTree, sqlTypeTree_inj t t', sqlFieldsTree_inj fs gs]
end

mutual
/-- 意味: NULL でない値の木。FLOAT64 は、そのビットの並びを数として書く。 -/
def datumTree : Datum → Tree
  | .bool b => .node [.nat 0, Tree.ofBool b]
  | .int i => .node [.nat 1, Tree.ofInt i]
  | .float x => .node [.nat 2, .nat x.toBits.toNat]
  | .str s => .node [.nat 3, .str s]
  | .date d => .node [.nat 4, Tree.ofInt d]
  | .timestamp u => .node [.nat 5, Tree.ofInt u]
  | .json t => .node [.nat 6, .str t]
  | .arr xs => .node [.nat 7, .node (valuesTree xs)]
  | .struct xs => .node [.nat 8, .node (valuesTree xs)]
  | .numeric n => .node [.nat 9, Tree.ofInt n]
  | .bignumeric n => .node [.nat 10, Tree.ofInt n]
  | .bytes bs => .node [.nat 11, Tree.ofList (fun b : UInt8 => .nat b.toNat) bs]
  | .time t => .node [.nat 12, Tree.ofInt t]
  | .datetime t => .node [.nat 13, Tree.ofInt t]
  | .interval m d u => .node [.nat 14, Tree.ofInt m, Tree.ofInt d, Tree.ofInt u]
  | .geography t => .node [.nat 15, .str t]
  | .range a b => .node [.nat 16, Tree.ofOption Tree.ofInt a, Tree.ofOption Tree.ofInt b]
/-- 意味: 値の並びの、木の並び。NULL は空の並び、NULL でない値は、その木 1 つの並び。 -/
def valuesTree : List (Option Datum) → List Tree
  | [] => []
  | none :: rest => .node [] :: valuesTree rest
  | some d :: rest => .node [datumTree d] :: valuesTree rest
end

theorem floatBits_inj (a b : Float.Model) : a.toBits.toNat = b.toBits.toNat ↔ a = b :=
  ⟨fun h => by cases a; cases b; simpa [UInt64.toNat_inj] using h, fun h => h ▸ rfl⟩

mutual
theorem datumTree_inj : ∀ a b : Datum, datumTree a = datumTree b ↔ a = b
  | .bool _, b => by cases b <;> simp [datumTree, Tree.ofBool_inj]
  | .int _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .float _, b => by cases b <;> simp [datumTree, floatBits_inj]
  | .str _, b => by cases b <;> simp [datumTree]
  | .date _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .timestamp _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .json _, b => by cases b <;> simp [datumTree]
  | .numeric _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .bignumeric _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .bytes _, b => by cases b <;> simp [datumTree, Tree.ofList_inj (f := fun b : UInt8 => Tree.nat b.toNat) (by simp [UInt8.toNat_inj])]
  | .time _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .datetime _, b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .interval .., b => by cases b <;> simp [datumTree, Tree.ofInt_inj]
  | .geography _, b => by cases b <;> simp [datumTree]
  | .range .., b => by cases b <;> simp [datumTree, Tree.ofOption_inj (f := Tree.ofInt) (by simp [Tree.ofInt_inj])]
  | .arr xs, b => by
    cases b with
    | arr ys => simp [datumTree, valuesTree_inj xs ys]
    | _ => simp [datumTree]
  | .struct xs, b => by
    cases b with
    | struct ys => simp [datumTree, valuesTree_inj xs ys]
    | _ => simp [datumTree]
theorem valuesTree_inj : ∀ xs ys : List (Option Datum), valuesTree xs = valuesTree ys ↔ xs = ys
  | [], ys => by rcases ys with _ | ⟨_ | _, _⟩ <;> simp [valuesTree]
  | none :: xs, ys => by
    rcases ys with _ | ⟨_ | _, ys⟩
    · simp [valuesTree]
    · simp [valuesTree, valuesTree_inj xs ys]
    · simp [valuesTree]
  | some d :: xs, ys => by
    rcases ys with _ | ⟨_ | e, ys⟩
    · simp [valuesTree]
    · simp [valuesTree]
    · simp [valuesTree, datumTree_inj d e, valuesTree_inj xs ys]
end

/-- 意味: 値 1 つの木。 -/
def valueTree : Value → Tree := Tree.ofOption datumTree

theorem valueTree_inj (a b : Value) : valueTree a = valueTree b ↔ a = b := Tree.ofOption_inj datumTree_inj

/-- 意味: 行の木。値の木の並び。 -/
def rowTree : Row → Tree := Tree.ofList valueTree

theorem rowTree_inj (a b : Row) : rowTree a = rowTree b ↔ a = b := Tree.ofList_inj valueTree_inj

/-- 意味: 関数の番号。引数を持つ関数は、その引数も並べる。 -/
def fnTree : Fn → Tree
  | .add => .node [.nat 0] | .sub => .node [.nat 1] | .mul => .node [.nat 2] | .div => .node [.nat 3]
  | .mod => .node [.nat 4] | .fdiv => .node [.nat 5] | .neg => .node [.nat 6] | .abs => .node [.nat 7]
  | .eq => .node [.nat 8] | .lt => .node [.nat 9] | .le => .node [.nat 10]
  | .not => .node [.nat 11] | .isNull => .node [.nat 12]
  | .is b => .node [.nat 13, Tree.ofBool b]
  | .concat => .node [.nat 14] | .length => .node [.nat 15]
  | .dateAdd => .node [.nat 16] | .dateDiff => .node [.nat 17] | .dateTruncMonth => .node [.nat 18]
  | .extract .year => .node [.nat 19, .nat 0]
  | .extract .month => .node [.nat 19, .nat 1]
  | .extract .day => .node [.nat 19, .nat 2]
  | .currentDate => .node [.nat 20] | .toFloat => .node [.nat 21]
  | .field i => .node [.nat 22, .nat i]
  | .arrayLength => .node [.nat 23] | .offset => .node [.nat 24] | .now => .node [.nat 25]
  | .lib f => .node [.nat 26, Tree.ofList Tree.nat (Family.code f)]
  | .builtin f => .node [.nat 27, Tree.ofList Tree.nat f.code]
  | .struct names => .node [.nat 28, Tree.ofList Tree.str names]

/-- 意味: 関数の番号だけを取り出したもの。 -/
theorem fnTree_inj (a b : Fn) : fnTree a = fnTree b ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> first | rfl | (simp [fnTree, Tree.ofBool_inj] at h; done) | skip
    all_goals first
      | (simp only [fnTree, Tree.node.injEq, List.cons.injEq, Tree.ofList_inj (f := Tree.str) (fun _ _ => Tree.str_inj), true_and, and_true] at h
         exact congrArg Fn.struct h)
      | (simp only [fnTree, Tree.node.injEq, List.cons.injEq, Tree.ofList_inj (f := Tree.nat) (by simp), true_and, and_true] at h
         first | rw [Family.code_inj h] | rw [BuiltinFn.code_inj h])
      | (rename_i x y; cases x <;> cases y <;> first | rfl | (simp [fnTree, Tree.ofBool] at h; done))
      | (rename_i x y; simp [fnTree] at h; rw [h])
      | (rename_i x; cases x <;> simp [fnTree] at h)
  · rintro rfl; rfl

mutual
/-- 意味: 式の木。構成子ごとの番号に、中身を続ける。 -/
def exprTree : Expr → Tree
  | .col i => .node [.nat 0, .nat i]
  | .outer i => .node [.nat 1, .nat i]
  | .lit t v => .node [.nat 2, sqlTypeTree t, valueTree v]
  | .call f args => .node [.nat 3, fnTree f, .node (exprsTree args)]
  | .safe f args => .node [.nat 4, fnTree f, .node (exprsTree args)]
  | .conn b es => .node [.nat 5, Tree.ofBool b, .node (exprsTree es)]
  | .ite c a b => .node [.nat 6, exprTree c, exprTree a, exprTree b]
  | .ifNull a b => .node [.nat 7, exprTree a, exprTree b]
/-- 意味: 式の並びの、木の並び。 -/
def exprsTree : List Expr → List Tree
  | [] => []
  | e :: es => exprTree e :: exprsTree es
end

mutual
theorem exprTree_inj : ∀ a b : Expr, exprTree a = exprTree b ↔ a = b
  | .col _, b => by cases b <;> simp [exprTree]
  | .outer _, b => by cases b <;> simp [exprTree]
  | .lit _ _, b => by cases b <;> simp [exprTree, sqlTypeTree_inj, valueTree_inj]
  | .call _ as, b => by
    cases b with
    | call _ bs => simp [exprTree, fnTree_inj, exprsTree_inj as bs]
    | _ => simp [exprTree]
  | .safe _ as, b => by
    cases b with
    | safe _ bs => simp [exprTree, fnTree_inj, exprsTree_inj as bs]
    | _ => simp [exprTree]
  | .conn _ as, b => by
    cases b with
    | conn _ bs => simp [exprTree, Tree.ofBool_inj, exprsTree_inj as bs]
    | _ => simp [exprTree]
  | .ite c x y, b => by
    cases b with
    | ite c' x' y' => simp [exprTree, exprTree_inj c c', exprTree_inj x x', exprTree_inj y y']
    | _ => simp [exprTree]
  | .ifNull x y, b => by
    cases b with
    | ifNull x' y' => simp [exprTree, exprTree_inj x x', exprTree_inj y y']
    | _ => simp [exprTree]
theorem exprsTree_inj : ∀ as bs : List Expr, exprsTree as = exprsTree bs ↔ as = bs
  | [], bs => by cases bs <;> simp [exprsTree]
  | a :: as, bs => by
    cases bs with
    | nil => simp [exprsTree]
    | cons b bs => simp [exprsTree, exprTree_inj a b, exprsTree_inj as bs]
end

/-- 意味: 外部の処理の呼び出しの相手の木。関数の名前と、モデルの名前（あれば）。 -/
def calleeTree (c : Callee) : Tree := .node [.str c.fn, Tree.ofOption Tree.str c.model, .str c.variant]

theorem calleeTree_inj (a b : Callee) : calleeTree a = calleeTree b ↔ a = b := by
  cases a; cases b; simp [calleeTree, Tree.ofOption_inj (f := Tree.str) (by simp)]

/-- 意味: 並べ替えの向きの木。降順かどうか。 -/
def dirTree (d : Dir) : Tree := .node [Tree.ofBool d.desc, Tree.ofBool d.farNulls]

theorem dirTree_inj (a b : Dir) : dirTree a = dirTree b ↔ a = b := by
  cases a; cases b; simp [dirTree, Tree.ofBool_inj]

/-- 意味: 上限の行数の木。 -/
def limitTree : Option Nat → Tree := Tree.ofOption Tree.nat

theorem limitTree_inj (a b : Option Nat) : limitTree a = limitTree b ↔ a = b := Tree.ofOption_inj (by simp)

theorem dirsTree_inj (a b : List Dir) : Tree.ofList dirTree a = Tree.ofList dirTree b ↔ a = b := Tree.ofList_inj dirTree_inj

/-- 意味: 集計の呼び出しに付く指定の木。 -/
def modsTree (m : AggMods) : Tree :=
  .node [.nat m.args, Tree.ofBool m.distinct, Tree.ofBool m.ignoreNulls, Tree.ofOption Tree.ofBool m.having, Tree.ofList dirTree m.order, limitTree m.limit]

theorem modsTree_inj (a b : AggMods) : modsTree a = modsTree b ↔ a = b := by
  cases a; cases b
  simp [modsTree, Tree.ofBool_inj, Tree.ofOption_inj (f := Tree.ofBool) (fun _ _ => Tree.ofBool_inj), dirsTree_inj, limitTree_inj]

/-- 意味: 一覧の関数を他と区別する、番号と型の並びの木。 -/
def codeTree (c : List Nat × List SqlType) : Tree := .node [Tree.ofList Tree.nat c.1, Tree.ofList sqlTypeTree c.2]

theorem codeTree_inj (a b : List Nat × List SqlType) : codeTree a = codeTree b ↔ a = b := by
  cases a; cases b; simp [codeTree, Tree.ofList_inj (f := Tree.nat) (by simp), Tree.ofList_inj sqlTypeTree_inj]

/-- 意味: 集計関数の木。 -/
def aggFnTree : AggFn → Tree
  | .countStar => .node [.nat 0]
  | .count => .node [.nat 1]
  | .countDistinct => .node [.nat 2]
  | .sum => .node [.nat 3]
  | .min => .node [.nat 4]
  | .max => .node [.nat 5]
  | .anyValue => .node [.nat 6]
  | .arrayAgg => .node [.nat 7]
  | .arrayAggBy l ds => .node [.nat 8, limitTree l, Tree.ofList dirTree ds]
  | .stringAgg s l ds => .node [.nat 9, .str s, limitTree l, Tree.ofList dirTree ds]
  | .ext f consts => .node [.nat 10, calleeTree f, rowTree consts]
  | .of m a => .node [.nat 11, modsTree m, aggFnTree a]
  | .lib f => .node [.nat 12, codeTree f.code]

theorem aggFnTree_inj (a : AggFn) : ∀ b : AggFn, aggFnTree a = aggFnTree b ↔ a = b := by
  induction a with
  | of m a ih => intro b; cases b <;> simp [aggFnTree, modsTree_inj, ih]
  | lib f => intro b; cases b <;> simp [aggFnTree, codeTree_inj]; exact ⟨AggLib.code_inj, congrArg _⟩
  | _ => intro b; cases b <;> simp [aggFnTree, limitTree_inj, dirsTree_inj, calleeTree_inj, rowTree_inj]

/-- 意味: 窓の範囲の端の木。 -/
def bndTree : Bnd → Tree
  | .free => .node [.nat 0]
  | .back k => .node [.nat 1, .nat k]
  | .cur => .node [.nat 2]
  | .ahead k => .node [.nat 3, .nat k]

theorem bndTree_inj (a b : Bnd) : bndTree a = bndTree b ↔ a = b := by cases a <;> cases b <;> simp [bndTree]

/-- 意味: 窓の範囲の木。 -/
def frameTree (f : Frame) : Tree := .node [Tree.ofBool f.range, bndTree f.lo, bndTree f.hi]

theorem frameTree_inj (a b : Frame) : frameTree a = frameTree b ↔ a = b := by
  cases a; cases b; simp [frameTree, Tree.ofBool_inj, bndTree_inj]

/-- 意味: ウィンドウ関数の木。 -/
def winFnTree : WinFn → Tree
  | .rowNumber => .node [.nat 0]
  | .lag => .node [.nat 1]
  | .lead => .node [.nat 2]
  | .sumRows => .node [.nat 3]
  | .whole a => .node [.nat 4, aggFnTree a]
  | .ext f consts => .node [.nat 5, calleeTree f, rowTree consts]
  | .frame a n fr ds => .node [.nat 6, aggFnTree a, .nat n, frameTree fr, Tree.ofList dirTree ds]
  | .pos f n fr ds => .node [.nat 7, codeTree f.code, .nat n, Tree.ofOption frameTree fr, Tree.ofList dirTree ds]

theorem winFnTree_inj (a b : WinFn) : winFnTree a = winFnTree b ↔ a = b := by
  cases a <;> cases b <;>
    simp [winFnTree, aggFnTree_inj, calleeTree_inj, rowTree_inj, frameTree_inj, dirsTree_inj, codeTree_inj, Tree.ofOption_inj frameTree_inj]
  exact fun _ _ _ => ⟨PosFn.code_inj, congrArg _⟩

/-- 意味: 集計の呼び出しの木。関数と、引数の式の並び。 -/
def aggCallTree (a : AggCall) : Tree := .node [aggFnTree a.fn, .node (exprsTree a.args)]

theorem aggCallTree_inj (a b : AggCall) : aggCallTree a = aggCallTree b ↔ a = b := by
  cases a; cases b; simp [aggCallTree, aggFnTree_inj, exprsTree_inj]

/-- 意味: 結合の種類の木。 -/
def joinKindTree : JoinKind → Tree
  | .inner => .nat 0
  | .left => .nat 1
  | .full => .nat 2

theorem joinKindTree_inj (a b : JoinKind) : joinKindTree a = joinKindTree b ↔ a = b := by
  cases a <;> cases b <;> simp [joinKindTree]

/-- 意味: サブクエリの種類の木。 -/
def subKindTree : SubKind → Tree
  | .exists => .nat 0
  | .scalar => .nat 1

theorem subKindTree_inj (a b : SubKind) : subKindTree a = subKindTree b ↔ a = b := by
  cases a <;> cases b <;> simp [subKindTree]

/-- 意味: 並べ替えのキーの並びの木。 -/
def orderTree : List (Expr × Dir) → Tree := Tree.ofList (pairTree exprTree dirTree)

theorem orderTree_inj (a b : List (Expr × Dir)) : orderTree a = orderTree b ↔ a = b :=
  Tree.ofList_inj (pairTree_inj exprTree_inj dirTree_inj)

/-- 意味: 取り出す行の範囲の木。飛ばす行の数と、取る行の数。 -/
def spanTree (n : Span) : Tree := .node [.nat n.skip, .nat n.count]

theorem spanTree_inj (a b : Span) : spanTree a = spanTree b ↔ a = b := by
  cases a; cases b; simp [spanTree]

/-- 意味: 問い合わせ（実行計画）の木。演算ごとの番号に、式と入力を続ける。 -/
def relTree : Rel → Tree
  | .scan n => .node [.nat 0, .str n]
  | .values ts rows => .node [.nat 1, Tree.ofList sqlTypeTree ts, Tree.ofList rowTree rows]
  | .filter p q => .node [.nat 2, exprTree p, relTree q]
  | .project es q => .node [.nat 3, .node (exprsTree es), relTree q]
  | .join k wl wr on l r => .node [.nat 4, joinKindTree k, .nat wl, .nat wr, exprTree on, relTree l, relTree r]
  | .agg keys aggs q => .node [.nat 5, .node (exprsTree keys), Tree.ofList aggCallTree aggs, relTree q]
  | .window part order f args q =>
    .node [.nat 6, .node (exprsTree part), orderTree order, winFnTree f, .node (exprsTree args), relTree q]
  | .unnest e o q => .node [.nat 7, exprTree e, Tree.ofBool o, relTree q]
  | .union l r => .node [.nat 8, relTree l, relTree r]
  | .distinct q => .node [.nat 9, relTree q]
  | .limit order n q => .node [.nat 10, orderTree order, spanTree n, relTree q]
  | .apply k n sub q => .node [.nat 11, subKindTree k, .nat n, relTree sub, relTree q]
  | .call f consts args q => .node [.nat 12, calleeTree f, rowTree consts, .node (exprsTree args), relTree q]
  | .rowwise f consts is n q => .node [.nat 13, calleeTree f, rowTree consts, Tree.ofList Tree.nat is, .nat n, relTree q]
  | .table f consts q => .node [.nat 14, calleeTree f, rowTree consts, relTree q]
  | .recur d b st => .node [.nat 15, Tree.ofBool d, relTree b, relTree st]

theorem relTree_inj (a : Rel) : ∀ b : Rel, relTree a = relTree b ↔ a = b := by
  induction a <;> intro b <;> cases b <;>
    simp_all [relTree, spanTree_inj, rowTree_inj, exprTree_inj, exprsTree_inj, joinKindTree_inj,
      orderTree_inj, winFnTree_inj, Tree.ofBool_inj, subKindTree_inj, calleeTree_inj, Tree.ofList_inj sqlTypeTree_inj,
      Tree.ofList_inj rowTree_inj, Tree.ofList_inj aggCallTree_inj, Tree.ofList_inj (f := Tree.nat) (by simp)]

/-! ## The nodes of a pipeline -/

/-- 意味: 文の条件の木の並び。条件の無い文では空なので、その文の木は、条件を持たない。 -/
def gateTrees : Option GoogleSql.Core.Gate → List Tree
  | none => []
  | some g => [.node [.str g.flag, Tree.ofOption Tree.str g.before]]

theorem gateTrees_inj (a b : Option GoogleSql.Core.Gate) : gateTrees a = gateTrees b ↔ a = b := by
  rcases a with _ | ⟨f, b1⟩ <;> rcases b with _ | ⟨g, b2⟩ <;> simp [gateTrees, Tree.ofOption_inj (f := Tree.str) (by simp)]

/-- 意味: スクリプトの文 1 つが作るテーブルの木。問い合わせと、列の型。条件があれば、続ける。 -/
def madeTree (m : Made) : Tree := .node (relTree m.rel :: Tree.ofList sqlTypeTree m.cols :: gateTrees m.gate)

theorem madeTree_inj (a b : Made) : madeTree a = madeTree b ↔ a = b := by
  cases a; cases b; simp [madeTree, relTree_inj, Tree.ofList_inj sqlTypeTree_inj, gateTrees_inj]

/-- 意味: 1 つのノードの中で順に実行する文の並びの木。文ごとに、名前と、作るテーブル。 -/
def segmentTree : Segment → Tree := Tree.ofList (pairTree Tree.str madeTree)

theorem segmentTree_inj (a b : Segment) : segmentTree a = segmentTree b ↔ a = b :=
  Tree.ofList_inj (pairTree_inj (by simp) madeTree_inj)

/-- 意味: スクリプトの後に読めるテーブルの木。テーブルの名前、最後の内容の名前、列の型。 -/
def outputTree (o : GoogleSql.Core.Output) : Tree := .node [.str o.table, .str o.version, Tree.ofList sqlTypeTree o.cols]

theorem outputTree_inj (a b : GoogleSql.Core.Output) : outputTree a = outputTree b ↔ a = b := by
  cases a; cases b; simp [outputTree, Tree.ofList_inj sqlTypeTree_inj]

/-- 意味: 結果の行の渡し方の木。列の型と、値を変えずに渡すか。文に条件があれば、続ける。 -/
def deliveryTree (d : GoogleSql.Core.Delivery) : Tree := .node (Tree.ofList sqlTypeTree d.types :: .nat (if d.asRead then 1 else 0) :: gateTrees d.gate)

theorem deliveryTree_inj (a b : GoogleSql.Core.Delivery) : deliveryTree a = deliveryTree b ↔ a = b := by
  obtain ⟨ts, _ | _, g⟩ := a <;> obtain ⟨us, _ | _, k⟩ := b <;> simp [deliveryTree, Tree.ofList_inj sqlTypeTree_inj, gateTrees_inj]

/-- 意味: パイプラインのノードの木。1 つの問い合わせのテーブルは 0、論理ビューは 1、複数の文は 2、実行の前の状態に応じて処理が変わるノードは 3、
マテリアライズドビューは 4 に、問い合わせと列の型を続ける。複数の文には、文の並びと、後に読めるテーブルを続ける。 -/
def stageTree : Stage → Tree
  | .result q d => .node [.nat 0, relTree q, deliveryTree d]
  | .view q cols => .node [.nat 1, relTree q, Tree.ofList sqlTypeTree cols]
  | .script s outs => .node [.nat 2, segmentTree s, Tree.ofList outputTree outs]
  | .kept u => .node [.nat 3, Tree.ofList sqlTypeTree u.cols, segmentTree u.create, segmentTree u.update, Tree.ofOption segmentTree u.refresh, Tree.ofOption segmentTree u.rebuild]
  | .cached q cols => .node [.nat 4, relTree q, Tree.ofList sqlTypeTree cols]

theorem stageTree_inj (a b : Stage) : stageTree a = stageTree b ↔ a = b := by
  cases a <;> cases b <;>
    simp [stageTree, relTree_inj, deliveryTree_inj, segmentTree_inj, Tree.ofList_inj sqlTypeTree_inj, Tree.ofList_inj outputTree_inj, Tree.ofOption_inj segmentTree_inj]
  rename_i u v; cases u; cases v
  simp

/-- 意味: 名前つきのノードの木。名前と、ノード。 -/
def namedStageTree : String × Stage → Tree := pairTree Tree.str stageTree

theorem namedStageTree_inj (a b : String × Stage) : namedStageTree a = namedStageTree b ↔ a = b :=
  pairTree_inj (by simp) stageTree_inj a b

/-! ## The data of the contracts -/

/-- 意味: 列の名前と型の並びの木。 -/
def columnsTree : List (String × SqlType) → Tree := Tree.ofList (pairTree Tree.str sqlTypeTree)

theorem columnsTree_inj (a b : List (String × SqlType)) : columnsTree a = columnsTree b ↔ a = b :=
  Tree.ofList_inj (pairTree_inj (by simp) sqlTypeTree_inj)

/-- 意味: 契約の形と型の木。 -/
def formTree : Form → Tree
  | .scalar ps t => .node [.nat 0, Tree.ofList sqlTypeTree ps, sqlTypeTree t]
  | .aggregate ps t => .node [.nat 1, Tree.ofList sqlTypeTree ps, sqlTypeTree t]
  | .window ps t => .node [.nat 2, Tree.ofList sqlTypeTree ps, sqlTypeTree t]
  | .rowwise i o => .node [.nat 3, Tree.ofList sqlTypeTree i, columnsTree o]
  | .table i o => .node [.nat 4, Tree.ofList sqlTypeTree i, columnsTree o]
  | .tables is o => .node [.nat 5, Tree.ofList (Tree.ofList sqlTypeTree) is, columnsTree o]

theorem formTree_inj (a b : Form) : formTree a = formTree b ↔ a = b := by
  cases a <;> cases b <;> simp [formTree, Tree.ofList_inj sqlTypeTree_inj, Tree.ofList_inj (fun _ _ => Tree.ofList_inj sqlTypeTree_inj), sqlTypeTree_inj, columnsTree_inj]

/-- 意味: 「同じ引数なら同じ結果」の条項の木。範囲と、見る列（あれば）。 -/
def sameTree (s : Same) : Tree :=
  .node [match s.scope with | .statement => .nat 0 | .run => .nat 1 | .apart n => .node [.str n], Tree.ofOption (Tree.ofList Tree.nat) s.columns]

theorem sameTree_inj (a b : Same) : sameTree a = sameTree b ↔ a = b := by
  obtain ⟨x, _⟩ := a; obtain ⟨y, _⟩ := b
  cases x <;> cases y <;> simp [sameTree, Tree.ofOption_inj (f := Tree.ofList Tree.nat) fun a b => Tree.ofList_inj (f := Tree.nat) (by simp)]

/-- 意味: 新しい列の置き場所の木。前は 0、後は 1。 -/
def placementTree : Placement → Tree
  | .before => .nat 0
  | .after => .nat 1

theorem placementTree_inj (a b : Placement) : placementTree a = placementTree b ↔ a = b := by
  cases a <;> cases b <;> simp [placementTree]

/-- 意味: 契約の述べる効果の木。 -/
def effectTree (e : OutsideEffect) : Tree :=
  .node [.str e.statement, Tree.ofList Tree.str e.reads, match e.gives with
    | .table t => .node [.nat 0, .str t]
    | .result i => .node [.nat 1, .nat i]
    | .nothing => .node [.nat 2]
    | .newTable t => .node [.nat 3, .str t], Tree.ofList (fun x => .node [.str x.1, .str x.2]) e.ignores]

theorem effectTree_inj (a b : OutsideEffect) : effectTree a = effectTree b ↔ a = b := by
  obtain ⟨_, _, x, _⟩ := a; obtain ⟨_, _, y, _⟩ := b
  cases x <;> cases y <;> simp [effectTree, Tree.ofList_inj (f := Tree.str) (by simp), Tree.ofList_inj (f := fun x : String × String => Tree.node [.str x.1, .str x.2]) (by simp [Prod.ext_iff])]

def fixedTree (x : Fixed) : Tree :=
  .node [.nat x.arg, .str x.field, match x.value with
    | .bool b => .node [.nat 0, Tree.ofBool b]
    | .int i => .node [.nat 1, Tree.ofInt i]
    | .text s => .node [.nat 2, .str s]]

theorem fixedTree_inj (a b : Fixed) : fixedTree a = fixedTree b ↔ a = b := by
  obtain ⟨_, _, x⟩ := a; obtain ⟨_, _, y⟩ := b
  cases x <;> cases y <;> simp [fixedTree, Tree.ofBool_inj, Tree.ofInt_inj]

/-- 意味: 契約のうち値として読み取れる部分の木。契約の全体の識別値も入る。 -/
def contractTree (c : ContractDecl) : Tree :=
  .node [.nat c.index, calleeTree c.callee, formTree c.form, Tree.ofList Tree.str c.inputs, Tree.ofOption placementTree c.placement,
    Tree.ofList sqlTypeTree c.consts, Tree.ofList Tree.str c.options,
    .nat c.rows.min, limitTree c.rows.max, Tree.ofOption sameTree c.same, .str c.digest, Tree.ofOption effectTree c.effect, Tree.ofList fixedTree c.fixed, Tree.ofBool c.made]

theorem contractTree_inj (a b : ContractDecl) : contractTree a = contractTree b ↔ a = b := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, _, _⟩ := b
  simp [contractTree, Tree.ofBool_inj, Tree.ofOption_inj effectTree_inj, Tree.ofList_inj fixedTree_inj, calleeTree_inj, formTree_inj, Tree.ofList_inj (f := Tree.str) (by simp), Tree.ofList_inj sqlTypeTree_inj,
    limitTree_inj, Tree.ofOption_inj sameTree_inj, Tree.ofOption_inj placementTree_inj, and_assoc]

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

/-- 意味: 宣言された列の木。名前、型、モード、型のパラメータ、照合順序（あれば）、疑似列であるか。 -/
def columnTree (c : Schema.Column) : Tree :=
  .node [.str c.name, colTypeTree c.type, modeTree c.mode, Tree.ofList Tree.nat c.params,
    Tree.ofOption Tree.str c.collation, .nat (if c.pseudo then 1 else 0)]

theorem columnTree_inj (a b : Schema.Column) : columnTree a = columnTree b ↔ a = b := by
  have hb : ∀ p q : Bool, ((if p then 1 else 0 : Nat) = if q then 1 else 0) ↔ p = q := by decide
  cases a; cases b
  simp [columnTree, colTypeTree_inj, modeTree_inj, Tree.ofList_inj (f := Tree.nat) (by simp),
    Tree.ofOption_inj (f := Tree.str) (by simp), hb]

/-- 意味: 期限で消えうる行の木。 -/
def expiryTree : Schema.Expiry → Tree
  | .never => .nat 0
  | .anyRow => .nat 1
  | .partitions c u ms => .node [.str c, .nat (match u with | .hour => 0 | .day => 1 | .month => 2 | .year => 3), .nat ms]

theorem expiryTree_inj (a b : Schema.Expiry) : expiryTree a = expiryTree b ↔ a = b := by
  have hu : ∀ p q : Schema.PartitionUnit, ((match p with | .hour => 0 | .day => 1 | .month => 2 | .year => 3 : Nat) =
      match q with | .hour => 0 | .day => 1 | .month => 2 | .year => 3) ↔ p = q := by intro p q; cases p <;> cases q <;> decide
  cases a <;> cases b <;> simp [expiryTree, hu]

/-- 意味: 宣言されたテーブルの木。名前と、列の並びと、期限で消えうる行と、外部テーブルであるか。 -/
def tableTree (t : Schema.Table) : Tree :=
  .node [.str t.table, Tree.ofList columnTree t.columns, expiryTree t.expires, .nat (if t.external then 1 else 0)]

theorem tableTree_inj (a b : Schema.Table) : tableTree a = tableTree b ↔ a = b := by
  have hb : ∀ p q : Bool, ((if p then 1 else 0 : Nat) = if q then 1 else 0) ↔ p = q := by decide
  cases a; cases b
  simp [tableTree, Tree.ofList_inj columnTree_inj, expiryTree_inj, hb]

/-- 意味: 宣言された外部入力テーブルの一覧の木。検査のプログラムは、プロジェクトの定数の木が、そこから読み取った一覧の木のリテラルと
等しいことを、カーネルに確かめさせる。

例: 表を 3 つ宣言した定数なら、その木 3 つの並び。 -/
def schemasTree (ts : List Schema.Table) : Tree := Tree.ofList tableTree ts

/-- 題名: 検査で使う木が同じ 2 つの、外部入力テーブルの宣言の一覧は、同じ一覧である

**The tree determines the declarations**: every table with every column, type, mode, type parameter and collation, and their order.

変数:
* `a` — 宣言の一覧。例: プロジェクトの定数 `Shop.inputs` の値
* `b` — 木が同じ、もう 1 つの一覧。例: 検査のプログラムが読み取った値 -/
theorem schemasTree_injective {a b : List Schema.Table} (h : schemasTree a = schemasTree b) : a = b :=
  (Tree.ofList_inj tableTree_inj).1 h

/-! ## The model -/

/-- **The tree of a program**: the target, the declared input tables with every column, the expected schemas of the tables with a
state, the data of the contracts it calls, and the nodes with every query of every case, written with numbers, texts and lists. Every
field of everything a program contains is in the tree.

意味: パイプラインの形式モデルの木。対象の名前、宣言された外部入力テーブル（すべての列を含む）、実行の前の状態を持つテーブルの期待するスキーマ、
閉包が呼ぶ契約のデータ、依存閉包のノード（どの場合の、どの問い合わせも含む）を、数・文字列・並びだけで書いたもの。どの項目も、木に入る。

例: 対象 `mart.valid_orders`、入力 `raw.orders`、ノード 1 つのパイプラインなら、
`node [str "mart.valid_orders", node [‹raw.orders の木›], node [], node [], node [‹ノードの木›], node []]`。 -/
def Program.toTree (P : Program) : Tree :=
  .node [.str P.target, Tree.ofList tableTree P.inputs, Tree.ofList tableTree P.states, Tree.ofList contractTree P.contracts,
    Tree.ofList namedStageTree P.nodes, Tree.ofList (pairTree Tree.str (Tree.ofList Tree.str)) P.among]

/-- 題名: 検査で使う木が同じ 2 つの形式モデルは、同じモデルである

**The tree determines the program.** Two programs with the same tree are the same.

**木が同じ 2 つの形式モデルは、同じモデルである。** したがって、ある木を持つモデルは高々 1 つである。

変数:
* `P` — パイプラインの形式モデル。例: `mart.valid_orders` のモデル
* `Q` — 木が同じ、もう 1 つの形式モデル。例: 検査のプログラムが項として組み立てたモデル -/
theorem Program.toTree_injective {P Q : Program} (h : P.toTree = Q.toTree) : P = Q := by
  cases P; cases Q
  simpa [Program.toTree, Tree.ofList_inj tableTree_inj, Tree.ofList_inj contractTree_inj, Tree.ofList_inj namedStageTree_inj,
    Tree.ofList_inj (pairTree_inj (f := Tree.str) (g := Tree.ofList Tree.str) (by simp) (fun a b => Tree.ofList_inj (by simp))), and_assoc] using h

/-! ## The certified goals

`all` is the project's constant of contracts; it is a term of the project like a statement or an
assumption, not data of the run. -/

/-- 意味: 契約の宣言が、形式モデルに合うこと。モデルが読み取った契約は、プロジェクトの定数 `all` にある契約と同じで、
相手は互いに異なり、どの場合の問い合わせにも、書かれたとおりの型が付く。

例: 契約を使わないパイプラインでは、型が付くことだけを言う。 -/
structure Declared (P : Program) (all : List GoogleSql.Core.Contract) : Prop where
  describes : ∀ c ∈ P.contracts, ∃ x, c.of? all = some x ∧ c.Describes x
  distinct : ((P.decls all).contracts.map (·.callee)).Nodup
  typed : P.WellTyped all

/-- 意味: `Declared` の判定。検査のプログラムは、この計算の結果が true であることを、カーネルに確かめさせる。 -/
def declaredB (P : Program) (all : List GoogleSql.Core.Contract) : Bool :=
  (P.contracts.all fun c => match c.of? all with | some x => decide (c.Describes x) | none => false) &&
    decide ((P.decls all).contracts.map (·.callee)).Nodup && decide (P.WellTyped all)

theorem declaredB_iff (P : Program) (all : List GoogleSql.Core.Contract) : declaredB P all = true ↔ Declared P all := by
  have h : (P.contracts.all fun c => match c.of? all with | some x => decide (c.Describes x) | none => false) = true ↔
      ∀ c ∈ P.contracts, ∃ x, c.of? all = some x ∧ c.Describes x := by
    simp only [List.all_eq_true]
    refine forall_congr' fun c => forall_congr' fun _ => ?_
    cases c.of? all <;> simp
  simp only [declaredB, Bool.and_eq_true, h, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.3⟩⟩

section
variable (all : List GoogleSql.Core.Contract)

/-- 意味: 木 `T` で述べた、契約の宣言がモデルに合うこと。 -/
def certDeclared (T : Tree) : Prop := ∀ P : Program, P.toTree = T → Declared P all

/-- **The certified postcondition goal**: the postcondition goal of every program whose tree
is `T`. For the tree of a program it is the postcondition goal of that program (`certPost_iff`).

意味: 木 `T` で述べた事後条件の証明目標。木が `T` であるどの形式モデルについても、事後条件の証明目標
（`Program.postGoal`）が成り立つこと。木が `T` のモデルは高々 1 つなので、モデル `P` の木について述べれば、
`P` の事後条件の証明目標そのものである。検査のプログラムがカーネルに問うのは、この形の命題である。

例: `certPost [] ‹mart.valid_orders のモデルの木› Shop.amountsPositive []`。 -/
def certPost (T : Tree) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ P : Program, P.toTree = T → P.postGoal all rd as

/-- 意味: 木 `T` で述べた成功の保証の証明目標。木が `T` であるどの形式モデルについても、成功の保証の
証明目標（`Program.successGoal`）が成り立つこと。 -/
def certSuccess (T : Tree) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ P : Program, P.toTree = T → P.successGoal all rd as

/-- 意味: 木 `T` で述べた正常実行の証明目標。木が `T` であるどの形式モデルについても、正常実行の証明目標
（`Program.runGoal`）が成り立つこと。 -/
def certRun (T : Tree) (as : List AssumptionDef) : Prop :=
  ∀ P : Program, P.toTree = T → P.runGoal all as

/-- 意味: 木 `T` で述べた充足可能性の証明目標。木が `T` であるどの形式モデルについても、充足可能性の
証明目標（`Program.satGoal`）が成り立つこと。木が `T` のモデルが無ければ中身なく成り立つが、検査の
プログラムは、木が `T` であるモデルの項をカーネルが受理したときにだけ、この命題を問う。 -/
def certSat (T : Tree) (as : List AssumptionDef) : Prop :=
  ∀ P : Program, P.toTree = T → P.satGoal all as

/-- 意味: 木 `T` で述べた、入力テーブルの行の有無まで述べる両立の命題（`Program.satShown`）。報告にだけ使う。 -/
def certShown (T : Tree) (as : List AssumptionDef) (k : WitnessRows) : Prop :=
  ∀ P : Program, P.toTree = T → P.satShown all as k

/-- What holds of a program holds of every program with its tree. -/
theorem Program.of_tree {motive : Program → Prop} {P : Program} {T : Tree} (h : P.toTree = T) (hp : motive P) :
    ∀ Q : Program, Q.toTree = T → motive Q := fun _ hq => Program.toTree_injective (h.trans hq.symm) ▸ hp

theorem certDeclared_intro (P : Program) (T : Tree) (h : P.toTree = T) (hp : declaredB P all = true) : certDeclared all T :=
  Program.of_tree h ((declaredB_iff P all).1 hp)

/-- **A proof of the goal of a program whose tree is `T` is a proof of the certified goal for
`T`.** The verifier applies this theorem to the term it built (`P`), the tree
literal (`T`), the theorem the kernel accepted for `P.toTree = T`, and the theorem the
evidence names.

**木が `T` であるモデルの証明目標の証明は、木 `T` で述べた目標の証明である。** 検査のプログラムは、
この定理を、組み立てたモデルの項 `P`、木のリテラル `T`、カーネルが受理した `P.toTree = T` の定理、
証拠が挙げた定理に適用した項を、カーネルに検査させる。

変数:
* `all` — プロジェクトの契約の定数。例: 契約なし
* `P` — 形式モデル。例: 検査のプログラムが項として組み立てたモデル
* `T` — その木。例: 今回の実行のモデルの木のリテラル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `h` — `P` の木が `T` であること。例: カーネルが受理した定理
* `hp` — `P` についての証明目標の証明。例: 証拠が挙げた定理 -/
theorem certPost_intro (P : Program) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (h : P.toTree = T) (hp : P.postGoal all rd as) : certPost all T rd as := Program.of_tree h hp

theorem certSuccess_intro (P : Program) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (h : P.toTree = T) (hp : P.successGoal all rd as) : certSuccess all T rd as := Program.of_tree h hp

theorem certRun_intro (P : Program) (T : Tree) (as : List AssumptionDef)
    (h : P.toTree = T) (hp : P.runGoal all as) : certRun all T as := Program.of_tree h hp

theorem certSat_intro (P : Program) (T : Tree) (as : List AssumptionDef)
    (h : P.toTree = T) (hp : P.satGoal all as) : certSat all T as := Program.of_tree h hp

theorem certShown_intro (P : Program) (T : Tree) (as : List AssumptionDef) (k : WitnessRows)
    (h : P.toTree = T) (hp : P.satShown all as k) : certShown all T as k := Program.of_tree h hp

/-- 題名: 形式モデルの木で述べた、入力テーブルの行の有無まで述べる両立の命題は、そのモデルの命題と同値である -/
theorem certShown_iff (P : Program) (as : List AssumptionDef) (k : WitnessRows) :
    certShown all P.toTree as k ↔ P.satShown all as k :=
  ⟨fun h => h P rfl, certShown_intro all P _ as k rfl⟩

theorem certDeclared_iff (P : Program) : certDeclared all P.toTree ↔ Declared P all :=
  ⟨fun h => h P rfl, fun h => certDeclared_intro all P _ rfl ((declaredB_iff P all).2 h)⟩

/-- 題名: 形式モデルの木で述べた事後条件の目標は、そのモデルの事後条件の目標と同値である

**The certified goal for the tree of a program is the goal of that program.**

**モデルの木で述べた事後条件の目標は、そのモデルの事後条件の目標と同じである。**

変数:
* `all` — プロジェクトの契約の定数。例: 契約なし
* `P` — 形式モデル。例: 今回の実行のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし -/
theorem certPost_iff (P : Program) (rd : ReqDef) (as : List AssumptionDef) :
    certPost all P.toTree rd as ↔ P.postGoal all rd as :=
  ⟨fun h => h P rfl, certPost_intro all P _ rd as rfl⟩

/-- 題名: 形式モデルの木で述べた成功の保証の目標は、そのモデルの成功の保証の目標と同値である -/
theorem certSuccess_iff (P : Program) (rd : ReqDef) (as : List AssumptionDef) :
    certSuccess all P.toTree rd as ↔ P.successGoal all rd as :=
  ⟨fun h => h P rfl, certSuccess_intro all P _ rd as rfl⟩

/-- 題名: 形式モデルの木で述べた正常実行の目標は、そのモデルの正常実行の目標と同値である -/
theorem certRun_iff (P : Program) (as : List AssumptionDef) :
    certRun all P.toTree as ↔ P.runGoal all as :=
  ⟨fun h => h P rfl, certRun_intro all P _ as rfl⟩

/-- 題名: 形式モデルの木で述べた前提の充足可能性の目標は、そのモデルの充足可能性の目標と同値である -/
theorem certSat_iff (P : Program) (as : List AssumptionDef) :
    certSat all P.toTree as ↔ P.satGoal all as :=
  ⟨fun h => h P rfl, certSat_intro all P _ as rfl⟩

end

/-! ## Goals written for one sequence of queries

Where no node has a state and none runs several statements, the generated goals are about a `Model`. The
verifier turns a theorem about it into one about `Model.program` before it asks for the certified goal. -/

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}

theorem Model.program_post (h : m.Alone) (hp : Verify.postGoal m all rd as) : m.program.postGoal all rd as := (Model.program_goals h).1.2 hp

theorem Model.program_success (h : m.Alone) (hp : Verify.successGoal m all rd as) : m.program.successGoal all rd as :=
  (Model.program_goals h).2.1.2 hp

theorem Model.program_run (h : m.Alone) (hp : Verify.runGoal m all as) : m.program.runGoal all as :=
  (Model.program_goals (rd := ⟨"", [], fun _ _ => True⟩) h).2.2.1.2 hp

theorem Model.program_sat (h : m.Alone) (hp : Verify.satGoal m all as) : m.program.satGoal all as :=
  (Model.program_goals (rd := ⟨"", [], fun _ _ => True⟩) h).2.2.2.1.2 hp

theorem Model.program_shown (h : m.Alone) (k : WitnessRows) (hp : Verify.satShown m all as k) : m.program.satShown all as k :=
  ((Model.program_goals (rd := ⟨"", [], fun _ _ => True⟩) h).2.2.2.2 k).2 hp

/-- 意味: 1 つの問い合わせで作り直すテーブルか論理ビューなら、その閉包のノード。 -/
def _root_.Flowtract.GoogleSql.Core.Stage.plain? : Stage → Option Node
  | .result q d => some (.result q d)
  | .view q cols => some (.view q cols)
  | _ => none

/-- 意味: どのノードも 1 つの問い合わせのノードなら、その閉包。 -/
def plainNodes : Stages → Option Closure
  | [] => some []
  | (n, x) :: rest => x.plain?.bind fun y => (plainNodes rest).map ((n, y) :: ·)

theorem plainNodes_spec : ∀ {es : Stages} {ns : Closure}, plainNodes es = some ns → ns.map (fun x => (x.1, stageOf x.2)) = es
  | [], _, h => by cases h; rfl
  | (n, x) :: rest, ns, h => by
    simp only [plainNodes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, ms, hm, rfl⟩ := h
    rw [List.map_cons, plainNodes_spec hm]
    cases x <;> cases hy <;> rfl

/-- 意味: パイプラインが、1 つの問い合わせで作り直すテーブルと論理ビューだけからなるときの、その形式モデル。ほかのノードがあれば「なし」。 -/
def Program.plain? (P : Program) : Option Model :=
  if P.states = [] then (plainNodes P.nodes).map fun ns =>
    { target := P.target, inputs := P.inputs, contracts := P.contracts, nodes := ns, clocks := P.clocks, order := P.order, among := P.among }
  else none

/-- 題名: 1 つの問い合わせのノードだけからなるパイプラインの形式モデルは、もとのパイプラインと同じものを表す -/
theorem Program.plain_program {P : Program} {m : Model} (h : P.plain? = some m) : m.program = P ∧ m.Alone := by
  obtain ⟨target, inputs, states, contracts, nodes, among⟩ := P
  simp only [Program.plain?, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨rfl, ns, hn, rfl⟩ := h
  exact ⟨by simp only [Model.program, plainNodes_spec hn], rfl, by simp only [Model.program, plainNodes_spec hn], by simp only [Model.program, plainNodes_spec hn]⟩

end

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
定理の名前、使う前提の充足可能性の定理の名前（あれば）、反例のデータの定数の名前（あれば）、対象の名前（あれば）。 -/
def evidenceItemTree (e : Evidence) : Tree :=
  .node [.str e.proposition, kindTree e.kind, nameTree e.proof, Tree.ofList nameTree e.used,
    nameTree e.witness, Tree.ofOption nameTree e.usedWitness,
    Tree.ofOption nameTree e.counterexample, Tree.ofOption .str e.target]

theorem evidenceItemTree_inj (a b : Evidence) : evidenceItemTree a = evidenceItemTree b ↔ a = b := by
  cases a; cases b
  simp [evidenceItemTree, kindTree_inj, nameTree_inj, Tree.ofList_inj nameTree_inj,
    Tree.ofOption_inj nameTree_inj, Tree.ofOption_inj (f := Tree.str) (fun a b => by simp)]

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
