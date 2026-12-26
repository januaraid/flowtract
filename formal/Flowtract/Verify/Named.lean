import Flowtract.Adapter.Json

/-!
# Flowtract.Verify.Named — the names that the catalog data and the page share

The generator writes the state of a proof, the end of a saved run and what a saved result has to do with the present object into the data of
the catalog by a name, and the page looks for the same names. They stand here, apart from the rules that decide which one holds
(`Flowtract.Verify.Status`, `Flowtract.Verify.Saved`, `Flowtract.Verify.ModelConditions`, `Flowtract.Catalog`), because everything a module of
the page imports becomes part of the WebAssembly module: those rules rest on the conversion and the meaning of SQL, of which the page computes nothing.
-/

namespace Flowtract.Verify.Status

/-- **The state of proof of a condition or of a requirement.**

意味: 条件または要件の証明状況。証明済み、証明済み・未形式化あり（要件のみ）、未証明、反例あり、未形式化。 -/
inductive State where
  | proved
  | provedWithUnformalized
  | notProved
  | counterexample
  | unformalized
  deriving DecidableEq, Repr

def State.name : State → String
  | .proved => "proved"
  | .provedWithUnformalized => "provedWithUnformalized"
  | .notProved => "notProved"
  | .counterexample => "counterexample"
  | .unformalized => "unformalized"

/-- **How the saved run ended**, apart from the states of proof.

意味: 保存した実行の終わり方。証明状況とは別の軸。終了コード 0 と 1 だけが通常の終わり方で、そのときだけ
証明状況がある。 -/
inductive RunKind where
  /-- 意味: 終了コード 0 または 1。証明状況がある。 -/
  | normal
  /-- 意味: 入力の不備（終了コード 3）。 -/
  | invalidInput
  /-- 意味: 対応範囲外（終了コード 4）。 -/
  | unsupported
  /-- 意味: 証拠どうしの矛盾（終了コード 5）。検証の仕組みの異常。 -/
  | conflictingEvidence
  /-- 意味: 時間・メモリの上限による中断（終了コード 5）。 -/
  | interrupted
  /-- 意味: そのほかの処理の失敗や異常（終了コード 5）。 -/
  | technicalAnomaly
  /-- 意味: コマンドの誤用（終了コード 2）。 -/
  | usage
  /-- 意味: Flowtract の終了コードではない値、または読めない終了コード。 -/
  | unknownExit
  deriving DecidableEq, Repr

def RunKind.name : RunKind → String
  | .normal => "normal"
  | .invalidInput => "invalidInput"
  | .unsupported => "unsupported"
  | .conflictingEvidence => "conflictingEvidence"
  | .interrupted => "interrupted"
  | .technicalAnomaly => "technicalAnomaly"
  | .usage => "usage"
  | .unknownExit => "unknownExit"

end Flowtract.Verify.Status

namespace Flowtract.Verify.Saved

/-- **What a saved result has to do with the present object.**

意味: 保存した検証結果と、現在の対象との対応。検証の結果（証明済みかどうか）とは別の情報である。 -/
inductive Correspondence where
  /-- 意味: 比べる識別が、すべて両方にあり、すべて等しい。 -/
  | corresponds
  /-- 意味: 両方にある識別のうち、違うものがある。再検証が要る。 -/
  | needsReverification
  /-- 意味: 違うものは無いが、どちらかに無い識別がある。一致を確認できない。 -/
  | cannotBeConfirmed
  deriving DecidableEq, Repr

def Correspondence.name : Correspondence → String
  | .corresponds => "corresponds"
  | .needsReverification => "needsReverification"
  | .cannotBeConfirmed => "cannotBeConfirmed"

end Flowtract.Verify.Saved

namespace Flowtract.Verify.ModelConditions

open Flowtract.Adapter (Json)

/-- **Whether a premise of this kind is a condition of the model as a whole**, told in the list of this module. Every other kind, among them
every kind nobody has thought of yet, has a row of its own in the table of the premises (`Viewer.premise_there`): the list of kinds stands
here once, and what is not in it is not lost.

意味: 外部の前提 1 件の種類が、形式モデル全体が実際の動作と合うための条件か。そうなら、実行環境について確認することの一覧に、事実ごとにまとめて
示す。ほかの種類は、知らない種類も含めて、前提の表に 1 件ずつ示す。 -/
def general (premise : Json) : Bool :=
  ["noInterference", "standardUpdate", "sqlValidity", "statement", "statementSuccess", "inputsUnchanged", "rowsVisible"].contains
    ((premise.getStr? "kind").getD "")

end Flowtract.Verify.ModelConditions

namespace Flowtract.Catalog

/-- What a declaration made by a fixed rule of Lean says of the definition it is made from. The rule is the same for
every definition, so whoever reads the definition and knows the form knows what the declaration says.

意味: Lean が決まった規則で作る宣言の形。元の定義を読めば、その宣言が何を述べるかが分かるもの。

例: 構造体 `Order` のフィールド `amount` の取り出し。 -/
inductive Form where
  | constructor | projection | cases | index | distinct | injective | size | branches | equation
  deriving DecidableEq, Repr

def Form.all : List Form :=
  [.constructor, .projection, .cases, .index, .distinct, .injective, .size, .branches, .equation]

/-- 意味: 出力の中での、形の名前。 -/
def Form.key : Form → String
  | .constructor => "constructor" | .projection => "projection" | .cases => "cases" | .index => "index"
  | .distinct => "distinct" | .injective => "injective" | .size => "size" | .branches => "branches"
  | .equation => "equation"

/-- What the form says, in words for the reader; the definition is named beside it. -/
def Form.says : Form → String
  | .constructor => "元の定義に書かれたとおりの中身から、その型の値を作るもの。"
  | .projection => "元の定義に書かれた、その名前のフィールドの値を取り出すもの。"
  | .cases => "元の定義の型の値を、作り方（構成子）ごとに分けて扱うための、Lean の決まった規則。"
  | .index => "元の定義の型の値が、書かれた順で何番目の作り方（構成子）によるかを表す番号（先頭が 0）。"
  | .distinct => "元の定義の型について、作り方（構成子）の違う値は等しくないこと、作り方の同じ値が等しければ中身も等しいことを述べる、Lean の決まった規則。"
  | .injective => "元の定義の型について、同じ作り方（構成子）による 2 つの値が等しければ、中身も等しいことを述べる定理。"
  | .size => "元の定義の型の値の大きさを数えるもの。再帰が止まることを示すために使う。"
  | .branches => "元の宣言の中に書かれた場合分けを、Lean が取り出したもの。どの場合があるかは、下の型に、場合ごとに 1 つの引数として書かれている。"
  | .equation => "元の定義が定める値を、等式として述べる定理。"

/-- 意味: モジュール `m` が、Lean の配布物のものか。 -/
def ofDistribution (m : String) : Bool :=
  ["Init", "Std", "Lean", "Lake"].contains ((m.splitOn ".").headD "")

end Flowtract.Catalog
