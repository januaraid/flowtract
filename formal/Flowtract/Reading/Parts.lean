import Flowtract.Verify

/-!
# Flowtract.Reading.Parts — what is a constraint and what only identifies its object

The reading of a requirement statement has one entry for each field of `Flowtract.ReqDef`: the
target table, the types of its columns, the condition. A person who reviews a business
requirement needs the condition; the other two say what it is about. This file says which
entry is which, so that a page can fold the technical ones.

The ground is the field, and nothing else: no words, no names, no guess about what a condition
means. A field that is not listed is a **constraint** (`partKind`), so a constraint is never
called technical because it was not recognised. Only two fields are technical
(`technical_fields`), and neither is part of what a proof of the requirement proves
(`goal_without_identification`): a verification compares them with the implementation apart from
the proof.
-/

namespace Flowtract.Reading

open Flowtract Flowtract.Verify

/-- 意味: 読み下しの項目の役割。 -/
inductive PartKind where
  /-- 守るべきこと。業務上の制約、または入力についての前提。 -/
  | constraint
  /-- 何についての文かを示す名前。 -/
  | identification
  /-- 対象のテーブルの列の型。 -/
  | columnTypes
  /-- 前提が読むテーブルの一覧。 -/
  | scope
  deriving DecidableEq, Repr

/-- 意味: 構造体の項目ごとの役割。挙げていない項目は、すべて「守るべきこと」とする。 -/
def partKind (field : String) : PartKind :=
  if field == "Flowtract.ReqDef.target" then .identification
  else if field == "Flowtract.ReqDef.columns" then .columnTypes
  else if field == "Flowtract.AssumptionDef.tables" then .scope
  else .constraint

/-- 意味: 技術的な定義として折りたたんでよいか。前提が読むテーブルの一覧は、前提の範囲を決めるので、たたまない。 -/
def PartKind.technical : PartKind → Bool
  | .identification | .columnTypes => true
  | .constraint | .scope => false

def PartKind.key : PartKind → String
  | .constraint => "constraint" | .identification => "identification"
  | .columnTypes => "columnTypes" | .scope => "scope"

#guard [``ReqDef.target, ``ReqDef.columns, ``AssumptionDef.tables].map (partKind ·.toString) ==
  [.identification, .columnTypes, .scope]
#guard partKind (``ReqDef.post).toString == .constraint && partKind (``AssumptionDef.pred).toString == .constraint &&
  partKind (``AssumptionDef.absent).toString == .constraint

/-- 題名: 技術的な定義として扱うのは、要件の文の対象テーブル名と出力の列の一覧（名前と型）だけである

**Only the target name and the column types of a requirement statement are technical.**

変数:
* `f` — 構造体の項目の名前。例: `Flowtract.ReqDef.columns` -/
theorem technical_fields {f : String} (h : (partKind f).technical = true) :
    f = "Flowtract.ReqDef.target" ∨ f = "Flowtract.ReqDef.columns" := by
  unfold partKind at h
  split at h
  next e => exact .inl (by simpa using e)
  split at h
  next e => exact .inr (by simpa using e)
  split at h <;> simp [PartKind.technical] at h

/-- 題名: 技術的な定義として扱う項目を変えても、要件の証明目標は変わらない

**The entries called technical are no part of what is proved.** Whatever target name and column
types a requirement statement has, its proof goals are those of its condition. (The target name
and the column types are compared with the implementation by the verification itself.)

変数:
* `m` — 形式モデル。例: `mart.valid_orders` を作るモデル
* `rd` — 要件の文。例: 「金額は正」
* `as` — 前提の一覧
* `t` — 別の対象テーブル名
* `cs` — 別の列の一覧 -/
theorem goal_without_identification (m : Model) (rd : ReqDef) (as : List AssumptionDef) (t : String)
    (cs : List OutputColumn) :
    postGoal m { rd with target := t, columns := cs } as = postGoal m rd as ∧
      successGoal m { rd with target := t, columns := cs } as = successGoal m rd as := ⟨rfl, rfl⟩

end Flowtract.Reading
