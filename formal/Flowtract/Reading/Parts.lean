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

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- 意味: 読み下しの項目の役割。 -/
inductive PartKind where
  /-- 守るべきこと。業務上の制約、または入力についての前提。 -/
  | constraint
  /-- 何についての文かを示す名前。 -/
  | identification
  /-- 対象のテーブルの列の一覧。 -/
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
#guard partKind (``ReqDef.post).toString == .constraint && partKind (``AssumptionDef.pred).toString == .constraint

/-- 題名: 技術的な定義として扱うのは、要件の文の対象テーブル名と出力の列の一覧（名前と型）だけである

**Only the target name and the list of columns of a requirement statement are technical.**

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

**The entries called technical are no part of what is proved.** Whatever target name and
columns a requirement statement has, its proof goals are those of its condition. (The target name
and the columns are compared with the implementation by the verification itself.)

変数:
* `m` — 形式モデル。例: `mart.valid_orders` を作るモデル
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `rd` — 要件の文。例: 「金額は正」
* `as` — 前提の一覧
* `t` — 別の対象テーブル名
* `cs` — 別の列の一覧 -/
theorem goal_without_identification (m : Model) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) (t : String)
    (cs : List OutputColumn) :
    postGoal m all { rd with target := t, columns := cs } as = postGoal m all rd as ∧
      successGoal m all { rd with target := t, columns := cs } as = successGoal m all rd as := ⟨rfl, rfl⟩

/-! ## The entries of an assumption that stand behind the names of its tables -/

/-- 意味: 前提の読み下しの項目の役割。項目の名前と、その値がテーブル名の一覧として読み取れたときの一覧から決める。値を読み取れない項目は「守るべきこと」とする。

例: 項目 `AssumptionDef.tables` の値がテーブル名の一覧として読めなければ、守るべきことの 1 つとして示す。 -/
def rowKind (field : String) (names : Option (List String)) : PartKind :=
  match partKind field, names with
  | .scope, none => .constraint
  | k, _ => k

#guard rowKind (``AssumptionDef.tables).toString none == .constraint

/-- 意味: 見出しにまとめて、たたんで示してよい項目か。前提が読むテーブルの一覧は、その名前を見出しに示すことを条件にたたむ。 -/
def PartKind.folded : PartKind → Bool
  | .scope => true
  | k => k.technical

/-- 題名: たたんで示す項目は、要件の文の対象テーブル名と出力の列の一覧、前提が読むテーブルの名前の一覧だけである

**What is folded is one of three entries; a list of tables only when its names were read.**

変数:
* `f` — 構造体の項目の名前。例: `Flowtract.AssumptionDef.tables`
* `names` — 値から読み取れたテーブル名の一覧。例: `raw.orders` だけの一覧 -/
theorem folded_fields {f : String} {names : Option (List String)} (h : (rowKind f names).folded = true) :
    f = "Flowtract.ReqDef.target" ∨ f = "Flowtract.ReqDef.columns" ∨ (f = "Flowtract.AssumptionDef.tables" ∧ names ≠ none) := by
  by_cases h1 : f = "Flowtract.ReqDef.target"
  · exact .inl h1
  by_cases h2 : f = "Flowtract.ReqDef.columns"
  · exact .inr (.inl h2)
  by_cases h3 : f = "Flowtract.AssumptionDef.tables"
  · subst h3
    cases names with
    | none => simp [rowKind, partKind, PartKind.folded, PartKind.technical] at h
    | some ns => exact .inr (.inr ⟨rfl, by simp⟩)
  have hk : partKind f = .constraint := by simp [partKind, h1, h2, h3]
  simp [rowKind, hk, PartKind.folded, PartKind.technical] at h

end Flowtract.Reading
