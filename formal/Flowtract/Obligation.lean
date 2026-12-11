import Flowtract.Pipeline

/-!
# Flowtract.Obligation — shared data model and generated obligations (RV-12, RV-16, N-16)

## Shared data model and interface (RV-12)
Stated requirement Lean and the Lean obtained from SQL speak about the **same**
mathematical objects:
* input: `Sql.Database` — named bags of rows of nullable INT64 values (`Sql.Value`);
* output: `Sql.Table` — the bag of rows of the target table;
* requirement library `ReqLib` (the elaborated, stated Lean files; external obligation:
  digest ↔ elaborated definition):
  - `req st`: target table, its columns with their types, postcondition `Database → Table → Prop`;
  - `assume a`: assumption predicate `Database → Prop` and whether its truth depends on
    the execution context (N-16);
  - `pres st`: target table, stated observation scope digest and observed columns.
  - `sample d`: a stored example — an input database and an output table of the target.
* pipeline side: `versionSem` = composed semantics (`Pipeline.dagSem`) of the closure of
  a `VersionIdentity`, resolved by the trusted resolver.

## Denotation of a generated goal (RV-12)
`Goal.denote` is a **fixed template** indexed only by the goal's fields:
* `post`        → `PartialCorrect (versionSem impl target) ⟨⋀ assumptions, req.post⟩`;
* `success`     → `TotalSuccess (versionSem impl target) ⟨⋀ assumptions, _⟩` (Q-07, D04);
* `preservation`→ `Preserves (⋀ assumptions) (versionSem baseline) obs (versionSem impl) obs`
  where `obs` is fixed by the stated preservation statement (`pres st`), whose scope
  must equal the goal's scope. The statement digest is therefore used (RV-12).
There are no free `post` / `requireSuccess` parameters: both come from the stated
statement and the obligation kind.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-- 意味: 要件の文 1 つの定義。対象テーブル名、対象テーブルの列とその型、対象テーブルが満たすべき条件からなる。

例: 対象が `sales_daily`、列が 2 つ、条件が「売上金額の列に負の値が無い」という定義。 -/
structure ReqDef where
  target : String
  /-- The columns of the target table the statement is about, with their types, in order
  (type check: compared with the schema the compiled pipeline gives the target).

  意味: 要件の文が述べる対象テーブルの列の型の、順序どおりの並び。実装の対象テーブルのスキーマと照合される。 -/
  columns : Schema
  /-- 意味: 要件が求める条件そのもの。入力データベースと、できあがった対象テーブルの内容について述べる。

  例: 「対象テーブルのどの行も売上金額が 0 以上である」。 -/
  post : Database → Table → Prop

structure AssumptionDef where
  pred : Database → Prop
  /-- N-16: truth depends on the execution context, not only on the data snapshot. -/
  contextDependent : Bool

/-- 意味: 保存の文 1 つの定義。対象テーブル名、観測範囲の識別子、観測する列の番号からなる。基準の版と現在の版を比べるときに、対象テーブルの何を見るかを定める。

例: 対象が `sales_daily` で、0 番目と 1 番目の列だけを観測するという定義。 -/
structure PresDef where
  target : String
  scope : Digest
  /-- Observed columns of the target (the stated observation projection). -/
  columns : List Nat

structure ReqLib where
  /-- 意味: 要件の文の識別子から、その定義（対象テーブル、列、条件）を引く表。定義されていない識別子には結果が無い。 -/
  req : Digest → Option ReqDef
  pres : Digest → Option PresDef
  assume : (String × Digest) → Option AssumptionDef
  /-- Stored example data of a requirement: an input database and an output table of the
  target (REQ-01, REQ-03). -/
  sample : Digest → Option (Database × Table)

/-- Trusted elaboration: SQL resolution, the function registry with the execution context
(the meaning of every function call), and the stated library. The registry comes with a
proof of its consistency: an elaboration cannot be built on an inconsistent registry. -/
structure Elab where
  /-- 意味: SQL の意味を決める環境。関数の登録簿と実行文脈を持ち、関数呼出しの意味を定める。 -/
  env : Env
  consistent : env.reg.Consistent
  /-- 意味: コンパイル済み SQL の識別子から、その SQL が表すクエリへの、信頼される対応。解決できない識別子には結果が無い。 -/
  resolve : Digest → Option Query
  /-- 意味: 明示された要件ライブラリ。要件の文、保存の文、前提、例のデータの定義を識別子から引く。 -/
  lib : ReqLib

/-- 意味: 入力データベース db が前提の集合 as をすべて満たす、という条件。どの前提もライブラリに定義があり、その条件が db で成り立つこと。

例: 前提が「注文IDは重複しない」だけなら、注文IDに重複の無いデータベースがこの条件を満たす。 -/
def asDenote (E : Elab) (as : AssumptionSet) (db : Database) : Prop :=
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.pred db

/-- 意味: 前提の集合 as が充足可能である、という条件。すべての前提を同時に満たす入力データベースが少なくとも 1 つ在ること。矛盾した前提による中身の無い証明を退けるために使う。

例: 「金額はすべて正」と「金額はすべて負」を、空でないテーブルについて同時に前提にすると成り立たない。 -/
def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ db, asDenote E as db

/-- 意味: 実装の版 v が対象テーブル target について表す意味（入力データベースと、対象テーブルについての実行結果の関係）。依存閉包の全ノードの SQL を解決し、ノードごとの意味を合成して得る。解決できなければ結果は無い。

例: 閉包が `stg_orders` と `sales_daily` の 2 ノードなら、2 つのクエリを依存の順に実行したときの `sales_daily` の結果。 -/
def versionSem (E : Elab) (v : VersionIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes E.resolve v.closure).map fun ns => dagSem (srcSem E.env) ns target

def project (cols : List Nat) (r : Row) : Row := cols.map fun i => r[i]?.getD none

/-- Observation fixed by a stated preservation statement.

意味: 保存の文 pd が定める「観測」。テーブル t の各行を観測する列だけに絞り、絞ったあとの行ごとに、それが何行あるかを数える。基準の版と現在の版でこの数が一致することが、保存の内容になる。

例: 0 番目の列だけを観測するなら、0 番目の列の値ごとの行数。 -/
def presObs (pd : PresDef) (t : Table) : Row → Nat := bagObs (t.map (project pd.columns))

theorem presObs_permInv (pd : PresDef) : PermInv (presObs pd) := by
  intro t t' hp
  exact bagObs_permInv _ _ (hp.map _)

/-- 意味: 生成された証明目標 g が何を主張するかを、目標の項目だけから決める固定の雛形。種類が事後条件なら「前提を満たす入力に対して実装が成功したとき、その結果は要件の条件を満たす」。成功の保証なら「前提を満たす入力に対して、実装は必ず成功する」。保存なら「前提を満たす入力に対して、基準の版と現在の版の観測結果が一致する」。どの場合も、文の定義がライブラリに在り、対象テーブルが一致し、版の意味が得られることを含む。

例: 実装の版 v12、対象 `sales_daily`、文「売上金額は負にならない」、種類が事後条件の目標は、「前提を満たすどの入力でも、v12 が作る `sales_daily` に負の売上金額は無い」を主張する。 -/
def Goal.denote (E : Elab) (g : Goal) : Prop :=
  match g.kind with
  | .post => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      PartialCorrect sem ⟨asDenote E g.assumptions, rd.post, false⟩
  | .success => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      TotalSuccess sem ⟨asDenote E g.assumptions, rd.post, true⟩
  | .preservation => ∃ pd b sc sem old, g.baseline = some b ∧ g.scope = some sc ∧
      E.lib.pres g.statement = some pd ∧ pd.target = g.target ∧ pd.scope = sc ∧
      versionSem E g.impl g.target = some sem ∧ versionSem E b g.target = some old ∧
      Preserves (asDenote E g.assumptions) old (presObs pd) sem (presObs pd)

theorem asDenote_mono {E : Elab} {a b : AssumptionSet} (h : ∀ x ∈ a, x ∈ b) {db : Database}
    (hb : asDenote E b db) : asDenote E a db := fun x hx => hb x (h x hx)

/-- More assumptions keep a goal true (the template is antitone in admissibility). -/
theorem denote_weaken (E : Elab) (g : Goal) (b : AssumptionSet) (h : ∀ x ∈ g.assumptions, x ∈ b)
    (hg : g.denote E) : ({ g with assumptions := b } : Goal).denote E := by
  unfold Goal.denote at hg ⊢
  cases hk : g.kind with
  | post =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hpc⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i s ha hr => hpc i s (asDenote_mono h ha) hr⟩
  | success =>
    rw [hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hts⟩ := hg
    exact ⟨rd, sem, h1, h2, h3, fun i ha => hts i (asDenote_mono h ha)⟩
  | preservation =>
    rw [hk] at hg
    obtain ⟨pd, bb, sc, sem, old, h1, h2, h3, h4, h5, h6, h7, hp⟩ := hg
    exact ⟨pd, bb, sc, sem, old, h1, h2, h3, h4, h5, h6, h7,
      fun i ha => hp i (asDenote_mono h ha)⟩

/-- RV-16: the requirement's postcondition depends only on the stated observation. -/
def Factors (rd : ReqDef) (pd : PresDef) : Prop :=
  ∀ db t t', presObs pd t = presObs pd t' → rd.post db t → rd.post db t'

end Flowtract
