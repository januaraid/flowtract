import Flowtract.Pipeline

/-!
# Flowtract.Obligation — shared data model and the meaning of generated goals

## Shared data model and interface
Stated requirement Lean and the Lean obtained from SQL speak about the **same**
mathematical objects:
* input: `Sql.Database` — named bags of rows of nullable values (`Sql.Value`): the
  ordinary input tables and, under the name of a pipeline node, the state of that node's
  table before the run (absent, or present with its rows; `Pipeline.PreState`);
* output: `Sql.Table` — the bag of rows of the target table after the run (its final
  state);
* requirement library `ReqLib` (the elaborated, stated Lean files; external obligation:
  digest ↔ elaborated definition):
  - `req st`: target table, its columns with their types, postcondition `Database → Table → Prop`;
  - `assume a`: assumption predicate `Database → Prop`.
* pipeline side: `versionSem` = composed semantics (`Pipeline.dagSem`) of the closure of
  a `VersionIdentity`, resolved by the trusted resolver, each node with its declared
  update (`Pipeline.nodeSem`).

## Denotation of a generated goal
`Goal.denote` is a **fixed template** indexed only by the goal's fields:
* `post`        → `PartialCorrect (versionSem impl target) ⟨⋀ assumptions, req.post⟩`;
* `success`     → `TotalSuccess (versionSem impl target) ⟨⋀ assumptions, _⟩`.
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

/-- 意味: 明示された前提 1 つの定義。入力データベースについての条件からなる。

例: 「`orders` の `customer_id` 列はどの行でも NULL でない」という条件。 -/
structure AssumptionDef where
  /-- 意味: 前提の内容。入力データベースが満たしているはずの条件。 -/
  pred : Database → Prop

/-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を、識別子から引く表の組。

例: 識別子 d1 から「売上金額は負にならない」という要件の文の定義を引く表。 -/
structure ReqLib where
  /-- 意味: 要件の文の識別子から、その定義（対象テーブル、列、条件）を引く表。定義されていない識別子には結果が無い。 -/
  req : Digest → Option ReqDef
  /-- 意味: 前提（名前と識別子）から、その定義を引く表。 -/
  assume : (String × Digest) → Option AssumptionDef

/-- Trusted elaboration: SQL resolution, the function registry with the execution context
(the meaning of every function call), and the stated library. The registry comes with a
proof of its consistency: an elaboration cannot be built on an inconsistent registry. -/
structure Elab where
  /-- 意味: SQL の意味を決める環境。関数の登録簿と実行文脈を持ち、関数呼出しの意味を定める。 -/
  env : Env
  consistent : env.reg.Consistent
  /-- 意味: ノードのコンパイル済みの定義の識別子から、その定義（作成のクエリと、増分更新のノードなら増分クエリ・更新方式・全件更新の指定）への、信頼される対応。解決できない識別子には結果が無い。 -/
  resolve : Digest → Option (NodeProgram Query)
  /-- 意味: 明示された要件ライブラリ。要件の文と前提の定義を識別子から引く。 -/
  lib : ReqLib

/-- 意味: 入力データベース db が前提の集合 as をすべて満たす、という条件。どの前提もライブラリに定義があり、その条件が db で成り立つこと。入力データベースは、通常の入力テーブルと、ノードのテーブルの更新前の状態を含むので、更新前の状態についての前提（例: 「更新前の `sales_daily` の注文IDは重複しない」）も、ほかの前提と同じ明示された前提である。

例: 前提が「注文IDは重複しない」だけなら、注文IDに重複の無いデータベースがこの条件を満たす。 -/
def asDenote (E : Elab) (as : AssumptionSet) (db : Database) : Prop :=
  ∀ a ∈ as, ∃ d, E.lib.assume a = some d ∧ d.pred db

/-- 意味: 前提の集合 as が充足可能である、という条件。すべての前提を同時に満たす入力データベースが少なくとも 1 つ在ること。矛盾した前提による中身の無い証明を退けるために使う。

例: 「金額はすべて正」と「金額はすべて負」を、空でないテーブルについて同時に前提にすると成り立たない。 -/
def satDenote (E : Elab) (as : AssumptionSet) : Prop := ∃ db, asDenote E as db

/-- 意味: 実装の版 v が対象テーブル target について表す意味（入力データベースと、対象テーブルについての実行結果の関係）。依存閉包の全ノードの定義を解決し、ノードごとの意味（全件置換、または更新前の状態への宣言された更新方式の適用）を合成して得る。入力データベースは更新前の状態を含み、結果は対象テーブルの更新後の最終状態である。解決できなければ結果は無い。

例: 閉包が `stg_orders` と `sales_daily` の 2 ノードなら、2 つのノードを依存の順に実行したときの `sales_daily` の結果。 -/
def versionSem (E : Elab) (v : VersionIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes E.resolve v.closure).map fun ns => dagSem (nodeSem (srcSem E.env)) ns target

/-- 意味: 生成された証明目標 g が何を主張するかを、目標の項目だけから決める固定の雛形。種類が事後条件なら「前提を満たす入力（更新前の状態を含む）に対して実装が成功したとき、その結果（更新後の最終状態）は要件の条件を満たす」。成功の保証なら「前提を満たす入力に対して、実装は必ず成功する」。どの場合も、文の定義がライブラリに在り、対象テーブルが一致し、版の意味が得られることを含む。

例: 実装の版 v12、対象 `sales_daily`、文「売上金額は負にならない」、種類が事後条件の目標は、「前提を満たすどの入力でも、v12 が作る `sales_daily` に負の売上金額は無い」を主張する。 -/
def Goal.denote (E : Elab) (g : Goal) : Prop :=
  match g.kind with
  | .post => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      PartialCorrect sem ⟨asDenote E g.assumptions, rd.post, false⟩
  | .success => ∃ rd sem, E.lib.req g.statement = some rd ∧ rd.target = g.target ∧
      versionSem E g.impl g.target = some sem ∧
      TotalSuccess sem ⟨asDenote E g.assumptions, rd.post, true⟩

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

end Flowtract
