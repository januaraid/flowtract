import Flowtract.Translate.SwapCheck
import Flowtract.GoogleSql.Core.Merge.Window

/-!
# The check of the time span of a batch

For a dbt model with `incremental_strategy: microbatch`, Flowtract writes declarations in front of the statements that draw the
time span of the batch (`Adapter.windowDeclarations`). What they became in the pipeline of a goal has to be the three plans
`Core.Batch.runNodes_window` speaks about, in the creation, the update and the full refresh; otherwise nothing is delivered.
-/

namespace Flowtract.Translate

open GoogleSql.Core (Segment TimePart Stage)

/-- 意味: バッチの期間を引く宣言が、`microbatch` のモデル `n` の文に置かれているか。 -/
def _root_.Flowtract.Adapter.RawNode.batched (n : Adapter.RawNode) : Bool :=
  match (n.incremental.map (·.statement) : Option Adapter.UpdateStatement) with
  | some (.dbt d) => !d.declarations.isEmpty
  | _ => false

/-- 意味: `microbatch` のモデル `n` の、バッチの大きさ。モデルの宣言が、その大きさの期間を引く宣言（`windowDeclarations`）と同じであるもの。 -/
def _root_.Flowtract.Adapter.RawNode.batch (n : Adapter.RawNode) : Option TimePart :=
  match (n.incremental.map (·.statement) : Option Adapter.UpdateStatement) with
  | some (.dbt d) => (["hour", "day", "month", "year"].find? fun s => Adapter.windowDeclarations s == d.declarations).bind partitionPart
  | _ => none

/-- 意味: 段 `s` が、作成、増分更新、全件更新（在るテーブルの全件更新を含む）のどれでも、大きさ `p` のバッチの期間を引く 3 つの文を含むこと。 -/
def spansOf (p : TimePart) : Stage → Bool
  | .kept u => (u.create :: u.update :: (u.refresh.toList ++ u.rebuild.toList)).all (GoogleSql.Core.Batch.draws Adapter.batchStart Adapter.batchEnd p)
  | _ => false

/-- 意味: ノード `n` が `microbatch` のモデルなら、名前と段の一覧 `stages` に `n` があり、その段が、宣言された大きさのバッチの期間を引くこと。 -/
def _root_.Flowtract.Adapter.RawNode.spansIn (n : Adapter.RawNode) (stages : List (String × Stage)) : Bool :=
  !n.batched || match n.batch with
    | some p => stages.any (·.1 == n.name) && stages.all fun x => x.1 != n.name || spansOf p x.2
    | none => false

theorem batch_sizes {n : Adapter.RawNode} {p : TimePart} (h : n.batch = some p) : p ∈ GoogleSql.Core.Batch.sizes := by
  unfold Adapter.RawNode.batch at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    have := List.mem_of_find?_eq_some hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> cases h <;> decide
  · cases h

end Flowtract.Translate
