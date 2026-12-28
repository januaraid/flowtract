import Flowtract.Verify.PrintedReport
import Flowtract.Verify.Saved

/-!
# Flowtract.Verify.PrintedIdentity — the three written forms of a result name what the result is about

`report_identifies` is about the report inside the program. Here: the JSON report, the text report and the saved result hold those values;
and every item of evidence of a row stands in both reports, also one about which nothing was asked.
-/

namespace Flowtract.Verify

open Flowtract.Adapter (Json)

/-- 題名: JSON の報告は、今回の対象、仕様と実装の識別値、意味論の識別値、ツールの版を、そのまま書く

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `g` — 要件体系と証拠の出どころ
* `o` — 検証の結果。例: 成立した報告
* `id`、`spec`、`impl`、`sem` — 文書の `identity` の項目と、その中の `specification`、`implementation`、`semanticsDigest` -/
theorem report_identity_json (i : Input) (g : Origin) (o : Cli.Outcome) :
    ∃ id spec impl sem, (reportJson i g o).get? "identity" = some id ∧
      id.get? "target" = some (.str i.translation.target) ∧
      id.get? "specification" = some spec ∧ spec.get? "digest" = some (.str i.specDigest) ∧
      id.get? "implementation" = some impl ∧
        impl.get? "revision" = some (.str i.revision) ∧
        impl.get? "compiledArtifacts" = some (.arr (i.translation.artifacts.map fun a =>
          .obj [("option", .str a.1), ("name", .str a.2.1), ("sha256", .str a.2.2)])) ∧
        impl.get? "closure" = some (.arr (i.closure.map fun n => .obj [("node", .str n.1), ("definitionDigest", .str n.2)])) ∧
        impl.get? "configuration" = some (.obj [("framework", .str i.translation.framework), ("dialect", .str i.dialect), ("engine", .str i.engine)]) ∧
        impl.get? "schemasSha256" = some (.str i.translation.constants.schemasSha256) ∧
      id.get? "semanticsDigest" = some sem ∧ sem.get? "project" = some (.str i.projectSemantics) ∧ sem.get? "tool" = some (.str i.toolSemantics) ∧
      id.get? "toolVersions" = some (.arr (i.toolVersions.map fun v => .obj [("name", .str v.1), ("version", .str v.2)])) :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: 人が読む報告にも、対象、仕様の識別値、成果物ごとの識別値、依存閉包のノードごとの識別値、意味論の識別値、ツールの版の行がある

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `g` — 要件体系と証拠の出どころ
* `o` — 検証の結果
* `a` — 読んだ成果物。例: `compiled`、`compiled.json` とその SHA-256 -/
theorem report_identity_text (i : Input) (g : Origin) (o : Cli.Outcome) :
    oneLine ("Target: " ++ i.translation.target) ∈ reportLines i g o ∧
    oneLine ("Specification (identification of the requirement system as compiled in this run): " ++ i.specDigest) ∈ reportLines i g o ∧
    (∀ a ∈ i.translation.artifacts, oneLine ("  --" ++ a.1 ++ " " ++ (if a.2.1.isEmpty then "(the file named)" else a.2.1) ++ " " ++ a.2.2) ∈ reportLines i g o) ∧
    oneLine ("Dependency closure: " ++ ", ".intercalate (i.closure.map fun n => n.1 ++ " (" ++ n.2 ++ ")")) ∈ reportLines i g o ∧
    oneLine ("Semantics digest: project " ++ i.projectSemantics ++ ", tool " ++ i.toolSemantics) ∈ reportLines i g o ∧
    oneLine ("Tools: " ++ ", ".intercalate (i.toolVersions.map fun v => v.1 ++ " " ++ v.2)) ∈ reportLines i g o := by
  unfold reportLines
  refine ⟨?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩ <;> refine List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ ?_))
  case refine_3 =>
    simp only [List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨a, ha, rfl⟩))
  all_goals simp only [List.mem_append, List.mem_cons, true_or, or_true]

/-- 題名: 保存した検証結果は、今回の対象、実装、識別値、ツールの版を、そのまま書く

変数:
* `i`、`g`、`r` — 検証の入力、出どころ、報告
* `x` — 今回の成果物から読み取った実装
* `src` — `verify` が写したソースファイルの一覧
* `ids` — 今回の識別。例: 仕様 `sha256:7a…` など
* `fs` — 保存する文書の項目の並び
* `prov` — 文書の来歴の項目 -/
theorem saved_identity (i : Input) (g : Origin) (r : Report) (x : Saved.Implementation) (src : List Saved.SourceFile) (ids : Saved.Identities)
    (fs : List (String × Json)) (h : Saved.document i g r x src ids = some fs) :
    ∃ prov, (Json.obj fs).get? "target" = some (.str i.translation.target) ∧
      (Json.obj fs).get? "identity" = some (Saved.identitiesJson ids) ∧
      (Json.obj fs).get? "implementation" = some x.toJson ∧
      (Json.obj fs).get? "provenance" = some prov ∧
      prov.get? "toolVersions" = some (.arr (i.toolVersions.map fun v => .obj [("name", .str v.1), ("version", .str v.2)])) := by
  unfold Saved.document at h
  split at h
  · cases h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- 題名: 命題の行に当たる証拠は、確かめた事実が無いものも含めて、どれも、人が読む報告にも並ぶ。事実が無い証拠は、何も問わなかったと書かれ、JSON の報告では、事実の項目が null になる

変数:
* `i`、`g`、`r` — 検証の入力、出どころ、報告
* `row` — 命題の行（作成者の命題か、正常実行）
* `en` — その命題に出された証拠と事実の組。例: 定理が見つからなかった証明
* `l` — 証拠について書く行
* `es` — 行の JSON の、証拠の一覧 -/
theorem row_evidence_told (i : Input) (g : Origin) (r : Report) (row : ObligationRow) (en : Entry)
    (hrow : .proposition row ∈ reportItems i r .propositions ∨ .run row ∈ reportItems i r .normalExecution)
    (hen : en ∈ entries i) (hk : (en.evidence.proposition, en.evidence.kind) = row.key) :
    (∀ l ∈ entryLines i en, oneLine l ∈ reportLines i g (.verified r)) ∧
    (en.fact = none → en.evidence.counterexample = none →
      entryLines i en = ["      evidence naming `" ++ en.evidence.proof.toString ++ "`: nothing was asked about it"] ∧
      ∃ es, (obligationJson i row).get? "evidence" = some (.arr es) ∧ entryJson i en ∈ es ∧ (entryJson i en).get? "facts" = some .null) := by
  have own : en ∈ (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key := List.mem_filter.2 ⟨hen, beq_iff_eq.2 hk⟩
  refine ⟨fun l hl => ?_, fun hf hc => ⟨?_, _, rfl, List.mem_map_of_mem own, ?_⟩⟩
  · have hm : l ∈ ((entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key).flatMap (entryLines i) := List.mem_flatMap.2 ⟨en, own, hl⟩
    rcases hrow with hx | hx
    · obtain ⟨_, _, e⟩ := ((reports_same_items i g r .propositions).2 (by decide)).2
      rw [e]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hx, ?_⟩)))
      exact List.mem_append_left _ (List.mem_append_right _ hm)
    · obtain ⟨_, _, e⟩ := ((reports_same_items i g r .normalExecution).2 (by decide)).2
      rw [e]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hx, ?_⟩)))
      exact List.mem_append_left _ (List.mem_append_right _ hm)
  · unfold entryLines
    rw [hc, hf]
    rfl
  · show some _ = _
    rw [hf]

end Flowtract.Verify
