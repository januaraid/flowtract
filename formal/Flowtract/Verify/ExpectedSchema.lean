import Flowtract.Verify.EndToEnd
import Flowtract.Translate.Sends

/-!
# Flowtract.Verify.ExpectedSchema — the schema expected of a table that is there before the run, on the product path

`Pipeline.expectedTables_complete` speaks of the types for any list of names. Here, for the translation of the run: the list of the report names every table that keeps
its content, each with the names, the types and the order of the output columns of the statement that makes it.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core Flowtract.Pipeline Flowtract.Translate

variable {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool}

/-- The node of a table that keeps its content, with its update and its columns. -/
theorem state_node {T : Delivered} (h : step sha si = .done format toFile T) {x : String × Update} (hx : x ∈ T.stages.states) :
    ∃ n ∈ T.nodes, n.name = x.1 ∧ n.hasState = true ∧ n.source.isUpdate = true ∧ x.2.cols = n.columns.map (·.2) := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨f, _, _, hf, _, _, _, _, _, _, _, ⟨L, hconv, hL⟩, _⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  have : (n.name, n.columns, n.stage) ∈ L.map fun x => (x.name, x.cols, x.stage) := by rw [← hL]; exact List.mem_map_of_mem hn
  obtain ⟨c, hc, e⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hstate : c.hasState = true := by simp [GoogleSql.Tree.Converted.hasState, e3, hu]
  have hm : (c.name, c.hasState, c.stage.isView) ∈ L.map fun x => (x.name, x.hasState, x.stage.isView) := List.mem_map_of_mem hc
  rw [GoogleSql.Tree.stagesConv_shape hsc] at hm
  obtain ⟨z, hz, ez⟩ := List.mem_map.1 hm
  obtain ⟨m, hmn, rfl⟩ := List.mem_map.1 hz
  simp only [Prod.mk.injEq] at ez
  have em := step_owner h hn hmn (ez.1.trans e1)
  subst em
  refine ⟨_, hn, rfl, by simp [CoreNode.hasState, hu], ez.2.1.trans hstate, ?_⟩
  rw [GoogleSql.Tree.stagesConv_types hsc c hc u (by rw [e3]; exact hu), GoogleSql.Tree.Converted.types, e2]

/-- 題名: 検証が成立したとき、内容を持ち越すどのテーブルも、期待するスキーマの一覧に、そのテーブルを作る文の、名前・型・順序のとおりの出力の列とともに挙がる

一覧は、必ず提供され、内容を持ち越すノードのほかのテーブルを含まない。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力。例: 日々の行を `mart.sales` に加えるパイプラインの検証
* `L` — プロジェクトの定義
* `es` — 期待するスキーマの一覧。例: `mart.sales` の 2 列
* `e` — その 1 つ
* `cs` — 文の出力の列。例: `sold_on`（DATE）、`amount`（INT64） -/
theorem expected_schema_of_run (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∃ es, closureExpectedTables (checkers i L) (request i).impl.version = some es ∧
      es.map (·.table) = i.translation.stages.states.map (·.1) ∧
      ∀ e ∈ es, ∃ cs : List OutputColumn, e.columns = cs.map (fun c => ⟨some c.name, c.type⟩) ∧ SqlColumns i.translation e.table cs := by
  have hf : fault i = none := by
    unfold outcomeWith at h
    cases hf : fault i with
    | none => rfl
    | some o => rw [hf] at h; exact absurd h (fault_exit i o hf)
  have hres : pipelineNodes (checkers i L).resolve (request i).impl.version.closure = some i.translation.stages := by
    have := (fault_none i hf).2.1
    unfold premisesOk at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 this).2
  obtain ⟨ns, h1, h2⟩ := verify_closure_supported _ _ (verify_sound _) _ (outcome_zero i L h)
  obtain rfl : i.translation.stages = ns := Option.some.inj (hres.symm.trans h1)
  have hread : ∀ n, (checkers i L).outputColumns (request i).impl.version.compiledArtifact n = outputColumnsOf i.translation n := fun n => by
    simp only [checkers]
    exact ite_eq_left rfl
  refine ⟨expectedTables (fun n => ((checkers i L).outputColumns (request i).impl.version.compiledArtifact n).map (·.map (·.name))) i.translation.stages,
    by unfold closureExpectedTables; rw [hres]; simp only [Option.bind_some, h2, ite_true], ?_, ?_⟩
  · simp [expectedTables, Function.comp_def]
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨n, hn, hname, -, hup, hcols⟩ := state_node hstep hx
    have hfind : outputColumnsOf i.translation x.1 = some (n.columns.map fun c => ⟨c.1, c.2⟩) := by
      unfold outputColumnsOf
      cases hq : i.translation.nodes.find? (·.name == x.1) with
      | none => simpa [hname] using List.find?_eq_none.1 hq n hn
      | some m =>
        have hm : m.name = x.1 := by simpa using List.find?_some hq
        obtain rfl := step_owner hstep hn (List.mem_of_find?_eq_some hq) (hm.trans hname.symm)
        rfl
    refine ⟨n.columns.map fun c => ⟨c.1, c.2⟩, ?_, (outputColumns_of_run hstep x.1 _ (fun m hm e => ?_) hfind).2⟩
    · simp only [hread, hfind, Option.map_some, List.map_map, hcols, Function.comp_def, List.length_map, ite_true]
      simp [List.zip_map']
    · obtain rfl := step_owner hstep hn hm (e.trans hname.symm)
      cases hs : m.source with
      | update c u r => exact nofun
      | _ => rw [hs] at hup; cases hup

end Flowtract.Verify
