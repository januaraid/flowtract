import Flowtract.Verify.EndToEnd
import Flowtract.Translate.ColumnsBefore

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

/-- The list of the report and the nodes it is made from. -/
theorem expected_nodes (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∃ es, closureExpectedTables (checkers i L) (request i).impl.version = some es ∧
      es.map (·.table) = i.translation.stages.states.map (·.1) ∧
      ∀ e ∈ es, ∃ n ∈ i.translation.nodes, n.name = e.table ∧ n.source.isUpdate = true ∧ e.columns = n.columns.map (fun c => ⟨some c.1, c.2⟩) ∧
        outputColumnsOf i.translation e.table = some (n.columns.map fun c => ⟨c.1, c.2⟩) := by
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
    refine ⟨n, hn, hname, hup, ?_, hfind⟩
    · simp only [hread, hfind, Option.map_some, List.map_map, hcols, Function.comp_def, List.length_map, ite_true]
      simp [List.zip_map']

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
  obtain ⟨es, h1, h2, h3⟩ := expected_nodes i L hstep h
  refine ⟨es, h1, h2, fun e he => ?_⟩
  obtain ⟨n, hn, hname, hup, hc, hfind⟩ := h3 e he
  refine ⟨n.columns.map fun c => ⟨c.1, c.2⟩, by rw [hc, List.map_map]; rfl, (outputColumns_of_run hstep e.table _ (fun m hm e' => ?_) hfind).2⟩
  obtain rfl := step_owner hstep hn hm (e'.trans hname.symm)
  cases hs : m.source with
  | update c u r => exact nofun
  | _ => rw [hs] at hup; cases hup

/-- **The columns an ALTER TABLE starts from are the columns the report asks to confirm.** It would be false if the script of an update were read with other names, types or another order than the report prints for that table.

題名: 検証が成立したとき、報告が、実行の前に在るテーブルに期待するとして挙げる列は、そのテーブルが在るときに送るスクリプトを読むときに、最初の文の前に在るとした列と、名前、型、順序が同じである

だから、報告の一覧のとおりのテーブルが在ることを確かめれば、列を変える `ALTER TABLE` が、文の前の列として当てにしたことも確かめたことになる。長さと NOT NULL は、一覧には無く、前提の文が述べる（`Translate.step_columns_before`）。

述べていないこと: 実際のテーブルが一覧のとおりであること（外部で確認する）。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力。例: 列を加える `ALTER TABLE` を毎回送るパイプラインの検証
* `L` — プロジェクトの定義
* `es` — 期待するスキーマの一覧
* `rep`、`ds`、`cs` — 成果物の読み取りの報告と、記述子と、渡された契約の全体
* `e` — 一覧の 1 つ。例: `mart.sales` の 2 列
* `raw`、`tables` — そのテーブルを作るノードと、解析のときに宣言した表
* `path` — 実行の種類。テーブルが在るときの更新（incremental）か、テーブルが在るときの全件更新（rebuild）
* `before`、`texts` — 最初の文の前に見えるものと、送るジョブの文字列
* `t` — 最初の文の前に見える、そのテーブル -/
theorem known_schema_of_run (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∃ es, closureExpectedTables (checkers i L) (request i).impl.version = some es ∧
      ∃ rep ds cs, si.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet si.descriptor = .ok ds ∧ contractsOf sha si = .ok cs ∧
        ∀ e ∈ es, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = e.table ∧ ∃ tables, Scripted si i.translation ds cs raw tables ∧
          ∀ path before texts, (path = "incremental" ∨ path = "rebuild") → Sent (deskOf ds si.responses cs (i.translation.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
            ∃ t, before.table? e.table = some t ∧ t.cols.map (fun c => (some c.1, c.2.sql?)) = e.columns.map (fun c => (c.name, some c.type)) := by
  obtain ⟨es, h1, -, h3⟩ := expected_nodes i L hstep h
  obtain ⟨rep, ds, cs, hr, hd, hc, h4⟩ := step_columns_before hstep
  refine ⟨es, h1, rep, ds, cs, hr, hd, hc, fun e he => ?_⟩
  obtain ⟨n, hn, hname, hup, hcols, -⟩ := h3 e he
  obtain ⟨raw, hraw, e1, tables, hs, h5⟩ := h4 n hn hup
  refine ⟨raw, hraw, e1.trans hname, tables, hs, fun path before texts hp hb => ?_⟩
  obtain ⟨t, ht, ht', -⟩ := h5 path before texts hp hb
  refine ⟨t, hname ▸ ht, ?_⟩
  have := congrArg (List.map fun x : String × Option SqlType => (some x.1, x.2)) ht'
  simpa [hcols, List.map_map, Function.comp_def] using this

end Flowtract.Verify
