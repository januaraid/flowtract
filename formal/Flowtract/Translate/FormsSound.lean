import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.FormsSound — the two premises are printed for every statement whose written form shows a need

`writtenForms` reads the statements as they are written and nothing of the plan Flowtract makes of them. Whatever it finds is in the premises of a delivered translation.
-/

namespace Flowtract.Translate

/-- 題名: 書き方が、関数に渡らない行での失敗か、いくつもの行が読む変わりうる行を示すノードがあれば、それについての前提が、渡される変換の前提に載る

書き方は、解析器の答えから作った木だけから読み、Flowtract の作る計画を見ない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — プロジェクトの契約
* `n`、`w` — ノードの名前と、その文の書き方 -/
theorem step_written_forms {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) {cs : List ContractDecl}
    (hc : contractsOf sha i = .ok cs) {n : String} {w : GoogleSql.Tree.WrittenForm} (hw : (n, w) ∈ writtenForms cs [] d.trees) :
    (w.folds = true → droppedPremise ∈ d.readingPremises) ∧ (w.again = true → ∃ ps, (n, evaluationsPremise ps) ∈ d.statementPremises) := by
  obtain ⟨f, p, L, hf, ⟨_, _, _, rfl⟩, -, hnames, -⟩ := run_assembled (step_done h)
  cases Except.ok.inj (hc.symm.trans (fixed_facts hf).contracts)
  have ht : (assembled sha i f p L).trees = treesOf p.done := (assembled_nodes (sha := sha) (i := i) (f := f) hnames).2
  replace hw : (n, w) ∈ writtenForms f.contracts [] (treesOf p.done) := ht ▸ hw
  constructor
  · intro hd
    have hm : n ∈ droppingNodes f.contracts (treesOf p.done) (L.map fun x => (x.name, x.stage)) := withForms_mem (.inr ⟨w, hw, hd⟩)
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [ite_eq_right (by simp only [List.isEmpty_iff]; exact List.ne_nil_of_mem hm)]
    exact List.mem_singleton.2 rfl
  · intro ha
    obtain ⟨ps, hp⟩ := evaluations_written (used := usedContracts f.contracts p.done) (es := L.map fun x => (x.name, x.stage)) hw ha
    exact ⟨ps, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hp))))))⟩

end Flowtract.Translate
