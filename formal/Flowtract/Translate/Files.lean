import Flowtract.Translate.Graph

/-!
# Flowtract.Translate.Files — external tables and models of a delivered translation

An operation can make something that stores no rows: an external table, whose rows are read from files by every statement that reads it, and a model. The node of such an
operation keeps its place in the order of the run. What the rest of the pipeline sees of it is said here.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- 題名: 渡された変換で、外部テーブルを作る操作の処理は、ファイルの行を表す入力テーブルを読むビューであり、その入力テーブルの列は、文が書いたものか、プロジェクトが宣言したものである

意味: ファイルの行は、ほかの入力テーブルと同じく、どんな行でもよい。ビューは、読む文ごとに計算するので、2 つの文が読む行は違っていてよい。列は `filesColumns` が決める。
文が列を書き、宣言もあるなら、両方が同じである。

述べていないこと: ファイルが、その列のとおりに読めること。外部で確認する前提である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 操作のノード
* `cols` — その外部テーブルの列 -/
theorem step_files (h : step sha i = .done format toFile d) : ∀ n ∈ d.nodes, n.kind = Adapter.kindName .operation → ∀ cols, filesOf? n.name n.source = some cols →
    n.source = .single true (filesQuery n.name cols) ∧ filesTable n.name cols ∈ d.inputs ∧
    ∃ written named given, filesColumns i.declared n.name written = .ok given ∧ cols = withFileName n.name named given := by
  intro n hn hk cols hc
  have hin : filesTable n.name cols ∈ d.inputs := by
    obtain ⟨f, ds, me, -, -, -, -, -, h1, -⟩ := run_facts (step_done h)
    exact h1.1.given n hn cols hc
  obtain ⟨rep, ds, cs, -, -, -, -, hN⟩ := node_facts h
  obtain ⟨raw, -, snap, hsnap, e1, -, e3, -, -, sql, tables, moved, -, ho, -⟩ := hN n hn
  have hraw : raw.kind = .operation ∨ ∃ s, raw.kind = .other s := by
    rw [e3] at hk
    cases hq : raw.kind <;> rw [hq] at hk <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact absurd hk (by decide)
  have hsv : ∀ s, stageOf snap raw.kind s = .single false s := fun s => by
    rcases hraw with e | ⟨_, e⟩ <;> rw [e] <;> cases snap <;> rfl
  rw [← e1] at hc hin ⊢
  revert hc
  generalize n.source = src at ho
  intro hc
  cases ho with
  | query => rw [hsv] at hc; cases hc
  | view => rw [hsv] at hc; cases hc
  | outer _ _ _ _ _ _ hg =>
    rw [filesOf_query] at hc
    cases hc
    exact ⟨rfl, hin, _, _, _, hg, rfl⟩
  | script => cases hc
  | only => cases hc
  | update => cases hc
  | operation => cases hc
  | keeps => cases hc

/-- 題名: 渡された変換で、閉包の操作が作るモデルを使うノードは、作る操作を待つ別のノードであり、同じモデルを作る操作は 1 つだけである

意味: `done` は、変換が読み終えた、閉包のノード。モデルの名前は、同じものを指しうるかどうか（`GoogleSql.mayName`）で比べる。

述べていないこと: モデルが何を答えるか。それは、モデルを使う関数の外部契約だけが述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_models (h : step sha i = .done format toFile d) : ∃ done : List Done, done.map (·.raw.name) = d.nodes.map (·.name) ∧
    ∀ a ∈ done, ∀ b ∈ done, ∀ m ∈ a.models,
      ((∃ c ∈ b.calls, ∃ k, c.model = some k ∧ GoogleSql.mayName k m = true) →
        b.raw.name ≠ a.raw.name ∧ b.raw.name ∈ waiters a.raw.name (done.map fun x => (x.raw.name, x.raw.declaredDeps))) ∧
      (b.raw.name ≠ a.raw.name → ∀ k ∈ b.models, GoogleSql.mayName k m = false) := by
  obtain ⟨f, p, cs, -, ⟨ns, ap, hd⟩, hlen, hnm, -, ⟨-, hdecl⟩, -⟩ := run_assembled (step_done h)
  refine ⟨p.done, ?_, fun a ha b hb m hm => modelFault_none (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hdecl).2).2 ha hb hm⟩
  subst hd
  refine List.ext_getElem (by simp [assembled, hlen]) fun k h1 h2 => ?_
  simp [assembled, coreNode]

end Flowtract.Translate
