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

意味: `models` は、ノードの文が CREATE MODEL で作るモデルの名前、`calls` は、ノードの文が呼ぶ、契約で述べる相手。モデルの名前は、同じものを指しうるかどうか
（`GoogleSql.mayName`）で比べる。待つとは、宣言された依存をたどって、その操作に着くことである。

述べていないこと: モデルが何を答えるか。それは、モデルを使う関数の外部契約だけが述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `a` — モデルを作る操作のノード
* `b` — 閉包のノード
* `m` — モデルの名前 -/
theorem step_models (h : step sha i = .done format toFile d) : ∀ a ∈ d.nodes, ∀ b ∈ d.nodes, ∀ m ∈ a.models,
    ((∃ c ∈ b.calls, ∃ k, c.model = some k ∧ GoogleSql.mayName k m = true) →
      b.name ≠ a.name ∧ b.name ∈ waiters a.name (d.nodes.map fun x => (x.name, x.dependencies))) ∧
    (b.name ≠ a.name → ∀ k ∈ b.models, GoogleSql.mayName k m = false) := by
  obtain ⟨f, p, cs, -, ⟨ns, ap, hd⟩, hlen, -, -, ⟨-, hdecl⟩, -⟩ := run_assembled (step_done h)
  have hm := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hdecl).2).2
  subst hd
  have hw : ((assembled sha i f p cs).nodes.map fun x => (x.name, x.dependencies)) = p.done.map fun x => (x.raw.name, x.raw.declaredDeps) := by
    refine List.ext_getElem (by simp [assembled, hlen]) fun k h1 h2 => ?_
    simp [assembled, coreNode]
  have of : ∀ n ∈ (assembled sha i f p cs).nodes, ∃ e ∈ p.done, n.name = e.raw.name ∧ n.calls = e.calls ∧ n.models = e.models := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
    have hk' : k < p.done.length := by simp [assembled, hlen] at hk; omega
    exact ⟨p.done[k], List.getElem_mem _, by simp [assembled, coreNode], by simp [assembled, coreNode], by simp [assembled, coreNode]⟩
  intro a ha b hb m hma
  obtain ⟨x, hx, x1, -, x3⟩ := of a ha
  obtain ⟨y, hy, y1, y2, y3⟩ := of b hb
  have key := modelFault_none hm hx hy (x3 ▸ hma)
  dsimp only at hw ⊢
  rw [x1, y1, y2, y3, hw]
  exact key

end Flowtract.Translate
