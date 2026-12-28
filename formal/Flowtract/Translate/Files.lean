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
    ∃ written parts named given, filesColumns i.declared n.name written parts = .ok given ∧ cols = withFileName n.name named given := by
  intro n hn hk cols hc
  have hin : filesTable n.name cols ∈ d.inputs := by
    obtain ⟨f, ds, me, -, -, -, -, -, h1, -⟩ := run_facts (step_done h)
    exact h1.1.given n hn cols hc
  obtain ⟨rep, ds, cs, -, -, -, -, hN⟩ := node_facts h
  obtain ⟨raw, -, snap, hsnap, e1, -, e3, -, -, sql, tables, -, ⟨-, ho⟩, -⟩ := hN n hn
  have hraw : raw.kind = .operation ∨ ∃ s, raw.kind = .other s := by
    rw [e3] at hk
    cases hq : raw.kind <;> rw [hq] at hk <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact absurd hk (by decide)
  have hsv : ∀ s, stageOf snap raw.kind s = .single false s := fun s => by
    rcases hraw with e | ⟨_, e⟩ <;> rw [e] <;> cases snap <;> rfl
  rw [← e1] at hc hin ⊢
  revert hc
  generalize n.source = src at ho
  intro hc
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | query => rw [hsv] at hc; cases hc
  | view => rw [hsv] at hc; cases hc
  | outer _ _ _ _ _ _ hg =>
    rw [filesOf_query] at hc
    cases hc
    exact ⟨rfl, hin, _, _, _, _, hg, rfl⟩
  | script => cases hc
  | only => cases hc
  | update => cases hc
  | operation => cases hc
  | keeps => cases hc
  | shown _ _ _ _ _ _ _ _ _ _ hf _ =>
    cases snap with
    | true => cases hc
    | false => rw [show stageOf false .view _ = GoogleSql.Tree.Stage.single true _ from rfl, hf] at hc; cases hc

/-- 題名: 渡された変換にある、ビューを作る操作は、ビューのノードと同じに、読まれるたびに計算する問い合わせである。対象として実行の後に読むときは、その行を写し取った最後のテーブルである

意味: ビューのノードについて `step_view_rows` が述べることと、同じ形である。1 つの操作が、ビューと、ほかのテーブルかモデルを作ることは、受け付けない（`Origin.shown`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `s` — ビューの問い合わせの解析木 -/
theorem step_shown (h : step sha i = .done format toFile d) : ∃ rep, i.reading.report = some rep ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind = .operation → queryOnly raw = false → n.shown = true →
      ∃ s, n.source = .single true s ∨ n.source = .single false s.read) := by
  obtain ⟨rep, ds, cs, -, h2, -, -, hN⟩ := node_facts h
  refine ⟨rep, h2, fun n hn => ?_⟩
  obtain ⟨raw, a1, snap, -, e1, -, e3, -, -, sql, tables, -, ⟨-, ho⟩, -⟩ := hN n hn
  refine ⟨raw, a1, e1, fun hk hq hc => ?_⟩
  have hc : oneQuery raw.name n.source = true := by simpa [CoreNode.shown, e3, hk, e1, Adapter.kindName] using hc
  generalize n.source = src at ho hc ⊢
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | query h => rw [hq] at h; cases h
  | view _ h => rw [hk] at h; cases h
  | only _ _ _ _ _ h => exact absurd hk h
  | outer => simp [oneQuery, filesOf_query] at hc
  | shown => cases snap <;> first | exact ⟨_, .inl rfl⟩ | exact ⟨_, .inr rfl⟩
  | script | update | operation | keeps => simp [oneQuery] at hc

end Flowtract.Translate
