import Flowtract.Adapter.Dbt
import Flowtract.Adapter.Dataform

/-!
# Flowtract.Adapter.Results — more about the compile results: failed nodes, the version, the job of a creation

`Dbt.run_unusable` speaks about the flags of a compile result; here: about what the run says of its nodes.
-/

namespace Flowtract.Adapter.Dbt

theorem runProblems_failed (label : String) (wantFlag : Bool) (m rr : Json)
    (h : ∀ rs, (rr.get? "results").bind Json.items? = some rs → ∃ r ∈ rs, r.getStr? "status" ≠ some "success") :
    runProblems label wantFlag m rr ≠ [] := by
  intro hnil
  simp only [runProblems, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨-, hr⟩, -⟩ := hnil
  split at hr
  · cases hr
  · rename_i rs hrs
    obtain ⟨r, hm, hs⟩ := h rs hrs
    have h1 := List.map_eq_nil_iff.1 hr
    exact absurd (List.filter_eq_nil_iff.1 h1 r hm) (by simpa using hs)

/-- 題名: 与えられた dbt コンパイル結果のどれかに、成功と記録されていないノードがあるか、ノードごとの結果の一覧が無ければ、読み取りは使えないとされる

**A compile result with a node that did not compile makes the reading unusable**, and so does one without results.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）
* `f` — 全件更新のコンパイル結果（あれば）
* `x` — そのうちのどれか
* `m` — `x` のマニフェスト
* `rr` — `x` の `run_results.json` の値
* `rs` — `rr` の、ノードごとの結果の一覧
* `r` — その 1 つ。例: `status` が `error` のもの -/
theorem failed_unusable (c : Compiled) (i f : Option Compiled) (x : Compiled) (m rr : Json)
    (hx : x = c ∨ i = some x ∨ f = some x)
    (hm : x.manifest = some m) (hr : x.runResults = some rr)
    (h : ∀ rs, (rr.get? "results").bind Json.items? = some rs → ∃ r ∈ rs, r.getStr? "status" ≠ some "success") :
    (read c i f).malformed ≠ [] := by
  show malformed c i f ≠ []
  intro hnil
  rcases hx with rfl | rfl | rfl
  · simp only [malformed, compiledProblems, hm, hr, List.append_eq_nil_iff] at hnil
    exact runProblems_failed x.label false m rr h hnil.1.1.2.1.2
  · simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.1.2
    simp only [secondProblems, compiledProblems, hm, hr, List.append_eq_nil_iff] at hs
    exact runProblems_failed x.label false m rr h hs.1.2.2.1.2
  · simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.2.1.1
    simp only [secondProblems, compiledProblems, hm, hr, List.append_eq_nil_iff] at hs
    exact runProblems_failed x.label true m rr h hs.1.2.2.1.2

/-- 題名: 調べた版でない dbt の成果物についての版の警告は、書かれた版を挙げる、成果物の全体についての警告である

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）
* `m` — `c` のマニフェスト。例: `metadata.dbt_version` が `1.13.0` のもの
* `w` — その警告 -/
theorem version_warning_whole (c : Compiled) (i f : Option Compiled) (m : Json)
    (hm : c.manifest = some m) (h : confirmedVersions.contains (version m) = false) :
    ∃ w ∈ (read c i f).warnings, w.code = "version_not_confirmed" ∧ w.node = "" ∧ w.subject = "dbt " ++ version m := by
  simp only [read, hm, Option.getD_some, warnings, h]
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))))), rfl, rfl, rfl⟩

/-- 題名: dbt がモデルのテーブルを作るときと全件更新のときに、本体の文と同じジョブで先に送るのは、期間の変数の宣言、_dbt_max_partition の宣言、成果物に書かれたとおりの sql_header だけで、この順である

マテリアライズドビューでは、dbt は `sql_header` を送らない。

変数:
* `ctx` — ノードを読むときの文脈
* `fr` — 全件更新のマニフェスト（あれば）
* `e` — `nodes` の要素。例: `sql_header` に一時的な関数を書いたモデル
* `path` — 作成か全件更新
* `header` — 本体の文の前に置く `sql_header`
* `code` — `_dbt_max_partition` を使うかどうかを調べる、コンパイル済みのクエリ。`microbatch` のモデルでは、期間の条件を付けたもの -/
theorem creation_job_written (ctx : Context) (fr : Option Json) (e : Json) :
    ∀ path ∈ [RunPath.create, .refresh], ∃ (header code : Option String),
      (¬ (kindOf e = .incremental ∧ path = .refresh) ∧ header = sentHeader e ∧ code = (e.getStr? "compiled_code").map (batchedQuery ctx e) ∨
        kindOf e = .incremental ∧ path = .refresh ∧ header = (otherEntry fr (idOf e)).bind headerOf ∧ code = (incrementalCode fr (idOf e)).map (batchedQuery ctx e)) ∧
      (runsOf ctx fr e).on path = (hookSql ctx "pre-hook" e).map ([.sql .before ·]) ++
        [((batchDeclarations e ++ if (configOf e).getStr? "materialized" == some "incremental" then
            (maxPartition (partitionOf e) (relationOf e) (code.getD "")).toList else []).map fun s => Piece.sql .declaration (s ++ ";")) ++
          header.toList.map (.sql .header) ++ [.main]] ++
        (hookSql ctx "post-hook" e).map ([.sql .after ·]) := by
  have job : ∀ (h c : Option String), creationJob e h c =
      ((batchDeclarations e ++ if (configOf e).getStr? "materialized" == some "incremental" then
        (maxPartition (partitionOf e) (relationOf e) (c.getD "")).toList else []).map fun s => Piece.sql .declaration (s ++ ";")) ++ h.toList.map (.sql .header) ++ [.main] := by
    intro h c
    unfold creationJob
    split <;> simp [List.map_append]
  intro path hp
  unfold runsOf
  split
  · rename_i hk
    have hk' : kindOf e = .incremental := by simpa using hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, .inl ⟨(fun h => nomatch h.2), rfl, rfl⟩, by rw [← job]; rfl⟩
    · exact ⟨_, _, .inr ⟨hk', rfl, rfl, rfl⟩, by rw [← job]; rfl⟩
  · rename_i hk
    exact ⟨_, _, .inl ⟨fun h => hk (by simpa using h.1), rfl, rfl⟩, by rw [← job]; cases path <;> rfl⟩

end Flowtract.Adapter.Dbt

namespace Flowtract.Adapter.Dataform

/-- 題名: 調べた版でない Dataform の成果物の読み取りは、版を来歴として残し、版の警告は、書かれた版を挙げる、成果物の全体についての警告である

変数:
* `j` — コンパイル結果の文書。例: `dataformCoreVersion` が `3.3.0` の文書
* `w` — その警告 -/
theorem version_warning_whole (j : Json) (h : confirmedVersions.contains (version j) = false) :
    (read j).extraction.producer = ("dataform", version j) ∧
      ∃ w ∈ (read j).warnings, w.code = "version_not_confirmed" ∧ w.node = "" ∧ w.subject = "dataform " ++ version j := by
  refine ⟨rfl, ?_⟩
  show ∃ w ∈ warnings j, _
  unfold warnings
  rw [h]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton.2 rfl), rfl, rfl, rfl⟩

end Flowtract.Adapter.Dataform

namespace Flowtract.Adapter

/-- 題名: 受け付けた読み取り結果のどのノードも、名前、種別、依存先、SQL から計算した識別値、意味を定めていない機能とともに、依存グラフにある

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析
* `h` — ノードの定義から識別値を計算する関数
* `e` — 読み取り結果
* `g` — 受け付けた依存グラフ
* `n` — 読み取ったノード。例: `mart.sales`
* `nd` — 依存グラフの、そのノード -/
theorem normalize_keeps (refs : String → List String) (h : Definition → Digest) (e : Extraction)
    (g : Dependency.Graph) (hg : normalize refs h e = .ok g) (n : RawNode) (hn : n ∈ e.content.nodes) :
    ∃ nd ∈ g.nodes, nd.name = n.name ∧ nd.kind = n.kind ∧ nd.declaredDeps = n.declaredDeps ∧
      nd.sqlDigest = h n.definition ∧ nd.declaredUnsupported = n.declaredUnsupported ++ n.updateUnsupported := by
  obtain ⟨_, rfl⟩ := (normalize_ok_iff refs h e g).1 hg
  exact ⟨_, List.mem_map_of_mem hn, rfl, rfl, rfl, rfl, rfl⟩

end Flowtract.Adapter
