import Flowtract.Translate.KeysHold

/-!
# Flowtract.Translate.KeysTold — a premise about the rows of a key is never about rows that the pipeline writes

What the statements of the pipeline leave satisfies the known keys because a check of the model asks it (`step_keys`). Here is the other side: which keys are left to a premise.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (TableKey)

/-- 意味: テーブル `t` を作る、パイプラインのどのノードも、契約の述べるプログラムであること。パイプラインが読むだけのテーブルなら、作るノードは無い。 -/
def OnlyOutside (done : List Done) (t : String) : Prop := ∀ e ∈ done, e.makes t = true → e.raw.external.isSome = true

theorem outside_or {done : List Done} (h : keyFault? done = none) : strayKey? done = none ∧ lateKey? done = none ∧ referredKey? done = none := by
  simp only [keyFault?, Option.or_eq_none_iff] at h
  exact h.2.2.2.2

/-- 題名: ほかの要素が宣言するキーのうち、確かめずに前提として挙げるものは、パイプラインの SQL が書かないテーブルのもので、パイプラインが作るテーブルを指さない

変数:
* `done` — 読み終えたノード
* `x` — 前提を挙げるノード、宣言する要素、テーブル、キー -/
theorem strayKeys_outside {done : List Done} (h : keyFault? done = none) {x} (hx : x ∈ strayKeys false done) :
    OnlyOutside done x.2.2.1 ∧ ∀ r, x.2.2.2.refers = some r → ∀ e ∈ done, e.makes r.1 = false := by
  obtain ⟨⟨entry, t, k⟩, h1, h2⟩ := List.mem_filterMap.1 hx
  dsimp only at h2
  split at h2
  · cases h2
  rename_i hc
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 h2
  have hc : keyCovered done t k = false := by simpa using hc
  have h3 := List.findSome?_eq_none_iff.1 (outside_or h).1 _ h1
  dsimp only at h3 ⊢
  rw [hc] at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  split at h3
  · cases h3
  rename_i h4
  split at h3
  · cases h3
  rename_i h5
  refine ⟨fun e he hm => ?_, fun r hr e he => ?_⟩
  · refine Classical.byContradiction fun hn => h4 (List.any_eq_true.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, by simpa using hn⟩)
  · refine Bool.eq_false_iff.2 fun hm => h5 ?_
    rw [hr]
    exact List.any_eq_true.2 ⟨e, he, hm⟩

/-- 題名: ほかの要素が宣言するキーが、パイプラインの SQL が作るテーブルのものなら、そのテーブルを作るどのノードも、残る行がキーを守ることを確かめるか、そのキーが在りえない

変数:
* `done` — 読み終えたノード
* `x` — 宣言する要素、テーブル、キー
* `e` — テーブルを作る、契約の述べるプログラムでないノード
* `e'` — テーブルを作るノード -/
theorem outsideKeys_asked {done : List Done} (h : keyFault? done = none) {x} (hx : x ∈ outsideKeys done) {e : Done} (he : e ∈ done) (hm : e.makes x.2.1 = true) (hs : e.raw.external = none)
    {e' : Done} (he' : e' ∈ done) (hm' : e'.makes x.2.1 = true) : e'.asks x.2.1 x.2.2 = true ∨ e'.barsKey x.2.1 x.2.2 = true := by
  obtain ⟨entry, t, k⟩ := x
  have h3 := List.findSome?_eq_none_iff.1 (outside_or h).1 _ hx
  dsimp only at h3 hm hm' ⊢
  split at h3
  · rename_i hc
    unfold keyCovered at hc
    simp only [Bool.and_eq_true] at hc
    exact Bool.or_eq_true_iff.1 (List.all_eq_true.1 hc.2 e' (List.mem_filter.2 ⟨he', hm'⟩))
  · split at h3
    · cases h3
    · rename_i h4
      exact absurd (List.any_eq_true.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, by rw [hs]; rfl⟩) h4

/-- 題名: 外部キーの指すテーブルの行が主キーを守ることを前提として挙げるのは、パイプラインの SQL が作らないテーブルについてだけである。作るテーブルなら、作るノードが主キーを残すか、確かめる

変数:
* `done` — 読み終えたノード
* `d` — 外部キーを宣言するノード
* `x` — 宣言するもの、指すテーブル、参照先の列 -/
theorem referred_asked {done : List Done} (h : keyFault? done = none) {d : Done} (hd : d ∈ done) {x} (hx : x ∈ d.refersTo) :
    keyKept done x.2.1 = true ∨ primaryAsked done x.2.1 x.2.2 = true ∨ OnlyOutside done x.2.1 := by
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (outside_or h).2.2 d hd)).2 x hx
  obtain ⟨w, to, cols⟩ := x
  dsimp only at h1 ⊢
  split at h1
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    refine or_assoc.1 (hc.imp id fun hc e he hm => Classical.byContradiction fun hn => ?_)
    have := List.any_eq_false.1 hc e he
    simp_all
  · cases h1

/-- 題名: 実行の前から在りうるテーブルに、文が残すどのキーも、最初の文の前から在りうるものとして数えてある

変数:
* `done` — 読み終えたノード
* `d` — その 1 つ
* `t` — 前の実行から残るテーブルか、LIKE、COPY、CLONE の元
* `k` — どれかのノードの文が残すキー -/
theorem left_known {done : List Done} (h : keyFault? done = none) {d : Done} (hd : d ∈ done) {t : String} (ht : t ∈ d.there ++ (d.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2)) {k : TableKey}
    (hk : k ∈ keysLeft done t) : (t, k) ∈ d.raw.known := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (outside_or h).2.1 d hd) t ht
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) k hk
  simpa using this

/-- 題名: 渡された変換では、キーを行が守ることについての前提は、パイプラインの SQL が書かないテーブルだけのものである

SQL が書くテーブルのキーは、モデルの中で確かめる（`step_keys`）。確かめられなければ、変換を断る。

* ほかの要素が宣言するキーは、テーブルを作るどのノードも確かめるか、在りえない。確かめずに挙げるのは、SQL の書かないテーブルのもので、パイプラインが作るテーブルを指さない
* 外部キーの指すテーブルの主キーは、作るノードが残すか確かめる。行について前提を挙げるのは、SQL の書かないテーブルだけである
* 実行の前から在りうるテーブルに文が残すキーは、最初の文の前から在りうるものとして数えてある

述べていないこと: Flowtract が見つけたもののほかにキーが無いこと。外で確認する前提として挙げる。プロジェクトの文から宣言を漏れなく見つけること（`Adapter.Writer.keysFound`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_told {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      (∀ x ∈ strayKeys false done, OnlyOutside done x.2.2.1 ∧ ∀ r, x.2.2.2.refers = some r → ∀ e ∈ done, e.makes r.1 = false) ∧
      (∀ x ∈ outsideKeys done, ∀ e ∈ done, e.makes x.2.1 = true → e.raw.external = none → ∀ e' ∈ done, e'.makes x.2.1 = true → e'.asks x.2.1 x.2.2 = true ∨ e'.barsKey x.2.1 x.2.2 = true) ∧
      (∀ e ∈ done, ∀ x ∈ e.refersTo, keyKept done x.2.1 = true ∨ primaryAsked done x.2.1 x.2.2 = true ∨ OnlyOutside done x.2.1) ∧
      ∀ e ∈ done, ∀ t ∈ e.there ++ (e.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2), ∀ k ∈ keysLeft done t, (t, k) ∈ e.raw.known := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hk := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2
  exact ⟨f, ds, done, hf.report, hd, fun _ hx => strayKeys_outside hk hx, fun _ hx _ he hm hs _ he' hm' => outsideKeys_asked hk hx he hm hs he' hm',
    fun _ he _ hx => referred_asked hk he hx, fun _ he _ ht _ hk' => left_known hk he ht hk'⟩

end Flowtract.Translate
