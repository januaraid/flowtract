import Flowtract.Translate.Told
import Flowtract.Translate.OutsideRange
import Flowtract.Translate.Warned
import Flowtract.Adapter.HookTexts

/-!
# Flowtract.Translate.Hooks — what a hook of the project makes for a delivered pipeline

`step_makers` speaks about the nodes that were read, `Adapter.Dbt.hook_makes` about the compile results they were read from. `step_hooks` joins the two for the hooks of a dbt project.
Dataform needs no such statement: one document holds the query of the creation and the one of the update, and for each of them the statements before and after it (`preOps`, `postOps`, `incrementalPreOps`,
`incrementalPostOps`), and its operations have one text for every run.
-/

namespace Flowtract.Translate

open Flowtract.Proto (Descriptors)

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: 成果物の全体についての警告のうち、全件更新の指定、設定、無効にしたテーブルについてのもののほかは、そのままの形で変換に載る。 -/
theorem general_warned {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) {rep : Adapter.ReadReport} (hr : i.reading.report = some rep) {w : Adapter.Warning}
    (hw : w ∈ rep.reading.warnings) (hn : w.node = "") (h1 : w.code ∉ Adapter.flagCodes) (h2 : w.code ≠ "setting_premise") (h3 : w.code ≠ "disabled_table_is_input") : w ∈ d.warnings := by
  obtain ⟨f, p, cl, hok, ⟨_, _, ws, rfl⟩, -⟩ := run_assembled (step_done h)
  cases hr.symm.trans (fixed_facts hok).report
  have h1 : Adapter.flagCodes.contains w.code = false := by simpa using h1
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, ?_⟩)))
  · rw [h1, beq_false_of_ne h3, hn]; rfl
  · split
    · rfl
    · rw [filterSettled_other h2]
      simp only [Option.map_some, Adapter.Warning.placed, h1, Bool.false_eq_true, ite_false]

/-- **A hook that a delivered pipeline relies on makes the object in every kind of run, by the text dbt rendered for that kind.**

題名: 渡された変換のノードが使うことになりうる関数、手続き、モデルを、dbt のプロジェクトのフックが作りうるなら、そのフックは、ノードより先に動き、作成、全件更新、増分更新のどれでも、その種類の実行のコンパイル結果にあるコードで、それを作る

その種類のコンパイル結果が渡されていなければ、作成の状態のコードについて言う（`Adapter.Dbt.renderingFor`）。このときは、`step_hooks_named` の警告が、そのフックと、渡されていないものを挙げる。

述べていないこと: 渡されていないコンパイル結果のコードも、同じものを作ること。作ったものが、検証した定義か契約のとおりであること。どちらも、外部で確認する。ビュー（この定理は、関数、手続き、モデルについて述べ、ビューは数えない）。依存閉包のビューは、ノードとして検証する。フックの作るビューを入力として読むことは、`step_written_told` と `step_written_later` が述べる。フックが実行時に作る文と、呼ぶ手続きのすることは、`step_told` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `c` — 作成の状態のコンパイル結果
* `inc`、`fr` — 増分の状態のものと、全件更新のもの（あれば）
* `declared` — 宣言されたスキーマ
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック
* `e` — 使うノード
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1`
* `x` — そのフックである作り手
* `path` — 実行の種類
* `h'` — その種類の実行のために展開したフック
* `s` — そのコード -/
theorem step_hooks {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ c inc fr declared m, f.static.report.reading = (Adapter.Dbt.read c inc fr).linked declared → c.manifest = some m → ∀ kv ∈ Adapter.Dbt.entries m "nodes", Adapter.Dbt.isOperation kv.2 = true →
        ∀ e ∈ done, ∀ o, (∀ v, o ≠ .view v) → Adapter.Uses (makersOf f.static.report.reading.writers f.static.content.nodes done) (e.usesNow f.static.content.nodes done) o →
          ∀ x ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, x.entry.name = Adapter.Dbt.nameOf "alias" kv.2 → x.Makes o →
            Adapter.Before f.static.content.nodes e.raw x ∧
            (∀ path, ∃ h' s, Adapter.Dbt.renderingFor (inc.bind (·.manifest)) (fr.bind (·.manifest)) kv.2 path = some h' ∧ h'.getStr? "compiled_code" = some s ∧
              Adapter.Settled o (Adapter.sentStatements [s])) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun c inc fr declared m hr hm kv hkv ho e he o hv hu x hx hxn hmk => ?_⟩
  obtain ⟨rep, tr, h1, h2, -, h3⟩ := done_in_range h
  cases h1.symm.trans hf.report
  cases h2.symm.trans hf.target
  obtain ⟨sql, hs, -⟩ := hd.read e he
  have hin : e.raw ∈ f.static.report.reading.extraction.content.nodes := (hf.nodes _ hs).1
  have hun : e.raw.unsupported = [] := h3 _ hin (by rw [← hf.names]; exact List.mem_map_of_mem (f := fun x => x.1.name) hs)
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have hno := hcons.unique
  unfold Adapter.Content.names at hno
  rw [hr] at hin hno
  have hne : x.entry.name ≠ e.raw.origin := fun e' => Adapter.Dbt.hook_apart c inc fr declared hm hkv ho hno hin hun (e'.symm.trans hxn)
  obtain ⟨hb, hp⟩ := (makers_ordered hd.ordered he hx hmk).1 hne hu
  have hc : f.static.content.nodes = (Adapter.Dbt.read c inc fr).linkedNodes declared := by
    show f.static.report.reading.extraction.content.nodes = _
    rw [hr]; rfl
  have hall := Adapter.Dbt.hook_makes c inc fr declared hm hkv ho hxn hv (hc ▸ hp)
  exact ⟨hb, hall⟩

/-- **What a hook sends in a kind of run nobody compiled is named, whatever the hook sends in the others.**

題名: 渡された変換では、dbt の増分の状態か全件更新のコンパイル結果が渡されていなければ、1 つの警告が、`on-run-start` と `on-run-end` のフックのすべてと、渡されていないものを挙げ、その種類の実行で送る文を外部で確認することを述べる

フックが、使うものを作るかどうかは問わない。作成の状態では何も作らないフックも、全件更新では、使う関数を消しうる。

`on-run-end` のフックも挙げる。それが消したものは、次の実行で無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 作成の状態のコンパイル結果
* `inc`、`fr` — 増分の状態のものと、全件更新のもの（あれば）
* `declared` — 宣言されたスキーマ
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック -/
theorem step_hooks_named {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c inc fr declared m, rep.reading = (Adapter.Dbt.read c inc fr).linked declared → c.manifest = some m →
      (inc.bind (·.manifest)).isNone = true ∨ (fr.bind (·.manifest)).isNone = true → ∀ kv ∈ Adapter.Dbt.entries m "nodes", Adapter.Dbt.isOperation kv.2 = true →
        Adapter.Dbt.nameOf "alias" kv.2 ∈ Adapter.Dbt.projectHooks m ∧ Adapter.Dbt.hookUnseen (inc.bind (·.manifest)) (fr.bind (·.manifest)) (Adapter.Dbt.projectHooks m) ∈ d.warnings := by
  obtain ⟨rep, -, hr, -⟩ := done_in_range h
  refine ⟨rep, hr, fun c inc fr declared m he hm hmiss kv hkv ho => ?_⟩
  obtain ⟨hin, hw⟩ := Adapter.Dbt.hook_warned c inc fr hm hkv ho hmiss
  refine ⟨hin, general_warned h hr ?_ rfl (show "hook_text_not_compared" ∉ Adapter.flagCodes by decide +kernel) (show "hook_text_not_compared" ≠ _ by decide +kernel) (show "hook_text_not_compared" ≠ _ by decide +kernel)⟩
  rw [he]; exact List.mem_append_left _ (List.mem_append_left _ hw)

end Flowtract.Translate
