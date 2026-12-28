import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Told — every entry of the project that can touch what a delivered pipeline uses is refused or named

`step_makers` says which entries are refused: those not put before the node. What is left are entries that run before the node and are not part of what is verified (a hook before all models, an entry reached
through an assertion), and entries whose doings their text does not show. `step_told` says that the delivered translation names them.

`RawStmt.changes` lists, per kind of statement that the product reads, what it does to a function or a model. It has no arm for the rest, so a new kind of statement does not build until somebody has said this.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 読める種類の文が、作るか、変えるか、消す、関数、手続き、モデルと、その名前の前に書く語。テーブル、ビューとその行だけに関わる文では、無い。`DROP` では、消すものの種類の名前から決める。

例: `DROP TABLE FUNCTION IF EXISTS d.f` なら、`function` と関数 `d.f`。 -/
def RawStmt.changes : RawStmt → List (String × Adapter.Made)
  | .function f => [("function", .routine (pathName f.1.2.1))]
  | .drop object _ path _ => match (object.toLower.splitToList (· == ' ')).getLast? with
    | some "model" => [("model", .model (pathName path))]
    | some "function" => [("function", .routine (pathName path))]
    | some "procedure" => [("procedure", .routine (pathName path))]
    | _ => []
  | .unstored (.model c) => [("model", .model (pathName c.1.2.1))]
  | .aside (.alter .model _) | .aside (.alter .schema _) | .aside (.alter .cached _) | .aside (.schema _) | .aside (.model _) | .aside (.data _) | .unstored (.files _) | .index _
  | .query _ | .insert .. | .update .. | .delete .. | .merge .. | .truncate _ | .create _ | .assert .. | .access .. | .alter .. | .options .. => []

/-- **A reminder at build time, not a proof about the search.** That a statement which `RawStmt.changes` lists is written with these words is a premise here, and no theorem shows it. The gain is that a new kind of
statement does not build before somebody has said what it changes.

題名: 読んだ文が関数、手続き、モデルを変え、その種類の語、`IF [NOT] EXISTS`、名前の順に書かれているなら、その語の並びは、変わるものを名指すものに数えられる

この順に書かれていることは、前提であり、示していない。

変数:
* `s` — 文。例: `DROP FUNCTION IF EXISTS d.f`
* `kw`、`o` — 名前の前に書く語と、変わるもの。例: `function` と `d.f`
* `a`、`w`、`b` — 前の語、その語、後の語
* `n`、`r` — 後の語から読める名前と、残り -/
theorem RawStmt.changes_named {s : RawStmt} {kw : String} {o : Adapter.Made} (h : (kw, o) ∈ s.changes) {a b r : List Adapter.Word} {w : Adapter.Word} {n : String} (hw : w.is kw = true)
    (ha : Adapter.onlyUsed a.reverse = false) (hd : Adapter.describesAt a.reverse w b = false) (hb : Adapter.pathAt (Adapter.pastIf b) = some (n, r)) (hn : o.named n = true) : Adapter.NamedIn o (a ++ w :: b) := by
  refine ⟨a, w, b, rfl, ?_, ha, hd, .inl ⟨n, r, hb, hn⟩⟩
  unfold RawStmt.changes at h
  split at h <;> try simp only [List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h
  case h_1 | h_3 =>
    obtain ⟨rfl, rfl⟩ := h
    simp [Adapter.Made.word, hw]
  · split at h <;> simp only [List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Adapter.Made.word, hw]

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

/-- **No entry of the project that can touch what the pipeline uses is passed over in silence.** This is the other half of `step_makers`: there an entry that is not before the node ends the translation.

題名: 渡された変換では、依存閉包のノードが依存先として読まない作り手は、ノードの使うことになりうるものを作りうるなら、変換の警告が両方を挙げ、することのすべては文字列に無いなら、変換の警告が作り手を挙げ、ノードの使うことになりうるもののすべてを持つ

作り手は、成果物のすべての要素とすべてのノードである。操作、`on-run-start` と `on-run-end` のフック、モデルのフック、dbt の関数の別はない。

述べていないこと: 2 つ目の警告の文に書く名前は、持つもののうち `Adapter.Made.told` を満たすものだけである。ビューと、データセットの書かれていない関数の名前と、GoogleSQL の名前空間（`NET`、`ML` など）と同じ名前のデータセットの、
2 つの部分だけの名前は、書かない。使うものは、SQL の文字列に書かれた名前（`Adapter.RawNode.usesShown`。呼び出しの書き方を問わず、定数だけから作る `EXECUTE IMMEDIATE` の文を含む）によって述べる。解析器の答えによるものは、断る側（`step_makers`、`step_made_first`）が扱う。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 渡された変換のノード
* `n` — それを読み取った、成果物のノード
* `x` — 作り手。例: `on-run-start` のフック
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1` -/
theorem step_told {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ x ∈ Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes, x.entry.name ≠ n.origin →
        ¬Adapter.Reads rep.reading.extraction.content.nodes n x.entry.name →
        (∀ o, Adapter.Uses (Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes) (n.usesShown rep.reading.writers rep.reading.extraction.content.nodes) o → x.Makes o →
          ∃ t, Adapter.madeWarning n o x.entry.name t ∈ d.warnings) ∧
        (x.entry ∈ rep.reading.writers → x.entry.unclear = true → ∃ ts os es, Adapter.hiddenWarning n ts os es ∈ d.warnings ∧ x.entry.name ∈ es ∧
          ∀ o, Adapter.Uses (Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes) (n.usesShown rep.reading.writers rep.reading.extraction.content.nodes) o → o ∈ os) := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, p, cl, hok, ⟨_, _, ws, rfl⟩, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  refine ⟨_, hf.report, fun c hc => ?_⟩
  have hin : c.name ∈ f.static.tr.closure := by rw [← et, ← hcl]; exact List.mem_map_of_mem hc
  rw [← hf.names] at hin
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hin
  have hn := (hf.nodes y hy).1
  refine ⟨y.1, hn, e, fun x hx ho hb => ?_⟩
  -- Every warning of these two codes about a node of the closure is delivered as it is.
  have keep : ∀ w ∈ f.static.report.reading.warnings, w.node = y.1.name → (w.code = "object_made_elsewhere" ∨ w.code = "object_perhaps_made_elsewhere") → w ∈ (assembled sha i f p cl).warnings := by
    intro w hw hn hc
    have h1 : f.static.tr.closure.contains w.node = true := by
      rw [hn, List.contains_eq_mem, decide_eq_true_eq, ← hf.names]; exact List.mem_map_of_mem (f := fun x => x.1.name) hy
    have h2 : (w.code == "disabled_table_is_input") = false := by rcases hc with e | e <;> rw [e] <;> decide +kernel
    have h3 : Adapter.flagCodes.contains w.code = false := by rcases hc with e | e <;> rw [e] <;> decide +kernel
    have h4 : filterSettled p.done w = some w := by
      unfold filterSettled
      split
      · rfl
      · rename_i q hq
        have hp := List.find?_some hq
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        have : w.code = "setting_premise" := hp.2.elim (fun e => by rw [e]; rfl) (·.1.2)
        rw [this] at hc
        exact absurd hc (by decide +kernel)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, by rw [h1, h2]; simp⟩, ?_⟩))
    split
    · rfl
    · rw [h4]
      simp only [Option.map_some, Adapter.Warning.placed, h3, Bool.false_eq_true, ite_false]
  obtain ⟨inv, rep, -, -, hrep, hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hf.delivered)
  have hrep := Option.some.inj (hrep.symm.trans hf.report)
  rw [hrep] at hrec
  obtain ⟨r0, hr⟩ := Adapter.recognise_linked hrec
  have hn' : y.1 ∈ r0.linkedNodes := by
    have : y.1 ∈ f.static.report.reading.extraction.content.nodes := hn
    rw [hr] at this; exact this
  have sub : ∀ w ∈ Adapter.makerWarnings r0.writers r0.extraction.content.sources r0.linkedNodes, w ∈ f.static.report.reading.warnings := fun w hw => by
    rw [hr]; exact List.mem_append_left _ (List.mem_append_right _ hw)
  have hk := Adapter.makers_told r0.writers r0.extraction.content.sources hn' (x := x) (by rw [hr] at hx; exact hx) ho (by rw [hr] at hb; exact hb)
  rw [hr]
  refine ⟨fun o hu hm => ?_, fun hw hc => ?_⟩
  · obtain ⟨t, ht⟩ := hk.1 o hu hm
    exact ⟨t, List.mem_append_left _ (keep _ (sub _ ht) rfl (.inl rfl))⟩
  · obtain ⟨ts, os, es, ht, he, -, ha⟩ := hk.2 hw hc
    exact ⟨ts, os, es, List.mem_append_left _ (keep _ (sub _ ht) rfl (.inr rfl)), he, ha⟩

end Flowtract.Translate
