import Flowtract.Translate.Added
import Flowtract.Translate.NamedRun

/-!
# The update of a delivered translation replaces exactly the declared partitions

`Script.read` refuses the statements of an update of dbt or Dataform that replaces the partitions of its new rows unless they have
the shape that `Tree.script_replaces` speaks about (`Script.swapsRight`; an update with a condition
of the user's own is let through without this, and then nothing is said of it here). Here this is joined with `step`: the statements the goals
are about, at every run in which they succeed.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Core (RunWorld)
open GoogleSql.Tree (Script.Ev before withMeaning Swapping)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem case_swaps (cs : List ContractDecl) (e) (he : e ∈ externs cs) : e.name ∉ GoogleSql.Tree.swapNames := by
  intro hm
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  simp only [GoogleSql.Tree.swapNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact key "date" (by decide +kernel) h
  · exact key "date_trunc" (by decide +kernel) h
  · exact key "datetime_trunc" (by decide +kernel) h
  · exact key "timestamp_trunc" (by decide +kernel) h
  · exact key "$subtract" (by decide +kernel) h
  · exact key "mod" (by decide +kernel) h
  · exact key "$in_array" (by decide +kernel) h
  · exact key "array_agg" (by decide +kernel) h
  · exact key "$is_null" (by decide +kernel) h
  · exact key "if" (by decide +kernel) h
  · exact key "range_bucket" (by decide +kernel) h
  · exact key "generate_array" (by decide +kernel) h
  · exact key "$not" (by decide +kernel) h
  · exact key "$in" (by decide +kernel) h

theorem swaps_run {cs : List ContractDecl} {p : String → GoogleSql.Core.Branch} {E : RunWorld} {raw : RawNode} {q : Replacing} {x : Swapping} (hq : raw.swapped = some q) (hg : q.slicing = some x.slicing)
    {cmds : List GoogleSql.Tree.Command} (hs : ((x.var ≠ x.temp ∧ x.var ≠ x.target) ∧ x.temp ≠ x.target) ∧ x.stands cmds = true) {ms : List String} {all : List GoogleSql.Tree.Command}
    (hall : (withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) ms all).map (·.2) = cmds) {X : String → Option Bool} {T : GoogleSql.Tree.Meaning → GoogleSql.Tree.Tables} {st fin n}
    (hr : Script.Ev X T st (withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) ms all) (fin, none)) :
    x.Replaces (E.env n) X T st (withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) ms all) fin := by
  refine GoogleSql.Tree.script_replaces (D := d.caseDecls cs p) (K := fun X => ∃ m, X = E.env m) (fun e he => case_swaps cs e he) hs.1 ?_ (hall ▸ hs.2) (fun c hc => ?_) hr
  · rintro _ ⟨m, rfl⟩ v; exact swapped_shared hq hg E m n v
  · obtain ⟨m, -, hm⟩ := List.mem_map.1 (List.of_mem_zip hc).1
    exact ⟨E.env m, ⟨m, rfl⟩, E.at m, m, hm.symm, rfl⟩

/-- 意味: 読んだ文 `cmds` が、分割の宣言 `q` の求める形の文を含むこと。`target` は対象、`names` はその列の名前。 -/
def Replacing.Kept (q : Replacing) (target : String) (names : List String) (cmds : List GoogleSql.Tree.Command) : Prop :=
  (q.listed = false → q.narrowed = false → ∃ x, swapOf target names q cmds = some x) ∧ (q.listed = true → namesRight target names q cmds = true)

theorem update_swaps {n : RawNode} {start : Start} {own : GoogleSql.Tree.ScopeTable} {texts : List String} {cs : List GoogleSql.Tree.Command} {q : Replacing}
    (h : (updateScript n start own texts).swapsRight cs = true) (hq : n.swapped = some q) : q.Kept n.name (own.cols.map (·.1)) cs := by
  have h : n.swapped.all (fun p => if p.listed then namesRight n.name (own.cols.map (·.1)) p cs else p.narrowed || (swapOf n.name (own.cols.map (·.1)) p cs).isSome) = true := h
  rw [hq, Option.all_some] at h
  refine ⟨fun h1 h2 => ?_, fun h1 => by rwa [h1] at h⟩
  rw [h1, h2] at h
  exact Option.isSome_iff_exists.1 h

/-- 補助定理: 分割を置き換える更新について `step` が渡すもの。`step_replaces` と `step_renews` の元になる。 -/
theorem step_swapped (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode} (hn : n ∈ d.nodes) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ tables moved,
      ∀ q inc, raw.swapped = some q → raw.incremental = some inc → (p n.name).present = true → ¬((p n.name).refresh = true ∧ inc.fullRefresh = .allowed) →
        ∃ start all ms before texts cmds s,
          Sends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw n.source (p n.name) (.script start [(n.name, GoogleSql.Core.after n.name)] all ms) ∧
          jobsOf raw (n.columns.map (·.1)) .incremental = .ok texts ∧ Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 before texts cmds s ∧
          q.Kept n.name (n.columns.map (·.1)) cmds ∧
          GoogleSql.Tree.Extended (dueOf i.ages raw tables []) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
          ∀ k, GoogleSql.Tree.Asserted k cmds all → ∀ (E : RunWorld) (T : GoogleSql.Tree.Tables) its fin,
            let M := withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m)
            Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M ms all) (fin, none) →
              (M (ms.drop k) cmds).map (·.2) = cmds ∧ Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M (ms.drop k) cmds) (fin, none) := by
  obtain ⟨rep, ds, cs', -, hrep, hds, hc', facts⟩ := node_facts h
  cases hc'.symm.trans hc
  obtain ⟨raw, a1, snap, -, a2, -, -, a3, -, sql, tables, -, ⟨-, a5⟩, -, -, -, -, -, -, -, -, -, -, -, told⟩ := facts n hn
  refine ⟨rep, ds, hrep, hds, raw, a1, a2, tables, movedBefore (d.trees.before n.name), fun q inc hq hinc hb hr => ?_⟩
  obtain ⟨fades, a5, quiet⟩ := a5.quiet told
  clear told
  generalize movedBefore (d.trees.before n.name) = moved at a5 ⊢
  rw [← a2] at hb hr quiet ⊢
  have htables : (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental").tables = tables := rfl
  generalize deskOf ds i.responses cs (d.treeDecls cs).env tables raw = desk at a5 htables ⊢
  have made : ∀ {c u rf}, n.source = .update c u rf → ∃ y ∈ c, y.name = GoogleSql.Core.after n.name ∧ y.stmt.output.map (·.1) = n.columns.map (·.1) := fun hs => by
    have := step_made h n hn (by rw [hs]; nofun) fun _ => ⟨false, false⟩
    rw [hs] at this
    obtain ⟨y, h1, h2, h3, h4, -⟩ := this
    exact ⟨y, h1, h2.trans h3, h4⟩
  generalize n.source = S at a5 made ⊢
  cases a5 with
  | query hq' => exact absurd hq' (by simp [queryOnly, hinc])
  | view _ _ h1 | script _ _ h1 | only _ _ h1 | operation _ _ h1 | keeps _ _ h1 => cases hinc.symm.trans h1
  | @update inc' creation c s own columns texts u rf hi hj hcr ho hm ht hu hcols hu' =>
    cases hinc.symm.trans hi
    subst hcols
    have named : own.cols.map (·.1) = n.columns.map (·.1) := by
      obtain ⟨y, h1, h2, h3⟩ := made rfl
      obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, h4⟩ := hcr
      have h4 : (s.table? raw.name).all (fun t => c.all fun y => y.name != GoogleSql.Core.after raw.name || y.stmt.output.map (·.1) == t.cols.map (·.1)) = true := h4
      rw [ho] at h4
      have := List.all_eq_true.1 h4 y h1
      rw [h2, a2] at this
      simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      exact this.symm.trans h3
    obtain ⟨s2, cmds, ms, h2, h3, -, -, -, -, -, -, -, h4, hap, hpl, -⟩ := hu
    have found := update_swaps h4 hq
    have chosen := Chosen.update hi hr hb hj hcr ho ht
    obtain ⟨w, hw⟩ : ∃ w, w = updateScript raw (startOf raw moved tables) own texts := ⟨_, rfl⟩
    have e1 : w.path = "incremental" := by rw [hw]; rfl
    have e2 : w.texts = texts := by rw [hw]; rfl
    have e3 : w.before.target = raw.name := by rw [hw]; rfl
    have e4 : w.final = GoogleSql.Core.after raw.name := by rw [hw]; rfl
    rw [← hw] at h2 h3 chosen hap hpl
    have added := script_added (ages := i.ages) (moved := moved) (fades := []) (n := raw) (w := w) (t := desk "incremental") (own := some own) (updates_scripted hi) htables (by rw [hw]; rfl) (by rw [hw]; intro x hx; cases hx; rfl)
      (.inl (by rw [hw]; rfl)) (by rw [hw]; rfl) (by rw [hw]; rfl) (by rw [hw]; rfl) s2 cmds
    clear hw h4
    have hlen := scriptNodes_length h3
    have hnodes : GoogleSql.Tree.Stage.nodes raw.name (p raw.name) (.update c u rf) = u := by
      simp only [GoogleSql.Tree.Stage.nodes, hb, ↓reduceIte]
      split
      · rename_i hf
        cases rf with
        | none => rfl
        | some r => exact absurd ⟨hf, (hu' r rfl).1⟩ hr
      · rfl
    have sends := Sends.script (ages := i.ages) (source := .update c u rf) chosen h2 hlen (by rw [hnodes]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl
    rw [e3, e4, e1] at sends
    rw [e1, e2] at h2
    rw [e1] at hlen
    rw [named] at ht found
    generalize w.commands (desk "incremental") s2 cmds = all at sends hlen added
    generalize w.start = start at sends
    refine ⟨start, all, ms, w.before, texts, cmds, s2, sends, ht, h2, found, added.1, fun hq => added.2 (quiet hq), ?_⟩
    intro k hall E T its fin M hrun
    obtain ⟨as, bs, cut, checks, short⟩ := hall.cut (Ms := ms.map fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) (by rw [List.length_map, hlen])
    have hrun : Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] ((ms.map fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m).zip all) (fin, none) := hrun
    rw [cut] at hrun
    have hrun := hrun.inner checks
    rw [← List.map_drop] at hrun short
    have hsnd : (M (ms.drop k) cmds).map (·.2) = cmds := List.map_snd_zip short
    exact ⟨hsnd, hrun⟩

/-- **The update of dbt or Dataform that replaces the partitions of its new rows does exactly this.**

題名: 新しい行の属する分割を置き換える、dbt と Dataform の更新は、渡された変換では、宣言した分割のうち新しい行のあるものだけを、新しい行で置き換える

成果物のノード `raw` が、そのような更新（dbt の `insert_overwrite` で分割の一覧を書かないもの、`microbatch`、`copy_partitions` を使うもの、Dataform の `INSERT_OVERWRITE`）を分割 `q` について宣言しているとき、テーブルが在り、全件更新でない場合に送る文は、
スクリプト `w` のジョブから読んだ文 `cmds` に、期限で消える行、写し、キーの確認の文を加えたもの `all` である。加わった文が、前の `k` 個と後の、キーの確認だけなら（`GoogleSql.Tree.Asserted`）、`all` の成功するどの実行でも、対象の行のうち、分割が新しい行のどれとも違う行はそのまま残り、
ほかの行は消え、新しい行はすべて入る（`Swapping.Replaces`）。分割の列と仕方は、宣言と、ノードの出力の列の名前から決まる（`swapOf`、`swapOf_ok`）。分割が NULL の古い行は残る。
`incrementalPredicates` のある Dataform の更新では、消える行がどれも新しい行と同じ分割のものであり、新しい行がすべて入ることだけを述べる。その分割の古い行は、その条件が真にならなければ残る。その条件の書き方によって、`swapOf` が文の形を読めないときは、何も述べない。

述べていないこと: 更新が成功すること。行を変える文（消えうる行の削除と、写し）を加えたときの、並び全体の結果。後の文が、対象を変えること。`copy_partitions` が分割を 1 つずつ複製する間の、途中の状態。宣言の範囲の外の整数を、BigQuery が 1 つの分割にまとめること。式が分ける値と、
テーブルの実際の分割が同じであること。ツールがこの文を送ること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード -/
theorem step_replaces (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode} (hn : n ∈ d.nodes) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ tables moved,
      ∀ q inc, raw.swapped = some q → raw.incremental = some inc → (p n.name).present = true → ¬((p n.name).refresh = true ∧ inc.fullRefresh = .allowed) →
        ∃ start all ms before texts cmds s,
          Sends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw n.source (p n.name) (.script start [(n.name, GoogleSql.Core.after n.name)] all ms) ∧
          jobsOf raw (n.columns.map (·.1)) .incremental = .ok texts ∧ Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 before texts cmds s ∧
          (q.listed = false → q.narrowed = false → ∃ x, swapOf n.name (n.columns.map (·.1)) q cmds = some x) ∧
          GoogleSql.Tree.Extended (dueOf i.ages raw tables []) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
          (∀ x, swapOf n.name (n.columns.map (·.1)) q cmds = some x → ∀ k, GoogleSql.Tree.Asserted k cmds all → ∀ (E : RunWorld) (T : GoogleSql.Tree.Tables) its fin,
            let M := withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m)
            Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M ms all) (fin, none) → x.Replaces (E.env n.name) (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M (ms.drop k) cmds) fin) := by
  obtain ⟨rep, ds, hrep, hds, raw, h1, h2, tables, moved, main⟩ := step_swapped h hc p hn
  refine ⟨rep, ds, hrep, hds, raw, h1, h2, tables, moved, fun q inc hq hinc hb hr => ?_⟩
  obtain ⟨start, all, ms, bef, texts, cmds, s, k1, k2, k3, k4, k5, k6, run⟩ := main q inc hq hinc hb hr
  refine ⟨start, all, ms, bef, texts, cmds, s, k1, k2, k3, k4.1, k5, k6, ?_⟩
  intro x hx k hall E T its fin M hrun
  obtain ⟨-, hg, -, -, -, hs⟩ := swapOf_ok hx
  simp only [swapHolds, Bool.and_eq_true, bne_iff_ne] at hs
  obtain ⟨hsnd, hrun⟩ := run k hall E T its fin hrun
  exact swaps_run (d := d) (p := p) hq hg hs hsnd hrun

/-- **The update of dbt that replaces the partitions the user names does exactly this.**

題名: 分割の一覧を書いた dbt の insert_overwrite は、渡された変換では、一覧にある分割の行だけを消し、増分クエリの行をすべて加える

成果物のノード `raw` が、分割の一覧（`partitions`）を書いた `insert_overwrite` を宣言しているとき、テーブルが在り、全件更新でない場合に送る文は、スクリプト `w` のジョブから読んだ文 `cmds` に、期限で消える行、写し、
キーの確認の文を加えたもの `all` である。加わった文がキーの確認だけなら（`GoogleSql.Tree.Asserted`）、`all` の成功するどの実行にも、対象を変える次のような MERGE が在り、その直前の行のうち、分割が一覧のどれかと SQL の `=` で等しい行だけが消え、
ほかの行はそのまま残り、MERGE のソースの行がすべて入る（`GoogleSql.Tree.Relisted`、`GoogleSql.Tree.Renewed`）。分割の列と仕方は、宣言と、ノードの出力の列の名前から決まる。分割が NULL の行は残る。新しい行の分割が一覧に無くても、その行は加わる。

述べていないこと: 更新が成功すること。一覧に問い合わせが書かれているとき、一覧の式が行の列を読むとき、分割の値が型を変えてから比べられるときに、どの行が消えるか。一覧の式か比較がエラーになりうるときに、一覧にある分割の行がすべて消えること。
ソースの行が増分クエリの結果であり、その列が名前のとおりに入ること。MERGE の前と後の文が対象を変えること。行を変える文を加えたときの、並び全体の結果。式が分ける値と、テーブルの実際の分割が同じであること。dbt がこの文を送ること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード -/
theorem step_renews (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode} (hn : n ∈ d.nodes) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ tables moved,
      ∀ q inc, raw.swapped = some q → q.listed = true → raw.incremental = some inc → (p n.name).present = true → ¬((p n.name).refresh = true ∧ inc.fullRefresh = .allowed) →
        ∃ g place, q.slicing = some g ∧ placeOf (n.columns.map (·.1)) q.field = some place ∧ ∃ start all ms before texts cmds s,
          Sends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw n.source (p n.name) (.script start [(n.name, GoogleSql.Core.after n.name)] all ms) ∧
          jobsOf raw (n.columns.map (·.1)) .incremental = .ok texts ∧ Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 before texts cmds s ∧
          GoogleSql.Tree.Extended (dueOf i.ages raw tables []) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
          ∀ k, GoogleSql.Tree.Asserted k cmds all → ∀ (E : RunWorld) (T : GoogleSql.Tree.Tables) its fin,
            let M := withMeaning (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m)
            Script.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M ms all) (fin, none) →
              GoogleSql.Tree.Relisted n.name place g (E.env n.name) (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (M (ms.drop k) cmds) fin := by
  obtain ⟨rep, ds, hrep, hds, raw, h1, h2, tables, moved, main⟩ := step_swapped h hc p hn
  refine ⟨rep, ds, hrep, hds, raw, h1, h2, tables, moved, fun q inc hq hl hinc hb hr => ?_⟩
  obtain ⟨start, all, ms, bef, texts, cmds, s, k1, k2, k3, k4, k5, k6, run⟩ := main q inc hq hinc hb hr
  obtain ⟨g, hg, hk⟩ := (Option.any_eq_true _ _).1 (k4.2 hl)
  obtain ⟨place, hk, hs⟩ := (Option.any_eq_true _ _).1 hk
  refine ⟨g, place, hg, hk, start, all, ms, bef, texts, cmds, s, k1, k2, k3, k5, k6, ?_⟩
  intro k hall E T its fin M hrun
  obtain ⟨hsnd, hrun⟩ := run k hall E T its fin hrun
  refine GoogleSql.Tree.script_relisted (D := d.caseDecls cs p) (K := fun X => ∃ m, X = E.env m) (fun e he => case_swaps cs e he) ?_ (hsnd.symm ▸ hs) (fun c hc => ?_) hrun
  · rintro _ ⟨m, rfl⟩ v; exact swapped_shared hq hg E m n.name v
  · obtain ⟨m, -, hm⟩ := List.mem_map.1 (List.of_mem_zip hc).1
    exact ⟨E.env m, ⟨m, rfl⟩, E.at m, m, hm.symm, rfl⟩

end Flowtract.Translate
