import Flowtract.Whole.SentAgrees

/-!
# Flowtract.Whole.SentJobs — the jobs Flowtract writes for a table entry, beside those the tool sends

`Whole/SentAgrees.lean` compares single statements. Here the comparison reaches `RawNode.jobs`, from which the conversion starts: for every run of an entry of `tables` both sides send one job, with the same texts of the author before and after, in the same
order, and with the statement of the tool between them.

**What differs is named in the theorems**: the drop of an object of another kind (`dropping`; what it does: `Whole/SentJob.lean`), the block for a missing dataset (`home?`; the same file), and the name of the staging table.
**Not compared**: how the texts of one job are put together (`scriptText` here, a `;` before trailing comments in the tool), a view, which is written as a table for the analyzer, and an update that compares the columns first.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json DataformUpdate RawNode RunPath blankText scriptText Piece)
open Adapter.Dataform (tableNode kindOf scriptJob sent)

theorem blank_join {ss : List String} {s : String} (hs : s ∈ ss) (h : blankText s = false) : blankText (String.join ss) = false := by
  unfold blankText at *
  rw [List.all_eq_false] at h ⊢
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, by rw [String.toList_join]; exact List.mem_flatMap.2 ⟨s, hs, hc⟩, h⟩

theorem blank_script {ss : List String} {s : String} (hs : s ∈ ss) (h : blankText s = false) : blankText (scriptText ss) = false := by
  unfold scriptText
  refine blank_join (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simp [h]⟩, rfl⟩) ?_
  unfold blankText Adapter.sentText at *
  rw [List.all_eq_false] at h ⊢
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_left _ hc, h⟩

theorem split_job : ∀ (xs : List String) (ps : List Piece), Adapter.splitMain (xs.map (.sql .before) ++ .main :: ps) = some (xs, ps)
  | [], _ => rfl
  | x :: xs, ps => by simp [Adapter.splitMain, split_job xs ps]

theorem texts_after (xs : List String) : Adapter.textsOfPieces (xs.map (.sql .after)) = xs := by
  unfold Adapter.textsOfPieces; induction xs <;> simp_all

theorem fill_job {before after ss : List String} : Piece.fill [ss] (scriptJob before after) = [sent before ++ ss ++ sent after] := by
  unfold Piece.fill scriptJob
  rw [List.append_assoc]
  show (match Adapter.splitMain ((sent before).map (.sql .before) ++ .main :: (sent after).map (.sql .after)) with | none => _ | some (_, _) => _) = _
  rw [split_job]
  simp only [texts_after, Piece.fill.attach]

theorem jobs_made {n : RawNode} {before after ss : List String} {path : RunPath} {d} (hr : n.runs.on path = [scriptJob before after]) (hm : n.mainJobs d path = some [ss]) {s : String} (hs : s ∈ ss) (hb : blankText s = false) :
    n.jobs d path = some [scriptText (sent before ++ ss ++ sent after)] := by
  unfold RawNode.jobs
  rw [hm, hr]
  have h2 := blank_script (ss := sent before ++ ss ++ sent after) (s := s) (by simp [hs]) hb
  rw [List.append_assoc] at h2
  simp [fill_job, h2]

/-- 意味: 前後の文 `k` のどれについても、ツールの「空」と、Flowtract の「空白だけ」が同じであること。違うのは、改行しない空白（U+00A0）などだけから成る文である。 -/
def AroundAlike (t : Json) (ks : List String) : Prop := ∀ k ∈ ks, ∀ s ∈ texts t k, empty s = blankText s

theorem job_sent {dataset : Option String} {before main after : List String} (h1 : ∀ s ∈ before, empty s = blankText s) (h2 : ∀ s ∈ after, empty s = blankText s) :
    job dataset before main after = job dataset (sent before) main (sent after) := by
  have key : ∀ {l : List String}, (∀ s ∈ l, empty s = blankText s) → (sent l).filter (!empty ·) = l.filter (!empty ·) := by
    intro l h
    unfold sent
    rw [List.filter_filter]
    exact List.filter_congr fun s hs => by simp [h s hs]
  unfold job
  simp only [List.filter_append, key h1, key h2]

theorem runs_made {t : Json} (hk : kindOf t = .table ∨ kindOf t = .incremental) : (tableNode t).runs.on .create = [scriptJob (texts t "preOps") (texts t "postOps")] ∧ (tableNode t).runs.on .refresh = [scriptJob (texts t "preOps") (texts t "postOps")] := by
  have e : (tableNode t).runs = Adapter.Dataform.runsOf t := by
    unfold tableNode; dsimp only; rcases hk with h | h <;> rw [h] <;> rfl
  rw [e]
  unfold Adapter.Dataform.runsOf
  rcases hk with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

theorem whole_solid {t : Json} (q : String) : blankText ((tableNode t).wholeText q) = false := by
  have hne : ((tableNode t).relation == "") = false := by
    rw [beq_eq_false_iff_ne]
    intro e1
    have := congrArg String.toList e1
    simp [tableNode, Adapter.backquoted] at this
  unfold RawNode.wholeText RawNode.textWith blankText
  rw [hne, List.all_eq_false]
  refine ⟨'c', ?_, by decide⟩
  simp only [Bool.false_eq_true, ite_false, String.toList_append, List.append_assoc]
  exact List.mem_append_left _ (by decide)

theorem literal_solid {a b : String} (h : blankText a = false) : blankText (a ++ b) = false := by
  unfold blankText at *
  rw [List.all_eq_false] at h ⊢
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_left _ hc, h⟩

/-- Whatever the declaration, its first statement begins with a word. -/
theorem statements_solid (d : DataformUpdate) (t : Adapter.Destination) (q : String) : ∃ s ∈ d.statements t q, blankText s = false := by
  unfold DataformUpdate.statements
  dsimp only
  split <;> refine ⟨_, by first | exact List.mem_singleton.2 rfl | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)), ?_⟩ <;>
    simp only [String.append_assoc] <;> exact literal_solid (by decide +kernel)

/-- 題名: テーブルか増分テーブルを作り直す実行では、変換の元になるジョブ（`RawNode.jobs`）と、ツールの送るジョブは、どちらも 1 つで、前後の文が同じ並びで入り、間の作り直す文が、空白と、語の大文字と小文字のほかは同じである

ツールのジョブには、作り直す文の前に、別の種類のものを消す文があり、データセットが無ければ、全体がブロックの中に入る。

変数:
* `version` — 文書の版
* `t` — `tables` の要素
* `v` — 版の 3 つの数
* `name` — 対象の、文の中での名前
* `found` — ツールが名前の下に見たもの
* `asked` — 実行の指定
* `missing` — データセットが無いこと
* `suffix` — 途中のテーブルの名前のためにツールが作る文字列
* `q` — クエリ
* `columns` — 既存のテーブルの列 -/
theorem creation_jobs {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (found : Found) (asked : Asked) (missing : Bool) (suffix : String)
    (hk : kindOf t = .table ∨ kindOf t = .incremental) (hu : kindOf t = .incremental → updated? t asked found = none) (hm : flag t "materialized" = false) (ha : AroundAlike t ["preOps", "postOps"]) {q : String} (hq : t.getStr? "query" = some q)
    (columns : List String) :
    ((tableNode t).jobs ((tableNode t).destination columns) .create = some [scriptText (sent (texts t "preOps") ++ [(tableNode t).wholeText q] ++ sent (texts t "postOps"))] ∧
      (tableNode t).jobs ((tableNode t).destination columns) .refresh = some [scriptText (sent (texts t "preOps") ++ [(tableNode t).wholeText q] ++ sent (texts t "postOps"))]) ∧
    ofTable version t found asked missing suffix =
      .jobs (job (if missing then home? t else none) (sent (texts t "preOps")) (dropping "table" name found ++ [creating t "table" name]) (sent (texts t "postOps"))) ∧
    folded (creating t "table" name) = folded ((tableNode t).wholeText q) := by
  have hmade : madeAs t = "table" := by
    rcases hk with e | e
    · simp [madeAs, (kind_typed e (en := "TABLE") (by simp)).1]
    · simp [madeAs, (kind_typed e (en := "INCREMENTAL") (by simp)).1]
  obtain ⟨a1, -, a3⟩ := creation_agrees h found asked missing suffix (hk.elim .inl fun e => .inr (.inr (.inr e))) hu
  have a3 := a3 hmade hm
  rw [hmade] at a1 a3
  have eq : text t "query" = q := by unfold text; rw [hq]; rfl
  rw [eq] at a3
  refine ⟨⟨?_, ?_⟩, ?_, a3⟩
  · exact jobs_made (runs_made hk).1 (ss := [(tableNode t).wholeText q]) (by show Option.map _ (t.getStr? "query") = _; rw [hq]; rfl) (List.mem_singleton.2 rfl) (whole_solid q)
  · refine jobs_made (runs_made hk).2 (ss := [(tableNode t).wholeText q]) ?_ (List.mem_singleton.2 rfl) (whole_solid q)
    have e : (tableNode t).incremental.bind (·.refresh) = none := by unfold tableNode; dsimp only; split <;> rfl
    show Option.map _ (((tableNode t).incremental.bind (·.refresh)).orElse fun _ => t.getStr? "query") = _
    rw [e, hq]; rfl
  · rw [a1, job_sent (ha _ (by simp)) (ha _ (by simp))]

/-- 題名: 既存の増分テーブルを更新する実行では、変換の元になるジョブ（`RawNode.jobs`）と、ツールの送るジョブは、どちらも 1 つで、前後の文が同じ並びで入り、間の更新の文は、途中のテーブルの名前と、空白、注釈のほかは同じである

変数:
* `version` — 文書の版
* `t` — `tables` の、増分テーブルの要素
* `v` — 版の 3 つの数
* `name` — 対象の、文の中での名前
* `found` — ツールが名前の下に見たもの
* `asked` — 実行の指定
* `missing` — データセットが無いこと
* `suffix` — 途中のテーブルの名前のためにツールが作る文字列
* `columns` — 既存のテーブルの列
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ -/
theorem update_jobs {version : String} {t : Json} {v} {name : String} (h : Taken version t v name) (hv : modern v = true) {found : Found} {asked : Asked} (missing : Bool) (suffix : String)
    (hk : kindOf t = .incremental) {columns : List String} (hu : updated? t asked found = some columns) (hb : BlankAlike t) (ha : AroundAlike t ["incrementalPreOps", "incrementalPostOps"]) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"])
    {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") (hc : Closed (updating t))
    (hsuffix : Shut ("`staging_table_temp_" ++ suffix ++ "`").toList) :
    (tableNode t).jobs ((tableNode t).destination columns) .incremental =
        some [scriptText (sent (texts t "incrementalPreOps") ++ d.statements ((tableNode t).destination columns) q ++ sent (texts t "incrementalPostOps"))] ∧
      ∃ main, ofTable version t found asked missing suffix = .jobs (job (if missing then home? t else none) (sent (texts t "incrementalPreOps")) main (sent (texts t "incrementalPostOps"))) ∧
        main.map code = (d.statements { (tableNode t).destination columns with temp := "`staging_table_temp_" ++ suffix ++ "`" } q).map code := by
  constructor
  · have hr : (tableNode t).runs.on .incremental = [scriptJob (texts t "incrementalPreOps") (texts t "incrementalPostOps")] := by
      have e : (tableNode t).runs = Adapter.Dataform.runsOf t := by unfold tableNode; dsimp only; rw [hk]; rfl
      rw [e]; unfold Adapter.Dataform.runsOf; rw [hk]; rfl
    have hi : (tableNode t).incremental = some (Adapter.Dataform.incrementalOf t) := by unfold tableNode; dsimp only; rw [hk]; rfl
    have hm : (tableNode t).mainJobs ((tableNode t).destination columns) .incremental = some [d.statements ((tableNode t).destination columns) q] := by
      unfold RawNode.mainJobs
      rw [hi]
      show (do let jobs := (Adapter.Dataform.statementOf t).jobs _ (← t.getStr? "incrementalQuery"); if jobs.isEmpty then none else some jobs) = _
      rw [hq, hd]; rfl
    obtain ⟨s, hs1, hs2⟩ : ∃ s ∈ d.statements ((tableNode t).destination columns) q, blankText s = false := statements_solid d _ q
    exact jobs_made hr hm hs1 hs2
  · obtain ⟨main, a1, a2⟩ := update_agrees h hv missing suffix hk hu hb hs hd hq h0 hc hsuffix
    exact ⟨main, by rw [a1, job_sent (ha _ (by simp)) (ha _ (by simp))], a2⟩

end Flowtract.Whole.Cli
