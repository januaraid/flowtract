import Flowtract.Whole.SentAgrees

/-!
# Flowtract.Whole.SentJobs — the jobs Flowtract writes for a table entry, beside those the tool sends

`Whole/SentAgrees.lean` compares single statements. Here the comparison reaches `RawNode.jobs`, from which the conversion starts: for every run of an entry of `tables` both sides send one job, with the same texts of the author before and after, in the same
order, and with the statement of the tool between them.

**What differs is named in the theorems**: the drop of an object of another kind (`dropping`; what it does: `Whole/SentJob.lean`), the block for a missing dataset (`home?`; the same file), and the name of the staging table.
**The other actions**: `operation_jobs`, `assertion_jobs`. **Which run it is**: `run_of`.
**How the texts of one job are put together**: `joined_same` (`Whole/SentJoined.lean`), and for the jobs of this file `script_of` and `operation_script` (`Whole/SentScript.lean`).
**Compared elsewhere**: an update that compares the columns first (`compared_jobs`, `Whole/SentCompared.lean`). **Not compared**: a view, which is written as a table for the analyzer.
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

/-- 題名: テーブルか増分テーブルを作り直す実行では、変換の元になるジョブ（`RawNode.jobs`）と、ツールの送るジョブは、どちらも 1 つで、前後の文が同じ並びで入り、間の作り直す文が、`OPTIONS` の書き方のほかは同じである（`Respelt`）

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
    (hk : kindOf t = .table ∨ kindOf t = .incremental) (hu : kindOf t = .incremental → updated? t asked found = none) (hm : flag t "materialized" = false) {q : String} (hq : t.getStr? "query" = some q)
    (columns : List String) :
    ((tableNode t).jobs ((tableNode t).destination columns) .create = some [scriptText (sent (texts t "preOps") ++ [(tableNode t).wholeText q] ++ sent (texts t "postOps"))] ∧
      (tableNode t).jobs ((tableNode t).destination columns) .refresh = some [scriptText (sent (texts t "preOps") ++ [(tableNode t).wholeText q] ++ sent (texts t "postOps"))]) ∧
    ofTable version t found asked missing suffix =
      .jobs (job (if missing then home? t else none) (sent (texts t "preOps")) (dropping "table" name found ++ [creating t "table" name]) (sent (texts t "postOps"))) ∧
    Respelt ([name, clauses t] ++ (Adapter.Dataform.writtenOptions t).flatMap (fun o => [o.1, o.2]) ++ [q]) (creating t "table" name) ((tableNode t).wholeText q) := by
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
  · rw [a1, job_sent ((blank_alike h.values).2 _ (by decide)) ((blank_alike h.values).2 _ (by decide))]

/-- 意味: 既存の増分テーブルを更新する実行の、変換の元になるジョブは、1 つで、作者の前の文、更新の文、作者の後の文を、この順に持つ。 -/
theorem update_written {t : Json} (hk : kindOf t = .incremental) (columns : List String) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) :
    (tableNode t).jobs ((tableNode t).destination columns) .incremental =
      some [scriptText (sent (texts t "incrementalPreOps") ++ d.statements ((tableNode t).destination columns) q ++ sent (texts t "incrementalPostOps"))] := by
  have hr : (tableNode t).runs.on .incremental = [scriptJob (texts t "incrementalPreOps") (texts t "incrementalPostOps")] := by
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

/-- 題名: 既存の増分テーブルを更新する実行では、変換の元になるジョブ（`RawNode.jobs`）と、ツールの送るジョブは、どちらも 1 つで、前後の文が同じ並びで入り、間の更新の文は、作者の書いたものを 1 文字も違わずに持ち、途中のテーブルの名前と、ツール自身の言葉の書き方だけが違う（`RespeltAll`）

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
theorem update_jobs {version : String} {t : Json} {v} {name : String} (h : Taken version t v name)
    (hv : modern v = true ∨ sent (texts t "preOps") = sent (texts t "incrementalPreOps") ∧ sent (texts t "postOps") = sent (texts t "incrementalPostOps")) {found : Found} {asked : Asked} (missing : Bool) (suffix : String)
    (hk : kindOf t = .incremental) {columns : List String} (hu : updated? t asked found = some columns) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"])
    {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "") :
    (tableNode t).jobs ((tableNode t).destination columns) .incremental =
        some [scriptText (sent (texts t "incrementalPreOps") ++ d.statements ((tableNode t).destination columns) q ++ sent (texts t "incrementalPostOps"))] ∧
      ∃ main, changing t name suffix columns = some main ∧ ofTable version t found asked missing suffix = .jobs (job (if missing then home? t else none) (sent (texts t "incrementalPreOps")) main (sent (texts t "incrementalPostOps"))) ∧
        RespeltAll (updateAuthors t name ("`staging_table_temp_" ++ suffix ++ "`") columns) main (d.statements { (tableNode t).destination columns with temp := "`staging_table_temp_" ++ suffix ++ "`" } q) := by
  constructor
  · exact update_written hk columns hd hq
  · obtain ⟨main, a0, a1, a2⟩ := update_agrees h missing suffix hk hu hs hd hq h0
    refine ⟨main, a0, ?_, a2⟩
    have e1 := job_sent (dataset := if missing then home? t else none) (main := main) ((blank_alike h.values).2 "incrementalPreOps" (by decide)) ((blank_alike h.values).2 "incrementalPostOps" (by decide))
    have e2 := job_sent (dataset := if missing then home? t else none) (main := main) ((blank_alike h.values).2 "preOps" (by decide)) ((blank_alike h.values).2 "postOps" (by decide))
    rw [a1, e1, e2]
    by_cases h1 : modern v = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, (hv.resolve_left h1).1, (hv.resolve_left h1).2]

/-! ## Which run it is -/

/-- 意味: ツールが名前の下に見たもの `found` と、実行の指定 `asked` のときの、増分テーブル `t` の実行の種類。テーブルが見えなければ作成、見えて作り直すなら全件更新。 -/
def runOf (t : Json) (asked : Asked) (found : Found) : RunPath := match found, updated? t asked found with
  | _, some _ => .incremental
  | .table _, none => .refresh
  | _, none => .create

/-- 題名: 増分テーブルの実行は、テーブルが見えなければ作成、見えて全件更新を頼まれ、保護されていないか保護を無視するなら全件更新、ほかは増分更新である

**A protected table is made anew only if the protection is overridden.** That run lies outside what the model says of a protected table (`dataformFullRefresh`: never).

変数:
* `t` — `tables` の、増分テーブルの要素
* `asked` — 実行の指定
* `found` — ツールが名前の下に見たもの -/
theorem run_of {t : Json} (hk : kindOf t = .incremental) (asked : Asked) (found : Found) :
    (runOf t asked found = .create ↔ ∀ cs, found ≠ .table cs) ∧
    (runOf t asked found = .refresh ↔ (∃ cs, found = .table cs) ∧ asked.full = true ∧ (flag t "protected" = false ∨ asked.override = true)) ∧
    (runOf t asked found = .incremental ↔ ∃ cs, found = .table cs ∧ updated? t asked found = some cs) := by
  have e := (kind_typed hk (en := "INCREMENTAL") (by simp)).1
  cases found with
  | table cs => obtain ⟨f, o⟩ := asked; cases f <;> cases o <;> cases h : flag t "protected" <;> simp [runOf, updated?, e, h]
  | _ => simp [runOf, updated?]

/-! ## An operation -/

/-- An operation that is not refused has no program: `jitCode` is no key of an operation, and the mode is refused. -/
theorem operation_compiled {a : Json} (h : (Adapter.Dataform.operationNode a).declaredUnsupported = []) : ¬ Programmed a := by
  have h : (Adapter.classify Adapter.Dataform.operationFields "" a ++ Adapter.Dataform.nestedUnsupported a ++ _ ++ _ ++ _ ++ _) = [] := h
  simp only [List.append_eq_nil_iff, Adapter.Dataform.nestedUnsupported] at h
  have mem : ∀ {o : Json} {k v}, o.get? k = some v → (k, v) ∈ o.fields := fun {o k v} e => by
    obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e
    rw [e]; simp
  rintro (e | e)
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨f, hf, -⟩ := Adapter.classify_nil _ _ _ h.1.1.1.1.1 _ _ (mem e)
    cases hf
  · obtain ⟨o, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
    obtain rfl : v = .str "ACTION_COMPILATION_MODE_JIT" := by cases v <;> simp_all [Json.str?]
    have h1 := h.1.1.1.1.2.1.1.1.1.2
    simp only [Adapter.classifyAt, e1, Adapter.classifyObject] at h1
    split at h1
    · obtain ⟨f, hf, hd⟩ := Adapter.classify_nil _ _ _ (List.append_eq_nil_iff.1 h1).1 _ _ (mem e3)
      cases hf
      exact absurd (hd _ rfl) (by decide)
    · cases h1

/-- 題名: 操作では、変換の元になるジョブ（`RawNode.jobs`）と、ツールの送るジョブは、どちらも、空でない `queries` の文字列を、書かれた順に、1 文字も違わずに持つ 1 つのジョブで、文が無ければ、どちらも何も送らない

ツールは、前にあるものを消さない。データセットが無いときのブロックは、出力を宣言した操作にだけ付く。

変数:
* `a` — 断る理由の無い、`operations` の要素
* `missing` — データセットが無いこと
* `dest` — 対象の名前と列
* `path` — 実行の種類 -/
theorem operation_jobs {a : Json} (hd : flag a "disabled" = false) (h : (Adapter.Dataform.operationNode a).declaredUnsupported = []) (missing : Bool) (dest : Adapter.Destination) {path : RunPath} (hp : path ≠ .incremental) :
    (Adapter.Dataform.operationNode a).jobs dest path = some (if sent (texts a "queries") = [] then [] else [scriptText (sent (texts a "queries"))]) ∧
      ofOperation a missing = .jobs (if sent (texts a "queries") = [] then [] else [⟨if missing && flag a "hasOutput" then home? a else none, sent (texts a "queries")⟩]) := by
  have hodd : Adapter.Dataform.oddTexts a ["queries"] = [] := by
    have h1 : _ ++ Adapter.Dataform.oddTexts a ["queries"] = [] := h
    exact (List.append_eq_nil_iff.1 h1).2
  have hb : ∀ s ∈ texts a "queries", empty s = blankText s := fun s hs => blank_same (Adapter.Dataform.odd_free hodd (List.mem_singleton.2 rfl) hs).1
  constructor
  · have hr : (Adapter.Dataform.operationNode a).runs.on path = if (sent (texts a "queries")).map (Piece.sql .operation) = [] then [] else [(sent (texts a "queries")).map (Piece.sql .operation)] := by
      have : (Adapter.Dataform.operationNode a).runs.on path = if ((sent (texts a "queries")).map (Piece.sql .operation)).isEmpty then [] else [(sent (texts a "queries")).map (Piece.sql .operation)] := by cases path <;> rfl
      rw [this]; simp
    have hm : ∃ js, (Adapter.Dataform.operationNode a).mainJobs dest path = some js := by cases path <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hp
    obtain ⟨js, hm⟩ := hm
    unfold RawNode.jobs
    rw [hm, hr]
    cases e : sent (texts a "queries") with
    | nil => rfl
    | cons x xs =>
      have hx : blankText x = false := by
        have : x ∈ sent (texts a "queries") := by rw [e]; exact List.mem_cons_self
        simpa using (List.mem_filter.1 this).2
      have none_main : ∀ l : List String, Adapter.splitMain (l.map (Piece.sql .operation)) = none := by
        intro l; induction l with
        | nil => rfl
        | cons y l ih => simp [Adapter.splitMain, ih]
      have back : ∀ l : List String, Adapter.textsOfPieces (l.map (Piece.sql .operation)) = l := by
        intro l; unfold Adapter.textsOfPieces; induction l <;> simp_all
      have hf : ∀ js, Piece.fill js ((x :: xs).map (Piece.sql .operation)) = [x :: xs] := by
        intro js; unfold Piece.fill; rw [none_main, back]
      have := blank_script (ss := x :: xs) (List.mem_cons_self) hx
      show some (List.filter _ (List.map scriptText (List.flatMap (Piece.fill js) (if (x :: xs).map (Piece.sql .operation) = [] then [] else [(x :: xs).map (Piece.sql .operation)])))) = _
      rw [ite_eq_right (by simp), List.flatMap_singleton, hf]
      simp [this]
  · unfold ofOperation job
    rw [ite_eq_right (by simp [hd]), ite_eq_right (operation_compiled h)]
    simp only [List.nil_append, List.append_nil]
    have : (texts a "queries").filter (!empty ·) = sent (texts a "queries") := List.filter_congr fun s hs => by simp [hb s hs]
    rw [this]
    cases sent (texts a "queries") <;> rfl

/-! ## An assertion -/

/-- 題名: アサーションでは、Flowtract は何も書かず、ツールは、アサーションの名前のビューを作る文と、その行を数える文だけを、別々のジョブで送る

問い合わせが 1 つの文なら、ツールの送るもののうち、テーブルか列を変える文は、アサーション自身の名前を書く文だけであり、Flowtract は、アサーションを、実行の順序としてだけ使う。問い合わせの中に `;` があれば、その後は別の文で、
ほかのテーブルを変えうる。そのような問い合わせは、操作の文と同じように、書くものを調べる（`Adapter.Dataform.several_searched`）。実行のときにプログラムが文を作るアサーションは、述べない。読み取りは、書くものの分からない要素として挙げる（`Adapter.Dataform.writers`）。

変数:
* `a` — `assertions` の要素
* `missing` — データセットが無いこと
* `dest` — 対象の名前と列
* `path` — 実行の種類
* `name` — 引用符で囲んだ、アサーションの名前 -/
theorem assertion_jobs {a : Json} {name : String} (hd : flag a "disabled" = false) (hp : ¬ Programmed a) (hn : target? a = some name) (missing : Bool) (dest : Adapter.Destination) (path : RunPath) :
    (Adapter.Dataform.assertionNode a).mainJobs dest path = none ∧
      ofAssertion a missing = .jobs [⟨if missing then home? a else none, ["\n      create or replace view " ++ name ++ " as " ++ text a "query"]⟩, ⟨none, ["select sum(1) as row_count from " ++ name]⟩] := by
  constructor
  · cases path <;> rfl
  · unfold ofAssertion; rw [ite_eq_right (by simp [hd]), ite_eq_right hp, hn]

end Flowtract.Whole.Cli
