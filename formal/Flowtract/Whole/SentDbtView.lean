import Flowtract.Whole.SentDbtSnapshot

/-!
# Flowtract.Whole.SentDbtView — a view of dbt and the statement Flowtract writes for it

dbt sends `create or replace view … as query`. Flowtract writes the same query under the same name as `create or replace table … as query`: a form that is only analysed, so that the
columns of the query are known. The model never reads a view as a table that is stored: `Translate.queryStage` makes a view of it, whose content is the query at the moment of the reading.

What is proved here: the hooks, the header, the name and the query are those of dbt, and the two statements differ in the one word `table` or `view` and in the clause `OPTIONS` (`creating`). That the analyzer
resolves the query in both statements alike is trusted, as everything about the analyzer is.
-/

namespace Flowtract.Whole.Dbt

open GoogleSql.Lex (lex)
open Adapter (Json RawNode Piece scriptText blankText endsStatement sentText)

/-- 意味: 名前 `name` の下にクエリ `q` を置く文。`word` は `table` か `view`、`options` は `OPTIONS` の句。契約の列も、分割とクラスタ化の句も無く、クエリは括弧で囲まない。 -/
def creating (word options name q : String) : String := "create or replace " ++ word ++ " " ++ name ++ options ++ "\nas " ++ q

/-- 題名: dbt がビューを作る文は、`creating` の語を `view` にしたものである

変数:
* `s` — ビューのモデルの設定
* `q` — クエリ -/
theorem viewCreation_word (s : Settings) (q : String) : viewCreation s q = creating "view" (optionsClause s.options) s.this q := rfl

theorem view_read {e : Json} (h : Adapter.Dbt.kindOf e = .view) : kindOf e = .ok .view ∧ (Adapter.Dbt.configOf e).getStr? "materialized" = some "view" := by
  have hr : e.getStr? "resource_type" = some "model" := by
    unfold Adapter.Dbt.kindOf at h
    cases hv : e.getStr? "resource_type" with
    | none => simp [hv] at h
    | some r => by_cases hm : r = "model"
                · rw [hm]
                · simp [hv, hm] at h
  have hm : (Adapter.Dbt.configOf e).getStr? "materialized" = some "view" := by
    unfold Adapter.Dbt.kindOf at h
    simp only [hr, Option.getD_some, ite_true] at h
    cases hv : (Adapter.Dbt.configOf e).getStr? "materialized" with
    | none => simp [hv] at h
    | some r =>
      simp only [hv, Option.getD_some] at h
      by_cases hi : r = "view"
      · rw [hi]
      · exfalso
        repeat' split at h
        all_goals simp_all
  have hj : setting e "materialized" = some (.str "view") := by
    rw [setting_config]
    unfold Json.getStr? at hm
    cases hv : (Adapter.Dbt.configOf e).get? "materialized" with
    | none => rw [hv] at hm; cases hm
    | some v => rw [hv] at hm; cases v <;> simp_all [Json.str?, Json.isNull, Option.filter]
  refine ⟨?_, hm⟩
  unfold kindOf
  simp only [hr, hj]

/-- 意味: 受け付けたビューのモデルで、比べる 2 つの読み取りについて仮定すること。`Accepted` と同じ。 -/
structure AcceptedView (ctx : Adapter.Dbt.Context) (inc fr : Option Json) (e : Json) (render : String → String) (s : Settings) : Prop where
  read : Settings.ofEntry e render = .ok s
  view : Adapter.Dbt.kindOf e = .view
  supported : (Adapter.Dbt.modelNode ctx inc fr e).unsupported = []
  renders : Renders ctx e render
  once : KeysOnce e

/-- 題名: `sql_header` と文 1 つのジョブは、最後の文が行末までの注釈で終わっていても、Flowtract のスクリプトと dbt のスクリプトとで同じである

変数:
* `header` — `sql_header`。空白だけのものは、dbt だけが置く
* `w` — Flowtract の書いた文
* `c` — それと同じ、dbt の形の文 -/
theorem single_script {header : Option String} {w c : String} (hh : EndedHeader header) (hw : Unopened w) (hb : blankText w = false) (hc : Unopened c) (h : SameText w c) :
    SameScript (scriptText ((written? header).toList ++ [w])) (script (header.toList.map .raw ++ [.statement c])) := by
  have last : statements true (core (sentText w)) = statements true (core (c ++ ";\n")) := ((sent_same hw).2.trans h.script).trans (last_ended hc).symm
  cases header with
  | none =>
    have e1 : scriptText ((written? none).toList ++ [w]) = sentText w := by simp [written?, scriptText, hb, String.join]
    have e2 : script ((none : Option String).toList.map .raw ++ [.statement c]) = c ++ ";\n" := by simp [script, String.join]
    rw [e1, e2]; exact last
  | some t =>
    have e2 : script ((some t).toList.map .raw ++ [.statement c]) = (t ++ "\n") ++ (c ++ ";\n") := by simp [script, String.join]
    rw [e2]
    cases ht : blankText t with
    | true =>
      have e1 : scriptText ((written? (some t)).toList ++ [w]) = sentText w := by simp [written?, Option.filter, ht, scriptText, hb, String.join]
      rw [e1]
      unfold SameScript
      rw [blank_core (g := t ++ "\n")]
      · exact last
      · intro x hx
        rw [String.toList_append] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact blank_lex (List.all_eq_true.1 ht x hx)
        · have : x = '\n' := by simpa using hx
          subst this; decide
    | false =>
      have e1 : scriptText ((written? (some t)).toList ++ [w]) = sentText t ++ sentText w := by simp [written?, Option.filter, ht, scriptText, hb, String.join]
      have he : endsStatement t = true := (hh t rfl).resolve_left (by simp [ht])
      have ho := unopened_ends he
      rw [e1]
      unfold SameScript
      rw [script_append (sent_same ho).1, script_append (finished_line ho he), (sent_same ho).2, (core_line ho).2.1, last]

section
variable {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings}

theorem AcceptedView.parts (h : AcceptedView ctx inc fr e render s) :
    s.kind = .view ∧ SameOptions (Adapter.Dbt.optionsOf e) s.options ∧ (EndedHeader s.header ∧ Adapter.Dbt.sentHeader e = written? s.header) ∧
      Adapter.Dbt.hookSql ctx "pre-hook" e = hookTexts s.pre ∧ Adapter.Dbt.hookSql ctx "post-hook" e = hookTexts s.post ∧
      (∀ x ∈ hookTexts s.pre ++ hookTexts s.post, Unopened x ∧ blankText x = false) ∧ ∀ q, e.getStr? "compiled_code" = some q → Unopened q := by
  have P := Settings.parts h.read
  have hp := (supported_means h.supported).2.1
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  have p1 : Adapter.Dbt.hookProblems ctx "pre-hook" e = [] := by simp only [hp]
  have p2 : Adapter.Dbt.hookProblems ctx "post-hook" e = [] := by simp only [hp]
  have p3 : Adapter.Dbt.headerProblems "" e = [] := by simp only [hp]
  have p4 : Adapter.Dbt.docProblems e = [] := by simp only [hp]
  have p5 : Adapter.Dbt.labelProblems e = [] := by simp only [hp]
  have p6 : Adapter.Dbt.optionProblems e = [] := by simp only [hp]
  have hk : s.kind = .view := by have := P.kind; rw [(view_read h.view).1] at this; exact (Except.ok.inj this).symm
  have h1 := hooks_read p1 h.renders
  have h2 := hooks_read p2 h.renders
  obtain ⟨h3, h4⟩ := header_ended P.header p3
  have ho := P.options
  rw [hk] at ho
  refine ⟨hk, view_options_read h.view ho p4 p5 p6 h.once, ⟨h3, ?_⟩, by rw [P.pre]; exact h1, by rw [P.post]; exact h2, ?_, fun q hq => query_closed p3 hq⟩
  · unfold Adapter.Dbt.sentHeader
    rw [ite_eq_right (by rw [h.view]; decide)]; exact h4
  · intro x hx
    rw [P.pre, P.post] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [← h1] at hx; exact hooks_closed p1 x hx
    · rw [← h2] at hx; exact hooks_closed p2 x hx

/-- 題名: Flowtract がビューのモデルについて書く文は、`creating` の語を `table` にしたもので、引用符と注釈は閉じている

`OPTIONS` には、強制される契約の列を比べるための組も入る（`writtenOptions`）。

変数:
* `q` — コンパイルされたクエリ -/
theorem AcceptedView.written (h : AcceptedView ctx inc fr e render s) {q : String} (hq : Unopened q) :
    ∃ o, o = Adapter.optionsText (writtenOptions e q) ∧ SameText ((Adapter.Dbt.modelNode ctx inc fr e).wholeText q) (creating "table" o s.this q) ∧
      Unopened (creating "table" o s.this q) ∧ Unopened ((Adapter.Dbt.modelNode ctx inc fr e).wholeText q) ∧ blankText ((Adapter.Dbt.modelNode ctx inc fr e).wholeText q) = false := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hf, hp, -⟩ := supported_means h.supported
  have hv : (Adapter.Dbt.kindOf e == Dependency.NodeKind.view) = true := by rw [h.view]; rfl
  obtain ⟨ht, hne⟩ := this_read (Settings.parts h.read).this
  have hw := joined_closed hp
  have c1 : Whole ("create or replace table " ++ s.this) := by rw [← ht]; exact hw _ (by simp [Adapter.Dbt.joinedTexts, hv])
  have c4 : Whole (optionsBody (writtenOptions e q)) := options_closed (hw _ (by simp [Adapter.Dbt.joinedTexts, hv])) hq
  have hx : (Adapter.Dbt.modelNode ctx inc fr e).wholeText q = "create or replace table " ++ s.this ++ Adapter.optionsText (writtenOptions e q) ++ " as" ++ (" " ++ q) := by
    have hc : Adapter.Dbt.clausesOf e = "" := by unfold Adapter.Dbt.clausesOf; rw [hv]; rfl
    have hr : (Adapter.Dbt.modelNode ctx inc fr e).relation = s.this := ht
    have hne : (s.this == "") = false := beq_eq_false_iff_ne.2 hne
    unfold RawNode.wholeText RawNode.textWith RawNode.comparison
    rw [hr, hne]
    unfold Adapter.Dbt.modelNode
    rw [hf, h.view]
    simp only [reduceCtorEq, or_false, or_true, ite_true, ite_false, hc, Bool.false_eq_true, decide_false, String.append_empty]
    unfold writtenOptions
    simp [Adapter.contractColumns, Adapter.contractInner]
  have hA : Whole ("create or replace table " ++ s.this ++ Adapter.optionsText (writtenOptions e q)) := by
    rw [optionsText_body]
    split
    · simpa using c1
    · exact c1.next blank_space c4
  rw [hx]
  unfold creating
  rw [show "create or replace " ++ "table" ++ " " ++ s.this = "create or replace table " ++ s.this from rfl]
  generalize hH : "create or replace table " ++ s.this ++ Adapter.optionsText (writtenOptions e q) = A at hA
  have e1 : A ++ " as" ++ (" " ++ q) = A ++ (" " ++ ("as " ++ q)) := by apply String.ext; simp
  have e2 : A ++ "\nas " ++ q = A ++ ("\n" ++ ("as " ++ q)) := by apply String.ext; simp
  have hq' : Unopened (A ++ ("\n" ++ ("as " ++ q))) := by
    have h1 : Whole (A ++ ("\n" ++ "as")) := hA.next blank_line (by unfold Whole; decide)
    have h2 : lex (A ++ ("\n" ++ ("as " ++ q))).toList = lex (A ++ ("\n" ++ "as")).toList ++ (" ".toList.map (fun c => ⟨.blank, [c]⟩) ++ lex q.toList) := by
      rw [← lex_apart h1 blank_space]; refine congrArg _ ?_; simp
    have h3 := h1.unopened
    unfold Unopened at *
    rw [h2]
    unfold GoogleSql.Lex.isOpen at *
    simp only [List.any_append, h3, hq, Bool.or_false, Bool.false_or]; rfl
  have hs : SameText (A ++ (" " ++ ("as " ++ q))) (A ++ ("\n" ++ ("as " ++ q))) := core_blank hA blank_space blank_line
  rw [e1, e2]
  refine ⟨hs, hq', ?_, ?_⟩
  · have key : ∀ g : String, Blank g.toList → Unopened (A ++ (g ++ ("as " ++ q))) := by
      intro g hg
      have h1 : Whole (A ++ (g ++ "as")) := hA.next hg (by unfold Whole; decide)
      have h2 : lex (A ++ (g ++ ("as " ++ q))).toList = lex (A ++ (g ++ "as")).toList ++ (" ".toList.map (fun c => ⟨.blank, [c]⟩) ++ lex q.toList) := by
        rw [← lex_apart h1 blank_space]; refine congrArg _ ?_; simp
      have h3 := h1.unopened
      unfold Unopened at *
      rw [h2]
      unfold GoogleSql.Lex.isOpen at *
      simp only [List.any_append, h3, hq, Bool.or_false, Bool.false_or]; rfl
    exact key " " blank_space
  · rw [← hH]; unfold blankText; simp only [String.append_assoc]; rw [String.toList_append]; rfl

/-- 意味: ビューを作る実行で、dbt の送るスクリプト。前のフック、作る文のジョブ、後のフックの順。`c` は、作る文。 -/
def viewedScripts (s : Settings) (c : String) : List String :=
  (hookTexts s.pre).map (script [.raw ·]) ++ [script (headed s ++ [.statement c])] ++ (hookTexts s.post).map (script [.raw ·])

/-- **A view.** The first part is about the jobs Flowtract writes, the second about what dbt does; `creating` is the same function in both, and what differs in its arguments is all that differs.

題名: 受け付けたビューのモデルで、Flowtract が書くスクリプトは、作成でも全件更新でも、フックも含めて、dbt の送るものと、作る文の語 `table` と `view`、`OPTIONS`、権限、API での削除のほかは同じである

Flowtract の `create or replace table` は、クエリの列を解析するための形で、送られるものを表さない。形式モデルは、このノードを、読むたびに計算されるビューとして扱い、作られたテーブルとしては扱わない（`Translate.queryStage`）。`OPTIONS` は、設定の名前と値が同じで、並ぶ順だけが違ってよい（`SameOptions`）。Flowtract は、ほかに、契約の列を比べるための組を書く（`writtenOptions`）。

述べていないこと: 解析器が、2 つの文の中のクエリを同じに解決すること。`ViewStands` の成り立たない倉庫（dbt は、前のフックの後で止まる。`view_ends_iff`）。権限の文。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `path` — 作成か全件更新
* `w` — 倉庫。同じ名前の下に何も無いか、ビューがあるか、全件更新を求めているもの
* `q` — コンパイルされたクエリ -/
theorem node_viewed (h : AcceptedView ctx inc fr e render s) {q : String} (hq : e.getStr? "compiled_code" = some q) {t : Adapter.Destination} {path : Adapter.RunPath} (hpath : path ≠ .incremental)
    {w : World} (hw : ViewStands s w) :
    (∃ jobs, (Adapter.Dbt.modelNode ctx inc fr e).jobs t path = some jobs ∧ SameJobs jobs (viewedScripts s (creating "table" (Adapter.optionsText (writtenOptions e q)) s.this q))) ∧
      (view s w q).acts = hookJobs s.pre ++ (if w.stands != .absent && w.stands != .view then [.drop s.this] else []) ++ [.job (headed s ++ [.statement (creating "view" (optionsClause s.options) s.this q)])] ++
        (grants s w "view" (w.stands == .view)).acts ++ hookJobs s.post ++ (docs s).acts ∧
      SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  obtain ⟨hk, ho, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := h.parts
  obtain ⟨hf, -⟩ := supported_means h.supported
  obtain ⟨_, rfl, w1, w2, w3, w4⟩ := h.written (h6 q hq)
  have hm := (view_read h.view).2
  have hb : Adapter.Dbt.microbatch e = false := by unfold Adapter.Dbt.microbatch; rw [h.view]; simp
  refine ⟨⟨scripts ((hookTexts s.pre).map ([·]) ++ [(written? s.header).toList ++ [(Adapter.Dbt.modelNode ctx inc fr e).wholeText q]] ++ (hookTexts s.post).map ([·])), ?_, ?_⟩, ?_, ho⟩
  · rw [← h3, ← h4]
    refine jobs_filled (w := (Adapter.Dbt.modelNode ctx inc fr e).wholeText q) (job := Adapter.Dbt.creationJob e (written? s.header) (some q)) ?_ ?_ ?_
    · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
      rw [hf, h.view]
      simp only [show Adapter.supportedNodeKind .view = true from rfl, ite_true]
      unfold Adapter.Dbt.runsOf
      rw [h.view, h2, hq, Option.map_some, Adapter.Dbt.batchedQuery_other _ _ _ hb]
      cases path <;> rfl
    · have hn : (Adapter.Dbt.modelNode ctx inc fr e).incremental = none := by
        show (if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then _ else none) = none
        rw [hf, h.view]; rfl
      have hc : (Adapter.Dbt.modelNode ctx inc fr e).compiledSql = some q := by
        show (((e.getStr? "compiled_code").map (Adapter.Dbt.batchedQuery ctx e)).map (Adapter.Dbt.sentQuery (Adapter.Dbt.nodeKind inc fr e) e)) = some q
        rw [hq, hf, h.view]
        simp only [Option.map_some, Adapter.Dbt.batchedQuery, hb, Bool.false_eq_true, ite_false]; rfl
      unfold RawNode.mainJobs
      cases path <;> simp_all
    · unfold Adapter.Dbt.creationJob Adapter.Dbt.batchDeclarations
      rw [hm, hb]
      simp only [Bool.false_eq_true, ite_false, List.map_nil, List.nil_append, show ((some "view" : Option String) == some "incremental") = false by decide]
      rw [fill_before]
      · cases written? s.header <;> rfl
      · intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
  · have split : ∀ a b : List (List String), scripts (a ++ b) = scripts a ++ scripts b := fun a b => by unfold scripts; rw [List.map_append, List.filter_append]
    rw [split, split]
    refine same_jobs_append (same_jobs_append (hooks_scripts (fun x hx => (h5 x (by simp [hx])).1) fun x hx => (h5 x (by simp [hx])).2) ?_)
      (hooks_scripts (fun x hx => (h5 x (by simp [hx])).1) fun x hx => (h5 x (by simp [hx])).2)
    have e0 : ∀ l : List String, blankText (scriptText (l ++ [(Adapter.Dbt.modelNode ctx inc fr e).wholeText q])) = false := fun l => script_not_blank (by simp) w4
    unfold scripts
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, e0, Bool.not_false, ite_true]
    exact SameJobs.cons (single_script h1 w3 w4 w2 w1) (SameJobs.refl [])
  · have hc : (only (compared s q ++ [.job (headed s ++ [.statement (viewCreation s q)])])).acts = [Step.job (headed s ++ [.statement (creating "view" (optionsClause s.options) s.this q)])] := by
      rw [viewCreation_word]
      unfold compared Plan.acts only
      cases s.contract <;> simp [Step.acts]
    have hd : ∀ b x, (when_ b [.drop x]).acts = if b then [.drop x] else [] := by intro b x; unfold when_ only Plan.acts; cases b <;> rfl
    have hs : ∀ b x, (when_ b x).stops = none := fun _ _ => rfl
    have hr : ((w.stands != .absent && w.stands != .view) && !refreshes s w) = false := by rcases hw with h | h | h <;> simp [h]
    unfold view
    simp only [hr, Bool.false_eq_true, ite_false]
    rw [Plan.acts_append, Plan.acts_append, Plan.acts_append, Plan.acts_append, Plan.acts_append, hc]
    simp [Plan.stops_append, (inside_acts _).1, (inside_acts _).2, hd, hs, grants_goes_on, show ∀ l, (only l).stops = none from fun _ => rfl]

end

end Flowtract.Whole.Dbt
