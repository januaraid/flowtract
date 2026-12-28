import Flowtract.Whole.OneView
import Flowtract.Whole.SentNode
import Flowtract.Whole.SentScript

/-!
# Flowtract.Whole.SentSends — a table, a view, an incremental table and an operation of Dataform as nodes of a run

The whole-path theorem speaks of nodes (`Whole.Node`), and of a node only through what it sends (`Node.sends`). `Takes` says that a node sends what the source of the tool says (`Cli.ofTable`), at every state of the warehouse the tool can see. Here follows, per kind
of entry, which job that is:

* `view_node`, `view_among` — a logical view, with or without statements around it. `view_shown`: without them, `one_view` (`Whole/OneView.lean`) says what every run of it does
* `made_node`, `made_runs` — a table, or an incremental table that is made anew
* `updated_node`, `updated_runs` — an incremental table that is there and is updated
* `operation_node`, `operation_runs` — an operation

For the last three the job is one script. It stands beside the script that Flowtract wrote and asked about (`RawNode.jobs`): the two are `Twin`, with every text of the author named.

`Takes` says nothing of a run for which `ofTable` gives no answer: an update that compares the columns first (`onSchemaChange` FAIL, EXTEND, SYNCHRONIZE), an entry whose text a program makes. The creation of a table with such a setting is covered. For every entry there is a node with `Takes` (`takes_some`).

**What stays a hypothesis**, by kind:

* all: the dataset is there (else: `dataset_first`, `wrapped_ends`, `inside_same`); `Hearing`, what BigQuery takes a text to mean. The theorems speak of the acts of a text. What the analyzer may truly say of it (`Line.resolves`), which `Node.Written` and so `Lawful` need, is not treated here
* view: BigQuery takes the query behind `create or replace view` as the one behind `create or replace table`, which is what Flowtract asked about (`ViewHeard`). The job is cut into its texts (`Job.texts`): that the one script BigQuery gets does what its texts do in order is trusted
* made anew: `materialized` is not true (the reader refuses it); that nothing is dropped first, where the script is compared with that of Flowtract; the statement of the tool is closed (`hm`)
* updated: the artifact is of a version after 1.4.8, or its two lists of statements around the query are equal (`hv`; the reader refuses the rest); the statements of the tool are closed; the name of the staging table, where one is made (`staging_name`)
* scripts: BigQuery takes `Twin` texts alike (`HeardAlike`)

**Not connected**: an update that compares the columns first (`compared_jobs`), and what the run of a script means for the goals; the last is `Whole/Chain.lean`.
-/

namespace Flowtract.Whole

/-- 意味: BigQuery が、ジョブの中で、`before` の後に送る文字列をどう受け取るか。 -/
abbrev Hearing := (before : List String) → (text : String) → Line

/-- 意味: 文字列の並びを、順に、1 つのジョブとして送るもの。 -/
def Hearing.lines (h : Hearing) : List String → List String → List Line
  | _, [] => []
  | before, t :: ts => h before t :: h.lines (before ++ [t]) ts

def Speech.hearing (speech : Speech) : Hearing := fun before text => ⟨text, speech.acts before text, speech.resolves before text⟩

theorem Speech.lines_eq (speech : Speech) : ∀ before ts, speech.hearing.lines before ts = speech.after before ts
  | _, [] => rfl
  | before, _ :: ts => congrArg (_ :: ·) (speech.lines_eq (before ++ [_]) ts)

end Flowtract.Whole

namespace Flowtract.Whole.Cli

open Adapter (Json DataformUpdate RawNode blankText scriptText)
open Adapter.Dataform (tableNode kindOf sent)
open GoogleSql.Tree (Stmt)

/-- 意味: 答えのジョブを、順に送ること。`cut` は、ジョブを、BigQuery の受け取る文字列に分けたもの。述べない場合は「なし」。 -/
def Answer.taken (h : Hearing) (cut : Job → List String) : Answer → Option Sending
  | .jobs js => some (js.foldr (fun j next => .job (h.lines [] (cut j)) next) .done)
  | .uncovered _ => none

/-- 意味: ノード `n` の送るものが、見たものごとに、答え `a` であること。答えが述べない場合（`Answer.uncovered`）については、何も言わない。 -/
def Follows (hear : Whole.Look → Hearing) (cut : Job → List String) (a : Whole.Look → Answer) (n : Node) : Prop := ∀ look s, (a look).taken (hear look) cut = some s → n.sends look = s

/-- **The node sends what the tool sends.** `hear` depends on what was seen, because the same text can stand at different places in different runs.

意味: ノード `n` が、`tables` の要素 `t` を、ツールの述べ方（`ofTable`）のとおりに送るものであること。`ofTable` の述べない実行については、何も言わない。`cut` は、ジョブを 1 つのスクリプトとして見る（`whole`）か、文ごとに見る（`Job.texts`）か。 -/
def Takes (hear : Whole.Look → Hearing) (cut : Job → List String) (version : String) (t : Json) (T : String) (override missing : Bool) (suffix : String) (n : Node) : Prop :=
  n.name = T ∧ Follows hear cut (fun look => ofTable version t (Sight.found look.toSight T) ⟨look.asked, override⟩ missing suffix) n

/-- 意味: ノード `n` が、`operations` の要素 `a` を、ツールの述べ方（`ofOperation`）のとおりに送るものであること。 -/
def TakesOperation (hear : Whole.Look → Hearing) (cut : Job → List String) (a : Json) (T : String) (missing : Bool) (n : Node) : Prop :=
  n.name = T ∧ Follows hear cut (fun _ => ofOperation a missing) n

/-- 題名: どの答えについても、そのとおりに送るノードがある

`Takes` と `TakesOperation` は、どの要素についても、満たすノードのある仮定である。

変数:
* `hear` — BigQuery が文字列をどう受け取るか
* `cut` — ジョブの分け方
* `a` — 見たものごとの、ツールの送るもの
* `T` — ノードの名前 -/
theorem takes_some (hear : Whole.Look → Hearing) (cut : Job → List String) (a : Whole.Look → Answer) (T : String) : ∃ n : Node, n.name = T ∧ Follows hear cut a n :=
  ⟨⟨T, [], false, fun look => ((a look).taken (hear look) cut).getD .done⟩, rfl, fun look s h => by dsimp only; rw [h]; rfl⟩

/-- 意味: ジョブの文字列の全体を、1 つのスクリプトとして見ること。 -/
def whole (j : Job) : List String := [j.script]

/-- The node of `plain_node` is one of these; `IsNode` asks beside it that the source answers for every run. -/
theorem takes_plain {speech : Speech} {version : String} {t : Json} {T : String} {override missing : Bool} {suffix : String} {n : Node} :
    IsNode speech version t T override missing suffix n ↔
      Takes (fun _ => speech.hearing) Job.texts version t T override missing suffix n ∧ ∀ look : Whole.Look, ∃ js, ofTable version t (Sight.found look.toSight T) ⟨look.asked, override⟩ missing suffix = .jobs js := by
  have key : ∀ a : Answer, a.sending speech = a.taken speech.hearing Job.texts := fun a => by
    cases a with
    | jobs js => unfold Answer.sending Answer.taken Speech.job; simp only [Speech.lines_eq]
    | uncovered => rfl
  unfold IsNode Takes Follows
  simp only [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun look s h => Option.some.inj ((h2 look).symm.trans h)⟩, fun look => ?_⟩
    have h3 := h2 look
    cases e : ofTable version t (Sight.found look.toSight T) ⟨look.asked, override⟩ missing suffix with
    | jobs js => exact ⟨js, rfl⟩
    | uncovered => rw [e] at h3; cases h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun look => ?_⟩
    obtain ⟨js, e⟩ := h3 look
    have h4 := h2 look _ (by rw [e]; rfl)
    rw [e, h4]; rfl

/-! ## Texts that are not empty -/

/-- 意味: 文字列に、英字があること。 -/
def Lettered (s : String) : Prop := ∃ c ∈ s.toList, c.isAlpha = true

theorem Lettered.behind {a b : String} (h : Lettered a) : Lettered (a ++ b) := let ⟨c, h1, h2⟩ := h; ⟨c, by rw [String.toList_append]; exact List.mem_append_left _ h1, h2⟩

theorem Lettered.solid {s : String} (h : Lettered s) : empty s = false := by
  obtain ⟨c, h1, h2⟩ := h
  refine List.all_eq_false.2 ⟨c, h1, fun h3 => ?_⟩
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  have h2 : 65 ≤ c.toNat ∧ c.toNat ≤ 122 := by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [UInt32.le_iff_toNat_le, ge_iff_le] at a b <;> exact ⟨by have : c.val.toNat = c.toNat := rfl; simp at a b; omega, by have : c.val.toNat = c.toNat := rfl; simp at a b; omega⟩
  simp only [trims, List.contains_cons, List.contains_nil, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, or_false] at h3
  omega

/-- What the tool writes for a text with a letter has a letter. -/
theorem Respelt.lettered {l : List String} {a b : String} (h : Respelt l a b) (hb : Lettered b) : Lettered a := by
  obtain ⟨ps, h1, -, rfl, rfl⟩ := h
  have pairs : ∀ x ∈ spellings, x.2.toList.any Char.isAlpha = true → x.1.toList.any Char.isAlpha = true := by decide +kernel
  induction ps with
  | nil => exact hb
  | cons p ps ih =>
    obtain ⟨c, hc, h2⟩ := hb
    simp only [said, String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · refine Lettered.behind ?_
      cases p with
      | given s => exact ⟨c, hc, h2⟩
      | own x y =>
        rcases h1 _ (.head _) with e | e
        · cases e; exact ⟨c, hc, h2⟩
        · obtain ⟨d, h3, h4⟩ := List.any_eq_true.1 (pairs _ e (List.any_eq_true.2 ⟨c, hc, h2⟩)); exact ⟨d, h3, h4⟩
    · obtain ⟨d, h3, h4⟩ := ih (fun p hp => h1 p (.tail _ hp)) ⟨c, hc, h2⟩
      exact ⟨d, by rw [said, String.toList_append]; exact List.mem_append_right _ h3, h4⟩

theorem RespeltAll.lettered {ls : List (List String)} {as bs : List String} (h : RespeltAll ls as bs) (hb : ∃ b ∈ bs, Lettered b) : ∃ a ∈ as, Lettered a := by
  induction h with
  | nil => exact hb
  | cons h1 _ ih =>
    obtain ⟨b, hb, h2⟩ := hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, .head _, h1.lettered h2⟩
    · obtain ⟨a, h3, h4⟩ := ih ⟨b, hb, h2⟩; exact ⟨a, .tail _ h3, h4⟩

theorem statements_lettered (d : DataformUpdate) (t : Adapter.Destination) (q : String) : ∃ s ∈ d.statements t q, Lettered s := by
  unfold DataformUpdate.statements
  dsimp only
  split <;> refine ⟨_, by first | exact List.mem_singleton.2 rfl | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)), ?_⟩ <;>
    simp only [String.append_assoc] <;> refine Lettered.behind ?_ <;> first | exact ⟨'i', by decide, by decide⟩ | exact ⟨'m', by decide, by decide⟩ | exact ⟨'C', by decide, by decide⟩

theorem creating_lettered (t : Json) (kind name : String) : Lettered (creating t kind name) := by
  unfold creating head
  simp only [String.append_assoc]
  exact Lettered.behind ⟨'c', by decide, by decide⟩

theorem RespeltAll.refl : ∀ as : List String, RespeltAll (as.map fun a => [a]) as as
  | [] => .nil
  | a :: as => .cons (.given a) (.refl as)

theorem RespeltAll.append {ls ls' : List (List String)} {as as' bs bs' : List String} (h : RespeltAll ls as bs) (h' : RespeltAll ls' as' bs') : RespeltAll (ls ++ ls') (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

/-- Texts that the tool leaves out change nothing of what it joins. -/
theorem joined_filter (ss : List String) : joined (ss.filter (!empty ·)) = joined ss := by
  have key : ∀ s, empty s = true → trimmed s = "" := fun s h => by
    have h4 : s.toList.dropWhile trims = [] := by
      have := List.dropWhile_append_of_pos (p := trims) (l₁ := s.toList) (l₂ := []) (fun c hc => List.all_eq_true.1 h c hc)
      simpa using this
    simp [trimmed, h4]
  unfold joined
  congr 2
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases h : empty s with
    | true => simpa [h, key s h] using ih
    | false => simp only [List.filter_cons, h, Bool.not_false, ite_true, List.map_cons, ih]

/-- A job with a statement in it is one script. -/
theorem taken_script {h : Hearing} {before main after : List String} (hm : ∃ s ∈ main, empty s = false) :
    (Answer.jobs (job none before main after)).taken h whole = some (.job [h [] (joined (before ++ main ++ after))] .done) := by
  obtain ⟨s, hs, he⟩ := hm
  have hf : s ∈ (before ++ main ++ after).filter (!empty ·) := List.mem_filter.2 ⟨by simp [hs], by simp [he]⟩
  unfold job
  split
  · rename_i e; rw [e] at hf; cases hf
  · rw [← joined_filter (before ++ main ++ after)]; rfl

/-! ## A view -/

/-- 意味: テーブル `T` を、あれば消す文。 -/
def droppingTable (T : String) : String := "drop table if exists `" ++ T ++ "`"

/-- **The trust about the text of a view.** Flowtract asked the analyzer about a statement that makes a table from the query of the view (`RawNode.wholeText`). The tool sends `create or replace view`.

意味: ジョブの中で、文字列 `before` の後に、BigQuery が、テーブルを消す決まった形の文を、そのとおりに受け取り、ビュー `t` の問い合わせからテーブルを作り直す文を、問い合わせ `q` のものと受け取るなら、ツールの送る文を、同じ問い合わせのビューを作り直す文と受け取ること。 -/
structure ViewHeard (h : Hearing) (t : Json) (T : String) (before : List String) : Prop where
  drops : (h before (droppingTable T)).acts = some [.drop false T]
  same : ∀ q, (h before ((tableNode t).wholeText (text t "query"))).acts = some [.code (.tables [.create T .replace false q])] →
    ∀ mid ∈ [[], [droppingTable T]], ∃ q', Same q q' ∧ (h (before ++ mid) (creating t "view" ("`" ++ T ++ "`"))).acts = some [.view T q']

theorem Hearing.lines_append (h : Hearing) : ∀ before ts us, h.lines before (ts ++ us) = h.lines before ts ++ h.lines (before ++ ts) us
  | before, [], us => by simp [Hearing.lines]
  | before, t :: ts, us => by simp [Hearing.lines, Hearing.lines_append h (before ++ [t]) ts us]

theorem acts_append {ls ls' : List Line} {as bs : List Act} (h1 : actsOf ls = some as) (h2 : actsOf ls' = some bs) : actsOf (ls ++ ls') = some (as ++ bs) := by
  unfold actsOf at *
  obtain ⟨x, e1, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨y, e2, rfl⟩ := Option.map_eq_some_iff.1 h2
  simp [List.mapM_append, e1, e2]

/-- 意味: ノード `n` の送るものが、働き `as` のジョブ 1 つであること。 -/
def _root_.Flowtract.Whole.Node.Runs (look : Whole.Look) (n : Node) (as : List Act) : Prop := ∃ ls, n.sends look = .job ls .done ∧ actsOf ls = some as

/-- 意味: ビューを作り直す文の前に送るもの。名前の下にテーブルが見えれば、それを消す文。 -/
def clearing (look : Whole.Look) (T : String) : List String := if look.object T = .table then [droppingTable T] else []

/-- 題名: ビューのノードは、作者の前の文、名前の下に見えたテーブルを消す文、ビューを作り直す文、作者の後の文を、この順に、1 つのジョブで送る

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の、ビューの要素
* `T` — 対象の名前
* `hear` — BigQuery が文字列をどう受け取るか
* `override`、`suffix` — ビューでは、何も変わらない
* `n` — ノード
* `look` — ツールが実行の前に見たもの -/
theorem view_node {version : String} {t : Json} {v} {T : String} (h : Taken version t v ("`" ++ T ++ "`")) (hk : kindOf t = .view)
    {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear Job.texts version t T override false suffix n) (look : Whole.Look) :
    n.sends look = .job ((hear look).lines [] (sent (texts t "preOps") ++ (clearing look T ++ [creating t "view" ("`" ++ T ++ "`")]) ++ sent (texts t "postOps"))) .done := by
  have hm : madeAs t = "view" := by simp [madeAs, (kind_typed hk (en := "VIEW") (by simp)).1]
  have h1 := (creation_agrees h (Sight.found look.toSight T) ⟨look.asked, override⟩ false suffix (.inr (.inl hk)) (by rw [hk]; exact nofun)).1
  have b1 := (blank_alike h.values).2 "preOps" (by decide)
  have b2 := (blank_alike h.values).2 "postOps" (by decide)
  rw [hm, job_sent b1 b2] at h1
  have key : ∀ {l : List String}, (∀ s ∈ l, empty s = blankText s) → (sent l).filter (!empty ·) = sent l := fun {l} hl =>
    List.filter_eq_self.2 fun s hs => by obtain ⟨a, b⟩ := List.mem_filter.1 hs; rw [hl s a]; exact b
  have e3 := (creating_lettered t "view" ("`" ++ T ++ "`")).solid
  have e4 : empty (droppingTable T) = false := Lettered.solid (by unfold droppingTable; simp only [String.append_assoc]; exact Lettered.behind ⟨'d', by decide, by decide⟩)
  have e5 : dropping "view" ("`" ++ T ++ "`") (Sight.found look.toSight T) = clearing look T := by
    unfold Sight.found clearing
    cases look.object T <;> simp [dropping, droppingTable, ← String.append_assoc]
  have e6 : (clearing look T).filter (!empty ·) = clearing look T := by unfold clearing; split <;> simp [e4]
  refine hn.2 look _ ?_
  dsimp only
  rw [h1, e5]
  unfold job
  simp only [Bool.false_eq_true, ite_false, List.filter_append, key b1, key b2, e6, List.filter_cons, List.filter_nil, e3, Bool.not_false, ite_true]
  split
  · rename_i e; simp at e
  · rfl

/-- 題名: ビューのノードの働きは、作者の前の文の働き、Flowtract が解析器に尋ねたのと同じ問い合わせのビューを作り直す働き、作者の後の文の働きを、この順に並べたものである

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の、ビューの要素
* `T` — 対象の名前
* `hear` — BigQuery が文字列をどう受け取るか
* `n` — ノード
* `look` — ツールが実行の前に見たもの
* `q` — Flowtract の尋ねた文の問い合わせ
* `as`、`bs` — 作者の前の文と、後の文の働き -/
theorem view_among {version : String} {t : Json} {v} {T : String} (h : Taken version t v ("`" ++ T ++ "`")) (hk : kindOf t = .view)
    {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear Job.texts version t T override false suffix n) {look : Whole.Look}
    (hv : ViewHeard (hear look) t T (sent (texts t "preOps"))) {q : Stmt} (hq : ((hear look) (sent (texts t "preOps")) ((tableNode t).wholeText (text t "query"))).acts = some [.code (.tables [.create T .replace false q])])
    {as bs : List Act} (ha : actsOf ((hear look).lines [] (sent (texts t "preOps"))) = some as)
    (hb : actsOf ((hear look).lines (sent (texts t "preOps") ++ (clearing look T ++ [creating t "view" ("`" ++ T ++ "`")])) (sent (texts t "postOps"))) = some bs) :
    ∃ q', Same q q' ∧ n.Runs look (as ++ viewing (decide (look.object T = .table)) T q' ++ bs) := by
  obtain ⟨q', h2, h3⟩ := hv.same q hq (clearing look T) (by unfold clearing; split <;> simp)
  refine ⟨q', h2, _, view_node h hk hn look, ?_⟩
  rw [Hearing.lines_append, Hearing.lines_append]
  refine acts_append (acts_append ha ?_) hb
  rw [List.nil_append, Hearing.lines_append]
  unfold viewing clearing at *
  by_cases e : look.object T = .table
  · simp only [e, ite_true, decide_true] at h3 ⊢
    simp [Hearing.lines, actsOf, hv.drops, h3]
  · simp only [e, ite_false, decide_false] at h3 ⊢
    simp only [List.append_nil] at h3
    simp [Hearing.lines, actsOf, h3]

/-- 題名: 前後に文の無いビューのノードは、Flowtract が解析器に尋ねた問い合わせと同じ問い合わせのビューを作り直す

`one_view` の仮定 `Node.Viewing` を、ツールの述べ方から満たす。

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の、ビューの要素
* `T` — 対象の名前
* `hear` — BigQuery が文字列をどう受け取るか
* `n` — ノード
* `look` — ツールが実行の前に見たもの
* `q` — Flowtract の尋ねた文の問い合わせ -/
theorem view_shown {version : String} {t : Json} {v} {T : String} (h : Taken version t v ("`" ++ T ++ "`")) (hk : kindOf t = .view) (hbare : sent (texts t "preOps") = [] ∧ sent (texts t "postOps") = [])
    {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear Job.texts version t T override false suffix n) {look : Whole.Look}
    (hv : ViewHeard (hear look) t T []) {q : Stmt} (hq : ((hear look) [] ((tableNode t).wholeText (text t "query"))).acts = some [.code (.tables [.create T .replace false q])]) :
    ∃ q', Same q q' ∧ n.Viewing look q' := by
  obtain ⟨q', h1, ls, h2, h3⟩ := view_among h hk hn (look := look) (as := []) (bs := []) (by rw [hbare.1]; exact hv) (by rw [hbare.1]; exact hq) (by rw [hbare.1]; rfl) (by rw [hbare.2]; rfl)
  exact ⟨q', h1, ls, h2, by rw [hn.1]; simpa using h3⟩

/-! ## A script -/

/-- `ls` names, for each statement, the texts of the author in it, in their order. It is no choice of the reader: without it, a comma inside a literal of the author could count as a word of the tool, and `'a,b'` and `'a, b'` would be the same.

意味: ツールの送るスクリプト `a` が、Flowtract の書いたスクリプト `b` と、空白、注釈、空の文と、ツール自身の言葉の書き方（`Respelt`）のほかは同じであること。`ls` は、文ごとの、作者の書いたものの並びで、1 文字も違わない。 -/
def Twin (ls : List (List String)) (a b : String) : Prop := ∃ xs ys, SameScript (scriptText xs) a ∧ RespeltAll ls xs ys ∧ b = scriptText ys

/-- 意味: 作者の文の、それぞれが、丸ごと作者の書いたものであること。 -/
def own (ss : List String) : List (List String) := ss.map fun s => [s]

/-- 意味: テーブルを作り直すスクリプトの、文ごとの、作者の書いたもの。前の文、対象の名前と句とオプションとクエリ `q`、後の文。 -/
def madeAuthors (t : Json) (name q : String) : List (List String) :=
  own (sent (texts t "preOps")) ++ [[name, clauses t] ++ (Adapter.Dataform.writtenOptions t).flatMap (fun o => [o.1, o.2]) ++ [q]] ++ own (sent (texts t "postOps"))

/-- 意味: 既存のテーブルを更新するスクリプトの、文ごとの、作者の書いたものと、文の挙げる列 `columns`。`suffix` は、途中のテーブルの名前の終わり。 -/
def updatedAuthors (t : Json) (name suffix : String) (columns : List String) : List (List String) :=
  own (sent (texts t "incrementalPreOps")) ++ updateAuthors t name ("`staging_table_temp_" ++ suffix ++ "`") columns ++ own (sent (texts t "incrementalPostOps"))

/-- **The trust about two texts.** It is asked of the script at hand with the texts of its author named, and only of `Twin` ones; asked for every list `ls`, it would be false. `Act.Same` allows a query that differs in a way without effect only in the making of a table or view; for INSERT, MERGE and every other statement the two trees have to be equal.

意味: `a` が `b` と対になる（`Twin`）とき、BigQuery が、Flowtract の書いた `b` をある働きと受け取るなら、ツールの送る `a` も、同じ働きと受け取ること。 -/
def HeardAlike (h : Hearing) (ls : List (List String)) (a b : String) : Prop := Twin ls a b → ∀ as, (h [] b).acts = some as → ∃ as', GoogleSql.Core.Each Act.Same as as' ∧ (h [] a).acts = some as'

/-- A node that sends one script does what was heard of the script Flowtract asked about. -/
theorem runs_alike {n : Node} {look : Whole.Look} {h : Hearing} {ls : List (List String)} {a b : String} (hs : n.sends look = .job [h [] a] .done) (ht : Twin ls a b) (ha : HeardAlike h ls a b) {as : List Act} (hb : (h [] b).acts = some as) :
    ∃ as', GoogleSql.Core.Each Act.Same as as' ∧ n.Runs look as' := by
  obtain ⟨as', h1, h2⟩ := ha ht as hb
  exact ⟨as', h1, _, hs, by simp [actsOf, h2]⟩

/-- 意味: ツールの文 `s` が、引用符と注釈の閉じた、つなぎ方で変わらないものであること（`closed_text` の求めること）。 -/
def Firm (s : String) : Prop := Adapter.wholeText s = true ∧ Adapter.Dataform.oddBlank s = false ∧ Adapter.Dataform.oddEnds s = false

/-- 題名: テーブルか増分テーブルを作り直す実行では、ノードは、`preOps`、別の種類のものを消す文、作り直す文、`postOps` をつないだスクリプト 1 つを送り、消す文が無ければ、それは、Flowtract の書くジョブと対になる（`Twin`）

`updated?` が「なし」のときが、作り直す実行である。`run_of` が、それを、見たものと実行の指定で述べる。

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の要素
* `T`、`name` — 対象の名前と、文の中での名前
* `q` — クエリ
* `hear` — BigQuery が文字列をどう受け取るか
* `override` — `--override-protected` を付けたこと
* `suffix` — 途中のテーブルの名前のための文字列
* `n` — ノード
* `look` — ツールが実行の前に見たもの -/
theorem made_node {version : String} {t : Json} {v} {T name : String} (h : Taken version t v name) (ho : Adapter.Dataform.openTexts (Adapter.Dataform.runsOf t) = []) (hk : kindOf t = .table ∨ kindOf t = .incremental) (hmat : flag t "materialized" = false)
    {q : String} (hq : t.getStr? "query" = some q) {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear whole version t T override false suffix n) {look : Whole.Look}
    (hu : kindOf t = .incremental → updated? t ⟨look.asked, override⟩ (Sight.found look.toSight T) = none) (hm : Firm (creating t "table" name)) :
    let drop := dropping "table" name (Sight.found look.toSight T)
    let text := joined (sent (texts t "preOps") ++ (drop ++ [creating t "table" name]) ++ sent (texts t "postOps"))
    n.sends look = .job [hear look [] text] .done ∧
      ∃ written, (∀ columns, (tableNode t).jobs ((tableNode t).destination columns) .create = some [written] ∧ (tableNode t).jobs ((tableNode t).destination columns) .refresh = some [written]) ∧ (drop = [] → Twin (madeAuthors t name q) text written) := by
  dsimp only
  obtain ⟨-, h2, h3⟩ := creation_jobs h (Sight.found look.toSight T) ⟨look.asked, override⟩ false suffix hk hu hmat hq []
  have h4 := hn.2 look
  dsimp only at h4
  rw [h2] at h4
  have h5 := (creating_lettered t "table" name).solid
  simp only [Bool.false_eq_true, ite_false] at h4
  rw [taken_script ⟨_, List.mem_append_right _ (.head _), h5⟩] at h4
  refine ⟨h4 _ rfl, _, fun columns => (creation_jobs h (Sight.found look.toSight T) ⟨look.asked, override⟩ false suffix hk hu hmat hq columns).1, fun e => ?_⟩
  rw [e, List.nil_append]
  exact ⟨_, _, script_of h.values ho (.inl ⟨rfl, rfl⟩) (fun s hs => by cases List.mem_singleton.1 hs; exact hm), ((RespeltAll.refl _).append (.cons h3 .nil)).append (.refl _), rfl⟩

/-- 題名: 既存の増分テーブルを更新する実行では、ノードは、作者の前の文、更新の文、作者の後の文をつないだスクリプト 1 つを送り、それは、Flowtract の書くジョブと、途中のテーブルの名前のほかは対になる（`Twin`）。途中のテーブルを使わない更新では、名前の違いも無い

列を先に比べない更新（`onSchemaChange` が無いか `IGNORE`）を述べる。

変数:
* `version`、`v` — 文書の版と、その 3 つの数
* `t` — `tables` の、増分テーブルの要素
* `T`、`name` — 対象の名前と、文の中での名前
* `d` — 読み取った更新の宣言
* `q` — 更新のクエリ
* `hear` — BigQuery が文字列をどう受け取るか
* `override` — `--override-protected` を付けたこと
* `suffix` — 途中のテーブルの名前のためにツールが作る文字列
* `n` — ノード
* `look` — ツールが実行の前に見たもの
* `columns` — 既存のテーブルの列 -/
theorem updated_node {version : String} {t : Json} {v} {T name : String} (h : Taken version t v name) (ho : Adapter.Dataform.openTexts (Adapter.Dataform.runsOf t) = [])
    (hv : modern v = true ∨ sent (texts t "preOps") = sent (texts t "incrementalPreOps") ∧ sent (texts t "postOps") = sent (texts t "incrementalPostOps"))
    (hk : kindOf t = .incremental) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"]) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "")
    {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear whole version t T override false suffix n) {look : Whole.Look} {columns : List String}
    (hu : updated? t ⟨look.asked, override⟩ (Sight.found look.toSight T) = some columns) :
    let written := fun temp => scriptText (sent (texts t "incrementalPreOps") ++ d.statements { (tableNode t).destination columns with temp := temp } q ++ sent (texts t "incrementalPostOps"))
    ∃ main, changing t name suffix columns = some main ∧ n.sends look = .job [hear look [] (joined (sent (texts t "incrementalPreOps") ++ main ++ sent (texts t "incrementalPostOps")))] .done ∧
      ((∀ s ∈ main, Firm s) → Twin (updatedAuthors t name suffix columns) (joined (sent (texts t "incrementalPreOps") ++ main ++ sent (texts t "incrementalPostOps"))) (written ("`staging_table_temp_" ++ suffix ++ "`"))) ∧
      (tableNode t).jobs ((tableNode t).destination columns) .incremental = some [written ((tableNode t).destination columns).temp] ∧
      ((∀ by_, d.method ≠ .overwrite by_) → d.compared = false → ∀ a b, written a = written b) := by
  dsimp only
  obtain ⟨h1, main, hc, h2, h3⟩ := update_jobs h hv false suffix hk hu hs hd hq h0
  have h4 := hn.2 look
  dsimp only at h4
  rw [h2] at h4
  obtain ⟨s, h5, h6⟩ := h3.lettered (statements_lettered _ _ _)
  simp only [Bool.false_eq_true, ite_false] at h4
  rw [taken_script ⟨s, h5, h6.solid⟩] at h4
  refine ⟨main, hc, h4 _ rfl, fun hm => ⟨_, _, script_of h.values ho (.inr ⟨hk, rfl, rfl⟩) hm, ((RespeltAll.refl _).append h3).append (.refl _), rfl⟩, h1, fun h7 h8 a b => ?_⟩
  unfold DataformUpdate.statements
  rw [h8]
  cases e : d.method with
  | overwrite x => exact absurd e (h7 x)
  | insert | merge => rfl

/-! ## An operation -/

/-- 題名: 操作のノードは、空でない `queries` をつないだスクリプト 1 つを送り、それは、Flowtract の書くジョブと対になる（`Twin`）。空でないものが無ければ、何も送らない

変数:
* `a` — `operations` の要素。止められて（`disabled`）いないもの
* `T` — ノードの名前
* `hear` — BigQuery が文字列をどう受け取るか
* `n` — ノード
* `look` — ツールが実行の前に見たもの
* `dest`、`path` — Flowtract が文を書くときの、書き込み先と実行の種類。操作の文は、どれでも同じ -/
theorem operation_node {a : Json} (hd : flag a "disabled" = false) (h : (Adapter.Dataform.operationNode a).declaredUnsupported = []) {hear : Whole.Look → Hearing} {T : String} {n : Node} (hn : TakesOperation hear whole a T false n) (look : Whole.Look)
    (dest : Adapter.Destination) {path : Adapter.RunPath} (hp : path ≠ .incremental) :
    (sent (texts a "queries") = [] ∧ n.sends look = .done ∧ (Adapter.Dataform.operationNode a).jobs dest path = some []) ∨
      n.sends look = .job [hear look [] (joined (sent (texts a "queries")))] .done ∧ (Adapter.Dataform.operationNode a).jobs dest path = some [scriptText (sent (texts a "queries"))] ∧
        Twin (own (sent (texts a "queries"))) (joined (sent (texts a "queries"))) (scriptText (sent (texts a "queries"))) := by
  obtain ⟨h1, h2⟩ := operation_jobs hd h false dest hp
  have h3 := hn.2 look
  dsimp only at h3
  rw [h2] at h3
  by_cases e : sent (texts a "queries") = []
  · rw [ite_eq_left e] at h1 h3
    exact .inl ⟨e, h3 _ rfl, h1⟩
  · rw [ite_eq_right e] at h1 h3
    exact .inr ⟨h3 _ rfl, h1, _, _, operation_script h, .refl _, rfl⟩

/-! ## What each of the scripts does

The nodes above, with what was heard of the script of Flowtract. The words of BigQuery about the script of the tool enter only through `HeardAlike`, whose condition `Twin` is proved. -/

/-- 題名: 名前の下に別の種類のものの無い、作り直す実行では、ノードの働きは、Flowtract が尋ねたスクリプトの働きである

変数は `made_node` と同じ。`as` は、尋ねたスクリプトの働き。 -/
theorem made_runs {version : String} {t : Json} {v} {T name : String} (h : Taken version t v name) (ho : Adapter.Dataform.openTexts (Adapter.Dataform.runsOf t) = []) (hk : kindOf t = .table ∨ kindOf t = .incremental) (hmat : flag t "materialized" = false)
    {q : String} (hq : t.getStr? "query" = some q) {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear whole version t T override false suffix n) {look : Whole.Look}
    (hu : kindOf t = .incremental → updated? t ⟨look.asked, override⟩ (Sight.found look.toSight T) = none) (hm : Firm (creating t "table" name)) (hnone : dropping "table" name (Sight.found look.toSight T) = [])
    {written : String} (ha : ∀ a, HeardAlike (hear look) (madeAuthors t name q) a written) {columns : List String} (hw : (tableNode t).jobs ((tableNode t).destination columns) .create = some [written]) {as : List Act} (hb : (hear look [] written).acts = some as) :
    ∃ as', GoogleSql.Core.Each Act.Same as as' ∧ n.Runs look as' := by
  obtain ⟨h1, w, h2, h3⟩ := made_node h ho hk hmat hq hn hu hm
  cases ((h2 columns).1).symm.trans hw
  exact runs_alike h1 (h3 hnone) (ha _) hb

/-- 題名: 途中のテーブルを使わない更新では、ノードの働きは、Flowtract が尋ねたスクリプトの働きである

変数は `updated_node` と同じ。`as` は、尋ねたスクリプトの働き。途中のテーブルを使う更新では、尋ねたスクリプトは、その名前が違う（`staging_name`）。 -/
theorem updated_runs {version : String} {t : Json} {v} {T name : String} (h : Taken version t v name) (ho : Adapter.Dataform.openTexts (Adapter.Dataform.runsOf t) = [])
    (hv : modern v = true ∨ sent (texts t "preOps") = sent (texts t "incrementalPreOps") ∧ sent (texts t "postOps") = sent (texts t "incrementalPostOps"))
    (hk : kindOf t = .incremental) (hs : text t "onSchemaChange" ∈ ["", "IGNORE"]) {d : DataformUpdate} (hd : Adapter.Dataform.statementOf t = .dataform d) {q : String} (hq : t.getStr? "incrementalQuery" = some q) (h0 : q ≠ "")
    {hear : Whole.Look → Hearing} {override : Bool} {suffix : String} {n : Node} (hn : Takes hear whole version t T override false suffix n) {look : Whole.Look} {columns : List String}
    (hu : updated? t ⟨look.asked, override⟩ (Sight.found look.toSight T) = some columns) (hplain : (∀ by_, d.method ≠ .overwrite by_) ∧ d.compared = false)
    (hm : ∀ main, changing t name suffix columns = some main → ∀ s ∈ main, Firm s)
    {written : String} (ha : ∀ a, HeardAlike (hear look) (updatedAuthors t name suffix columns) a written) (hw : (tableNode t).jobs ((tableNode t).destination columns) .incremental = some [written]) {as : List Act} (hb : (hear look [] written).acts = some as) :
    ∃ as', GoogleSql.Core.Each Act.Same as as' ∧ n.Runs look as' := by
  obtain ⟨main, hc, h1, h2, h3, h4⟩ := updated_node h ho hv hk hs hd hq h0 hn hu
  have e := h3.symm.trans hw
  rw [h4 hplain.1 hplain.2 _ ("`staging_table_temp_" ++ suffix ++ "`")] at e
  cases e
  exact runs_alike h1 (h2 (hm _ hc)) (ha _) hb

/-- 題名: 操作のノードの働きは、Flowtract が尋ねたスクリプトの働きである

変数は `operation_node` と同じ。`as` は、尋ねたスクリプトの働き。 -/
theorem operation_runs {a : Json} (hd : flag a "disabled" = false) (h : (Adapter.Dataform.operationNode a).declaredUnsupported = []) {hear : Whole.Look → Hearing} {T : String} {n : Node} (hn : TakesOperation hear whole a T false n) {look : Whole.Look}
    {dest : Adapter.Destination} {written : String} (ha : ∀ a', HeardAlike (hear look) (own (sent (texts a "queries"))) a' written) (hw : (Adapter.Dataform.operationNode a).jobs dest .create = some [written]) {as : List Act} (hb : (hear look [] written).acts = some as) :
    ∃ as', GoogleSql.Core.Each Act.Same as as' ∧ n.Runs look as' := by
  rcases operation_node hd h hn look dest (path := .create) nofun with ⟨-, -, h1⟩ | ⟨h1, h2, h3⟩
  · cases h1.symm.trans hw
  · cases h2.symm.trans hw
    exact runs_alike h1 h3 (ha _) hb

end Flowtract.Whole.Cli
