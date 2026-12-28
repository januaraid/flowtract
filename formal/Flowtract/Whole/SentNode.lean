import Flowtract.Whole.Sent
import Flowtract.Whole.SentJobs
import Flowtract.Whole.SentJoined

/-!
# Flowtract.Whole.SentNode — an entry of a Dataform artifact as a node of a run

`Cli.ofTable` says what the tool sends once it has looked. `Cli.node` makes of it a node of the run of the whole path (`Whole.Node`): the tool looks once, before the run, and sends what it then decided. `plain_node`: for a plain table this is the node the
whole-path theorem speaks about (`Dataform.node`), so that theorem rests on the same description of the tool as the comparison with the jobs Flowtract writes.
-/

namespace Flowtract.Whole.Cli

open Adapter (Json)

/-- 意味: ツールが、名前 `T` の下に見たもの。テーブルなら、その列の名前も見る。ツールの知らない種類のものもある。 -/
def Sight.found (s : Sight) (T : String) : Found := match s.object T with
  | .absent => .absent
  | .table => .table ((s.columns T).map (·.1))
  | .view => .view
  | .other => .unknown

/-- 意味: 1 つのジョブとして送る文字列を、順に並べたもの。データセットが無ければ、それを作る文と、残りの全体を入れたブロックの 2 つ（`Job.script`）。 -/
def Job.texts (j : Job) : List String := match j.dataset with
  | none => j.statements
  | some d => ["create schema if not exists " ++ d, "begin\n" ++ terminated (trimmed (joined j.statements)) ++ "\nend"]

/-- 意味: ジョブを順に送り、どれかが失敗すれば、そこで終わること。述べない場合は「なし」。 -/
def Answer.sending (speech : Speech) : Answer → Option Sending
  | .jobs js => some (js.foldr (fun j next => .job (speech.job j.texts) next) .done)
  | .uncovered _ => none

/-- 意味: `tables` の要素 `t` を、ツールが実行するノード。`missing` は、データセットがまだ無いこと、`suffix` は、途中のテーブルの名前のためにツールが作る文字列。`fades` は、期限によって消えることを、プロジェクトが宣言していること。述べない場合には、どのノードも当てはまらない。 -/
def IsNode (speech : Speech) (version : String) (t : Json) (T : String) (override missing : Bool) (suffix : String) (n : Node) : Prop :=
  n.name = T ∧ ∀ look : Whole.Look, (ofTable version t (Sight.found look.toSight T) ⟨look.asked, override⟩ missing suffix).sending speech = some (n.sends look)

/-- 題名: 通常のテーブルのノードは、ツールの送るものの記述（`Cli.ofTable`）から作ったノードと、文字列も並びも同じである

データセットが在り、文書の版が 3 つの数で、名前の部分が空でなく、逆引用符の中で書き換える文字を含まず、`materialized` が真でない場合を述べる（真なら、ツールは `create or replace materialized table` と書く）。

変数:
* `speech` — BigQuery が文字列をどう受け取るか
* `version` — 文書の版。例: `3.2.1`
* `t` — `tables` の要素
* `T` — 対象の名前
* `sql` — クエリ
* `override` — `--override-protected` を付けたこと。通常のテーブルでは、何も変わらない
* `suffix` — 途中のテーブルの名前のための文字列。通常のテーブルでは、使わない -/
theorem plain_node {version : String} {t : Json} {T sql : String} (h : Dataform.Plain t T sql) {v} (hv : numbers? version = some v) (hn : target? t = some ("`" ++ T ++ "`")) (hm : flag t "materialized" = false) (speech : Speech) (override : Bool) (suffix : String) :
    IsNode speech version t T override false suffix (Dataform.node speech T sql) := by
  refine ⟨rfl, fun look => ?_⟩
  have h1 : flag t "disabled" = false := by
    have := h.enabled
    unfold flag
    cases e : (t.get? "disabled").bind Json.bool? with
    | none => rfl
    | some b => cases b with
      | false => rfl
      | true => exact absurd e this
  have h2 : ¬ ((t.get? "jitCode").isSome ∨ ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) = some "ACTION_COMPILATION_MODE_JIT") := by
    rw [h.compiled.1]; simpa using h.compiled.2
  have h3 : text t "enumType" = "TABLE" := by unfold text; rw [h.enumType]; rfl
  have h4 : ∀ k, t.get? k = none → texts t k = [] := fun k e => by unfold texts; rw [e]; rfl
  have h5 : bigquery t = .obj [] := by unfold bigquery; rw [h.bare.2.2]; rfl
  have h6 : creating t "table" ("`" ++ T ++ "`") = Dataform.creating T sql := by
    unfold creating head options Dataform.creating
    have hq : text t "query" = sql := by unfold text; rw [h.query]; rfl
    rw [h5, hq, hm]
    simp only [text, texts, Json.getStr?, Json.get?, Json.fields]
    apply String.toList_injective
    simp [String.toList_append]
  unfold ofTable
  rw [h1, hn, hv]
  simp only [Bool.false_eq_true, ite_false, h2, h3, h4 _ h.bare.1, h4 _ h.bare.2.1, h6]
  have h7 : empty (Dataform.creating T sql) = false := by
    unfold empty
    rw [List.all_eq_false]
    exact ⟨'c', by unfold Dataform.creating; simp only [String.toList_append, List.append_assoc]; exact List.mem_append_left _ (by decide), by decide⟩
  have h8 : empty (Whole.dropping T) = false := by
    unfold empty
    rw [List.all_eq_false]
    exact ⟨'d', by unfold Whole.dropping; simp only [String.toList_append, List.append_assoc]; exact List.mem_append_left _ (by decide), by decide⟩
  have h9 : "drop view if exists " ++ ("`" ++ T ++ "`") = Whole.dropping T := by simp [Whole.dropping, ← String.append_assoc]
  unfold Sight.found
  cases e : look.object T <;>
    simp [dropping, job, h7, h8, h9, Answer.sending, Job.texts, Dataform.node, Dataform.texts, e, show ("TABLE" = "VIEW") = False by decide]

end Flowtract.Whole.Cli
