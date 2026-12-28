import Flowtract.Translate
import Flowtract.GoogleSql.Tree.Limits

/-!
# Flowtract.Assess.Rests — what the result about a target that converts rests on

"Within the range" says that a table converts. What can then be proved for it can still rest on
something outside: on external contracts, on the premises Flowtract generates about the capacity of the
execution environment, on failures that the model permits although the SQL seems to avoid them, on the columns of a table that is
there before the run, on the default time zone, on a table at an earlier point in time, and on facts about single statements. All of these are taken
from the conversion of this very target (`Translate.Delivered`), so that they are what `translate` and `verify` state.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 関数の結果が、引数のほかに `r` に依りうること（`BuiltinFn.varies`）。 -/
def Fn.variesBy (r : Rest) : Fn → Bool
  | .builtin f => f.varies.contains r
  | _ => false

/-- 意味: ノードの、どの場合の文も含めた、問い合わせの一覧。 -/
def Stage.queries : Stage → List Rel
  | .result q _ | .view q _ | .cached q _ => [q]
  | .script s _ => s.map (·.2.rel)
  | .update u => u.every.map (·.2.rel)

/-- 意味: 結果が `r` に依りうる関数を呼ぶノード。 -/
def Stages.varying (es : Stages) (r : Rest) : List String := (es.filter fun x => x.2.queries.any (·.uses (Fn.variesBy r))).map (·.1)

end Flowtract.GoogleSql.Core

namespace Flowtract.Assess

open Flowtract.GoogleSql.Core (Callee SizeKind)
open Flowtract.GoogleSql.Tree (DataLimit)

/-- What can be proved for a target that converts rests on this.

意味: 変換された対象について、証明が何に頼ることになるか。
* `contracts` — 閉包のどこかのノードが呼ぶ、契約のある相手。上流だけが呼ぶものも入る。
* `documented` — そのうち、プロジェクトが契約を述べず、BigQuery の文書から取った性質だけを仮定するもの（`Translate.Searched.contract`）。
* `premises` — Flowtract が生成する、実行環境の容量についての前提の種類と、もとになったノード。
* `clock` — 現在の日付や時刻を使うノード。1 つでもあれば、実行の時点についての前提を Flowtract が生成する。
* `moment`、`session` — 値を定めきっていない関数の結果が、実行の時点（書式を指定した CAST が補う年と月）、実行する人（SESSION_USER）に依りうるノード。結果はほかのもの（`Core.Rest`）にも依りうる。それらには印を付けないので、
  印が無いことは、結果が引数だけで決まることを意味しない。
* `unprotected` — `IF` などの条件が、副問い合わせか外部の呼び出しを守らない式を持つノード。モデルは、その失敗を許す。
* `limits` — データによっては BigQuery の上限を超えて失敗する呼び出しの種類と、それを持つノード。
* `laterRead` — 対象が、パイプラインのテーブルを読む論理ビューかマテリアライズドビューで、テーブルができた後に読むことを前提とするか（`Translate.readingTexts`）。
* `states` — 実行の前の内容を持ち越すテーブル。在るなら期待する列を持つことが、目標の前提になる（`Translate.Delivered.states`）。
* `openInputs` — 絞り込みの要求を満たすと分からない形で、パイプラインの作らないテーブルを読むか変えるノード（`Tree.openInputNote`）。
* `statements` — 文について、それ以外に外で確かめることのあるノード（`Translate.Delivered.statementPremises`）。
* `zone` — 既定のタイムゾーンが UTC であることを前提とするか（`Tree.zonePremise`、`Tree.stampPremise`）。
* `datetime` — 文字列で書いた DATETIME が、オプション `default_time_zone` の影響を受けないことを前提とするか（`Tree.datetimePremise`）。`SET @@time_zone` の後でもありうる。
* `keys` — 行が宣言されたキーを守ることを、正常実行の証明が示さなければならないノード（`Translate.Delivered.keyed`）。
* `earlier` — 閉包のどこかで、テーブルを過去の時点の内容で読むか（`Translate.versionPremise`）。 -/
structure Rests where
  contracts : List Callee
  documented : List Callee
  premises : List (SizeKind × List String)
  clock : List String
  moment : List String
  session : List String
  unprotected : List String
  limits : List (DataLimit × List String)
  laterRead : Bool
  states : List String
  openInputs : List String
  statements : List String
  zone : Bool
  datetime : Bool
  keys : List String
  earlier : Bool
  /-- The outside premises of the translation of this target (`Delivered.readingPremises`), all of them, also those a mark stands for. -/
  stated : List String

/-- 意味: 変換の結果から取り出す。`cs` はプロジェクトの契約。 -/
def Rests.of (cs : List Translate.ContractDecl) (T : Translate.Delivered) : Rests :=
  { contracts := (T.nodes.flatMap (·.calls)).eraseDups
    documented := (T.nodes.flatMap (·.calls)).eraseDups.filter fun f => cs.any fun c => c.made && c.callee = f
    premises := T.premises
    clock := T.clockNodes
    moment := T.stages.varying .moment
    session := T.stages.varying .session
    unprotected := (T.nodes.filter fun n => n.source.unprotected (Translate.treeDecls [] cs)).map (·.name)
    limits := DataLimit.nodes (Translate.treeDecls [] cs) T.trees
    laterRead := Translate.readingTexts.any T.readingPremises.contains
    states := T.states.map (·.table)
    openInputs := ((T.statementPremises.filter fun p => GoogleSql.Tree.isOpenInput p.2).map (·.1)).eraseDups
    statements := ((T.statementPremises.filter fun p => !GoogleSql.Tree.isOpenInput p.2).map (·.1)).eraseDups
    zone := T.readingPremises.contains GoogleSql.Tree.zonePremise || T.readingPremises.contains GoogleSql.Tree.stampPremise
    datetime := T.readingPremises.contains GoogleSql.Tree.datetimePremise
    keys := T.keyed
    earlier := T.readingPremises.contains Translate.versionPremise
    stated := T.readingPremises }

/-- 意味: 人に示す形。ビューの前後の文だけのノードは、ビューの名前で挙げる（`Adapter.shownNames`）。マテリアライズドビューの作成と更新の計算も、ビューの名前で挙げる（`ownerOf`）。 -/
def Rests.shown (r : Rests) : Rests :=
  { r with
    premises := r.premises.map fun p => (p.1, Adapter.shownNames p.2)
    clock := Adapter.shownNames r.clock
    moment := Adapter.shownNames (r.moment.map GoogleSql.Core.ownerOf)
    session := Adapter.shownNames (r.session.map GoogleSql.Core.ownerOf)
    unprotected := Adapter.shownNames r.unprotected
    limits := r.limits.map fun p => (p.1, Adapter.shownNames (p.2.map GoogleSql.Core.ownerOf))
    keys := Adapter.shownNames r.keys
    openInputs := Adapter.shownNames r.openInputs
    statements := Adapter.shownNames r.statements }

theorem Rests.mem_contracts {cs : List Translate.ContractDecl} {T : Translate.Delivered} {f : Callee} :
    f ∈ (Rests.of cs T).contracts ↔ ∃ n ∈ T.nodes, f ∈ n.calls := by
  simp [Rests.of, List.mem_eraseDups, List.mem_flatMap]

/-- One thing the result about a target rests on. Closed: no constructor carries a text.

意味: 「範囲内」の対象に付ける印。外部契約に頼ること、BigQuery の文書から取った性質に頼ること、Flowtract が生成する前提の種類、条件に守られない式があること、データによる上限のある呼び出し、テーブルを読む論理ビューか
マテリアライズドビューであること、実行の前からあるテーブルの列、既定のタイムゾーン、文字列で書いた DATETIME、文について外で確かめること、行が宣言されたキーを守ることの証明が要ること、テーブルを過去の時点の内容で読むこと。 -/
inductive Mark where
  | contract
  | documented
  | size (k : SizeKind)
  | clock
  | moment
  | session
  | unprotected
  | limit (k : DataLimit)
  | laterRead
  | state
  | zone
  | datetime
  | openInput
  | statements
  | keys
  | earlier
  deriving DecidableEq

namespace Mark

def all : List Mark := [.contract, .documented, .size .count, .size .rowNumber, .size .length, .clock, .moment, .session, .unprotected, .limit .jsonText, .limit .jsonValue, .limit .pattern, .laterRead, .state, .zone, .datetime, .openInput, .statements, .keys, .earlier]

theorem mem_all (m : Mark) : m ∈ all := by
  cases m with
  | size k => cases k <;> decide
  | limit k => cases k <;> decide
  | _ => decide

/-- 意味: 印の名前。 -/
def name : Mark → String
  | .contract => "rests on an external contract"
  | .documented => "rests on properties taken from the BigQuery documentation"
  | .size .count => "premise added by Flowtract: COUNT within INT64"
  | .size .rowNumber => "premise added by Flowtract: ROW_NUMBER within INT64"
  | .size .length => "premise added by Flowtract: length of a string or an array within INT64"
  | .clock => "premise added by Flowtract: the current time is from 2000-01-01 on and before 2100-01-01 (UTC)"
  | .moment => "a cast with FORMAT may take the year or the month from the moment of the run"
  | .session => "a result depends on who runs the statement (SESSION_USER)"
  | .unprotected => "a condition that does not protect a subquery or an external call"
  | .limit .jsonText => "fails for some data: a JSON in a STRING nested more than 1,000 deep"
  | .limit .jsonValue => "fails for some data: a JSON value nested more than 500 deep"
  | .limit .pattern => "fails for some data: a very long LIKE pattern"
  | .laterRead => "a logical or materialized view that is read after its tables were built"
  | .earlier => "a table read at an earlier point in time"
  | .state => "a table that is there before the run has the columns its SQL makes"
  | .zone => "the default time zone is UTC"
  | .datetime => "a DATETIME written as text does not follow the option default_time_zone"
  | .keys => "the rows have to satisfy the declared keys"
  | .openInput => "no input table demands a partition filter that is not recognised in the SQL"
  | .statements => "something to confirm outside about single statements"

/-- 意味: 印の説明。どの診断にも同じ文を使う。 -/
def text : Mark → String
  | .documented =>
    "A table calls VECTOR_SEARCH, itself or in a table upstream, and the project states no contract for it. What is proved then rests on two properties taken from the BigQuery documentation (reference page \"Search functions\"): a row of the result pairs a row of the query table with a row of the base table, and a row of the query table gets at most top_k rows. The page does not say that a call succeeds, so normal execution cannot be proved: before flowtract verify can establish the verification of such a table, the project has to state an external contract for VECTOR_SEARCH that says when the call does not fail."
  | .contract =>
    "What is proved for the table holds only as far as the external processing it calls, itself or in a table upstream, behaves as the contract in the Lean project says. That it does is confirmed outside Flowtract."
  | .size k => Translate.sizeStatement k ++ " Flowtract adds this premise by itself, and shows it in the goals and the report."
  | .clock => Translate.clockStatement ++ " Flowtract adds this premise about the moment of the run by itself, and shows it in the goals and the report. It says nothing about dates and times in the input data."
  | .moment =>
    "A cast of a text with FORMAT fills in the year, its upper digits or the month from the moment of the run where the text lacks them (CAST('03' AS DATE FORMAT 'DD')). The model permits a different value in every node and at a later reading, so nothing that needs the same value there can be proved. A format with a year of four digits and a month, for a text that begins with four digits, does not depend on the moment."
  | .session =>
    "SESSION_USER is the one who runs the statement. The model permits a different user in every node and at a later reading of a view, so nothing that needs the same user there can be proved. Of the things a result can rest on beside its arguments, only the moment of the run, the user and the default time zone are marked: a target without these marks can still call a function whose result rests on the rules of a named time zone, on a key or on the version of the engine."
  | .unprotected =>
    "A subquery or an external call inside IF, CASE, COALESCE, IFNULL, AND or OR is computed in the model whatever the condition says. Where it can fail, a proof of normal execution has to exclude that failure too, although the condition seems to avoid it."
  | .earlier =>
    "The SQL of the table, or of a table upstream, reads a table at an earlier point in time (FOR SYSTEM_TIME AS OF). In the model that version is an input table of its own. That the point in time lies inside the time travel window and that the table had the declared columns then is confirmed outside Flowtract."
  | .limit k => k.text
  | .laterRead =>
    "The table is a logical view over tables of the project, a logical view with statements in its closure that write another table before or after a view is made, or a materialized view. What is proved for it holds of a reading after one run built these tables, with the external input tables it reads itself unchanged since that run. Who reads it, when, and what an external function then answers may differ from the run. What it shows at other times is not part of the model. Of a materialized view that may answer with older rows it holds of the contents one answer rests on, which can be of different moments; that the rows are the latest is not verified."
  | .state =>
    "A table of the closure keeps its content between the runs (an incremental table, or an operation that makes its table with CREATE TABLE IF NOT EXISTS and writes it). If it is there before the run, the goals take as a premise that it has exactly the columns and types its own SQL makes. That the real table has them is confirmed outside Flowtract."
  | .zone =>
    "A statement of the closure uses, or may use, a TIMESTAMP or the current date or time without naming a time zone. The model computes in UTC there. That neither the project nor the organization sets another default time zone, and that the readers of a view that is the table have the same default, is confirmed outside Flowtract."
  | .datetime =>
    "A statement of the closure writes a DATETIME as text. The documentation of the option default_time_zone of a project or an organization names such queries as affected and does not say how; nor does it say that SET @@time_zone ends the effect. The model takes the DATETIME as it is written. That the option is not set where the statements run, and where a view that is the table is read, or that it does not change these values, is confirmed outside Flowtract."
  | .keys =>
    "A statement or an enforced contract declares a primary key or a foreign key. BigQuery does not check it, but may rely on it and then return other rows. Therefore the proof of normal execution has to show that the rows which the pipeline writes satisfy the key; where that follows from the input only, state the assumption on the input. It is no obstacle to the conversion."
  | .openInput =>
    "A statement of the closure reads or changes a table the pipeline does not make, at a place where Flowtract does not recognise a condition on its partitioning column. BigQuery refuses such a statement if the table demands one (require_partition_filter), and the declaration of the table cannot say whether it does. That it does not, or that the condition is there, is confirmed outside Flowtract. flowtract translate lists the tables of each node (outsidePremises)."
  | .statements =>
    "The conversion states something else about single statements that is confirmed outside Flowtract, for example that a GRANT it passes over succeeds, or that a table that is there before the run has no stricter limits than the statements creating it write. flowtract translate lists the sentences (outsidePremises, kind statementSuccess)."

end Mark

/-- 意味: 頼るものから、印を決める。 -/
def Rests.marks (r : Rests) : List Mark :=
  Mark.all.filter fun
    | .contract => r.contracts.any fun f => !r.documented.contains f
    | .documented => !r.documented.isEmpty
    | .size k => r.premises.any (·.1 == k)
    | .clock => !r.clock.isEmpty
    | .moment => !r.moment.isEmpty
    | .session => !r.session.isEmpty
    | .unprotected => !r.unprotected.isEmpty
    | .limit k => r.limits.any (·.1 == k)
    | .laterRead => r.laterRead
    | .earlier => r.earlier
    | .state => !r.states.isEmpty
    | .zone => r.zone
    | .datetime => r.datetime
    | .keys => !r.keys.isEmpty
    | .openInput => !r.openInputs.isEmpty
    | .statements => !r.statements.isEmpty

/-- 意味: 呼び出す相手のうち、プロジェクトが契約を述べているもの。 -/
def Rests.declared (r : Rests) : List Callee := r.contracts.filter fun f => !r.documented.contains f

/-- 意味: 契約のある相手には、プロジェクトの契約か、文書から取った性質かの、どちらかの印が付く。 -/
theorem Rests.contract_marked {r : Rests} {f : Callee} (h : f ∈ r.contracts) : if f ∈ r.documented then .documented ∈ r.marks else .contract ∈ r.marks := by
  split
  · rename_i hd
    exact List.mem_filter.2 ⟨Mark.mem_all _, by cases hc : r.documented with
      | nil => rw [hc] at hd; cases hd
      | cons => rfl⟩
  · rename_i hd
    exact List.mem_filter.2 ⟨Mark.mem_all _, List.any_eq_true.2 ⟨f, h, by simpa using hd⟩⟩

/-- 意味: 文書から取った性質だけを仮定する相手は、契約の一覧で、Flowtract が作ったものの相手である。 -/
theorem Rests.mem_documented {cs : List Translate.ContractDecl} {T : Translate.Delivered} {f : Callee} :
    f ∈ (Rests.of cs T).documented ↔ (∃ n ∈ T.nodes, f ∈ n.calls) ∧ ∃ c ∈ cs, c.made = true ∧ c.callee = f := by
  simp [Rests.of, List.mem_eraseDups, List.mem_flatMap]

theorem Rests.size_marked {r : Rests} {p : SizeKind × List String} (h : p ∈ r.premises) : .size p.1 ∈ r.marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, List.any_eq_true.2 ⟨p, h, by simp⟩⟩

theorem Rests.clock_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} (h : T.clockNodes ≠ []) :
    .clock ∈ (Rests.of cs T).marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, by simpa [Rests.of] using h⟩

/-- 題名: 実行の時点か実行する人に結果が依りうる関数を呼ぶノードがあれば、診断はその印を付ける

変数:
* `cs`、`T` — プロジェクトの契約と、変換の結果
* `x`、`q` — ノードと、その問い合わせの 1 つ -/
theorem Rests.varying_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : String × GoogleSql.Core.Stage} {q : GoogleSql.Core.Rel}
    (hx : x ∈ T.stages) (hq : q ∈ x.2.queries) :
    (q.uses (GoogleSql.Core.Fn.variesBy .moment) = true → .moment ∈ (Rests.of cs T).marks) ∧
      (q.uses (GoogleSql.Core.Fn.variesBy .session) = true → .session ∈ (Rests.of cs T).marks) := by
  have key : ∀ r, q.uses (GoogleSql.Core.Fn.variesBy r) = true → (!(T.stages.varying r).isEmpty) = true := fun r h => by
    have hm : x.1 ∈ T.stages.varying r := List.mem_map_of_mem (List.mem_filter.2 ⟨hx, List.any_eq_true.2 ⟨q, hq, h⟩⟩)
    cases hc : T.stages.varying r with
    | nil => rw [hc] at hm; cases hm
    | cons => rfl
  exact ⟨fun h => List.mem_filter.2 ⟨Mark.mem_all _, key _ h⟩, fun h => List.mem_filter.2 ⟨Mark.mem_all _, key _ h⟩⟩

theorem Rests.unprotected_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {n} (hn : n ∈ T.nodes)
    (h : n.source.unprotected (Translate.treeDecls [] cs) = true) : .unprotected ∈ (Rests.of cs T).marks := by
  have hm : n.name ∈ (Rests.of cs T).unprotected := List.mem_map_of_mem (List.mem_filter.2 ⟨hn, h⟩)
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  cases hc : (Rests.of cs T).unprotected with
  | nil => rw [hc] at hm; cases hm
  | cons => simp

theorem Rests.limit_marked {r : Rests} {p : DataLimit × List String} (h : p ∈ r.limits) : .limit p.1 ∈ r.marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, List.any_eq_true.2 ⟨p, h, by simp⟩⟩

theorem Rests.dataLimit_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {n} (hn : n ∈ T.nodes) {k : DataLimit}
    (h : k ∈ n.source.dataLimits (Translate.treeDecls [] cs)) : .limit k ∈ (Rests.of cs T).marks := by
  obtain ⟨ns, hm⟩ := GoogleSql.Tree.DataLimit.mem_nodes (es := T.trees) (List.mem_map.2 ⟨n, hn, rfl⟩) h
  exact Rests.limit_marked (r := Rests.of cs T) hm

theorem Rests.laterRead_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {p : String}
    (hp : p ∈ Translate.readingTexts) (h : p ∈ T.readingPremises) : .laterRead ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show Translate.readingTexts.any T.readingPremises.contains = true
  exact List.any_eq_true.2 ⟨p, hp, List.contains_iff_mem.2 h⟩

theorem Rests.keys_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} (h : T.keyed ≠ []) : .keys ∈ (Rests.of cs T).marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, by simpa [Rests.of] using h⟩

theorem Rests.earlier_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered}
    (h : Translate.versionPremise ∈ T.readingPremises) : .earlier ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show T.readingPremises.contains Translate.versionPremise = true
  exact List.contains_iff_mem.2 h

theorem Rests.zone_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered}
    (h : GoogleSql.Tree.zonePremise ∈ T.readingPremises ∨ GoogleSql.Tree.stampPremise ∈ T.readingPremises) : .zone ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show (T.readingPremises.contains GoogleSql.Tree.zonePremise || T.readingPremises.contains GoogleSql.Tree.stampPremise) = true
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using h

theorem Rests.datetime_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered}
    (h : GoogleSql.Tree.datetimePremise ∈ T.readingPremises) : .datetime ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show T.readingPremises.contains GoogleSql.Tree.datetimePremise = true
  exact List.contains_iff_mem.2 h

/-- The premises of a translation that a mark tells of. Only those that a mark tells of whenever they are stated (`Rests.premise_marked`).

意味: 印が述べる、変換の前提の文。 -/
def Mark.premises : Mark → List String
  | .laterRead => Translate.readingTexts
  | .zone => [GoogleSql.Tree.zonePremise, GoogleSql.Tree.stampPremise]
  | .datetime => [GoogleSql.Tree.datetimePremise]
  | .earlier => [Translate.versionPremise]
  | _ => []

theorem Rests.premise_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {p : String} {m : Mark}
    (hp : p ∈ m.premises) (h : p ∈ T.readingPremises) : m ∈ (Rests.of cs T).marks := by
  unfold Mark.premises at hp
  split at hp
  · exact Rests.laterRead_marked hp h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Rests.zone_marked (.inl h)
    · exact Rests.zone_marked (.inr h)
  · exact Rests.datetime_marked (List.mem_singleton.1 hp ▸ h)
  · exact Rests.earlier_marked (List.mem_singleton.1 hp ▸ h)
  · cases hp

theorem Rests.state_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : Schema.Table}
    (h : x ∈ T.states) : .state ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show (!(T.states.map (·.table)).isEmpty) = true
  have hm : x.table ∈ T.states.map (·.table) := List.mem_map.2 ⟨x, h, rfl⟩
  cases hc : T.states.map (·.table) with
  | nil => rw [hc] at hm; cases hm
  | cons => rfl

private theorem premises_nonempty {l : List (String × String)} {x : String × String} {p : String × String → Bool} (h : x ∈ l) (hp : p x = true) :
    (!((l.filter p).map (·.1)).eraseDups.isEmpty) = true := by
  have hm : x.1 ∈ ((l.filter p).map (·.1)).eraseDups := List.mem_eraseDups.2 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨h, hp⟩, rfl⟩)
  cases hc : ((l.filter p).map (·.1)).eraseDups with
  | nil => rw [hc] at hm; cases hm
  | cons => rfl

/-- 題名: 文について外で確かめることがあれば、診断はその印を付ける。入力テーブルが絞り込みを要求しないことには、別の印を付ける

変数:
* `cs`、`T` — プロジェクトの契約と、変換の結果
* `x` — ノードの名前と、確かめることを述べた文 -/
theorem Rests.statements_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : String × String}
    (h : x ∈ T.statementPremises) : (if GoogleSql.Tree.isOpenInput x.2 then .openInput else .statements) ∈ (Rests.of cs T).marks := by
  split
  · rename_i ho; exact List.mem_filter.2 ⟨Mark.mem_all _, premises_nonempty h ho⟩
  · rename_i ho; exact List.mem_filter.2 ⟨Mark.mem_all _, premises_nonempty (p := fun p => !GoogleSql.Tree.isOpenInput p.2) h (by simpa using ho)⟩

end Flowtract.Assess
