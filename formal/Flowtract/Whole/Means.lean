import Flowtract.Whole.Lawful
import Flowtract.Verify.EndToEnd
import Flowtract.Verify.InputPremises

/-!
# Flowtract.Whole.Means — what the printed premises say of a run, and what the names of a requirement stand for

A verification prints sentences to confirm (`Verify.printedPremises`). `Setup.Means` says of a run what each of them says. It is a function of the kind of the premise and of what it carries, without a default case. Three rules, by which a reader can check it:

* nothing here speaks of a statement of the closure succeeding by itself, of a requirement, or of a goal. `Departure.failure` is a failure for a reason the model does not have; a run in which a statement divides by zero satisfies every premise and stops
* everything is about the run that happened: its record, its moments, its contents
* a sentence that excludes something names its departure (`Departure.sentences`); a sentence without a kind excludes `Departure.told` of itself

**One exception to the rule that no part of Flowtract's model is named**: the premise about sizes (`PrintedPremise.environment`). What it speaks of is every number the engine may compute in any order the model permits, and this set of evaluations is a notion
of the model alone. The sentence is about capacity and is stated for the model's plan.

What is still open is said at each definition: `Setup.world` and `Setup.Names` are complete for a run of one node.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Clock Err Table RunWorld Step)
open Translate (FullTables FullRow Delivered)
open Verify (Case PrintedPremise Input)

/-- 意味: `d` が起きないことを述べる、報告の前提の文。 -/
def Departure.sentences : Departure → List String
  | .others => [Adapter.noInterferencePremise]
  | .artifact => [Adapter.unmodifiedPremise, Adapter.compileStatePremise, Adapter.compileSamePremise, Adapter.fullRefreshPremise]
  | .statements => [Adapter.standardStatementsPremise, Adapter.ownMacrosPremise, Adapter.versionPremise]
  | .resent => [Adapter.retryPremise]
  | .scratch => [Adapter.emptyTablePremise]
  | .partly | .failure => [Adapter.completeRunPremise]
  | .invalid => [Translate.sqlValidityStatement]
  | .aged => [Adapter.expirationPremise, Adapter.undeclaredExpirationPremise]
  | .hidden => [Translate.rowsVisibleText]
  | .told text => [text]

/-- **One run, with everything the premises and the requirement speak about.**

意味: 1 回の実行と、その周り。

* `look`、`nodes`、`site`、`nature` — ツールが実行の前に見たもの、ツールが実行するノード、実行の周り、実行の中身
* `record` — 実行の記録
* `tables` — 要件の文と、作成者の前提の中の、テーブルの名前の指す内容（`Setup.Names`） -/
structure Setup (U : Type) where
  look : Look
  nodes : List Node
  site : Site
  nature : Nature U
  record : Record
  tables : FullTables U

namespace Setup
variable {U : Type} (S : Setup U)

/-- 意味: 文 `sentence` が起きないと述べることが、どれも起きていないこと。 -/
def Without (sentence : String) : Prop := ∀ d : Departure, sentence ∈ d.sentences → ¬ S.nature.departs d

/-- 意味: 時刻 `u` に、始まったノード `k` の文があること。 -/
def Stands (k : String) (u : Nat) : Prop := ∃ c i, S.record k = some c ∧ u = c.clock i

/-- 意味: ノード `k` の最初の文の時刻。始まっていないノードと、ノードでない名前については、0。 -/
def begun (k : String) : Nat := (S.record k).elim 0 (·.clock 0)

/-- **The world of the run, for the node `target`.** With one node this is the world of every statement. With several nodes each needs its own clock and answers; that is still to be written.

意味: 対象を作るノードの文の、時計、値を定めきっていない関数の値、外部の処理の答え。 -/
def world (target : String) : RunWorld :=
  ⟨fun _ => S.nature.time (S.begun target), S.nature.fns, S.nature.ext target (S.begun target), fun _ => S.nature.own target (S.begun target)⟩

/-- 意味: ノード `k` の、時刻 `u` の文の、時計、値を定めきっていない関数の値、外部の処理の答え。 -/
def answers (k : String) (u : Nat) : GoogleSql.Core.World := ⟨⟨S.nature.time u, S.nature.fns.mix (S.nature.own k u)⟩, S.nature.ext k u⟩

/-- 意味: 要件の文と、作成者の前提の中の、時点の名前の指すもの。対象を作る文を始めた時点。 -/
@[reducible] def moment (target : String) : RunMoment := .all (S.nature.time (S.begun target))

/-- **What a table name in a requirement or an assumption stands for.** For every record there is such a choice, also for one that stopped or in which no node began, and it says nothing about rows, success or size.

意味: 要件の文と作成者の前提の中の、入力テーブル `ts` の名前が、その実行の中の、ある文が見つけた内容を指すこと。文によって内容が違えば、どれを指すこともできる。どのノードも始まらなければ、何を指してもよい。再帰の作業表の名前は、テーブルの名前ではないので、
何も指さない。

まだ述べていないこと: 複数の文が読む入力の、読み取りごとの名前（`raw.orders@mart.sales` など）と、実行の前の状態のテーブルの名前。どちらも、ノードが 1 つで、状態を持たない実行には無い。 -/
def Names (ts : List Schema.Table) : Prop :=
  (∀ t ∈ ts, (∃ k u, S.Stands k u ∧ S.tables t.table = S.nature.full u t.table) ∨ ∀ k u, ¬ S.Stands k u) ∧ S.tables GoogleSql.Core.workName = none

/-- 意味: 入力テーブル `t` が、この実行のどの文の時刻にも在り、その行が、宣言された列を持ち、宣言に合うこと。その時刻の内容は、1 つに決まっている。

まだ分けていないこと: 1 つの文を実行する間に行が変わるテーブル（ファイルの上の外部テーブルなど）。2 度以上参照されるなら、前提の文が、それを外す。1 度だけ参照されるなら、文は無いが、ここでは扱っていない。 -/
def Kept (t : Schema.Table) : Prop :=
  ∀ k u, S.Stands k u → ∃ rows, S.nature.full u t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t (S.nature.full u).kept

/-- **What a printed premise says of the run.**

意味: 報告が外部で確認するよう求める前提 `q` が、この実行について述べること。`all` は、プロジェクトの契約の定数。`i` は検証の入力、`c` は実行の場合で、対象の名前のほかは、大きさについての前提だけが使う（ファイルの初めに書いた、ただ 1 つの例外）。

* 起きないことを述べる文 — それが起きていない（`Without`）
* `existingSchema` — 実行の前にテーブルが在れば、その行は、期待する列を持つ
* `inputSchema` — `Kept`
* `contract` — 始まったどのノードの、どの文の時刻でも、外部の処理は、契約に従う
* `environment` — 測られるどの大きさも、INT64 に収まる
* `clock` — 挙げたノードと、対象を作るノードの文は、2000 年から 2099 年までに始まる。順に始まることは、時計が後戻りしないことから従う
* `inputsUnchanged` — 挙げたテーブルの内容は、どの文の時刻にも、1 つに決まっている -/
def Means (i : Input) (all : List GoogleSql.Core.Contract) (c : Case) : PrintedPremise → Prop
  | .premise (.noInterference _) => S.Without Adapter.noInterferencePremise
  | .premise .standardUpdate => S.Without Adapter.standardStatementsPremise
  | .premise (.existingSchema e) => ∀ l, S.site.start (.table e.table) = some (some (.rows l)) → ∀ r ∈ l, GoogleSql.Core.Row.Typed r (e.columns.map (·.type))
  | .premise (.inputSchema t) => S.Kept t
  | .sqlValidity => S.Without Translate.sqlValidityStatement
  | .contract _ reader x => ∀ y, (x.apart reader).of? all = some y → ∀ k u, S.Stands k u → (S.answers k u).Conforms [(x.apart reader).seen y]
  | .environment kind _ => ∀ E, (S.world i.translation.target).Varies E → ∀ st, GoogleSql.Core.Closure.SizeFits E (i.model.at c).nodes (i.model.at c).target S.tables.kept st kind
  | .clock nodes => ∀ k u, k ∈ nodes ∨ k = i.translation.target → S.Stands k u → (S.nature.time u).InService
  | .reading text _ => S.Without text
  | .statementSuccess _ text => S.Without text
  | .inputsUnchanged ts => ∀ n ∈ ts, ∀ k u, S.Stands k u → (S.nature.full u n).isSome = true
  | .rowsVisible _ => S.Without Translate.rowsVisibleText

end Setup

end Flowtract.Whole
