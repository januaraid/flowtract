import Flowtract.Whole.Lawful
import Flowtract.Verify.EndToEnd
import Flowtract.Verify.InputPremises

/-!
# Flowtract.Whole.Means — what the printed premises say of a run, and what the names of a requirement stand for

A verification prints sentences to confirm (`Verify.printedPremises`). `Setup.Means` says of a run what each of them says. It is a function of the kind of the premise and of what it carries, without a default case. Three rules, by which a reader can check it:

* nothing here speaks of a statement of the closure succeeding by itself, of a requirement, or of a goal. `Departure.failure` is a failure for a reason the model does not have; a run in which a statement divides by zero satisfies every premise and stops
* everything is about the run that happened: its record, its moments, its contents
* what a premise excludes is said by one table (`Excludes`), and `Setup.Means` supposes of every premise that nothing it excludes happened; a sentence without a kind excludes `Departure.told` of itself

**One exception to the rule that no part of Flowtract's model is named**: the premise about sizes (`PrintedPremise.environment`). What it speaks of is every number the engine may compute in any order the model permits, and this set of evaluations is a notion
of the model alone. The sentence is about capacity and is stated for the model's plan.

**Of which moments a premise speaks.** Only of those at which a statement of the run stood (`Course.stood`), and, where the target is a view, of the moment at which it is read after the run (`Setup.Stands`). A premise about another moment would be one that nobody reads in the
report; it would be supposed in silence.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Clock Err Table RunWorld Step)
open Translate (FullTables FullRow Delivered)
open Verify (Case PrintedPremise Input)

/-- 意味: 列 `c` が、名前・型・順序のとおり `cs` であること。 -/
def Columns.Are (c : Columns) (cs : List OutputColumn) : Prop := c.map (·.1) = cs.map (·.name) ∧ c.mapM (fun x => GoogleSql.Tree.sqlType x.2) = .ok (cs.map (·.type))

/-- 意味: 列 `c` が、期待する列 `es` と、順に、同じ型であること。名前の分かっている列では、名前も同じであること。 -/
def Columns.Meet (c : Columns) (es : List Pipeline.ExpectedColumn) : Prop := GoogleSql.Core.Each (fun x e => x.2.sql? = some e.type ∧ ∀ n, e.name = some n → x.1 = n) c es

/-- 意味: 報告の前提の文 `t` が、`d` が起きないことを述べること。`input` と `standing` は、文ではなく、表の形の前提が述べる（`Excludes`）。 -/
def Departure.Sentence (d : Departure) (t : String) : Prop :=
  match d with
  | .again _ => ∃ ps, t = Translate.evaluationsPremise ps
  | d => t ∈ sentences d
where
  sentences : Departure → List String
  | .others => [Adapter.noInterferencePremise]
  | .artifact => [Adapter.unmodifiedPremise, Adapter.compileStatePremise, Adapter.compileSamePremise, Adapter.fullRefreshPremise]
  | .statements => [Adapter.standardStatementsPremise, Adapter.ownMacrosPremise, Adapter.versionPremise]
  | .resent => [Adapter.retryPremise]
  | .scratch => [Adapter.emptyTablePremise]
  | .partly | .failure => [Adapter.completeRunPremise]
  | .invalid => [Translate.sqlValidityStatement]
  | .aged => [Adapter.expirationPremise, Adapter.undeclaredExpirationPremise]
  | .hidden => [Translate.rowsVisibleText]
  | .zone => [GoogleSql.Tree.zonePremise, GoogleSql.Tree.stampPremise]
  | .datetime => [GoogleSql.Tree.datetimePremise]
  | .keys => [GoogleSql.Tree.keyPremise]
  | .collated => [Translate.defaultCollationPremise]
  | .dropped => [Translate.droppedPremise]
  | .told text => [text]
  | .again _ | .input _ | .standing _ => []

/-- **What a printed premise excludes.** The one place where the sentences of the report and the departures meet.

意味: 報告の前提 `q` が、`d` が起きないことを述べること。1 つのノードについての文は、そのノードのことだけを外す。入力テーブルの前提は、行のほかに宣言が述べることを外し、行については `Setup.Kept` が述べる。実行の前から在るテーブルの前提も、同じである。 -/
def Excludes (q : PrintedPremise) (d : Departure) : Prop :=
  match q with
  | .premise (.noInterference _) => d.Sentence Adapter.noInterferencePremise
  | .premise .standardUpdate => d.Sentence Adapter.standardStatementsPremise
  | .premise (.existingSchema e) => d = .standing e.table
  | .premise (.inputSchema t) => d = .input t.table
  | .sqlValidity => d.Sentence Translate.sqlValidityStatement
  | .reading text _ => d.Sentence text ∧ ∀ k, d ≠ .again k
  | .statementSuccess node text => d.Sentence text ∧ ∀ k, d = .again k → k = node
  | .rowsVisible _ => d.Sentence Translate.rowsVisibleText
  | .contract .. | .environment .. | .clock _ | .inputsUnchanged _ => False

/-- **A name for one reading**, such as `raw.orders@mart.sales`: the content that the statement at a place of a node found in a table. For the reader of a view, `node` is empty.

意味: 読み取り 1 つの名前 `name` と、それが指すもの。ノード `node` の、`at_` の言う場所の文が、テーブル `table` に見つけた内容。`node` が「なし」なら、実行の後に対象のビューを読む者の読み取り。 -/
structure ReadingName where
  name : String
  table : String
  node : Option String
  at_ : Mark → Prop

/-- **One run, with everything the premises and the requirement speak about.**

意味: 1 回の実行と、その周りと、その後に対象を読むこと。

* `look`、`nodes`、`site`、`nature` — ツールが実行の前に見たもの、ツールが実行するノード、実行の周り、実行の中身
* `record` — 実行の記録
* `target` — 対象の名前
* `read`、`house` — 実行の後に対象を読む時刻と、そのときの倉庫（`Setup.Behind`）
* `tables` — 要件の文と、作成者の前提の中の、テーブルの名前の指す内容（`Setup.Names`）
* `speak` — 形式モデルの処理の名前ごとの、その時点を決める文。文のノードと、時刻。読む者なら、ノードは「なし」（`Setup.Timed`） -/
structure Setup (U : Type) where
  look : Look
  nodes : List Node
  site : Site
  nature : Nature U
  record : Record
  target : String
  read : Nat
  house : Store
  tables : FullTables U
  speak : String → Option String × Nat

namespace Setup
variable {U : Type} (S : Setup U)

/-- 意味: 前提 `q` が起きないと述べることが、どれも起きていないこと。 -/
def Without (q : PrintedPremise) : Prop := ∀ d : Departure, Excludes q d → ¬ S.nature.departs d

/-- 意味: 対象を読むのが、どのノードも終わった後であり、`house` が、そのときの倉庫であること。 -/
structure Behind : Prop where
  over : S.record.Over S.read
  holds : ∀ x, S.record.Holds S.site S.read x (S.house x)

/-- 意味: 対象が、パイプラインの作るビューであること。その問い合わせは、読む者が、読む時刻に評価する。 -/
def Viewed : Prop := ∃ n ∈ S.nodes, ∃ q, (n.sends S.look).Has (.view S.target q)

/-- **The statement of a node at a place, and the moment at which it stood.** A place that the run did not reach has no moment.

意味: ノード `k` の、`at_` の言う場所のどれかの文が、時刻 `u` に行われたこと。`k` が「なし」なら、対象のビューを、実行の後の時刻 `u` に読むこと。 -/
def StandsAt : Option String → (Mark → Prop) → Nat → Prop
  | some k, at_, u => ∃ c x i, S.record k = some c ∧ at_ x ∧ c.stood x i ∧ u = c.clock i
  | none, _, u => S.Viewed ∧ u = S.read

/-- 意味: 時刻 `u` に、ノード `k` のどれかの文が行われたこと。`k` が「なし」なら、対象のビューを、時刻 `u` に読むこと。前提と名前は、この時刻のことだけを述べる。 -/
def Stands (k : Option String) (u : Nat) : Prop := S.StandsAt k (fun _ => True) u

/-- 意味: ノード `k` の、時刻 `u` の文の、時計、値を定めきっていない関数の値、外部の処理の答え。`k` が「なし」なら、読む者のもの。 -/
def answers (k : Option String) (u : Nat) : GoogleSql.Core.World :=
  ⟨⟨S.nature.time u, S.nature.fns.mix (k.elim (S.nature.readerOwn u) (S.nature.own · u))⟩, k.elim (S.nature.readerExt u) (S.nature.ext · u)⟩

/-- 意味: モデルの名前が、その名前のノードの、どの文でも指しうること。文が 1 つのノードだけのパイプラインで使う。 -/
def wholly (k : String) : String × (Mark → Prop) := (k, fun _ => True)

/-- For a node of several statements each has a name of its own in the model (`T@1`, `T@2`, …), and `owner` gives the node. Which statement a name stands for is left open here: any that stood.

意味: モデルの名前が、その名前の文を持つノード `owner k` の、どの文でも指しうること。文が 1 つのノードだけなら、`wholly` と同じになる。 -/
def within (owner : String → String) (k : String) : String × (Mark → Prop) := (owner k, fun _ => True)

/-- **Which statement gives a name of the model its moment.** For every record there is such a choice.

意味: `speak` が、どの名前にも、この実行で行われた文を割り当てること。`places` は、モデルの名前ごとの、ノードと、その中の文の場所。その場所の文が行われたなら、その文を割り当てる。対象のビューの名前には、読む者を割り当てる。その場所の文が行われなければ、
行われた文のどれかでよく、何も行われなければ、何でもよい。 -/
structure Timed (places : String → String × (Mark → Prop)) : Prop where
  stands : ∀ k, S.Stands (S.speak k).1 (S.speak k).2 ∨ ∀ k' u, ¬ S.Stands k' u
  reader : S.Viewed → S.speak S.target = (none, S.read)
  node : ∀ k, (k = S.target → ¬ S.Viewed) → (∃ u, S.StandsAt (some (places k).1) (places k).2 u) → (S.speak k).1 = some (places k).1 ∧ S.StandsAt (some (places k).1) (places k).2 (S.speak k).2

/-- **The world of the run.** Every name of the model has the clock and the answers of its own statement.

意味: 形式モデルの処理の名前ごとの、時計、値を定めきっていない関数の値、外部の処理の答え。 -/
def world : RunWorld :=
  ⟨fun k => S.nature.time (S.speak k).2, S.nature.fns, fun s => (S.answers (S.speak s.node).1 (S.speak s.node).2).ext s, fun k => (S.speak k).1.elim (S.nature.readerOwn (S.speak k).2) (S.nature.own · (S.speak k).2)⟩

/-- 意味: 要件の文と、作成者の前提の中の、時点の名前の指すもの。`now` は、対象を作る文を始めた時点（ビューなら、読む者の文）、ほかは、名前ごとの文を始めた時点。 -/
@[reducible] def moment : RunMoment := ⟨S.nature.time (S.speak S.target).2, fun k => S.nature.time (S.speak k).2⟩

/-- 意味: 文か作成者の前提の中の名前 `name` が、`k` の、`at_` の言う場所の、この実行で行われた文のどれかが、テーブル `t` に見つけた内容を指すこと。そういう文が無ければ、何を指してもよい。 -/
def Named (name t : String) (at_ : Option String → (Mark → Prop) → Prop) : Prop :=
  (∃ k P u, at_ k P ∧ S.StandsAt k P u ∧ S.tables name = S.nature.full u t) ∨ ∀ k P u, at_ k P → ¬ S.StandsAt k P u

/-- 意味: 名前 `n` が、ノード `n` が自分のテーブルを変える前に見つけた内容を指すこと。テーブルが無ければ、何も指さない。1 つも文が行われなければ、何を指してもよい。 -/
def Before (n : String) : Prop := ∀ c x i, S.record n = some c → c.stood x i → match c.finds i (.table n) with
  | some none => S.tables n = none
  | some (some (.rows _ l)) => ∃ rows, S.tables n = some rows ∧ rows.map FullRow.stored = l.map GoogleSql.Tree.store
  | _ => True

/-- **What a table name in a requirement or an assumption stands for.** For every record there is such a choice, also for one that stopped or in which no node began, and it says nothing about rows, success or size.

意味: 要件の文と作成者の前提の中の名前の指すもの。

* 入力テーブル `ts` の名前だけなら、その実行の中の、ある文が見つけた内容。文によって内容が違えば、どれを指すこともできる
* 読み取りの名前 `rs` なら、その場所の文が見つけた内容
* 行を次の実行に持ち越すテーブル `ss` の名前なら、更新の前の内容
* 再帰の作業表の名前は、テーブルの名前ではないので、何も指さない -/
structure Names (ts : List Schema.Table) (rs : List ReadingName) (ss : List Schema.Table) : Prop where
  plain : ∀ t ∈ ts, S.Named t.table t.table fun _ _ => True
  readings : ∀ r ∈ rs, S.Named r.name r.table fun k P => k = r.node ∧ P = r.at_
  states : ∀ t ∈ ss, S.Before t.table
  work : S.tables GoogleSql.Core.workName = none

/-- 意味: 入力テーブル `t` が、この実行のどの文の時刻にも在り、その行が、宣言された列を持ち、宣言に合うこと。その時刻の内容は、1 つに決まっている。

まだ分けていないこと: 1 つの文を実行する間に行が変わるテーブル（ファイルの上の外部テーブルなど）。2 度以上参照されるなら、前提の文が、それを外す。1 度だけ参照されるなら、文は無いが、ここでは扱っていない。 -/
def Kept (t : Schema.Table) : Prop :=
  ∀ k u, S.Stands k u → ∃ rows, S.nature.full u t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t (S.nature.full u).kept

/-- 意味: 時点についての前提の述べる文が、時刻 `u` に行われたこと。`k` は、挙げたノードか、対象を作るノード。「なし」なら、対象のビューを読む者。 -/
def Timely (i : Input) (nodes : List String) (k : Option String) (u : Nat) : Prop := (∀ n, k = some n → n ∈ nodes ∨ n = i.translation.target) ∧ S.Stands k u

/-- 意味: `k'` の文が、`k` の文の後に来るものであること。同じノードか、`k'` が `k` を直接または間接に待つか、`k'` が実行の後に読む者である。 -/
def Upon (k k' : Option String) : Prop := k = k' ∨ k' = none ∨ ∃ a b, k = some a ∧ k' = some b ∧ Relation.TransGen (fun x y => ∃ n ∈ S.nodes, n.name = y ∧ x ∈ n.after) a b

/-- 意味: 前提 `q` が、起きないことのほかに、この実行について述べること。`all` は、プロジェクトの契約の定数。`i` は検証の入力、`c` は実行の場合で、対象の名前のほかは、大きさについての前提だけが使う（ファイルの初めに書いた、ただ 1 つの例外）。

* `reading` — 名前に在るものについての 2 つの文は、挙げたノードの名前に、実行の前に在ったものを述べる。ほかの文は、起きないことだけを述べる
* `existingSchema` — 実行の前にテーブルが在れば、その列は、期待する列のとおりで、行は、その型の値を持つ
* `inputSchema` — `Kept`
* `contract` — この実行で行われたどの文の時刻でも、外部の処理は、契約に従う。対象がビューなら、読む者の時刻でも
* `environment` — 測られるどの大きさも、INT64 に収まる
* `clock` — 挙げたノードと、対象を作るノードの文と、対象のビューを読む者の文は、2000 年から 2099 年までに始まる。そのうち、後のもの（`Upon`）は、時計でも、前には始まらない
* `inputsUnchanged` — 挙げたテーブルの内容は、どの文の時刻にも、1 つに決まっている -/
def States (i : Input) (all : List GoogleSql.Core.Contract) (c : Case) : PrintedPremise → Prop
  | .premise (.noInterference _) | .premise .standardUpdate | .sqlValidity | .statementSuccess _ _ | .rowsVisible _ => True
  | .reading text ns => (text = Adapter.plainObjectsPremise → ∀ n ∈ ns, S.site.start (.table n) ≠ some (some .other)) ∧
      (text = Adapter.viewOverViewPremise → ∀ n ∈ ns, ∀ x, S.site.start (.table n) = some (some x) → (∃ q, x = .view q) ∨ S.look.asked = true)
  | .premise (.existingSchema e) => ∀ cs l, S.site.start (.table e.table) = some (some (.rows cs l)) → cs.Meet e.columns ∧ ∀ r ∈ l, GoogleSql.Core.Row.Typed r (e.columns.map (·.type))
  | .premise (.inputSchema t) => S.Kept t
  | .contract _ reader x => ∀ y, (x.apart reader).of? all = some y → ∀ k u, S.Stands k u → (S.answers k u).Conforms [(x.apart reader).seen y]
  | .environment kind _ => ∀ E, S.world.Varies E → ∀ st, GoogleSql.Core.Closure.SizeFits E (i.model.at c).nodes (i.model.at c).target S.tables.kept st kind
  | .clock nodes => (∀ k u, S.Timely i nodes k u → (S.nature.time u).InService) ∧ ∀ k k' u u', S.Timely i nodes k u → S.Timely i nodes k' u' → S.Upon k k' → u ≤ u' → (S.nature.time u).now ≤ (S.nature.time u').now
  | .inputsUnchanged ts => ∀ n ∈ ts, ∀ k u, S.Stands k u → (S.nature.full u n).isSome = true

/-- **What a printed premise says of the run.**

意味: 報告が外部で確認するよう求める前提 `q` が、この実行について述べること。起きないと述べることが、どれも起きておらず（`Without`）、そのほかに述べること（`States`）が成り立つ。 -/
def Means (i : Input) (all : List GoogleSql.Core.Contract) (c : Case) (q : PrintedPremise) : Prop := S.Without q ∧ S.States i all c q

end Setup

end Flowtract.Whole
