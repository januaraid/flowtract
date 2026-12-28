import Flowtract.GoogleSql.Tree.Script.Origin
import Flowtract.Adapter.Settled
import Flowtract.GoogleSql.Tree.Script.Functions
import Flowtract.Translate.Noted
import Flowtract.Translate.CalledContracts

/-!
# Flowtract.Translate.Followed — what holds of the texts that a delivered translation was read from

Many theorems speak about a function that reads one script or one statement. This file takes them to the translation that the product delivers. `step_every_script`
is the one way there: whatever holds of the scripts that were read to the end holds of every script of every node; `step_every_text` and `step_every_statement`
say the same for the texts of the jobs and for their statements, `step_every_query` for the nodes that send nothing but their query.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope Served JobTexts Cut)

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: 渡された変換 `d` のもとになった、成果物のノードのどれについても `P` が成り立つこと。`P` には、記述子、契約の全体、ノードが渡される。 -/
def EveryNode (sha : ByteArray → String) (i : StepInput) (d : Delivered) (P : Descriptors → List ContractDecl → RawNode → Prop) : Prop :=
  ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ P ds cs raw

/-- 意味: ノード `raw` がクエリのほかにも SQL を送るなら、作成のスクリプト（増分更新のノードでは更新のスクリプトも）を送り、作成、更新、全件更新で送るどのスクリプトも、最後まで読んであり、`P` を満たすこと。
読むときに宣言した表 `tables` は、渡された変換のそのノードを読んだときのものである（`Scripted`）。
`P` には、読み取りに渡すもの、最初の文の前に見えるもの、ジョブの文字列の並びが渡される。 -/
def OfScripts (i : StepInput) (d : Delivered) (P : Desk → Scope → List String → Prop) (ds : Descriptors) (cs : List ContractDecl) (raw : RawNode) : Prop :=
  queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
    ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
      P (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) before texts

/-- 意味: 送るどのジョブの文字列も、解析器の答えから文の並びに切ってあり、それについて `Q` が成り立つこと。`Q` には、契約が宣言した効果、ジョブの文字列のもと、文字列、その構文木、切った文の並びが渡される。 -/
def OfTexts (Q : List Served → JobTexts → String → Msg → List GoogleSql.Tree.Script.Item → Prop) (t : Desk) (_ : Scope) (texts : List String) : Prop :=
  ∀ j text, texts[j]? = some text → ∃ r m its, t.parse j text = .ok r ∧ Answered t.ds t.responses r m ∧
    GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its ∧ Q t.served (t.joined j) text m its

/-- 意味: 読んだどの文についても `Q` が成り立つこと。 -/
def OfStatements (Q : Desk → ReadItem → Prop) (t : Desk) (before : Scope) (texts : List String) : Prop := ∀ z, JobIn t 0 before texts z → Q t z

/-- 意味: ノード `raw` が送るのがクエリだけなら、それ（プログラムが作るテーブルでは、契約から書いた問い合わせ）が、ツールの書くとおりにテーブルを作る文にして（`RawNode.wholeText`）解析してあり、
その文字列と、答えの中の問い合わせ（`Tree.createdQuery`）について `Q` が成り立つこと。読むときに宣言した表 `tables` は、渡された変換 `d` のそのノードを読んだときのものである（`ReadWith`）。 -/
def OfQuery (i : StepInput) (d : Delivered) (Q : RawNode → String → Msg → Prop) (ds : Descriptors) (cs : List ContractDecl) (raw : RawNode) : Prop :=
  queryOnly raw = true → ∃ sql tables r m, ReadWith i d ds cs raw tables ∧ queryOf cs raw = .ok sql ∧ request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds i.responses r m ∧
    Q raw (raw.wholeText sql) (GoogleSql.Tree.createdQuery m)

/-! ## The way from a run to its texts -/

theorem Jobs.text {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : ∀ k text, texts[k]? = some text → ∃ r m its, t.parse (j + k) text = .ok r ∧
    Answered t.ds t.responses r m ∧ GoogleSql.Tree.Script.items t.served (t.joined (j + k)) text m = .ok its := by
  induction h with
  | nil => exact fun _ _ h => nomatch h
  | @cons j _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih =>
    intro k text ht
    cases k with
    | zero => cases ht; exact ⟨_, _, _, h1, h2, h3⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at ht
      obtain ⟨r, m, its, h⟩ := ih k text ht
      exact ⟨r, m, its, by rw [show j + (k + 1) = j + 1 + k by omega]; exact h⟩

/-- `step_every_script` with the check of the branches (`Desk.follows`). -/
theorem step_every_branched {format : Cli.Format} {toFile : Bool} {d : Delivered} {P : Desk → Scope → List String → Prop}
    (hP : ∀ t before texts commands s, Jobs t 0 before texts commands s → (∀ x ∈ s.notes, x ∈ GoogleSql.Tree.environmentPremises → x ∈ d.readingPremises) →
      t.follows before texts = true → P t before texts)
    (h : step sha i = .done format toFile d) : EveryNode sha i d (OfScripts i d P) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, hq, -, h2⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun h => ?_⟩
  obtain ⟨hs, -, ha⟩ := hd.scripted hf hed h
  refine ⟨e.tables, hs, fun path before texts hp => ?_⟩
  obtain ⟨cs, s, hj, hk, hb⟩ := ha path before texts hp
  exact hP _ _ _ cs s hj (fun x hx => h2 x (hk.notes hx)) hb

theorem step_every_script {format : Cli.Format} {toFile : Bool} {d : Delivered} {P : Desk → Scope → List String → Prop}
    (hP : ∀ t before texts commands s, Jobs t 0 before texts commands s → (∀ x ∈ s.notes, x ∈ GoogleSql.Tree.environmentPremises → x ∈ d.readingPremises) →
      P t before texts)
    (h : step sha i = .done format toFile d) : EveryNode sha i d (OfScripts i d P) :=
  step_every_branched (fun t before texts cs s hj hx _ => hP t before texts cs s hj hx) h

theorem step_every_text {format : Cli.Format} {toFile : Bool} {d : Delivered}
    {Q : List Served → JobTexts → String → Msg → List GoogleSql.Tree.Script.Item → Prop}
    (hQ : ∀ served w text m its, GoogleSql.Tree.Script.items served w text m = .ok its → Q served w text m its)
    (h : step sha i = .done format toFile d) : EveryNode sha i d (OfScripts i d (OfTexts Q)) :=
  step_every_script (fun _ _ _ _ _ hj _ j text ht => by
    obtain ⟨r, m, its, h1, h2, h3⟩ := hj.text j text ht
    rw [Nat.zero_add] at h1 h3
    exact ⟨r, m, its, h1, h2, h3, hQ _ _ _ _ _ h3⟩) h

theorem step_every_statement {format : Cli.Format} {toFile : Bool} {d : Delivered} {Q : Desk → ReadItem → Prop}
    (hQ : ∀ (t : Desk) z, z.item.read t.env z.before z.answer = .ok z.does →
      (∀ x ∈ z.does.2.notes, x ∈ GoogleSql.Tree.environmentPremises → x ∈ d.readingPremises) → Q t z)
    (h : step sha i = .done format toFile d) : EveryNode sha i d (OfScripts i d (OfStatements Q)) :=
  step_every_script (fun t _ _ _ _ hj h1 z hz => hQ t z hz.does fun x hx => h1 x ((hj.noted hz).1 x hx)) h

theorem step_every_query {format : Cli.Format} {toFile : Bool} {d : Delivered} {Q : RawNode → String → Msg → Prop}
    (hQ : ∀ raw sql m, (∀ x ∈ GoogleSql.Tree.environmentNotes sql m, x ∈ GoogleSql.Tree.environmentPremises → x ∈ d.readingPremises) → Q raw sql m)
    (h : step sha i = .done format toFile d) : EveryNode sha i d (OfQuery i d Q) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, hq, -, h2⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun h => ?_⟩
  obtain ⟨⟨r, m, a1, a2, a3, -⟩, -⟩ := hq.1 h
  exact ⟨sql, e.tables, r, m, hd.readWith hf hed, (hf.nodes (e.raw, sql) hm).2.1, a1, a2, hQ _ _ _ fun x hx => h2 x (a3 hx)⟩

/-! ## Transactions, outside processing, loops -/

/-- 題名: 渡された変換のどのスクリプトでも、トランザクションの始まりと終わりが交互に現れ、どれも同じスクリプトの中で終わる

調べたのは、スクリプトの構文木から切り出したものの並び（`Script.Made`）で、読んだ文の並びも、そこから作ってある。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_transactions {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfTexts GoogleSql.Tree.TransactionsEnd)) :=
  step_every_text (fun _ _ _ _ _ h => GoogleSql.Tree.items_transactions h) h

/-- 題名: 渡された変換のどのスクリプトでも、スクリプトの作らない手続きの呼び出しは、契約が宣言した効果を書いた文に置き換えてあり、EXECUTE IMMEDIATE は、実行する文字列が計算した文字列と同じことを確かめる ASSERT と、その文字列から書いた文に置き換えてあるか、書かれた文についての契約の効果に置き換えてある

効果に置き換えたときは、書かれた引数の値を変数に入れ、宣言されたテーブルと、結果の場所に書かれた変数のどれにも、その引数で契約の関数を呼んだ結果を入れる文がある。テーブルも結果も挙げない契約の関数は、
ASSERT で呼ぶ。置き換えた文を並べる順は、書き直す規則（`Tree.effectPieces`）のとおりである。宣言されたテーブルと変数をちょうど挙げて、それが処理のする事の全部であることを確かめる前提（`effectNote`）も、
同じ所に入る。それが、外部で確認する前提として渡されることは `step_silent` が述べる。

述べていないこと: 宣言された効果が、その処理のする事の全部であること。置き換えた文のある所が、並びの中で、呼び出しの書かれた順になっていること。引数の値を入れる変数の名前が、ほかの名前と重ならないこと。計算した文字列から書いた文（`Tree.textPieces`）が、EXECUTE IMMEDIATE と同じ働きをすること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_effects {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfTexts GoogleSql.Tree.EffectsDeclared)) :=
  step_every_text (fun _ _ _ _ _ h => GoogleSql.Tree.items_effects h) h

/-- 題名: 渡された変換のどのスクリプトについても、読んだ文の並びは、繰り返しを計算した回数だけ書き並べたものから作ってあり、書き並べた並びが失敗しえないなら、繰り返しのあるスクリプトも、その回数を超えて続かず、失敗せず、同じ状態で終わる

述べていないこと: 文の 1 つ 1 つの働き。書き並べた並びと、読んだ文の並びとは、文の切り出し（`cutItems`）でつながる。それが意味を変えないことは、この定理では述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_loops {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfTexts GoogleSql.Tree.LoopsWritten)) :=
  step_every_text (fun _ _ _ _ _ h => GoogleSql.Tree.items_loops h) h

/-! ## What is written around the query -/

/-- 意味: 実行の種類の、スクリプトの読み取りでの名前。 -/
def pathNamed : Adapter.RunPath → String
  | .create => "create"
  | .refresh => "refresh"
  | .incremental => "incremental"

/-- 意味: ジョブの文字列 `texts` が、ノード `n` の、実行の種類 `path` のジョブから作ったものであること。ジョブは順に並び、テーブルに書く文 `main` が本体の場所に入り、書かれた SQL は、書かれたとおりに
その前か後か、別のジョブにある（`Piece.Placed`）。`main` は、ノードの宣言から書いた文（`mainJobs`）で、更新の文は、対象のテーブルの列の名前を `columns` として書く（作成と全件更新の文は、それを使わない）。ただし、中身を計算して読む種類のノードでは、契約の列を書かないものでもよい。空白だけのものは除いてある。 -/
def SentAs (n : RawNode) (columns : List String) (path : Adapter.RunPath) (texts : List String) : Prop :=
  ∃ sent main, (sent = n ∨ n.kind.computed = true ∧ sent = { n with contract := [] }) ∧ sent.mainJobs (sent.destination columns) path = some main ∧
    texts = (((n.runs.on path).flatMap (Adapter.Piece.fill main)).map Adapter.scriptText).filter (!Adapter.blankText ·) ∧
    ∀ job ∈ n.runs.on path, Adapter.Piece.Placed main job (Adapter.Piece.fill main job)

theorem jobsOf_sent {n : RawNode} {columns : List String} {path : Adapter.RunPath} {texts : List String} (h : jobsOf n columns path = .ok texts) :
    SentAs n columns path texts := by
  unfold jobsOf at h
  split at h
  · exact absurd h (by unfold stopUnsupported; exact nofun)
  · split at h
    · rename_i hj
      cases h
      obtain ⟨main, h0, h1, h2⟩ := Adapter.jobs_texts hj
      exact ⟨n, main, .inl rfl, h0, h1, h2⟩
    · exact absurd h (by unfold stopUnsupported; exact nofun)

theorem creationOf_sent {n : RawNode} {texts : List String} (h : creationOf n = .ok texts) : SentAs n [] .create texts := by
  unfold creationOf at h
  split at h
  · rename_i hk
    obtain ⟨sent, main, hs, h0, h1, h2⟩ := jobsOf_sent h
    exact ⟨{ n with contract := [] }, main, .inr ⟨(Bool.and_eq_true_iff.1 hk).2, rfl⟩, by rcases hs with rfl | ⟨-, rfl⟩ <;> exact h0, h1, h2⟩
  · exact jobsOf_sent h

/-- 意味: 名前が `path` の実行で送る文字列 `texts` が、ノード `n` に書かれた SQL を、書かれた所に置いたものであること（`SentAs`）。増分更新のノードの更新では、増分更新のジョブによる。増分更新のノードでなければ、
どの実行でも、作成のジョブによる。増分更新のジョブの、テーブルに書く文は、最初の文の前に見えるもの `before` にある、自分のテーブル `own` の列の名前で書いてある。 -/
def SentAround (there : GoogleSql.Tree.Surroundings) (n : RawNode) (path : String) (before : Scope) (texts : List String) : Prop :=
  (∃ p columns, path = pathNamed p ∧ (p = .incremental → ∃ own, before = .start n.name (some own) there ∧ columns = own.cols.map (·.1)) ∧ SentAs n columns p texts) ∨
    n.incremental = none ∧ SentAs n [] .create texts

theorem Sent.around {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {path : String} {before : Scope} {texts : List String} (h : Sent desk there n path before texts) : SentAround there n path before texts := by
  cases h with
  | create h => exact .inl ⟨.create, [], rfl, nofun, creationOf_sent h⟩
  | update h1 _ _ h4 =>
    rcases h4 with ⟨-, h4⟩ | ⟨hi, -, -, rfl⟩
    · exact .inl ⟨.incremental, _, rfl, fun _ => ⟨_, rfl, rfl⟩, jobsOf_sent h4⟩
    · exact .inr ⟨hi, creationOf_sent h1⟩
  | refresh h1 _ _ _ _ h6 =>
    split
    · rename_i e; exact .inl ⟨.create, [], rfl, nofun, e ▸ creationOf_sent h1⟩
    · exact .inl ⟨.refresh, _, rfl, nofun, jobsOf_sent h6⟩

/-- 題名: 渡された変換が読んだどのスクリプトも、成果物のノードのジョブを順に並べ、本体の文の無いジョブは書かれた SQL だけのジョブとして、本体のあるジョブは、書かれた前の SQL、ノードの宣言から書いた、テーブルに書く文、書かれた後の SQL をこの順に置いて作ったものである

更新の、テーブルに書く文は、作成が残し、更新の最初の文の前に見えるテーブルの、列の名前で書いてある。本体より前のジョブの後も、対象のテーブルが同じ名前の列を持つことは、dbt について `step_columns_read` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_around {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts → SentAround (aroundTables raw tables) raw path before texts ∧
        ∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_passed h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨raw, a, b, c⟩ := h4 n hn
  refine ⟨raw, a, b, fun hq => ?_⟩
  obtain ⟨tables, c1, c2⟩ := c hq
  exact ⟨tables, c1, fun path before texts hp => ⟨hp.around, (c2 path before texts hp).1⟩⟩

/-! ## Functions of a script -/

/-- 意味: 関数 `g` が、読んだ文 `z` の作る関数であること。`z` は CREATE FUNCTION の文で、名前、引数の名前、結果の型、本体の式は、そこに書かれたものである。契約のある JavaScript の関数では、
本体の式は、その契約の相手の呼び出しである（`GoogleSql.Tree.RawStmt.coded`）。 -/
def MadeBy (t : Desk) (z : ReadItem) (g : GoogleSql.Tree.ScopeFun ⊕ GoogleSql.Tree.ScopeTemplate) : Prop :=
  ∃ st f joined, z.item.raw t.env z.before z.answer = .ok (st, joined) ∧ st.coded t.env z.before.target = .function f ∧ GoogleSql.Tree.Defines f g

theorem Items.functions {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') :
    ∀ g ∈ s'.readables, g ∈ s.readables ∨ ∃ z, ItemIn t j k s its z ∧ MadeBy t z g := by
  induction h with
  | nil => exact fun _ h => .inl h
  | cons h1 h2 h3 _ ih =>
    intro g hg
    rcases ih g hg with h | ⟨z, hz, hm⟩
    · exact (GoogleSql.Tree.item_functions (Desk.reads_ok h3) g h).imp id fun hm => ⟨_, .here h1 h2 h3, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hm⟩

theorem ItemIn.functions {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) :
    ∀ g ∈ z.before.readables, g ∈ s.readables ∨ ∃ z', ItemIn t j k s its z' ∧ MadeBy t z' g := by
  induction h with
  | here => exact fun _ h => .inl h
  | later h1 h2 h3 _ ih =>
    intro g hg
    rcases ih g hg with h | ⟨z, hz, hm⟩
    · exact (GoogleSql.Tree.item_functions (Desk.reads_ok h3) g h).imp id fun hm => ⟨_, .here h1 h2 h3, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hm⟩

theorem JobIn.functions {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) :
    ∀ g ∈ z.before.readables, g ∈ s.readables ∨ ∃ z', JobIn t j s texts z' ∧ MadeBy t z' g := by
  induction h with
  | here h1 h2 h3 h4 => exact fun g hg => (h4.functions g hg).imp id fun ⟨z', hz, hm⟩ => ⟨z', .here h1 h2 h3 hz, hm⟩
  | later h1 h2 h3 h4 _ ih =>
    intro g hg
    rcases ih g hg with h | ⟨z, hz, hm⟩
    · exact (h4.functions g (GoogleSql.Tree.nextJob_functions _ h)).imp id fun ⟨z', hz, hm⟩ => ⟨z', .here h1 h2 h3 hz, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 h4 hz, hm⟩

theorem Sent.functions {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {path : String} {before : Scope} {texts : List String} (h : Sent desk there n path before texts) :
    before.readables = [] := by cases h <;> rfl

/-- 題名: 渡された変換のどのスクリプトの、どの文でも、そこから呼べる、スクリプトの関数は、どれも、同じスクリプトの CREATE FUNCTION の文が作ったもので、名前、引数の名前、結果の型、本体は、その文にあるものである

引数の型がすべて書かれていて、本体に問い合わせの無い関数の、文の中の呼び出しは、この本体に置き換えて読む（`GoogleSql.Tree.raw_written`）。ほかの関数では、この本体の文字列を、文とともに解析器に渡す（`asked`）。

述べていないこと: 作る文が、呼ぶ文より前にあること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_called {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => ∀ z, JobIn t 0 before texts z → ∀ g ∈ z.before.readables, ∃ z', JobIn t 0 before texts z' ∧ MadeBy t z' g) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_every_script (P := fun t before texts => ∀ z, JobIn t 0 before texts z →
    ∀ g ∈ z.before.readables, g ∈ before.readables ∨ ∃ z', JobIn t 0 before texts z' ∧ MadeBy t z' g) (fun _ _ _ _ _ _ _ _ hz => hz.functions) h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨raw, a, b, c⟩ := h4 n hn
  refine ⟨raw, a, b, fun hq => ?_⟩
  obtain ⟨tables, c1, c2⟩ := c hq
  refine ⟨tables, c1, fun path before texts hp z hz g hg => ?_⟩
  exact (c2 path before texts hp z hz g hg).resolve_left (by rw [hp.functions]; exact List.not_mem_nil)

/-! ## Partitioning -/

/-- 意味: `x` が、読んだ文 `z` の作るテーブルの、名前と、分割とクラスタ化であること。`z` は CREATE TABLE の文で、分割とクラスタ化は、そこに書かれたものか、元のテーブルから引き継いだものである。 -/
def MadeForm (t : Desk) (z : ReadItem) (x : String × Option GoogleSql.Tree.SplitForm) : Prop :=
  ∃ ddl c joined, z.item.kind = .statement ddl ∧ z.item.raw t.env z.before z.answer = .ok (.create c, joined) ∧ GoogleSql.Tree.MakesForm z.before c x

theorem Items.forms {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') :
    ∀ y ∈ s'.forms, y ∈ s.forms ∨ ∃ z, ItemIn t j k s its z ∧ MadeForm t z y := by
  induction h with
  | nil => exact fun _ h => .inl h
  | cons h1 h2 h3 _ ih =>
    intro y hy
    rcases ih y hy with h | ⟨z, hz, hm⟩
    · exact (GoogleSql.Tree.item_forms (Desk.reads_ok h3) y h).imp (·.1) fun hm => ⟨_, .here h1 h2 h3, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hm⟩

theorem ItemIn.forms {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) :
    ∀ y ∈ z.before.forms, y ∈ s.forms ∨ ∃ z', ItemIn t j k s its z' ∧ MadeForm t z' y := by
  induction h with
  | here => exact fun _ h => .inl h
  | later h1 h2 h3 _ ih =>
    intro y hy
    rcases ih y hy with h | ⟨z, hz, hm⟩
    · exact (GoogleSql.Tree.item_forms (Desk.reads_ok h3) y h).imp (·.1) fun hm => ⟨_, .here h1 h2 h3, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hm⟩

theorem nextJob_forms (s : Scope) : s.nextJob.forms ⊆ s.forms := GoogleSql.Tree.filtered_forms s _

theorem JobIn.forms {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) :
    ∀ y ∈ z.before.forms, y ∈ s.forms ∨ ∃ z', JobIn t j s texts z' ∧ MadeForm t z' y := by
  induction h with
  | here h1 h2 h3 h4 => exact fun y hy => (h4.forms y hy).imp id fun ⟨z', hz, hm⟩ => ⟨z', .here h1 h2 h3 hz, hm⟩
  | later h1 h2 h3 h4 _ ih =>
    intro y hy
    rcases ih y hy with h | ⟨z, hz, hm⟩
    · exact (h4.forms y (nextJob_forms _ h)).imp id fun ⟨z', hz, hm⟩ => ⟨z', .here h1 h2 h3 hz, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 h4 hz, hm⟩

theorem Jobs.forms {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') :
    ∀ y ∈ s'.forms, y ∈ s.forms ∨ ∃ z, JobIn t j s texts z ∧ MadeForm t z y := by
  induction h with
  | nil => exact fun _ h => .inl h
  | cons h1 h2 h3 h4 _ ih =>
    intro y hy
    rcases ih y hy with h | ⟨z, hz, hm⟩
    · exact (h4.forms y (nextJob_forms _ h)).imp id fun ⟨z', hz, hm⟩ => ⟨z', .here h1 h2 h3 hz, hm⟩
    · exact .inr ⟨z, .later h1 h2 h3 h4 hz, hm⟩

/-- 意味: ノード `n` の、`before` から始まるスクリプト `texts` のどこかで見える、テーブルの名前と、分割とクラスタ化 `x` が、文の言うものであること。そのスクリプトの CREATE TABLE の文が作るテーブルのものか、
更新なら、始まるときに在る自分のテーブルについて、作成のスクリプトの CREATE TABLE の文が作るものである。前後の文が書く、前から在るほかのテーブルについては、宣言は分割とクラスタ化を言わないので、
分かっていることは無い。 -/
def FormStated (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (path : String) (before : Scope) (texts : List String) (x : String × Option GoogleSql.Tree.SplitForm) : Prop :=
  (∃ z, JobIn (desk path) 0 before texts z ∧ MadeForm (desk path) z x) ∨ (x.1 ∈ n.beside ∧ x.2 = none) ∨
    path = "incremental" ∧ x.1 = n.name ∧ ∃ creation z, creationOf n = .ok creation ∧ JobIn (desk "create") 0 (.start n.name none there) creation z ∧ MadeForm (desk "create") z x

theorem Sent.forms {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {path : String} {before : Scope} {texts : List String} (h : Sent desk there n path before texts)
    (ht : ∀ t ∈ there.writes, t.name ∈ n.beside ∧ t.form = none) : ∀ y ∈ before.forms, FormStated desk there n path before texts y := by
  have left : ∀ y ∈ (GoogleSql.Tree.Scope.start n.name none there).forms, y.1 ∈ n.beside ∧ y.2 = none := fun y hy => by
    obtain ⟨t, h, rfl⟩ := List.mem_map.1 hy
    exact ht t h
  cases h with
  | create => exact fun y hy => .inr (.inl (left y hy))
  | refresh => exact fun y hy => .inr (.inl (left y hy))
  | @update creation cs s own _ hc hj ho =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · have hn : own.name = n.name := by simpa using List.find?_some ho
      rcases hj.forms (own.name, own.form) (GoogleSql.Tree.table?_forms ho) with h | ⟨z, hz, hm⟩
      · exact .inr (.inl (hn ▸ left _ h))
      · exact .inr (.inr ⟨rfl, rfl, creation, z, hc, hz, hn ▸ hm⟩)
    · exact .inr (.inl (left y hy))

/-- **No table is known to be stored in another way than a statement says.** The first statement that makes the table of a node is the one of the tool, and it has the clauses of the
settings (`Adapter.creation_stored`), so that what is known of the table is what the settings declare, until a statement makes it again.

題名: 渡された変換のどのスクリプトのどの場所でも、見えているテーブルの分割とクラスタ化について分かっていることは、そのスクリプトの CREATE TABLE の文が、書いたか、元のテーブルから引き継いだものである。更新のスクリプトが始まるときに在る自分のテーブルでは、作成のスクリプトの文のものである。前後の文が書く、前から在るほかのテーブルでは、作り直すまで、分かっていることは無い

場所とは、どの文の前と、最後の文の後もである。元のテーブルが見えなければ、元の名前だけが分かっている（`GoogleSql.Tree.FromSource`）。ツールが自分のテーブルを作る文には、設定の分割とクラスタ化の句が書いてある
（`Adapter.creation_stored`）。文がテーブルを作り直せば、その前に分かっていたことは残らない（`GoogleSql.Tree.item_forms`）。

述べていないこと: 更新のスクリプトが始まるときに在る自分のテーブルが、作成の文のとおりに分割されていること（外部で確認する）。設定の句が、成果物のとおりであること。前後の文が書くほかのテーブルを、文が作り直した後に、分割が分かっていること（「分かっていることは無い」は、作り直した後でも、この定理に反しない）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
-/
theorem step_forms {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        (∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
          ∀ y ∈ z.before.forms, FormStated (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts y) ∧
        ∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s ∧
          ∀ y ∈ s.forms, FormStated (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts y := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_passed h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨raw, a, b, c⟩ := h4 n hn
  refine ⟨raw, a, b, fun hq => ?_⟩
  obtain ⟨tables, c1, c2⟩ := c hq
  refine ⟨tables, c1, fun path before texts hp => ⟨fun z hz y hy => ?_, ?_⟩⟩
  · exact (hz.forms y hy).elim (hp.forms (fun _ => besideTables_form) y) .inl
  · obtain ⟨commands, s, hj⟩ := (c2 path before texts hp).1
    exact ⟨commands, s, hj, fun y hy => (hj.forms y hy).elim (hp.forms (fun _ => besideTables_form) y) .inl⟩

/-- 題名: 渡された変換のどのスクリプトの、どの文も（変数への代入と条件の計算を除く）、分割とクラスタ化を変えない。文の前に見えているテーブルを置き換える、CLONE でない CREATE OR REPLACE TABLE は、分割とクラスタ化が分かっていて同じであり、ALTER TABLE は、それに使われていると分かる列を、消しも、名前を変えも、別の型にもしない

述べていないこと: 文の前に見えていないテーブルを置き換えること（始まるときに在るかもしれないテーブルとの比較は `step_asked` と `step_replaced` が述べる）。`ItemKind.statement` でない文
（変数の宣言と代入、条件など）。スクリプトの前から在るテーブルの分割とクラスタ化が、作成の文のとおりであること。分割とクラスタ化が分からないテーブルの列を変える文が、それに使われた列に触れないこと（どちらも、外部で確認する前提に挙げる）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_split {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ ddl, z.item.kind = .statement ddl → ∀ st joined,
      z.item.raw t.env z.before z.answer = .ok (st, joined) → GoogleSql.Tree.KeepsSplit z.before z.does.2 st)) :=
  step_every_statement (fun _ _ hr _ _ hk _ _ hw => GoogleSql.Tree.item_split hr hk hw) h

/-! ## What is checked of every statement -/

/-- **What is proved of a statement that was read holds in every delivered translation.** A theorem whose hypothesis is `it.read env s m = .ok x`
is joined to `step` by this one.

題名: 渡された変換のどのスクリプトも、すべてのジョブの文を順に最後まで読んであり、どの文も、読み取りの規則が、その文の答えから読んだものである

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_reads {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => (∃ commands s, Jobs t 0 before texts commands s) ∧
      ∀ z, JobIn t 0 before texts z → z.item.read t.env z.before z.answer = .ok z.does) :=
  step_every_script (fun _ _ _ commands s hj _ => ⟨⟨commands, s, hj⟩, fun _ hz => hz.does⟩) h

theorem ItemIn.asked {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) : ∃ k r, t.statement j k z.before z.written = .ok r := by
  induction h with
  | here h1 _ _ => exact ⟨_, _, h1⟩
  | later _ _ _ _ ih => exact ih

theorem JobIn.asked {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) : ∃ j k r, t.statement j k z.before z.written = .ok r := by
  induction h with
  | here _ _ _ h => exact ⟨_, h.asked⟩
  | later _ _ _ _ _ ih => exact ih

/-- 意味: 関数を作る文の答え `m` が、一時的な関数を作るものであること。 -/
def forThisJob (m : Msg) : Bool :=
  GoogleSql.Tree.tally (fun _ => false) (fun x => x.get? "create_scope" == some [.enum "CREATE_TEMP"]) m != 0

/-- 意味: 読んだ文 `z` が、変換が文ごとに行う検査を通っていること。`env` は、読み取りが木の外に尋ねること。

* `rewritten` — 文がすることは、変数と関数の呼び出しを残したままの文（`Script.Item.original`）に、分岐の中の文なら条件を付けたもの（`Script.Item.behind`）の、変数を読む所と呼び出しだけを書き直したものだと確かめてある（`Scope.rewritten`）
* `closed` — 文がすることの並びは、次の文の一部である計算では終わらない
* `names` — 文の答えに、Flowtract が自分で使う変数と紛れる名前の列は無い
* `lasting` — 残る関数を作る文の答えの中に、前に作った一時的な関数のうち、規則が本体に置き換えるものの呼び出しは無い
* `lastingText` — 残る関数を作る文字列（`Adapter.definedFunctions`）の中に、前に作った一時的な関数のうち、解析器が本体を展開するものの名前の、書かれた呼び出し（`Adapter.calledPaths`）は無い。展開した呼び出しは答えに残らないので、文字列について述べる -/
structure CheckedItem (env : GoogleSql.Tree.Env) (z : ReadItem) : Prop where
  rewritten : ∃ os ds ws bs, z.item.original env z.before z.answer = .ok (os, ds) ∧ z.item.behind z.before os = .ok ws ∧ z.before.rewritten z.does.2 z.item.hides ds ws bs = true ∧
    z.does.1 = bs.map GoogleSql.Tree.Original.command
  closed : GoogleSql.Tree.Script.closed z.does.1 = true
  names : GoogleSql.Tree.hidesFlag z.answer = false
  lasting : GoogleSql.Tree.makesFunction z.answer = true → forThisJob z.answer = false → ∀ f ∈ z.before.funs, (GoogleSql.Tree.lastingParts? f.name).isNone = true →
    ∀ c ∈ GoogleSql.Tree.callsOf z.answer, ∀ n, GoogleSql.Tree.calledName c = some n → n.1 ∉ f.answered
  lastingText : Adapter.definedFunctions z.written.sql ≠ [] → ∀ f ∈ z.before.templates, (GoogleSql.Tree.lastingParts? f.name).isNone = true →
    ∀ c ∈ Adapter.calledPaths z.written.sql, GoogleSql.Tree.sameName f.name c = false

theorem shortLived?_none {s : Scope} {sql : String} (h : shortLived? s sql = none) (hd : Adapter.definedFunctions sql ≠ []) :
    ∀ f ∈ s.templates, (GoogleSql.Tree.lastingParts? f.name).isNone = true → ∀ c ∈ Adapter.calledPaths sql, GoogleSql.Tree.sameName f.name c = false := by
  intro f hf hl c hc
  unfold shortLived? at h
  rw [ite_eq_right (by simpa using hd)] at h
  have := List.find?_eq_none.1 h f.name (List.mem_append_right _ (List.mem_map_of_mem hf))
  exact Bool.eq_false_iff.2 fun e => this (by rw [hl, Bool.true_and]; exact List.any_eq_true.2 ⟨c, hc, e⟩)

theorem Desk.statement_lasting {t : Desk} {j k : Nat} {s : Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} (h : t.statement j k s it = .ok r) :
    shortLived? s it.sql = none := by
  unfold Desk.statement at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · assumption

theorem read_checked {env : GoogleSql.Tree.Env} {z : ReadItem} (h : z.item.read env z.before z.answer = .ok z.does) (hs : shortLived? z.before z.written.sql = none) :
    CheckedItem env z := by
  refine ⟨GoogleSql.Tree.item_rewritten h, GoogleSql.Tree.item_closed h, ?_, fun h1 h2 f hf hl c hc n hn hin => ?_, shortLived?_none hs⟩
  · unfold GoogleSql.Tree.Script.Item.read at h
    have h := (GoogleSql.Tree.withReasons_ok.1 h).2
    split at h
    · cases h
    · rename_i h1; simpa using h1
  · unfold GoogleSql.Tree.Script.Item.read at h
    have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (GoogleSql.Tree.withReasons_ok.1 h).1).2).1
    unfold GoogleSql.Tree.Scope.shortLived at h
    unfold forThisJob at h2
    rw [ite_eq_left (by rw [h1, Bool.true_and]; simpa using h2)] at h
    dsimp only at h
    have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) f hf
    refine this ?_
    rw [hl, Bool.true_and]
    exact List.any_eq_true.2 ⟨n.1, hin, List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨c, hc, by rw [hn]; rfl⟩)⟩

/-- 題名: 渡された変換のどのスクリプトの、どの文についても、変数を読む所と関数の呼び出しだけを書き直したことを確かめてあり、Flowtract が自分で使う名前と紛れる列は無く、残る関数の本体は、一時的な関数を呼ばない

どの検査のことかは、`CheckedItem` が述べる。書き直しの検査から、元の文に許される結果について何が言えるかは、`GoogleSql.Tree.Originals.readsB_sound` と `Jobs.reads` が述べる。

呼ばないことは、規則が本体に置き換える一時的な関数については答えの中の呼び出しで、解析器が本体を展開するものについては、書かれた文字列の中の呼び出しで確かめる。

述べていないこと: 書き直した文の結果が、どれも、元の文の結果であること。文字列から探した呼び出しに、漏れが無いこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_items_checked {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => CheckedItem t.env z)) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => by
    obtain ⟨_, _, _, hr⟩ := hz.asked
    exact read_checked hz.does (Desk.statement_lasting hr)) h

/-! ## The default time zone -/

theorem zone_environment : GoogleSql.Tree.zonePremise ∈ GoogleSql.Tree.environmentPremises := List.mem_cons_self

/-- 題名: 渡された変換に、既定のタイムゾーンが UTC であるという前提が無ければ、ノードのどのクエリでも、関数の呼び出し、型の変換、定数のどれも、既定のタイムゾーンによりうるものに当たらず、`@@time_zone` も読まない

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_unnoted {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
    (hn : GoogleSql.Tree.zonePremise ∉ d.readingPremises) :
    EveryNode sha i d (OfQuery i d fun _ sql m => (∀ c ∈ GoogleSql.Tree.callsOf m, GoogleSql.Tree.callDepends c = false) ∧
      (∀ c ∈ GoogleSql.Tree.castsOf m, GoogleSql.Tree.castDepends c = false) ∧ GoogleSql.Tree.readsZone m = false ∧
      (∀ l ∈ GoogleSql.Tree.literals m, GoogleSql.Tree.literalDepends sql l = false) ∧ GoogleSql.Tree.structDepends sql m = false) :=
  step_every_query (fun _ _ _ h1 => GoogleSql.Tree.unnoted fun hz => hn (h1 _ hz zone_environment)) h

/-- 題名: 渡された変換に、既定のタイムゾーンが UTC であるという前提が無ければ、どのスクリプトの、`SET @@time_zone` より前の文でも、関数を作る文と DEFAULT の無い DECLARE を除いて、関数の呼び出し、型の変換、定数のどれも、既定のタイムゾーンによりうるものに当たらず、`@@time_zone` も読まない

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_unnoted_scripts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
    (hn : GoogleSql.Tree.zonePremise ∉ d.readingPremises) :
    EveryNode sha i d (OfScripts i d (OfStatements fun _ z => z.before.zone = none → z.item.kind.blank = false → GoogleSql.Tree.makesFunction (z.before.placed z.item.sql z.answer) = false →
      GoogleSql.Tree.readsZone z.answer = false ∧ GoogleSql.Tree.codeDepends (z.before.zoned (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer))) = false ∧
        (∀ l ∈ GoogleSql.Tree.literals (z.before.placed z.item.sql z.answer), GoogleSql.Tree.literalDepends z.item.sql l = false) ∧
        GoogleSql.Tree.structDepends z.item.sql (z.before.placed z.item.sql z.answer) = false)) :=
  step_every_statement (fun _ _ hr h1 hz hb hf => GoogleSql.Tree.read_unnoted hr hz hb hf fun hx => hn (h1 _ hx zone_environment)) h

/-- 題名: 渡された変換のどのスクリプトでも、`SET @@time_zone` の後の文には、関数を作る文と DEFAULT の無い DECLARE を除いて、そのタイムゾーンを書き入れた後に、既定のタイムゾーンによりうる定数も、組み込みの関数の呼び出しも、型の変換も残っていない

加わる前提は、文字列で書いた DATETIME についてのものだけである。

述べていないこと: 列の既定の値の中の関数と型の変換（`Tree.nowOnly` が除く）と、OPTIONS の値のこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_settled {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun _ z => z.before.zone.isSome = true → z.item.kind.blank = false →
      GoogleSql.Tree.makesFunction (z.before.placed z.item.sql z.answer) = false →
      (∀ l ∈ GoogleSql.Tree.literals (GoogleSql.Tree.withoutOptions (z.before.placed z.item.sql z.answer)), GoogleSql.Tree.literalDepends z.item.sql l = false) ∧
        (∀ c ∈ GoogleSql.Tree.callsOf (GoogleSql.Tree.nowOnly (z.before.zoned (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer)))),
          GoogleSql.Tree.isBuiltIn c = true → GoogleSql.Tree.callDepends c = false) ∧
        (∀ c ∈ GoogleSql.Tree.castsOf (GoogleSql.Tree.nowOnly (z.before.zoned (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer)))),
          GoogleSql.Tree.castStamped c = true → (GoogleSql.Tree.oneMsg c "time_zone").isSome = true) ∧
        GoogleSql.Tree.structDepends z.item.sql z.answer = false ∧ z.before.environment z.item.sql z.answer = GoogleSql.Tree.datetimeNotes z.item.sql z.answer)) :=
  step_every_statement (fun _ _ hr _ hz hb hf => let ⟨_, hz⟩ := Option.isSome_iff_exists.1 hz; GoogleSql.Tree.read_settled hr hz hb hf) h

/-! ## Tables a program makes, and copies -/

/-- 題名: 渡された変換では、プログラムが作るどのテーブルにも、それを相手とする契約があり、解析したのは、その契約から書いた問い合わせである。プログラムについて外部で確認することは、すべてノードの前提に載っている

述べていないこと: プログラムが契約を満たすこと。契約から書いた問い合わせの入力が、依存先の行をちょうど合わせたものであることは、`step_hands` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_external {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => raw.external.isSome = true → ∃ c ∈ cs, c.callee = nodeCallee raw.name ∧
      ∃ sql tables r m, ReadWith i d ds cs raw tables ∧ standIn c raw.declaredDeps raw.name = .ok sql ∧ request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds i.responses r m ∧
        ∀ t ∈ externalTexts, (raw.name, t) ∈ d.statementPremises := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, hq, h1, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun hx => ?_⟩
  obtain ⟨c, hc, b1, b2, -, b3, -⟩ := queryOf_contract hx (hf.nodes (e.raw, sql) hm).2.1
  obtain ⟨⟨r, m, a1, a2, -, a4, -⟩, -⟩ := hq.1 b3
  exact ⟨c, hc, b1, sql, e.tables, r, m, hd.readWith hf hed, b2, a1, a2, fun t ht => h1 t (a4 (by rwa [externalNotes_of hx]))
    (by simp [GoogleSql.Tree.toConfirm, externalTexts_apart t ht, externalTexts_shown t ht])⟩

/-- 題名: 渡された変換では、LIKE、COPY、CLONE の元のうち、スクリプトから見えないものは、同じノードが作るテーブルではなく、制限も、既定の値も、既定の丸め方も引き継がせないと分かっている、パイプラインのほかのノードのテーブルか、それが、外部で確認する前提に挙がっているテーブルである。引き継ぐパーティションの条件の要求は、前提に挙がっている

外の元の列は、どれかの文が読むテーブルとして入力の一覧に挙がるか、宣言のとおりであることが前提に挙がる。

`done` は、変換を作った、読み終えたノードの並びである。それぞれが、送るスクリプトの最後に見える、見えない元とテーブルのすべてを持つ（`Finished`、`Kept`）。分割とクラスタ化に求めることは、`step_needs` が述べる。

述べていないこと: ノードの成果物とスクリプトから読んだこと（`Done.leaves`）が、BigQuery のテーブルのとおりであること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE TABLE t LIKE s` を送るノード
* `x` — 元のテーブルと、新しいテーブルを作る文が既定の丸め方を自分で書くか。文が元の分割とクラスタ化に求めることを挙げる組ではないもの
* `t` — 元のテーブルの宣言 -/
theorem step_taken {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ x ∈ e.assumed, x.2.2 = [] → e.makes x.1 = false ∧ ((∃ e' ∈ done, e'.makes x.1 = true ∧ ∀ e' ∈ done, e'.handsOn x.1 x.2.1.1 = none) ∨
        ((∀ e' ∈ done, e'.makes x.1 = false) ∧ (e.raw.name, takenNote x.1 x.2.1.1 x.2.1.2.isSome) ∈ d.statementPremises ∧
          ∀ t ∈ e.tables, t.table = x.1 → (∃ e' ∈ done, e'.uses t.table = true) ∨ (e.raw.name, takenColumnsNote t) ∈ d.statementPremises)) ∧
        (demandsFilter done (done.length + 1) x.1 = true → ∀ n, x.2.1.2 = some n → n ∈ e.takers x.1 ∧ (e.raw.name, GoogleSql.Tree.filterNote n) ∈ d.statementPremises) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he x hx hn => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hf := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).1).2
  refine and_assoc.1 ⟨?_, fun hq n hm => (taken_filter hf he hx hn hq n hm).imp id fun h => hd.taken h⟩
  exact (taken_sound hf he hx hn).imp id fun h => h.imp id fun ⟨a, b⟩ => ⟨a, hd.taken b, fun _ ht hk =>
    (taken_columns hf he hx hn ht hk).2.elim (fun ⟨e', h1, h2⟩ => absurd h2 (by simp [a e' h1])) fun h => h.imp id fun h => hd.taken h⟩

/-- **Without the premise, every statement that reads or changes an input table is recognised as filtered.**

題名: 渡された変換では、絞り込みを調べる文の一覧に、スクリプトの、BigQuery に送られるどの文も、読むか変えるテーブルのうち、ノード自身のものか、それまでに同じスクリプトが作ったものでないもののどれとも組にして入っている。前提に挙がっていないノードと入力テーブルの組では、ノードがほかのノードの読むビューであるか、一覧のどの文も、条件が要らないか、テーブルの同じ 1 つのありうる分割を表す列を絞っている。その列が分割の列だと宣言から分からなければ、列の名前が前提に挙がっている

入力テーブルの宣言には、パーティションの条件を求めることを書く所が無い。前提は、入力テーブルが絞り込みを要求しないことである。ビューは、要求を読み手に残す。テーブルは、文に書かれた名前で見分けるので、スクリプトが行を変えた後の読み取りも、作り直す前の読み取りも、過去の版の読み取りも、同じテーブルについてのものである。
クエリだけを送るノードの一覧は、クエリの挙げるテーブルのすべてを、クエリと組にしたものであり、ほかには無い。絞っていると認めるのは、宣言から分割に使えると分かる日付か時刻の列を、実行の前に決まっている値と比べるときである（`GoogleSql.Tree.Command.sure`、`splitColumns`）。取り込みの時刻の分割は、`_PARTITIONTIME` と `_PARTITIONDATE` のどちらで絞ってもよい。ほかのノードが作ったテーブルを読む文は、除く（`Done.visitsTo`）。

述べていないこと: 絞られている列が、実際のテーブルの分割の列であること（宣言から分からないときの前提は、`columnPremises` が作る）。分割の列が宣言から分かるとき（分割の期限か、取り込みの時刻の疑似列）は、その列についての前提は、いつも挙がらない。宣言どおりに分割されていることは、スキーマの前提の一部である。BigQuery が、絞っていると認めた形の文を受け付けること。ビューを読むノードの扱いは、`open_through_view` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `x` — 読むノード。例: `SELECT * FROM p.raw.orders` のビュー
* `t` — パイプラインの作らないテーブルの宣言。例: `p.raw.orders` のもの
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ
* `c` — その文がすること
* `n` — 文に書かれたテーブルの名前
* `sql` — クエリだけを送るノードの、解析する SQL
* `stmt` — その答えを読んだ文
* `a` — 一覧の、テーブルの名前と文の組 -/
theorem step_open_inputs {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧ ∀ x ∈ done,
      (∀ t ∈ outerTables f.static.files done,
        (∃ ts, GoogleSql.Tree.current t.table ∈ ts ∧ (x.raw.name, GoogleSql.Tree.openInputNote ts) ∈ d.statementPremises) ∨ (x.isView = true ∧ ∃ y ∈ done, y.names x.raw.name = true) ∨
          (∀ a ∈ x.visitsTo done (GoogleSql.Tree.current t.table), a.2.sure (viewColumns done) a.1 none = true) ∨
          ∃ cs ∈ splitColumns t, (∀ a ∈ x.visitsTo done (GoogleSql.Tree.current t.table), a.2.sure (viewColumns done) a.1 none = true ∨ ∃ c ∈ cs, a.2.sure (viewColumns done) a.1 (some c) = true) ∧
            (splitStated t = true ∨ ∃ ts bs, (∀ c ∈ cs, c ∈ bs) ∧ GoogleSql.Tree.columnInput (GoogleSql.Tree.current t.table) bs ∈ ts ∧ (x.raw.name, GoogleSql.Tree.columnInputNote ts) ∈ d.statementPremises)) ∧
      (queryOnly x.raw = false → Scripted i d ds f.contracts x.raw x.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env x.tables x.raw) (aroundTables x.raw x.tables) x.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env x.tables x.raw path) 0 before texts z →
            ∀ c ∈ z.item.sent (d.treeDecls f.contracts).env z.before z.answer z.does.1, ∀ n ∈ c.mentions, (n = before.target ∨ ∀ u, z.before.table? n = some u → u.made = false) → (n, c) ∈ x.visits) ∧
      (queryOnly x.raw = true → ∃ sql stmt, queryOf f.contracts x.raw = .ok sql ∧
        Answers ds i.responses f.contracts (d.treeDecls f.contracts).env x.tables x.raw.name (x.raw.wholeText sql) stmt ∧
        ∀ a, a ∈ x.visits ↔ a.1 ∈ stmt.scan.mentions ∧ a.2 = .query false stmt) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun x hx => ⟨fun t ht => ?_, fun hq => ?_, fun hq => ?_⟩⟩
  rotate_right
  · obtain ⟨sql, hm, h1, -⟩ := hd.read x hx
    obtain ⟨-, -, stmt, h2, h3⟩ := h1.1 hq
    exact ⟨sql, stmt, (hf.nodes _ hm).2.1, h2, fun a => by
      rw [h3, List.mem_map]
      exact ⟨fun ⟨n, hn, e⟩ => e ▸ ⟨List.mem_eraseDups.1 hn, rfl⟩, fun ⟨hn, hc⟩ => ⟨a.1, List.mem_eraseDups.2 hn, Prod.ext rfl hc.symm⟩⟩⟩
  · by_cases hm : GoogleSql.Tree.current t.table ∈ openInputs (openTables f.static.files done) done x
    · refine .inl ⟨_, hm, hd.opened (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ite_eq_right ?_⟩))⟩
      intro he
      have he : openInputs (openTables f.static.files done) done x = [] := List.isEmpty_iff.1 he
      rw [he] at hm
      cases hm
    · refine .inr ((open_inputs_sound hx ht hm).imp id fun h => ?_)
      have free : ∀ {a}, a ∈ x.visitsTo done (GoogleSql.Tree.current t.table) → a.2.sure (viewColumns done) a.1 none = false →
          a ∈ (x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure (viewColumns done) a.1 none := fun ha hn => List.mem_filter.2 ⟨ha, by rw [hn]; rfl⟩
      by_cases h0 : ∀ a ∈ x.visitsTo done (GoogleSql.Tree.current t.table), a.2.sure (viewColumns done) a.1 none = true
      · exact .inl h0
      have ⟨a₀, h1⟩ := Classical.not_forall.1 h0
      have ⟨ha₀, h1⟩ := Classical.not_imp.1 h1
      have h1 := free ha₀ (Bool.eq_false_iff.2 h1)
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [List.isEmpty_iff.1 h] at h1; cases h1
      · obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
        refine .inr ⟨c, hc, fun a ha => ?_, ?_⟩
        case refine_2 =>
          cases hs : splitStated t with
          | true => exact .inl rfl
          | false => obtain ⟨ts, bs, h2, h3, h4⟩ := taken_columns_named hx ht hs hc h1 h; exact .inr ⟨ts, bs, h2, h3, hd.opened h4⟩
        cases hn : a.2.sure (viewColumns done) a.1 none with
        | true => exact .inl rfl
        | false => exact .inr (List.any_eq_true.1 (List.all_eq_true.1 h a (free ha hn)))
  · obtain ⟨h1, -, h2⟩ := hd.scripted hf hx hq
    refine ⟨h1, fun path before texts hp z hz c hc n hn hm => ?_⟩
    obtain ⟨_, s, hj, hs, -⟩ := h2 path before texts hp
    refine hs.visits (hz.carry (p := (·.visits)) (fun h _ hv => GoogleSql.Tree.item_visits h ▸ List.mem_append_left _ hv) (fun _ => rfl) hj ?_)
    rw [GoogleSql.Tree.item_visits hz.does]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩)
    unfold GoogleSql.Tree.Scope.visitsOf
    refine List.mem_map.2 ⟨n, List.mem_filter.2 ⟨List.mem_eraseDups.2 hn, ?_⟩, rfl⟩
    rcases hm with hm | hm
    · simp [hm, hz.target]
    refine Bool.or_eq_true_iff.2 (.inr ?_)
    cases ht : z.before.table? n with
    | none => rfl
    | some u => simp [hm u ht]

theorem said_in (sep : String) {x : String} : ∀ {l : List String}, x ∈ l → ∃ a b, sep.intercalate l = a ++ x ++ b
  | [_], h => by cases List.mem_singleton.1 h; exact ⟨"", "", by simp⟩
  | y :: z :: l, h => by
    have e : sep.intercalate (y :: z :: l) = y ++ sep ++ sep.intercalate (z :: l) := by simp [String.append_assoc]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨"", sep ++ sep.intercalate (z :: l), by rw [e]; simp [String.append_assoc]⟩
    · obtain ⟨a, b, h⟩ := said_in sep h
      exact ⟨y ++ sep ++ a, b, by rw [e, h]; simp only [String.append_assoc]⟩

/-- The clause of the premise names every statement of the nodes in question that is not known to filter. -/
theorem left_open_named {ds xs : List Done} {d x : Done} (hx : x ∈ xs) {v : String × GoogleSql.Tree.Command} (hv : v ∈ x.visits) (hl : leftOpen ds d v = true) :
    ∃ p q, unsettledText ds d xs = p ++ v.2.kindText ++ q := by
  have on : (GoogleSql.Tree.current v.1 == d.raw.name || (openViews ds d).contains v.1) = true := by
    unfold leftOpen at hl
    rcases Bool.or_eq_true_iff.1 hl with h | h
    · exact Bool.or_eq_true_iff.2 (.inl (Bool.and_eq_true_iff.1 h).1)
    · exact Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.1 h).1)
  obtain ⟨n, hn⟩ : ∃ n, (n, v) ∈ countedOn (fun n => GoogleSql.Tree.current n == d.raw.name || (openViews ds d).contains n) x.visits := by
    unfold countedOn
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (List.mem_filter (p := fun a : String × GoogleSql.Tree.Command => GoogleSql.Tree.current a.1 == d.raw.name || (openViews ds d).contains a.1).2 ⟨hv, on⟩)
    exact ⟨_, List.mem_map.2 ⟨(v, k), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_some_iff.2 ⟨hk, e⟩), rfl⟩⟩
  have hm : n ++ " that read or change it, " ++ v.2.kindText ++
      (if (openViews ds d).contains v.1 then throughText ds v.1 else if v.1 == d.raw.name then "" else ", an earlier state of it") ∈ x.unsettled ds d := by
    unfold Done.unsettled
    exact List.mem_map.2 ⟨(n, v), List.mem_filter.2 ⟨hn, hl⟩, rfl⟩
  obtain ⟨p, q, h⟩ := said_in ", " hm
  have hxs : xs.isEmpty = false := by cases xs with
    | nil => cases hx
    | cons => rfl
  unfold unsettledText
  rw [hxs]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨p', q', h'⟩ := said_in "; " (List.mem_map.2 ⟨x, hx, rfl⟩)
  rw [h']
  split
  · rename_i hu; rw [hu] at hm; cases hm
  · rw [h]
    exact ⟨" (Flowtract does not know whether the filter is enough in: " ++ (p' ++ (x.raw.name ++ (": " ++ (p ++ (n ++ " that read or change it, "))))), _, by simp only [String.append_assoc]; rfl⟩

/-- 題名: 絞り込みを要求するテーブルを読むノードについての警告が、渡された変換に載らないのは、そのノードの文がそのテーブルを読むところが、どれも分割の列で絞っているか、どれも COPY か CLONE の元の読み取りであるときだけである。載る警告は、分割の列が分かれば、それと、絞っていると分からない文をすべて名指す

どの問い合わせを絞っているとするかは、公式文書の「パーティションの列だけを参照する条件が、少なくとも 1 つ要る」という規則のうち、文書が例に挙げる形だけである。
それ以外の形は、絞っていると分からないので、警告が残る。絞っていると分からない文（`leftOpen`）には、絞らないビューを通して読む文も入る。COPY か CLONE の元の読み取りは、それらの文を読んだときに付ける別名で見分ける（`GoogleSql.Tree.copyAlias`）。

述べていないこと: 名指しに使う言葉（`GoogleSql.Tree.Command.kindText`）が、ほかの文と違うこと。同じ種類の文が 2 つあれば、同じ言葉になり、何番目の文かで見分ける。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物の読み取りの報告を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `a` — 読むノードの名前。例: `p.mart.daily`
* `t` — 絞り込みを要求するテーブルの名前。例: `p.mart.events`
* `r` — そのテーブルのノード
* `c` — 分割の列。例: `created_at`
* `s` — 警告の対象に付く句
* `x` — 読むノード
* `v` — その文と、文に書かれたテーブルかビューの名前
* `p`、`q` — 句の中の、文を名指す言葉の前と後ろ
* `n` — 変換したノード -/
theorem step_filter {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ a t, Adapter.filterReader a t ∈ f.static.report.reading.warnings → a ∈ d.nodes.map (·.name) → a ≠ t →
        Adapter.filterReader a t ∈ d.warnings ∨ ∃ r ∈ done, r.raw.name = t ∧ ∃ c, r.raw.filterOn = some c ∧
          ((∃ s, { Adapter.filterReader a t with subject := (Adapter.filterReader a t).subject ++ " (partitioning column " ++ c ++ ")" ++ s } ∈ d.warnings ∧
              ∀ x ∈ done, x.raw.name = a → ∀ v ∈ x.visits, leftOpen done r v = true → ∃ p q, s = p ++ v.2.kindText ++ q) ∨
            ∃ n ∈ d.nodes, n.name = a ∧ (n.source.pruned t (some c) = true ∨ n.source.onlyCopies t = true)) := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  refine ⟨f, ds, done, hf.report, hds, hd, fun a t hw ha hne => ?_⟩
  have hcode : (Adapter.filterReader a t).code ≠ "disabled_table_is_input" := by simp [Adapter.filterReader]
  rcases hd.told _ hw (by rw [← et, ← hcl]; exact ha) hcode with h1 | hv
  · exact .inl h1
  have placed : ∀ x, ({ Adapter.filterReader a t with subject := x } : Adapter.Warning).placed f.static.tr.closure = { Adapter.filterReader a t with subject := x } := fun x => by
    have h : Adapter.flagCodes.contains (Adapter.filterReader a t).code = false := show Adapter.flagCodes.contains "setting_premise" = false by decide +kernel
    rw [Adapter.Warning.placed, h]; rfl
  cases hs : filterSettled done (Adapter.filterReader a t) with
  | some w =>
    have hv := hv w hs
    unfold filterSettled at hs
    split at hs
    · cases hs
      have e : (Adapter.filterReader a t).placed f.static.tr.closure = Adapter.filterReader a t := placed _
      rw [e] at hv
      exact .inl hv
    · rename_i y hy
      have ht : (Adapter.filterReader a t).confirm ≠ Adapter.filterPremise := by unfold Adapter.filterReader Adapter.filterPremise; dsimp only; decide +kernel
      simp only [ht, ite_false] at hs
      split at hs
      · cases hs
      · have hp := List.find?_some hy
        simp only [Bool.and_eq_true] at hp
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hp.1
        have hname : y.raw.name = t := by
          have h2 := hp.2
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
          have h3 := congrArg Adapter.Warning.subject (h2.resolve_right fun q => ht q.2)
          simp only [Adapter.filterReader] at h3
          exact (String.append_right_inj _ |>.1 h3).symm
        have e : w = { Adapter.filterReader a t with
            subject := (Adapter.filterReader a t).subject ++ " (partitioning column " ++ c ++ ")" ++ unsettledText done y (done.filter (·.raw.name == a)) } := by
          refine (Option.some.inj hs).symm.trans ?_
          simp only [columnText, hc, String.append_assoc]; rfl
        rw [e, placed] at hv
        exact .inr ⟨y, List.mem_of_find?_eq_some hy, hname, c, hc, .inl ⟨_, hv, fun x hx hxa v hm hl =>
          left_open_named (List.mem_filter.2 ⟨hx, by simp [hxa]⟩) hm hl⟩⟩
  | none =>
    obtain ⟨y, hym, hy, ew, x, hx, hxa, hxn⟩ := filterSettled_none hs
    have eq : t = y.raw.name := by
      have := congrArg Adapter.Warning.subject ew
      simp only [Adapter.filterReader] at this
      exact String.append_right_inj _ |>.1 this
    obtain ⟨c, hcol⟩ := Option.isSome_iff_exists.1 hy
    have hg := pruned_of_filtered (d := y) hx (by rw [hxa, ← eq]; exact hne) (hxa ▸ hxn)
    rw [hcol, ← eq] at hg
    obtain ⟨n, hn, h1, h2, -⟩ := hd.made x hx
    exact .inr ⟨y, hym, eq.symm, c, hcol, .inr ⟨n, hn, h1.trans hxa, h2 ▸ hg⟩⟩

/-- **Which MERGE into an input table goes without the premise.** The case behind a verification that was established wrongly: an INSERT beside WHEN NOT MATCHED BY SOURCE, with filters in ON and in the clause.

題名: パイプラインの作らないテーブルを、`WHEN NOT MATCHED [BY TARGET]` と `WHEN NOT MATCHED BY SOURCE` の両方の句がある MERGE で変えるノードについては、そのテーブルが、絞り込みの要求についての前提に挙がっている。挙がらないのは、`ON FALSE` で、`WHEN NOT MATCHED BY SOURCE` のどの句の条件も、FALSE か、分割の列でありうる同じ 1 つの列を絞るときと、ノードがほかのノードの読むビューであるときだけである

述べていないこと: `ON FALSE` のその形を、BigQuery が受け付けること。1 度の観測による（`GoogleSql.Tree.filterForms`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `x` — MERGE を送るノード
* `t` — 変えられるテーブルの宣言。例: `p.raw.stock` のもの
* `a` — 文と、文に書かれたテーブルの名前。文は、一部の道でだけ実行するものでもよい
* `u` — 変えるテーブルと、その列
* `s` — ソース
* `on` — `ON` の条件
* `cs` — 句の並び -/
theorem step_merge_named {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧ ∀ x ∈ done,
      ∀ t ∈ outerTables f.static.files done, ∀ a ∈ x.visitsTo done (GoogleSql.Tree.current t.table), ∀ u s on cs, a.2.ungated = .dml u (.merge s on cs) → u.name = a.1 →
        (∃ c ∈ cs, c.side = .source) → (∃ c ∈ cs, c.side = .target) →
        (∃ ts, GoogleSql.Tree.current t.table ∈ ts ∧ (x.raw.name, GoogleSql.Tree.openInputNote ts) ∈ d.statementPremises) ∨ (x.isView = true ∧ ∃ y ∈ done, y.names x.raw.name = true) ∨
          (on.isNever = true ∧ ((∀ c ∈ cs, c.side = .target → c.cond.isNever = true) ∨
            ∃ ks ∈ splitColumns t, ∃ k ∈ ks, ∀ c ∈ cs, c.side = .target → c.cond.isNever = true ∨ ∃ v ∈ u.cols, v.id ∈ c.cond.prunes ∧ v.name.toLower = k.toLower)) := by
  obtain ⟨f, ds, done, h1, h2, h3, h4⟩ := step_open_inputs h
  refine ⟨f, ds, done, h1, h2, h3, fun x hx t ht a ha u s on cs hu hn hs hg => ((h4 x hx).1 t ht).imp id fun h5 => h5.imp id fun h5 => ?_⟩
  have key : ∀ k, a.2.sure (viewColumns done) a.1 k = true → GoogleSql.Tree.Dml.filters (viewColumns done) u k (.merge s on cs) = true := fun k hk => by
    rw [← GoogleSql.Tree.Command.sure_ungated, hu] at hk
    simpa [GoogleSql.Tree.Command.sure, hn] using (Bool.and_eq_true_iff.1 hk).2
  have none_ : a.2.sure (viewColumns done) a.1 none = true → on.isNever = true ∧ ∀ c ∈ cs, c.side = .target → c.cond.isNever = true := fun hk => by
    obtain ⟨h6, h7, -⟩ := GoogleSql.Tree.Dml.filters_clauses (key _ hk)
    exact ⟨h7 hs hg, fun c hc hc' => (h6 c hc hc').resolve_right fun h => by obtain ⟨_, -, -, e⟩ := h; cases e⟩
  rcases h5 with h5 | ⟨ks, hks, h5, -⟩
  · exact (none_ (h5 a ha)).imp id .inl
  · rcases h5 a ha with h5 | ⟨k, hk, h5⟩
    · exact (none_ h5).imp id .inl
    · obtain ⟨h6, h7, -⟩ := GoogleSql.Tree.Dml.filters_clauses (key _ h5)
      refine ⟨h7 hs hg, .inr ⟨ks, hks, k, hk, fun c hc hc' => (h6 c hc hc').imp id fun ⟨v, hv, h8, h9⟩ => ⟨v, hv, h8, Option.some.inj h9⟩⟩⟩

/-- 題名: 渡された変換では、設定が絞り込みを要求するノードのテーブルを変える MERGE の、`WHEN NOT MATCHED BY SOURCE` のどの句の条件も、FALSE か、分割の列を絞っている。INSERT の句があれば、`ON FALSE` か、`ON` が絞り、`WHEN NOT MATCHED BY SOURCE` の句が無い。
`WHEN MATCHED` があれば、`ON` が FALSE か絞っているか、INSERT の句が無くて、`WHEN MATCHED` のどの句の条件も FALSE か絞っているか、`WHEN NOT MATCHED BY SOURCE` の句もある。UPDATE と DELETE の条件も、FALSE か、分割の列を絞っている

ノードが自分で作ったテーブルを、その後の文で変えるときも入る（`step_open_inputs`）。一部の道でだけ実行する文も入る。

述べていないこと: スクリプトの CREATE TABLE が要求を付けた、設定に要求の無いテーブル。それについては、文を読むときに同じ規則で断る（`item_filtered`）。文が問い合わせの中でそのテーブルを読むところ（`GoogleSql.Tree.Command.unfiltered` が同じに調べて断るが、渡された変換についての命題は無い）。残った文を BigQuery が受け付けること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 絞り込みを要求するテーブルのノード。例: `p.mart.events` のもの
* `x` — 文を送るノード。`e` 自身でもよい。ビュー、マテリアライズドビューと、ビューを作る操作は除く
* `a` — 文と、文に書かれたテーブルの名前
* `u` — 変えるテーブルと、その列
* `s` — ソース
* `on` — `ON` の条件
* `cs` — 句の並び
* `w` — UPDATE か DELETE の条件
* `sets` — UPDATE が列に入れる値 -/
theorem step_merge_filtered {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, e.raw.filterOn.isSome = true → ∀ x ∈ done, x.shown = false → ∀ a ∈ x.visits, a.1 = e.raw.name →
        (∀ u s on cs, a.2.ungated = .dml u (.merge s on cs) → u.name = a.1 →
          (∀ c ∈ cs, c.side = .target → u.Filtered e.raw.filterOn c.cond ∧ (on.isNever = true ∨ c.cond.nullOnly (u.splits e.raw.filterOn) = false)) ∧
          ((∃ c ∈ cs, c.side = .source) → on.isNever = true ∨ u.Filtered e.raw.filterOn on ∧ (∃ n ∈ s.mentions, GoogleSql.Core.isVariable n = false) ∧ ∀ c ∈ cs, c.side ≠ .target) ∧
          ((∃ c ∈ cs, c.side = .both) → u.Filtered e.raw.filterOn on ∨
            (∀ c ∈ cs, c.side ≠ .source) ∧ ((∃ c ∈ cs, c.side = .target) ∨ ∀ c ∈ cs, c.side = .both → u.Filtered e.raw.filterOn c.cond))) ∧
        ∀ u w, (a.2.ungated = .dml u (.delete w) ∨ ∃ sets, a.2.ungated = .dml u (.update w sets)) → u.name = a.1 → u.Filtered e.raw.filterOn w := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he hq x hx hv a ha hn => ?_⟩
  have key : a.2.unfiltered e.raw.name e.raw.filterOn = false := Bool.eq_false_iff.2 fun hu => by
    obtain ⟨_, hc, -⟩ := hd.fits
    unfold crossFault? at hc
    have hc := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).1
    have hc := List.findSome?_eq_none_iff.1 hc e he
    rw [ite_eq_right (by simp [Option.isSome_iff_ne_none.1 hq])] at hc
    refine List.find?_eq_none.1 (Option.map_eq_none_iff.1 hc) x hx ?_
    simp only [Bool.and_eq_true]
    exact ⟨by simp [hv], List.any_eq_true.2 ⟨a, ha, by unfold breaksDemand; simp [hn, hu]⟩⟩
  have own : ∀ u y, a.2.ungated = .dml u y → u.name = a.1 → GoogleSql.Tree.Dml.unfiltered u e.raw.filterOn y = false := fun u y hy hu => by
    unfold GoogleSql.Tree.Command.unfiltered at key
    simpa [hy, hu, hn] using (Bool.or_eq_false_iff.1 key).1
  refine ⟨fun u s on cs hu hn => GoogleSql.Tree.Dml.unfiltered_clauses (own u _ hu hn), fun u w hu hn => u.filtered_of ?_⟩
  rcases hu with hu | ⟨sets, hu⟩ <;> exact own u _ hu hn

/-- 題名: 渡された変換では、文が、LIKE、COPY、CLONE の元の分割とクラスタ化に求めることに、引き継ぎをどれだけたどった先でも、パイプラインのノードのテーブルは反しない。先が、分割を求められる、パイプラインの外のテーブルなら、それが、外部で確認する前提に挙がっている

求めることは、ALTER が変える列が使われていないことか、分割されていることである（`GoogleSql.Tree.Need`）。どの文が何を求めるかは、`GoogleSql.Tree.altered_taken`、`GoogleSql.Tree.created_needs`、`GoogleSql.Tree.optioned_needs` が述べる。dbt の seed のテーブルは分割されないので、分割を求められない（`filesBreak`）。

述べていないこと: ノードの成果物とスクリプトから読んだこと（`Done.leaves`、`RawNode.layout`）が、BigQuery のテーブルのとおりであること。たどった先が外のテーブルで、ALTER が列を変えるとき、その列が使われていないこと。
これは、その ALTER の前提（`GoogleSql.Tree.alterNote`）が言う。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE TABLE t LIKE s; ALTER TABLE t DROP COLUMN a` を送るノード
* `x` — 元のテーブルと、求めることの一覧
* `n` — 求めることの 1 つ
* `y` — たどった先のテーブルと、そこで求めること -/
theorem step_needs {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ x ∈ e.assumed, ∀ n ∈ x.2.2, ∀ y, Follows done (x.1, n) y → filesBreak f.static.files y = false ∧ (∀ e' ∈ done, e'.breaksNeed y = false) ∧
        ∀ timed, y.2 = .split timed → (∀ e' ∈ done, e'.makes y.1 = false) → (e.raw.name, splitNote y.1 timed) ∈ d.statementPremises := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he x hx n hn y hy => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  exact (needs_sound (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).1).2 he hx hn hy).imp id (.imp id fun h timed ht hm => hd.taken (h timed ht hm))

/-- 題名: 渡された変換のどのスクリプトでも、始まるときに在るかもしれないテーブルを置き換える CREATE OR REPLACE TABLE が求める分割とクラスタ化は、読み終えたノードが、求めるものとして持つ

そのような文は、CLONE でも一時テーブルでもなく、スクリプトがその前に作っても消してもいないテーブルを置き換えるものである（`Tree.Scope.Meets`）。求めるものは、文が作るテーブルの分割とクラスタ化で
ある。渡された変換では、それが、残るテーブルと比べてある（`step_replaced`）。

述べていないこと: dbt のノードで、ツールが自分のテーブルを作る文の前に何も送らないとき、自分のテーブルについて求めるものは、比べない（`Done.expects`）。ALTER の列の変更を、Flowtract が置き換えの文として書いたもの。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ
* `ddl` — テーブルを作るか消す文かどうか
* `c` — CREATE TABLE の文。例: `CREATE OR REPLACE TABLE p.d.t (…) PARTITION BY d`
* `joined` — ソースの行に値を足す変数のテーブル
* `t` — 文の後の、そのテーブル -/
theorem step_asked {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
        ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z → ∀ ddl c joined, z.item.kind = .statement ddl →
          z.item.raw (d.treeDecls f.contracts).env z.before z.answer = .ok (.create c, joined) → z.before.Meets c →
          ∃ t, z.does.2.table? c.name = some t ∧ (c.name, t.form) ∈ e.replaced := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, ha⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp z hz ddl c joined hk hr hc => ?_⟩
  obtain ⟨cs, s, hj, hkept, -⟩ := ha path before texts hp
  obtain ⟨t, h1, h2⟩ := GoogleSql.Tree.item_asked hz.does hk hr hc
  exact ⟨t, h1, hkept.replaced (hz.carry (p := (·.replaced)) GoogleSql.Tree.item_kept (fun _ => rfl) hj h2)⟩

/-- 意味: 読んだ文 `z` が、対象の種類を書く文（DROP、GRANT、ALTER や、ビュー、外部テーブル、モデルを作る文など。`RawStmt.object?`）なら、対象は、`kindOf` が対象の種類を挙げるときには、文に書かれた種類のものであり、
モデルを作るか消す文なら、`other` が、その名前のほかのものを挙げないこと。 -/
def NamesKind (env : GoogleSql.Tree.Env) (kindOf other : String → Option String) (z : ReadItem) : Prop :=
  ∀ ddl st joined, z.item.kind = .statement ddl → z.item.raw env z.before z.answer = .ok (st, joined) → ∀ x, st.object? = some x →
    (∀ k, kindOf x.1 = some k → x.2 = k) ∧ (x.2 = "MODEL" → other x.1 = none)

/-- 題名: 渡された変換のどのスクリプトでも、DROP、GRANT、ALTER と、ビュー、外部テーブル、モデルを作る文の対象は、プロジェクトから種類が分かるなら、文に書かれた種類のものである

`done` は、変換を作った、読み終えたノードの並びである。プロジェクトから分かる種類（`kindOf?`）は、成果物のノードの種類と、スクリプトが残すテーブル、ビュー、外部テーブル、モデルから決まる。

述べていないこと: ノードの種類が、BigQuery にあるもののとおりであること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `GRANT …` を送るノード
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `GRANT …` -/
theorem step_kinds {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z →
            NamesKind (d.treeDecls f.contracts).env (kindOf? f.static.report.reading.besides f.static.content.nodes (makersOf f.static.report.reading.writers f.static.content.nodes done) done) (otherThan? f.static.report.reading.besides f.static.content.nodes (makersOf f.static.report.reading.writers f.static.content.nodes done) done) z := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp z hz ddl st joined hk hr x hx => ?_⟩
  obtain ⟨_, s, hj, hs, -⟩ := h2 path before texts hp
  have hx := GoogleSql.Tree.item_object hz.does hk hr hx
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  exact kinds_sound (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).2 he (hs.kinds ((hj.noted hz).2 x hx))

/-- **What DROP does to what has the name**, by its kind. That another kind makes it fail with IF EXISTS as well is an observation (`kindFault?`).

意味: `object` の種類を書く DROP の文の後に、その名前で在るもの。`stands` は、文の前に在るものの種類。`quiet` は、IF EXISTS と書かれていること。「なし」は、文が失敗すること。 -/
def dropOn (object : String) (quiet : Bool) (stands : Option String) : Option (Option String) :=
  match stands with
  | none => if quiet then some none else none
  | some k => if k = object then some none else none

/-- **No DROP fails on what the run before left.** This is about every script of the pipeline, a hook and `pre_operations` included, and about every name that the project makes: the own one of the node, a table
beside it, and what another node makes.

題名: 渡された変換のどのスクリプトの、どの DROP の文も、前の実行がその名前に残したもののために失敗することは無い

プロジェクトがその名前に残すもの（`kindOf?`）は、文の書く種類のものである。だから、`DROP VIEW IF EXISTS` の後に同じ名前のテーブルを作る操作や、テーブルのノードの前に `DROP VIEW IF EXISTS` を、
ビューのノードの前に `DROP TABLE IF EXISTS` を送るフックは、渡されない。
初めの実行では成功しても、次の実行からは、いつも失敗するからである。

述べていないこと: `kindOf?` が種類を答えない名前のもの。それは、宣言されたソース、依存閉包の外の操作が作るもの、Dataform のアサーション、読み取りが種類を知らないノード、プロジェクトの
どこにも無い名前である。プロジェクトの外の誰かが、その名前に別の種類のものを置いていないこと。途中で失敗した実行が残したもの。どちらも、文が成功することを確かめる前提が挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `DROP VIEW IF EXISTS …` を送るノード
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `DROP VIEW IF EXISTS p.d.v`
* `ddl` — テーブルを作るか消す文かどうか
* `object`、`quiet`、`name`、`mode` — 文に書かれた種類、IF EXISTS、名前、CASCADE など
* `joined` — ソースの行に値を足す変数のテーブル
* `k` — 前の実行が、その名前に残したものの種類。例: `TABLE` -/
theorem step_drops {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z → ∀ ddl object quiet name mode joined, z.item.kind = .statement ddl →
            z.item.raw (d.treeDecls f.contracts).env z.before z.answer = .ok (.drop object quiet name mode, joined) →
              ∀ k, kindOf? f.static.report.reading.besides f.static.content.nodes (makersOf f.static.report.reading.writers f.static.content.nodes done) done (GoogleSql.Tree.pathName name) = some k → dropOn object (quiet.getD false) (some k) = some none := by
  obtain ⟨f, ds, done, h1, h2, h3, h4⟩ := step_kinds h
  refine ⟨f, ds, done, h1, h2, h3, fun e he hq => ?_⟩
  obtain ⟨h5, h6⟩ := h4 e he hq
  refine ⟨h5, fun path before texts hp z hz ddl object quiet name mode joined hk hr k hk' => ?_⟩
  have := (h6 path before texts hp z hz ddl _ joined hk hr _ rfl).1 k hk'
  simp only [dropOn]
  rw [ite_eq_left this.symm]

/-- **No CREATE TABLE stands on the name of something else.** CREATE OR REPLACE TABLE does not take the place of a view, a materialized view, an external table or a model, and
CREATE TABLE IF NOT EXISTS leaves it.

題名: 渡された変換のどのスクリプトでも、CREATE TABLE の文が作るほかのテーブルの名前には、プロジェクトから種類が分かるなら、テーブルが在る

「ほかのテーブル」は、名前がノード自身のものでないテーブルである。だから、フックが `CREATE OR REPLACE TABLE` で書く名前に、プロジェクトがビュー、マテリアライズドビュー、外部テーブル、モデルを作っていることは無い。

述べていないこと: ノード自身の名前のテーブルを作る文のこと（ビューについては `step_named_once`）。`kindOf?` が種類を答えない名前のもの（`step_drops` と同じ）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: 前後の文でログのテーブルを作るノード
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `CREATE OR REPLACE TABLE p.d.log …`
* `ddl` — テーブルを作るか消す文かどうか
* `c` — 文を読んだもの
* `joined` — ソースの行に値を足す変数のテーブル
* `k` — プロジェクトが、その名前に残すものの種類 -/
theorem step_creates {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z → ∀ ddl c joined, z.item.kind = .statement ddl →
            z.item.raw (d.treeDecls f.contracts).env z.before z.answer = .ok (.create c, joined) → c.view = false → c.name ≠ e.raw.name →
              ∀ k, kindOf? f.static.report.reading.besides f.static.content.nodes (makersOf f.static.report.reading.writers f.static.content.nodes done) done c.name = some k → k = "TABLE" := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp z hz ddl c joined hk hr hv hn k hk' => ?_⟩
  obtain ⟨_, s, hj, hs, -⟩ := h2 path before texts hp
  have ht : z.before.target = e.raw.name := hz.target.trans (by cases hp <;> rfl)
  have hx := GoogleSql.Tree.item_creates hz.does hk hr hv (ht ▸ hn)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  exact ((kinds_sound (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).2 he (hs.kinds ((hj.noted hz).2 _ hx))).1 k hk').symm

/-- **No model that a statement makes is missing** in what is recorded of the node.

題名: 渡された変換のどのスクリプトでも、文が作るか消すモデルは、読み終えたそのノードの、作るモデルの一覧にあり、ALTER MODEL と EXPORT MODEL の対象は、そのノードの変えるモデルの一覧にある

作るモデルの一覧から、ほかのノードの DROP や CREATE が、同じ名前の別の種類のものに当たらないことを見る（`step_drops`、`step_creates`）。使うモデルを、作るノードが先に作ることは、`step_makers` と `step_made_first` が言う。

述べていないこと: 読んだ文の並びが、書いた文のすべてであること（`step_reads`、`step_around`）。文の名前の書き方が違うのに、BigQuery では同じモデルであること。関数の本体や、宣言されていないノードが使うモデル。使うモデルが、作るノードの文の後に在ること（`step_models_there`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE MODEL …` を送る操作
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `CREATE MODEL …`
* `ddl` — テーブルを作るか消す文かどうか
* `st` — 文を読んだもの
* `joined` — ソースの行に値を足す変数のテーブル
* `x` — モデルの名前と、作るか消すものかどうか -/
theorem step_models_told {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z → ∀ ddl st joined, z.item.kind = .statement ddl →
            z.item.raw (d.treeDecls f.contracts).env z.before z.answer = .ok (st, joined) →
              ∀ x ∈ st.models, x.2 ∈ if x.1 = true then e.models else e.altered := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp z hz ddl st joined hk hr x hx => ?_⟩
  obtain ⟨_, s, hj, hs, -⟩ := h2 path before texts hp
  have := hs.told.1 (hz.carry (p := (·.told)) GoogleSql.Tree.item_told (fun _ => rfl) hj (GoogleSql.Tree.item_models hz.does hk hr hx))
  obtain ⟨b, k⟩ := x
  rcases List.mem_append.1 this with h | h
  · obtain ⟨_, h, e⟩ := List.mem_map.1 h; cases e; exact h
  · obtain ⟨_, h, e⟩ := List.mem_map.1 h; cases e; exact h

/-! ## The texts of settings -/

/-- **Every node of the closure was read from an entry that gives no reason to refuse it.** Each rule of the reading that adds a reason
(`Adapter.Dbt.model_unknown_or_feature_unsupported` and the like) therefore says something about every delivered translation.

題名: 渡された変換では、依存閉包のどのノードも、渡された成果物の要素から読み取ったもので、その要素に、読み取りの規則が挙げる、対応範囲外の理由は 1 つも無い

ノードの名前、種別、SQL、宣言された更新と、送るジョブは、その要素から作ったものである。送るジョブの前には、呼ぶ関数を定義するほかのノードの SQL だけを加える（`Adapter.EntrySettled`）。
ビューの前後の文がほかのテーブルを書くなら、その要素からは、ビューと、その文だけを持つノードとの 2 つを作り、送るジョブをそのどちらかに置く（`Adapter.RawNode.SettledBy`）。
そこで、読み取りの規則が「当てはまればノードを対応範囲外にする」と述べる命題のどれからも、渡された変換のノードの要素にはそれが当てはまらないことが従う。

述べていないこと: 名前が同じ要素が、成果物に 1 つしか無いこと。プログラムが作るテーブル、実行時に SQL を作るテーブル、dbt の関数では、要素から作ったノードと、送るジョブが同じこと（これらについては、断る理由が無いことだけを述べる）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの -/
theorem step_entries {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) →
      Adapter.EntrySettled { operation := Cli.Operation.read.name, options := readOptions i.read.options, artifacts := i.read.artifacts } raw := by
  obtain ⟨hd, rep, hr, -, -, hu⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  exact ⟨rep, hr, fun raw hraw hn => Adapter.settled_entries hrec hraw (hu raw hraw hn).1⟩

/-- **A node that finds what it wrote beside its own table is the only entry of the artifact in which such a statement is found.** All entries were
looked at: those outside the closure, Python models, custom materializations and the hooks of the project included.

題名: 渡された変換で、ノードが自分の書いたほかのテーブルの内容を後の文で読むなら、成果物のほかのどの要素の SQL の文字列にも、そのテーブルの名前は、読まれるだけの所にしか無い。ノードとほかの要素の CREATE OR REPLACE TABLE は、同じ分割とクラスタ化の句を書く。成果物から実行するもののすべては分からない要素の名前は、ノードに挙がっている

ほかの要素も書くテーブルでは、ノードは、書いた内容を後の文で読まない。読むたびに、宣言した列を持つ任意の行が在るとする（`Tree.onCopies`）。

ほかの要素とは、ノードを読み取った要素（`RawNode.origin`）でない要素である。ビューの前後の文だけを持つノードでは、そのビューの要素から読み取ったものなので、ビューはほかの要素に入らない。

実行するもののすべては分からない要素には、手続きを呼ぶものと、実行時に文を作るものも入る（`Adapter.Writer.unclear`）。

述べていないこと: 文字列から見つけられない書き込み（定数だけからできていない EXECUTE IMMEDIATE の文、成果物に無い手続きの中の文、プログラムの中の文）が無いこと。成果物の要素のすべてが、送る SQL とともに `writers` にあること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `w` — その前後の文が書くほかのテーブル。例: `p.log.runs`
* `x` — 成果物の要素の 1 つ -/
theorem step_alone {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ w ∈ raw.beside,
      (relies n.name n.source w = true → ∀ x ∈ rep.reading.writers, x.name ≠ raw.origin → x.writes w = false) ∧
      (∀ x ∈ rep.reading.writers, x.name = raw.origin → ∀ y ∈ rep.reading.writers, y.name ≠ raw.origin → ∀ l ∈ x.layouts w, ∀ l' ∈ y.layouts w, l = l') ∧
      ∀ x ∈ rep.reading.writers, x.name ≠ raw.origin → x.unclear = true → x.name ∈ raw.unseen := by
  obtain ⟨hd, rep, hr, -, -, -⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  obtain ⟨rep', hr', hb⟩ := step_beside h
  cases hr.symm.trans hr'
  refine ⟨rep, hr, fun n hn => ?_⟩
  obtain ⟨raw, h1, h2, h3⟩ := hb n hn
  refine ⟨raw, h1, h2, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := Adapter.looked_entries hrec h1 w hw
  obtain ⟨-, b1, b2, -⟩ := h3 w hw
  exact ⟨fun hb => a1 (b1 hb), a2 b2, a3⟩

theorem alone_toConfirm (us : List String) (w : String) : GoogleSql.Tree.toConfirm (aloneText us w) = true := by
  refine GoogleSql.Tree.letter_toConfirm (c := 'W') ?_ rfl
  simp only [aloneText, String.toList_append, List.append_assoc]; rfl

theorem replaceable_toConfirm (w : String) : GoogleSql.Tree.toConfirm (replaceableText w) = true := by
  refine GoogleSql.Tree.letter_toConfirm (c := 'I') ?_ rfl
  simp only [replaceableText, String.toList_append, List.append_assoc]; rfl

theorem conflict_toConfirm (us : List String) (w : String) : GoogleSql.Tree.toConfirm (conflictText us w) = true := by
  refine GoogleSql.Tree.letter_toConfirm (c := 'W') ?_ rfl
  simp only [conflictText, String.toList_append, List.append_assoc]; rfl

/-- 題名: 渡された変換では、どのノードが残すテーブルも、どのノードが次の実行の始まりに求めるもの（`Done.expects`）とも、分割とクラスタ化が同じである。dbt で、ツールが前もって比べて消す自分のテーブルは、求めるものに入らない。残すノードが、見つけたテーブルを `CREATE TABLE IF NOT EXISTS` でそのままにしただけなら、求めるノードが見つけるテーブルの分割とクラスタ化を、外部で確認する前提に載せていてもよい

`done` のそれぞれは、送るスクリプトの最後に見えるテーブルと、始まるときに在るかもしれないまま CREATE OR REPLACE TABLE で置き換えるテーブルの、すべてを持つ（`Finished`、`Kept`）。どの文が
何を求めるかは `step_asked` が述べる。テーブルの名前は、大文字と小文字を区別せずに比べる。

述べていないこと: dbt のノードで、ツールが自分のテーブルを作る文の前に何も送らないとき、その文が自分のテーブルに求めること。dbt は、分割かクラスタ化の違う自分のテーブルを、作る前に消す。分割とクラスタ化を引き継いだ、外のテーブルが、実行と実行の間に変わらないこと。ほかの誰かが、その間にテーブルを作り直さないこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 求めるノード。例: `CREATE OR REPLACE TABLE t … PARTITION BY a` を送る操作
* `e'` — 残すノード。`e` と同じでもよい
* `r` — 始まるときに在るテーブルと、求める分割とクラスタ化
* `t` — `e'` のスクリプトの後に見える、同じ名前のテーブル -/
theorem step_replaced {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ e' ∈ done, ∀ r ∈ e.expects f.static.drops, ∀ t ∈ e'.leaves, fold t.name = fold r.1 →
        (t.form = r.2 ∧ r.2.isSome = true) ∨ (e'.passes t = true ∧ (e.raw.name, replaceableText r.1) ∈ d.statementPremises) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he e' he' r hr t ht hn => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  obtain ⟨_, _, _, hp, _⟩ := hd.read e he
  exact (split_sound (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).1).1).2 he he' hr ht hn).imp_right fun hq => ⟨hq.1, hp _ hq.2 (replaceable_toConfirm _)⟩

/-- **What has to be confirmed about the tables written beside a node is delivered.**

題名: 渡された変換では、前後の文が書くほかのテーブルについて外で確認することが、ノードの名前とともに、外部で確認する前提に載っている

どのことを確認するかは `Done.Said` が述べる。書いた内容を後の文が読むテーブルをほかの誰も書かないこと、前から在れば置き換えられるものであること、行の変更が、同時の変更のために失敗しないことである。

述べていないこと: 操作のノードについては、何も述べない。前後の文が書くほかのテーブルを持つのは、テーブルを作るノードだけである（`Adapter.RawNode.writesBeside`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ -/
theorem step_said {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, e.Said ∧ ∀ w,
        (aloneText e.raw.unseen w ∈ e.notes → (e.raw.name, aloneText e.raw.unseen w) ∈ d.statementPremises) ∧
        (replaceableText w ∈ e.notes → (e.raw.name, replaceableText w) ∈ d.statementPremises) ∧
        (conflictText e.raw.unseen w ∈ e.notes → (e.raw.name, conflictText e.raw.unseen w) ∈ d.statementPremises) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he => ⟨hd.said e he, fun w => ?_⟩⟩
  obtain ⟨_, _, _, hp, _⟩ := hd.read e he
  exact ⟨fun h => hp _ h (alone_toConfirm _ w), fun h => hp _ h (replaceable_toConfirm w), fun h => hp _ h (conflict_toConfirm _ w)⟩

/-- 題名: 行を変える文が受け付けられるのは、その対象が、文の前に見えるテーブルの 1 つのときだけである

変数:
* `s` — 文の前に見えるもの
* `t` — 文の対象の写し
* `r` — 照らし合わせた対象 -/
theorem target_there {s : Scope} {t : GoogleSql.Tree.RawTarget} {r : GoogleSql.Tree.Target × GoogleSql.Tree.ScopeTable} (h : s.targetOf t = .ok r) :
    r.2 ∈ s.tables ∧ r.2.name = t.2.1 := by
  unfold GoogleSql.Tree.Scope.targetOf at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · cases h; exact ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
    · cases h

theorem there_toConfirm {t : GoogleSql.Tree.ScopeTable} : ∀ x ∈ t.thereNotes, GoogleSql.Tree.toConfirm x = true := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · refine GoogleSql.Tree.letter_toConfirm (c := 'T') ?_ rfl
    simp only [String.toList_append, List.append_assoc]; rfl
  · unfold GoogleSql.Tree.roundingNotes at hx
    dsimp only at hx
    split at hx
    · cases hx
    · cases List.mem_singleton.1 hx
      refine GoogleSql.Tree.letter_toConfirm (c := 'T') ?_ rfl
      simp only [String.toList_append, List.append_assoc]; rfl

/-- **No table outside the closure is taken to be there without saying so.** What a statement can need is in the scope before it: a table that is not is refused (`target_there`). Before the first
statement of a script the scope has the declared tables the statements write beside the node's own, and on an update the table of the node, nothing else. Of each of the declared ones the report asks
that it is there, with its columns, whatever the statements do with it: also where they read no row of it, as TRUNCATE and an INSERT after it do.

題名: 渡された変換が、最初の文の前から在るとするテーブルは、更新のときのノード自身のテーブルと、文が書く宣言されたほかのテーブルだけで、後者のそれぞれが在り、宣言の列と制限を持つことは、いつも、ノードの名前とともに、外部で確認する前提に載っている

文がその行を読むかどうかにはよらない。宣言されたテーブルの行についての前提（`Verify.schemaHolds`）は、行を読む文があるときだけ、別に加わる。

述べていないこと: 実際のテーブルが在ること。無ければ、書く文は失敗するか、`CREATE TABLE IF NOT EXISTS` が作ったものに書く。その実行は、保証の範囲の外にある。読み飛ばした文（`GRANT`、`ALTER TABLE … SET OPTIONS`）の
対象が在ることは、その文が成功するという前提に含まれる（`step_passed`）。更新のときのノード自身のテーブルについては、`Verify.statePremise` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `t` — 最初の文の前に在るとするテーブル。例: `p.log.runs`
* `x` — それについて外で確かめることの文
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列 -/
theorem step_there {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables, Scripted i d ds cs raw tables ∧
          (∀ t ∈ besideTables raw tables, ∀ x ∈ t.thereNotes, (n.name, x) ∈ d.statementPremises) ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
            ∀ t ∈ before.tables, t ∈ besideTables raw tables ∨ (path = "incremental" ∧ t.name = raw.name)) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn' => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn'
  obtain ⟨sql, hm, hq, h2, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun h => ?_⟩
  obtain ⟨h0, h1, h3⟩ := hd.scripted hf hed h
  refine ⟨e.tables, h0, fun t ht x hx => ?_, fun path before texts hs t ht => ?_⟩
  · obtain ⟨⟨before, texts, hs⟩, -⟩ := h1
    obtain ⟨cs, s, hj, hk, -⟩ := h3 _ _ _ hs
    have h4 : x ∈ before.notes := by
      generalize hp : "create" = path at hs
      cases hs with
      | update => exact absurd hp (by decide +kernel)
      | _ => exact List.mem_flatMap.2 ⟨t, ht, hx⟩
    exact he ▸ h2 x (hk.notes (hj.carry (p := (·.notes)) (fun h _ => GoogleSql.Tree.item_noted h _) (fun _ => rfl) h4)) (there_toConfirm x hx)
  · cases hs with
    | update =>
      rcases List.mem_append.1 ht with ht | ht
      · cases List.mem_singleton.1 ht
        exact .inr ⟨rfl, rfl⟩
      · exact .inl ht
    | _ => exact .inl (by simpa [GoogleSql.Tree.Scope.start, aroundTables] using ht)

/-- **Where all statements of a run are taken to find one content of a table that a node writes, the report says what that rests on.**

題名: 渡された変換が、前後の文の書くテーブルについて、どの文も、ノードの前の同じ内容か、そのノードの書いたものを見つけるとするなら、ほかの誰もそのテーブルを書かないことが、ノードの名前とともに、外部で確認する前提に載っている

ほかの入力テーブルは、読む文ごとに違う内容でありうるとする（`varies`）。前提の文は、実行するもののすべては成果物から分からない、プロジェクトのほかの要素（`RawNode.unseen`）の名前も挙げる。

述べていないこと: その前提が成り立つこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `w` — そのテーブル。例: `p.log.audit`
* `rep` — 成果物の読み取りの報告
* `n` — それを書く、変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード -/
theorem step_steady {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) {w : String} (hw : w ∈ d.steady) :
    ∃ rep, i.reading.report = some rep ∧ ∃ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ w ∈ raw.beside ∧
      relies n.name n.source w = true ∧ (n.name, aloneText raw.unseen w) ∈ d.statementPremises := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨e, he, h1, h2, h3, h4⟩ := hd.steady w hw
  obtain ⟨sql, hm, _, hp, _⟩ := hd.read e he
  obtain ⟨n, hn, e1, e2, -⟩ := hd.made e he
  refine ⟨_, hf.report, n, hn, e.raw, (hf.nodes (e.raw, sql) hm).1, e1.symm, h1, by rw [e1, e2]; exact h4, ?_⟩
  rw [e1]
  exact hp _ ((hd.said e he h2 h3 w h1).1 h4) (alone_toConfirm _ w)

/-- 題名: 渡された変換では、依存閉包のどのノードも、成果物の要素から読み取ったもので、その設定のうち、ツールが文にそのまま書き入れる文字列は、どれも、書き入れる場所を終わらせない

そのとき、文全体の部分は、前の部分、文字列の部分、後の部分をこの順につないだものになる（`GoogleSql.Lex.stands_alone`）。どの設定について言うかは、Dataform では `Adapter.Dataform.TextsAlone`、
dbt では `Adapter.Dbt.TextsAlone` と `Adapter.Dbt.FunctionTextsAlone` が述べる。

述べていないこと: 名前が同じ要素が、成果物に 1 つしか無いこと。ツールが、ほかの設定を文にそのまま書かないこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの -/
theorem step_texts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) →
      Adapter.TextsSettled { operation := Cli.Operation.read.name, options := readOptions i.read.options, artifacts := i.read.artifacts } raw := by
  obtain ⟨rep, hr, hs⟩ := step_entries h
  exact ⟨rep, hr, fun raw hraw hn => Adapter.settled_texts (hs raw hraw hn)⟩

/-- **No node and no input of a delivered translation has a name that means another one where it is written.**

題名: 渡された変換では、依存閉包のどのノードの名前も、それが依存するどのテーブルの名前も、逆引用符で囲めば、1 つの名前として読まれ、その名前自身を表す

依存閉包が読むソースも、どれかのノードの依存先として、ここに入る。

述べていないこと: ツールが、名前を、読み取った文字のまま書くこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの -/
theorem step_names_denote {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → Adapter.NamesDenoted raw := by
  obtain ⟨hd, rep, hr, -, -, hu⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  exact ⟨rep, hr, fun raw hraw hn => Adapter.settled_names hrec hraw (hu raw hraw hn).1⟩

/-- 題名: 渡された変換では、契約が答えた関数と、契約の効果で置き換えた手続きは、既定のプロジェクトが何であっても、変換を作ったどのノードが定義するものとも違う

契約が答えた関数とは、渡された変換の問い合わせが、どれかの場合に呼ぶ外部の処理である（`Rel.callees`）。ノードの定義するもの（`Done.made`）と、契約の効果で置き換えた手続き（`Done.answered`）は、
送るどのスクリプトについても、最後まで読んだときに残っているものを、すべて含む（`Finished`、`Kept`）。

述べていないこと: 本体を読めない関数。計算できない文字列の EXECUTE IMMEDIATE の中の呼び出し。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 定義するノード
* `b` — 場合。例: テーブルはまだ無い
* `x` — 形式モデルのノード
* `r` — その問い合わせ
* `c` — 問い合わせが呼ぶ外部の処理
* `e'` — 契約の効果で置き換えた処理のあるノード
* `n` — その処理の、契約を引いたときの名前
* `g` — 定義される名前。例: `p.mart.load`
* `p`、`q` — それぞれの文を実行するプロジェクト -/
theorem step_answered {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ g ∈ e.made, ∀ p q,
        (∀ b, ∀ x ∈ d.stages.closure b, ∀ r, (∃ cols, x.2 = .view r cols) ∨ (∃ cols, x.2 = .result r cols) → ∀ c ∈ r.callees, GoogleSql.resolved p c.fn ≠ GoogleSql.resolved q g) ∧
        ∀ e' ∈ done, ∀ n ∈ e'.answered, GoogleSql.resolved p n ≠ GoogleSql.resolved q g := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he g hg p q => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  obtain ⟨h1, h2⟩ := contract_apart (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).2 he hg p q
  refine ⟨fun b x hx r hr c hk => ?_, h2⟩
  obtain ⟨k, hm, rfl⟩ := step_contracted h b x hx r hr c hk
  obtain ⟨cs, hcs, ha, hu, -⟩ := step_contracts h
  cases hf.contracts.symm.trans hcs
  obtain ⟨n, hn, hk⟩ := hu k hm
  obtain ⟨e', he', hs⟩ := hd.calls n hn
  exact h1 k ((ha k).2 (.inl hm)) e' he' (hs ▸ hk)

/-- 題名: 渡された変換では、文が加える外部キーの指すテーブルの列は分かっていて、キーの列と数も型も同じであり、それを作るほかのノードのどれについても、その列の主キーが無いとは分かっていない

外部キーは、送るどのスクリプトについても、最後まで読んだときにキーについて分かっていること（`Done.keys`）から取り出す（`Finished`、`Kept`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 外部キーを加える文のあるノード
* `r` — 文が指すテーブルの名前、列の番号、キーの列の型、テーブルの列
* `cols` — そのテーブルの列
* `e'` — そのテーブルを作る、ほかのノード
* `p` — 実行の種類の 1 つで、主キーについて分かっていること -/
theorem step_references {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ r ∈ e.references, ∃ cols, r.2.2.2 = some cols ∧ GoogleSql.Tree.referenceFault? r.1 cols r.2.1 r.2.2.1 none = none ∧
        ∀ e' ∈ done, e'.raw.name ≠ e.raw.name → e'.makes r.1 = true → ∀ p ∈ e'.primaries r.1, GoogleSql.Tree.referenceFault? r.1 cols r.2.1 r.2.2.1 p = none := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  exact ⟨f, ds, done, hf.made, hds, hd, fun e he r hr => references_fit (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1 he hr⟩

/-- 題名: 渡された変換で使った契約の相手が、既定のプロジェクトが何であれ、変換を作ったどれかのノードの文が作る、本体を読まない関数と同じなら、契約は、その関数を作った文そのものを述べていて、契約の形はその関数の種類（普通の関数、集計の関数、表関数）に合い、契約の型は、文の書いた型のすべてと合う

述べていないこと: 関数が契約を満たすこと。文の本体が呼ぶ別の関数や、読むテーブルが変わったこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 関数を作る文のあるノード
* `g` — 関数の名前と、作った文
* `c` — 使った契約
* `e'` — 契約の相手を呼ぶノード
* `p`、`q` — それぞれの文を実行するプロジェクト -/
theorem step_defined {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ g ∈ e.unread, ∀ c ∈ f.contracts, ∀ e' ∈ done, c.callee ∈ e'.calls → ∀ p q, GoogleSql.resolved p c.callee.fn = GoogleSql.resolved q g.1 →
        ∃ text, g.2 = some text ∧ definitionOf? c.callee.variant = some text ∧ formFits c.form text = true ∧ TypesStated c text := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he g hg c hc e' he' hu p q hn => ?_⟩
  obtain ⟨_, hx, -⟩ := hd.fits
  unfold crossFault? at hx
  exact contract_defined (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hx).2).2).2).2).2).1 he (List.mem_append_left _ hg) hc he' hu hn

/-- **No contract about a function that reads what the pipeline makes.** This is on the path of the product, for every delivered translation. That no name in a body is missed is
`GoogleSql.Tree.names_shown`; its premise about the descriptors is part of the conclusion here.

題名: 渡された変換で使った契約の相手が、既定のプロジェクトが何であれ、変換を作ったどれかのノードの文が作る、本体を読まない関数と同じなら、その関数と、呼ぶ関数を何段でもたどって着くどの関数についても、変換を作ったノードの文が作る定義の本体は、何を読むかが決まり、プロジェクトのノードが書くテーブルやビューを読まず、依存閉包の外の要素が作るか、変えるか、消しうる関数を、受け付けるフックの関数を除いて、呼ばない

SQL でない言語の関数やリモートの関数では、「何を読むかが決まる」とは言わない。`ns` は、その言語だけになる。その関数が読むものと、プロジェクトのどのノードも作らない関数が読むものは、外部で確認する前提に挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 関数を作る文のあるノード
* `g` — 関数の名前と、作った文
* `c` — 使った契約
* `e'` — 契約の相手を呼ぶノード
* `p`、`q` — それぞれの文を実行するプロジェクト
* `r` — 契約の相手から着く関数
* `b` — その定義
* `ns` — 定義の本体に書かれた名前
* `t` — 本体に書かれたテーブルの名前
* `w` — プロジェクトのノードが書くテーブルかビュー
* `k` — 本体が呼ぶ関数
* `x` — 依存閉包の外の作り手 -/
theorem step_unwritten {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ds.syntaxKinds = GoogleSql.Analyzer.pinnedKinds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ g ∈ e.unread, ∀ c ∈ f.contracts, ∀ e' ∈ done, c.callee ∈ e'.calls → ∀ p q, GoogleSql.resolved p c.callee.fn = GoogleSql.resolved q g.1 →
        (∃ b ∈ bodiesOf (hookFunctions f.static.report.reading.writers f.static.content.nodes) done, b.1 = g.1) ∧
        ∀ r, Reached (bodiesOf (hookFunctions f.static.report.reading.writers f.static.content.nodes) done) c.callee.fn r → ∀ b ∈ bodiesOf (hookFunctions f.static.report.reading.writers f.static.content.nodes) done, GoogleSql.mayName r b.1 = true →
          ∃ ns, b.2 = some ns ∧ GoogleSql.Tree.unclear? ns = none ∧ (∀ t ∈ GoogleSql.Tree.bodyTables ns, ∀ w ∈ writtenTables f.static.content.nodes done, mayRead t w = false) ∧
            ∀ k ∈ GoogleSql.Tree.routineNames ns, ∀ x ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, x.Makes (.routine k) → (∀ e ∈ done, e.raw.origin ≠ x.entry.name) →
              accepted (hookFunctions f.static.report.reading.writers f.static.content.nodes) x.entry (.routine k) = true := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, fixed_kinds hf.made hds, hd, fun e he g hg c hc e' he' hu p q hn => ?_⟩
  obtain ⟨_, hx, -⟩ := hd.fits
  unfold crossFault? at hx
  exact contract_reads (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hx).2).2).2).2).1 he (List.mem_append_left _ hg) hc he' hu
    (GoogleSql.mayName_iff.2 (.inr ⟨p, q, hn⟩))

/-- **No contract stands for a definition of the project that was not read.** `step_makers` says that whatever makes a function ends before the function is used. It leaves room for an entry that is not verified with the
pipeline: a hook, or an operation behind an assertion. What such an entry makes is no matter of a contract, but for the hooks of `step_hooked`.

題名: 渡された変換で、契約で読んだ関数と、契約の効果で置き換えた手続きを、依存閉包の外の要素（プロジェクト全体のフックも）が作るか、変えるか、消しうることは無い。例外は、契約で読んだ関数について、dbt がどのモデルよりも先に動かすフックのうち、受け付ける関数（`hookFunctions`）を作るだけのものである。それについては `step_hooked` が述べる

作り手の一覧と、作りうることの述べ方は、`step_makers` と同じである。

述べていないこと: 要素の文字列に無い作り方（`Adapter.Writer.unclear`）。それは、変換の警告が、要素の名前を挙げる（`step_told`）。プロジェクトの外で作られるもの。契約の前提として外部で確認する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 呼ぶノード
* `n` — 呼ばれる関数か手続きの名前
* `x` — 作り手
* `e'` — 読み終えたノードの 1 つ -/
theorem step_waits {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ n, n ∈ e.calls.map (·.fn) ∨ n ∈ e.answered → ∀ x ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, x.Makes (.answered n) → (∀ e' ∈ done, e'.raw.origin ≠ x.entry.name) →
        n ∈ e.calls.map (·.fn) ∧ accepted (hookFunctions f.static.report.reading.writers f.static.content.nodes) x.entry (.answered n) = true := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he n hn x hx hm ho => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  exact contract_waits (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).2).1 he hn hx hm ho

/-- **A function that a hook makes before the models is used by its statement only.** The hook is no node of the closure, so its statement is taken from the text of the artifact, by its words.

題名: 渡された変換で使った契約の相手が、既定のプロジェクトが何であれ、受け付けるフックの作る関数と同じなら、契約は、フックのその文そのものを述べていて、契約の形は関数の種類に合い、契約の型は文の書いた型のすべてと合う。渡されたどのコンパイル結果でも、その関数を作りうる要素は、その文を持つそのフックだけである。本体に書かれた名前は、何を読むかが決まり、プロジェクトのノードが書くテーブルやビューではない。実行でフックが動くことは、外部で確認する前提に載っている

どの種類の実行でもフックが関数を作ることは、`step_hooks` が述べる。

述べていないこと: 渡されていないコンパイル結果で、フックの文が同じこと（`step_hooks_named` の警告が挙げる）。フックが成功すること。dbt は、フックが失敗しても、モデルを動かすことがある。本体に書かれた名前は、文字列の語から取り出したもので、構文解析器の答えではない。取り出しに漏れが無いことは、証明していない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `x` — フックが先に作る関数
* `c` — 使った契約
* `e` — 契約の相手を呼ぶノード
* `p`、`q` — それぞれの文を実行するプロジェクト
* `y` — その関数を作りうる要素。例: 全件更新のコンパイル結果にある同じフック
* `t` — 本体に書かれたテーブルの名前
* `w` — プロジェクトのノードが書くテーブルかビュー -/
theorem step_hooked {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ x ∈ hookFunctions f.static.report.reading.writers f.static.content.nodes, ∀ c ∈ f.contracts, ∀ e ∈ done, c.callee ∈ e.calls → ∀ p q, GoogleSql.resolved p c.callee.fn = GoogleSql.resolved q x.name →
        definitionOf? c.callee.variant = some x.text ∧ formFits c.form x.text = true ∧ TypesStated c x.text ∧ (e.raw.name, hookNote x.hook x.name) ∈ d.statementPremises ∧
          (∀ y ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, y.Makes (.routine x.name) → x ∈ startFunctions y.entry ∧ y.entry.name = x.hook) ∧
          GoogleSql.Tree.unclear? x.names = none ∧ ∀ t ∈ GoogleSql.Tree.bodyTables x.names, ∀ w ∈ writtenTables f.static.content.nodes done, mayRead t w = false := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun x hx c hc e he hu p q hn => ?_⟩
  obtain ⟨_, hr, -⟩ := hd.fits
  unfold crossFault? at hr
  have hn' := GoogleSql.mayName_iff.2 (.inr ⟨p, q, hn⟩)
  have hm : (x.name, some x.text) ∈ e.unreadFor (hookFunctions f.static.report.reading.writers f.static.content.nodes) c := by
    unfold Done.unreadFor
    rw [ite_eq_left (List.contains_iff_mem.2 hu)]
    exact List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h1 := Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hr).2).2).2
  obtain ⟨text, h2, h3, h7, h9⟩ := contract_defined (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 h1.2).2).1 he hm hc he hu hn
  cases h2
  have hb : (x.name, some x.names) ∈ bodiesOf (hookFunctions f.static.report.reading.writers f.static.content.nodes) done := List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨ns, h4, h5, h6, -⟩ := (contract_reads (Option.or_eq_none_iff.1 h1.2).1 he hm hc he hu hn').2 _ .self _ hb hn'
  cases h4
  exact ⟨h3, h7, h9, hd.hooked (hook_told he hc hu hx hn'), (hookFunctions_alone hx).2, h5, h6⟩

/-- 題名: 渡された変換で、関数を作る文を述べる契約を使ったなら、変換を作ったどれかのノードの文か、受け付けるフックの文が、その名前でありうる関数を作る

一時的な関数は除く。相手が一時的な関数の契約は、関数のコードに結び付く。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `c` — 使った契約
* `e'` — 契約の相手を呼ぶノード
* `x` — フックが先に作る関数 -/
theorem step_present {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ c ∈ f.contracts, ∀ e' ∈ done, c.callee ∈ e'.calls → isTempFunction c.callee.fn = false → (definitionOf? c.callee.variant).isSome = true →
        (∃ e ∈ done, ∃ g ∈ e.unread, GoogleSql.mayName c.callee.fn g.1 = true) ∨ ∃ x ∈ hookFunctions f.static.report.reading.writers f.static.content.nodes, GoogleSql.mayName c.callee.fn x.name = true := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun c hc e' he' hu ht hv => ?_⟩
  obtain ⟨_, hx, -⟩ := hd.fits
  unfold crossFault? at hx
  exact definition_present (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hx).2).2).2).2).2).2).1 hc he' hu ht hv

/-- **No object the closure uses is made by the project after the node, or at an undeclared time.**

題名: 渡された変換では、閉包のノードが使うことになりうる関数、手続き、モデル、ビューを、成果物のほかの要素が作るか、変えるか、消しうるなら、その要素は、宣言された依存から先に終わり、どの種類の実行でも作る。1 つの問い合わせだけを送るノード自身は、使うものを作らない

直接に使うものは、文の答えが挙げる関数、手続き、モデルと、SQL の字面が挙げるものと、読むビューである（`Done.usesNow`）。使う関数の本体や、ビューが、また使うものも、深さを問わずに数える（`Adapter.Uses`）。作りうることは、
探し方によらずに述べてある（`Adapter.Maker.Makes`）。文の並びを送るノードの、自身の作るものは、`step_made_first` が、文ごとに述べる。
先に終わる要素は、作成、全件更新、増分更新のどれでも、その名前の `CREATE` を送る（`Adapter.Provides`、`Adapter.Settled`）。どのモデルよりも先に動く要素（`on-run-start`）も、同じである。ある種類の実行だけが作るものを、作らない実行で使えば、初回には無く、次からは前の実行のものだからである。作り手には、成果物のどの要素も、どのノードも在る（`Adapter.makers_cover`）。

述べていないこと: 手続きを呼ぶ要素や、実行時に文を作る要素のように、することのすべては文字列に無いもの（`Adapter.Writer.unclear`）。これは、使うものとともに、外部で確認する前提に挙げる（`step_told`）。
プロジェクトの外の変更。先に作られるものが、契約のとおりであること。種類ごとに送る文（`Adapter.RawNode.textsOn`）が、成果物のその種類のコンパイル結果のものであること。dbt のプロジェクトのフックについては、`step_hooks` が述べる。渡されていないコンパイル結果のコードは、外部で確認する（`step_hooks_named`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 使うノード
* `o` — 使うことになりうるもの。例: モデル `p.ml.churn`
* `x` — 作り手。閉包の中のものも、外のものも含む。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem step_makers {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ o, ∀ x ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, x.Makes o →
        (x.entry.name ≠ e.raw.origin → Adapter.Uses (makersOf f.static.report.reading.writers f.static.content.nodes done) (e.usesNow f.static.content.nodes done) o →
          Adapter.Before f.static.content.nodes e.raw x ∧ Adapter.Provides f.static.content.nodes x o) ∧
        (x.entry.name = e.raw.origin → queryOnly e.raw = true → ∀ p ∈ e.usesNow f.static.content.nodes done,
          ¬Adapter.Uses (Adapter.others (makersOf f.static.report.reading.writers f.static.content.nodes done) e.raw) [p] o) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he o x hx hm => ?_⟩
  obtain ⟨h1, h2⟩ := makers_ordered hd.ordered he hx hm
  refine ⟨h1, fun hn hq p hp ho => ?_⟩
  have := h2 hn (p, []) (by rw [Done.meets, hq]; exact List.mem_map.2 ⟨p, hp, rfl⟩) ho
  cases o <;> simp [Adapter.Made.among] at this

/-- **A delivered pipeline has no table or view and model of one name.** BigQuery keeps no table beside a model of the same name in one dataset (observed; `Adapter.OneName`).

題名: 渡された変換のどのノードについても、その使うことになりうるモデルの名前では、プロジェクトのどの要素もテーブルもビューも作らず、その作るテーブルとビューの名前では、どの要素もモデルを作らない

名前は、書かれた形で比べ、省かれた部分は合うとし、大文字と小文字は区別しない（`Adapter.Made.named`）。作るものは、操作でないノードと、`CREATE` の文に書かれたものである（`Adapter.created_listed`）。

述べていないこと: `CREATE` の文に書かれない作り方（`LOAD DATA`、名前の変更、プログラム、実行時に作る文）。プロジェクトの外の作るもの。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — ノード
* `m` — モデルの名前。例: `p.ml.churn`
* `t` — テーブルかビューの名前 -/
theorem step_kinds_apart {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done,
        (∀ m, Adapter.Uses (makersOf f.static.report.reading.writers f.static.content.nodes done) (e.usesNow f.static.content.nodes done) (.model m) →
          ∀ t ∈ Adapter.tablesOf (makersOf f.static.report.reading.writers f.static.content.nodes done) f.static.content.nodes, (Adapter.Made.model m).named t = false) ∧
        ∀ t ∈ e.raw.tablesMade, ∀ m ∈ Adapter.modelsMade (makersOf f.static.report.reading.writers f.static.content.nodes done), (Adapter.Made.model t).named m = false := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  exact ⟨f, ds, done, hf.report, hds, hd, fun e he => made_names_apart hd.ordered he⟩

end Flowtract.Translate
