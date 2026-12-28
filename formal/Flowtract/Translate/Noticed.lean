import Flowtract.GoogleSql.Tree.Script.Expiries
import Flowtract.Translate.Copied
import Flowtract.Translate.Names

/-!
# Flowtract.Translate.Noticed — what a delivered translation does not contain

Two checks of the conversion refuse a script: that of an expiration of partitions written in a statement around a query (`checkScopes`), and that of a call which BigQuery
can resolve to another function than the one that was read (`miswritten?`, `declaredTwice?`). Here is said, without the checks, what no script of a delivered translation has.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-- **No statement around a query makes partitions expire unnoticed.**

題名: 渡された変換では、操作のほかのノードのどの文も、分割の期限を設定しない

分割の期限を付けると、古い分割の行は、文が無くても消える。操作のほかのノードでは、文に書かれた期限は、テーブルの内容についての証明に入らないので、断る。設定の名前は、大文字と小文字を区別せずに調べ、値は問わない。期限を NULL で無くす文も入る。
設定に書かれた期限（ツールが自分の文に書くもの）は、別に、設定から読んで行の消えうるものとして扱うので、ここでは、文から除いてある（`Desk.view`）。

除くもの: テーブルが必ず在るか、前の文がもう作ったために、何もしない CREATE TABLE IF NOT EXISTS（`Scope.does` の成り立たないもの）。

述べていないこと: 操作の文。そこでは期限を受け付け、テーブルのどの行も消えうるとする。文でなく、契約の述べる処理が付ける期限。文に書かずに、LIKE、COPY、CLONE の元のテーブルから引き継ぐ期限。宣言された元については `step_copied` が、ほかの元については `step_taken` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文
* `ddl` — テーブルを作るか消す文かどうか
* `st` — 答えのとおりの文。例: `ALTER TABLE p.d.t SET OPTIONS (partition_expiration_days = 3)`
* `joined` — ソースの行に値を足す変数のテーブル
* `c` — CREATE TABLE の文 -/
theorem step_no_expiry {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → raw.kind ≠ .operation → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z → ∀ ddl st joined, z.item.kind = .statement ddl →
          z.item.raw (d.treeDecls cs).env z.before z.answer = .ok (st, joined) → (∀ c, st = .create c → z.before.does c) →
            ¬ GoogleSql.Tree.ExpiryWritten st.tableOptions := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq hk => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht z hz ddl st joined hd hr hi he => ?_⟩
  obtain ⟨commands, s, own, hj, ⟨e, extra, scopes, -, hm, hc⟩, -⟩ := hp path before texts ht
  have left := hz.carry (p := (·.fading)) GoogleSql.Tree.item_fading (fun _ => rfl) hj
  rw [(checkScopes_ok hc hm).1 hk] at left
  exact GoogleSql.Tree.item_expiry hz.does hd hr he hi (List.subset_nil.1 left)

/-- 意味: 文 `z` の書く呼び出し（`Adapter.calledPaths`）が、読んだ関数のほかのものを指しえないこと。`GoogleSql.resolved` は、既定のプロジェクトを決めたときに名前が指すもので、大文字と小文字を区別しない。

* `written` — 残る関数と同じ名前になりうる呼び出しは、関数の名前のとおりに、プロジェクトから、大文字と小文字まで同じに書いてある
* `apart` — 文の呼ぶ、契約のある関数は、本体を読んだどの関数とも、同じ名前になりえない -/
structure CalledExactly (t : Desk) (z : ReadItem) : Prop where
  written : ∀ f ∈ z.before.callable, (GoogleSql.Tree.lastingParts? f).isSome = true → ∀ c ∈ Adapter.calledPaths z.item.sql, ∀ p q,
    GoogleSql.resolved p c = GoogleSql.resolved q f → c = f
  apart : ∀ f ∈ z.before.callable, ∀ k ∈ t.contracts, fold k.callee.fn ∈ (Adapter.calledPaths z.item.sql).map fold → ∀ p q,
    GoogleSql.resolved p k.callee.fn ≠ GoogleSql.resolved q f

theorem miswritten?_none {s : Scope} {sql : String} (h : miswritten? s sql = none) {f : String} (hf : f ∈ s.callable) (hl : (GoogleSql.Tree.lastingParts? f).isSome = true)
    {c : String} (hc : c ∈ Adapter.calledPaths sql) {p q : String} (e : GoogleSql.resolved p c = GoogleSql.resolved q f) : c = f := by
  have h := Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h f (List.mem_filter.2 ⟨hf, hl⟩))
  have h := List.find?_eq_none.1 h c hc
  rw [GoogleSql.mayName_iff.2 (.inr ⟨p, q, e⟩), Bool.true_and] at h
  simpa using h

theorem Desk.statement_spelled {t : Desk} {j k : Nat} {s : Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} (h : t.statement j k s it = .ok r) :
    miswritten? s (widened s it).sql = none := by
  unfold Desk.statement at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  · cases h
  · assumption

/-- **No call means another function than the one that was read.**

題名: 渡された変換のどのスクリプトの、どの文でも、プロジェクトの定義する関数を指しうる呼び出しは、その名前のとおりに書いてあり、契約のある関数の呼び出しが、本体を読んだ関数を指すことも無い

指しうるとは、文を実行するプロジェクトのどれかで、大文字と小文字を区別しなければ同じ名前になることである。BigQuery は関数の名前の大文字と小文字を区別し、プロジェクトの無い名前には、実行するプロジェクトを補う。成果物はそのプロジェクトを述べない。
解析器が本体を展開する関数については、文の後に続けて渡す本体の中の呼び出しも入る。

述べていないこと: 文字列から探した呼び出し（`Adapter.calledPaths`）に、漏れが無いこと。構文木に在る呼び出しについては、`step_calls_found` が述べる。答えの中のどの呼び出しも名前のとおりに書いてあることは、`step_names_clear` が別に述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_called_exactly {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements CalledExactly)) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => by
    obtain ⟨_, _, _, hr⟩ := hz.asked
    refine ⟨fun f hf hl c hc p q e => miswritten?_none (Desk.statement_spelled hr) hf hl hc e, fun f hf k hk hu p q e => ?_⟩
    have := (Desk.statement_clear hr).2.2 f hf k hk hu
    rw [GoogleSql.mayName_iff.2 (.inr ⟨p, q, e⟩)] at this
    cases this) h

end Flowtract.Translate
