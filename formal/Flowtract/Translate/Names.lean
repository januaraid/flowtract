import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Names — no name in a script of a delivered translation is taken for another

BigQuery tells the names of tables and of functions apart by letter case, the analyzer does not. A function whose definition was read could have an external contract too. The
tools use names of their own beside those of the project. This file says what the checks of these three give for the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 文が、答えから式か問い合わせを読むものであること。読み飛ばす文、確認することだけを残す文、トランザクションの始まりと終わり、名前だけを書いた `SET @@time_zone`、値の無い
DECLARE は、そうでない。 -/
def Script.Item.computes (it : Script.Item) : Bool :=
  match it.kind with
  | .statement _ | .declare _ true | .set _ | .fields _ | .zone none => true
  | _ => false

theorem item_names {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hk : it.computes = true) :
    nameReasons env.spelling it.sql m = [] := by
  obtain ⟨x, hx, -, -⟩ := item_steps h
  suffices hr : ∃ y, it.raw env s m = .ok y by
    obtain ⟨y, hy⟩ := hr
    exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 hy).1).2).1
  unfold Script.Item.steps at hx
  unfold Script.Item.computes at hk
  split at hx <;> simp_all only [Bool.false_eq_true]
  all_goals
    obtain ⟨y, hy, -⟩ := bind_ok.1 hx
    first
      | exact ⟨y, hy⟩
      | (obtain ⟨z, hz, -⟩ := bind_ok.1 hy; exact ⟨z, hz⟩)
      | (obtain ⟨z, hz, -⟩ := bind_ok.1 hy; obtain ⟨w, hw, -⟩ := bind_ok.1 hz; exact ⟨w, hw⟩)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-! ## Names in a statement -/

/-- 意味: 並びの中に、大文字と小文字だけが違う 2 つの名前が無いこと。解析器は、そのような 2 つを区別しない。 -/
def CaseApart (l : List String) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.toLower = b.toLower → a = b

/-- 意味: 文 `z` を読むときに、名前の取り違えが起こらないこと。

* `tables` — 文から見えるテーブル（スクリプトが作ったものと、依存先のもの）の名前に、大文字と小文字だけが違う 2 つは無い
* `functions` — 文から呼べる、スクリプトの関数（本体を読むもの。`ANY TYPE` の引数を持つ関数も入る）の名前についても同じ
* `declared` — 解析器に渡した文（呼びうる `ANY TYPE` の関数の本体を続けたもの）が契約の名前で呼ぶ関数は、その関数のどれとも、同じ関数を指しえない（プロジェクトの有無だけが違う名前も、同じ関数を指しうる）。本体と契約のどちらに従うかの選択は起こらない
* `written` — 答えが挙げるどのテーブルも、本体を続ける前の、書かれた文の中に、答えの述べる名前のとおりに、大文字と小文字まで同じに書かれている
* `called` — 解析器に渡した文が呼ぶ、スクリプトの関数と、契約のある関数のどれも、作られたか宣言された名前のとおりに書かれている
* `ordered` — 結果の列の順序が決まっていない呼び出しの結果は、列の名前だけで読む -/
structure NamesClear (t : Desk) (z : ReadItem) : Prop where
  tables : CaseApart (z.before.tables.map (·.name) ++ t.tables.map (·.table))
  functions : CaseApart z.before.callable
  declared : ∀ f ∈ z.before.callable, ∀ c ∈ t.contracts, fold c.callee.fn ∈ (Adapter.calledPaths z.item.sql).map fold → GoogleSql.mayName c.callee.fn f = false
  written : ∀ c ∈ GoogleSql.Tree.tablesOf z.answer, GoogleSql.Tree.TableNamed z.written.sql c
  called : z.item.computes = true → ∀ c ∈ GoogleSql.Tree.callsOf z.answer, GoogleSql.Tree.Named t.env.spelling z.item.sql c
  ordered : z.item.computes = true → ∀ c ∈ GoogleSql.Tree.unplacedCalls t.env.spelling z.answer,
    GoogleSql.Tree.byName ((GoogleSql.Tree.unplacedCalls t.env.spelling z.answer).map (·.1)) (GoogleSql.Tree.unplacedCalls t.env.spelling z.answer).length z.item.sql = true ∧
      GoogleSql.Tree.wholeRow z.answer c.2 = false

/-- What the request for a statement says of the names that the statement can use. -/
theorem Desk.statement_clear {t : Desk} {j k : Nat} {s : Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} (h : t.statement j k s it = .ok r) :
    CaseApart (s.tables.map (·.name) ++ t.tables.map (·.table)) ∧ CaseApart s.callable ∧
      ∀ f ∈ s.callable, ∀ c ∈ t.contracts, fold c.callee.fn ∈ (Adapter.calledPaths (widened s it).sql).map fold → GoogleSql.mayName c.callee.fn f = false := by
  unfold Desk.statement at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  · cases h
  · rename_i h1 _
    split at h
    · cases h
    · rename_i h2
      obtain ⟨h2, h3⟩ := Option.or_eq_none_iff.1 h2
      refine ⟨fun a ha b hb => GoogleSql.Tree.firstOnlyCase?_none h2 a (List.mem_append_left _ ha) b (List.mem_append_left _ hb), GoogleSql.Tree.firstOnlyCase?_none h3, fun f hf c hc hu => Bool.eq_false_iff.2 fun e => ?_⟩
      have := List.find?_eq_none.1 h1 f hf
      have hu := List.contains_iff_mem.2 hu
      exact this (List.any_eq_true.2 ⟨c, List.mem_filter.2 ⟨hc, by rw [hu]; rfl⟩, by rw [e, hu]; rfl⟩)

theorem ItemIn.asked {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) : ∃ k r, t.statement j k z.before z.written = .ok r := by
  induction h with
  | here h1 _ _ => exact ⟨_, _, h1⟩
  | later _ _ _ _ ih => exact ih

theorem JobIn.asked {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) : ∃ j k r, t.statement j k z.before z.written = .ok r := by
  induction h with
  | here _ _ _ h => exact ⟨_, h.asked⟩
  | later _ _ _ _ _ ih => exact ih

theorem ItemIn.tables {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) : ∀ c ∈ GoogleSql.Tree.tablesOf z.answer, GoogleSql.Tree.TableNamed z.written.sql c := by
  induction h with
  | here _ _ h => exact readItem_tables h
  | later _ _ _ _ ih => exact ih

theorem JobIn.tables {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) : ∀ c ∈ GoogleSql.Tree.tablesOf z.answer, GoogleSql.Tree.TableNamed z.written.sql c := by
  induction h with
  | here _ _ _ h => exact h.tables
  | later _ _ _ _ _ ih => exact ih

/-- **No name in a script is taken for another.**

題名: 渡された変換のどのスクリプトの、どの文でも、見えるテーブルどうし、呼べる関数どうしに、大文字と小文字だけが違う名前は無く、本体を読んだ関数の呼び出しを契約が答えることは無く、テーブルも関数も、大文字と小文字まで名前のとおりに書かれている

BigQuery は、テーブルと、利用者の作った関数の名前の大文字と小文字を区別するが、解析器は区別しない。`EXECUTE IMMEDIATE` で実行する文字列の文と、手続きの本体の文も、文の並びに入る。文が呼びうる `ANY TYPE` の関数の本体は、
文の後に続けて解析器に渡すので、関数の名前については、本体の中の呼び出しも同じに確かめている。テーブルの名前は、書かれた文の中だけで確かめ、本体の読むテーブルは断る。

ほかのノードが定義する関数と契約の名前は、`step_answered` が述べる。

述べていないこと: 列の名前。BigQuery は、列の名前の大文字と小文字を区別しない。ASCII のほかの文字の、大文字と小文字だけの違い。解析器も、それらは区別する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_names_clear {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements NamesClear)) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => by
    obtain ⟨_, _, _, hr⟩ := hz.asked
    obtain ⟨h1, h2, h3⟩ := Desk.statement_clear hr
    exact ⟨h1, h2, h3, hz.tables, fun hk => GoogleSql.Tree.names_ok (GoogleSql.Tree.item_names hz.does hk),
      fun hk => GoogleSql.Tree.order_ok (GoogleSql.Tree.item_names hz.does hk)⟩) h

/-! ## Names of the tools -/

/-- 題名: 渡された変換では、更新の途中で使うテーブルの名前はプロジェクトのどのテーブルの名前とも違い、プロジェクトのワイルドカードテーブルにも合わず、スクリプトの読むテーブルの列に、Flowtract が加える変数と同じ名前は無い

dbt は、更新の途中の行を、対象の名前に `__dbt_tmp` を付けたテーブルに書く。同じ名前のテーブルがプロジェクトにあれば、文がどちらを読むかを取り違える。Flowtract は、値の分からないもの（バッチの期間など）を
変数として文に加える。読むテーブルに同じ名前の列があれば、変数の位置で列が読まれる。ツールと Flowtract の書き加える名前は、ノードの SQL の文字列にも現れない（`RawNode.taken?`）。

述べていないこと: STRUCT の列の、中の項目の名前。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 渡されたノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `x` — 途中のテーブルの名前。例: `p.mart.sales__dbt_tmp`
* `s` — プロジェクトのノードかソースの名前
* `c` — 列。例: `order_id` -/
theorem step_helpers_apart {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables, Sending (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (besideTables raw tables) raw ∧ raw.taken? = none ∧
          (∀ x ∈ raw.helpers, ∀ s ∈ rep.reading.extraction.content.nodes.map (·.name) ++ rep.reading.extraction.content.sources,
            s ≠ x ∧ Schema.Table.covers { table := s, columns := [] } x = false) ∧
          ∀ t ∈ tables, ∀ c ∈ t.columns, c.name.toLower ∉ Adapter.addedVariables) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun hq => ?_⟩
  obtain ⟨tables, ha, hn, -⟩ := hd.free e hed hq
  obtain ⟨h1, h2⟩ := namesFree_ok hn
  exact ⟨tables, ha.1, namesFree_taken hn, h1, fun t ht c hc => h2 _ (List.mem_flatMap.2 ⟨t, ht, List.mem_map_of_mem hc⟩)⟩

end Flowtract.Translate
