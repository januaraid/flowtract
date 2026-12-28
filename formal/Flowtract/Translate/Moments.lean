import Flowtract.GoogleSql.Tree.Script.Moments
import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Moments — a transaction of a delivered translation uses one clock

In a transaction some functions give the time at which it began and others the time at which the statement begins. The model has one time for a transaction, so a script that
needs both is refused: between statements while the script is read (`step_one_clock`), and for a view that a script reads after all nodes are read (`step_clock_views`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope NowKind)
open Flowtract.GoogleSql.Core (Rel)

variable {sha : ByteArray → String} {i : StepInput}

/-! ## The statements of a job, in their order -/

/-- 意味: `zs` が、文の並びを順に読んだものであること。 -/
inductive InOrder (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → List ReadItem → Prop
  | nil {k s} : InOrder t j k s [] []
  | cons {k s it its r m x zs} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok x → InOrder t j (k + 1) x.2 its zs →
      InOrder t j k s (it :: its) (⟨s, it, t.view it m, x⟩ :: zs)

/-- 意味: `zs` が、送るジョブの 1 つの文を、すべて順に読んだものであること。引数は、最初のジョブの番号、最初の文の前に見えるもの、ジョブの文字列の並び。 -/
inductive OneJob (t : Desk) : Nat → Scope → List String → List ReadItem → Prop
  | here {j s text texts r m its zs} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      InOrder t j 0 s its zs → OneJob t j s (text :: texts) zs
  | later {j s text texts r m its cs s' zs} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → OneJob t (j + 1) s'.nextJob texts zs → OneJob t j s (text :: texts) zs

theorem Items.inOrder {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : ∃ zs, InOrder t j k s its zs := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons h1 h2 h3 _ ih => obtain ⟨zs, hz⟩ := ih; exact ⟨_, .cons h1 h2 h3 hz⟩

theorem InOrder.mem {t : Desk} {j k : Nat} {s : Scope} {its zs} (h : InOrder t j k s its zs) : ∀ z, z ∈ zs ↔ ItemIn t j k s its z := by
  induction h with
  | nil => exact fun z => ⟨nofun, nofun⟩
  | cons h1 h2 h3 _ ih =>
    refine fun z => ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .here h1 h2 h3
      · exact .later h1 h2 h3 ((ih z).1 h)
    · cases h with
      | here a b c =>
        cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
        exact List.mem_cons_self
      | later a b c d =>
        cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
        exact List.mem_cons_of_mem _ ((ih z).2 d)

/-- 題名: 読んだどの文も、それを送るジョブの、すべての文を順に並べたものの中にある

変数:
* `t` — 読み取りに渡すもの
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列の並び
* `cs`、`s'` — 読んだ文の並びがすることと、最後の文の後に見えるもの
* `z` — 読んだ文の 1 つ -/
theorem Jobs.oneJob {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {z : ReadItem} (hz : JobIn t j s texts z) :
    ∃ zs, OneJob t j s texts zs ∧ z ∈ zs := by
  induction h with
  | nil => cases hz
  | cons h1 h2 h3 h4 _ ih =>
    cases hz with
    | here a b c d =>
      cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
      obtain ⟨zs, ho⟩ := h4.inOrder
      exact ⟨zs, .here h1 h2 h3 ho, (ho.mem z).2 d⟩
    | later a b c d e =>
      cases h1.symm.trans a; cases answered_unique h2 b; cases h3.symm.trans c
      cases h4.unique d
      obtain ⟨zs, ho, hm⟩ := ih e
      exact ⟨zs, .later h1 h2 h3 h4 ho, hm⟩

/-! ## One clock in a transaction -/

/-- 意味: 文 `z` が使う、現在の時刻の種類。呼び出すスクリプトの関数の本体の中のものも入る。 -/
def ReadItem.clocks (z : ReadItem) : List NowKind := z.before.clocks z.answer

/-- 意味: 文の並び `zs` で、トランザクションを始める文から、次にトランザクションを始めるか終える文までの間の、どの 2 つの文も、同じ種類の現在の時刻しか使わないこと。 -/
def OneClock (zs : List ReadItem) : Prop :=
  ∀ before begins within after, zs = before ++ begins :: (within ++ after) → (∃ u, begins.item.kind = .transaction true u) →
    (∀ z ∈ within, ∀ b u, z.item.kind ≠ .transaction b u) → ∀ z ∈ within, ∀ z' ∈ within, ∀ a ∈ z.clocks, ∀ b ∈ z'.clocks, a = b

/-- Behind a statement that leaves the transaction open with the kinds `l`, every statement up to the next one that begins or ends a transaction uses one kind with `l`. -/
private theorem InOrder.same {t : Desk} {j : Nat} : ∀ (within : List ReadItem) {k : Nat} {s : Scope} {its after} {l : List NowKind},
    InOrder t j k s its (within ++ after) → s.within = some l → (∀ a ∈ l, ∀ b ∈ l, a = b) → (∀ z ∈ within, ∀ b u, z.item.kind ≠ .transaction b u) →
    ∃ c, ∀ a, (a ∈ l ∨ ∃ z ∈ within, a ∈ z.clocks) → a = c := by
  intro within
  induction within with
  | nil =>
    intro _ _ _ _ l _ _ hs _
    cases l with
    | nil => exact ⟨.unsaid, fun a h => by rcases h with h | ⟨_, h, -⟩ <;> cases h⟩
    | cons c l => exact ⟨c, fun a h => by
      rcases h with h | ⟨_, h, -⟩
      · exact hs a h c List.mem_cons_self
      · cases h⟩
  | cons z within ih =>
    intro k s its after l h hw _ hk
    cases h with
    | cons _ _ h3 h4 =>
      obtain ⟨l', e, hs', hl⟩ := (GoogleSql.Tree.item_moments (Desk.reads_ok h3) hw).2 (hk _ List.mem_cons_self)
      obtain ⟨c, hc⟩ := ih h4 e hs' fun z hz => hk z (List.mem_cons_of_mem _ hz)
      refine ⟨c, fun a h => ?_⟩
      rcases h with h | ⟨z, hz, h⟩
      · exact hc a (.inl (hl a (List.mem_append_left _ h)))
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hc a (.inl (hl a (List.mem_append_right _ h)))
        · exact hc a (.inr ⟨z, hz, h⟩)

theorem InOrder.oneClock {t : Desk} {j k : Nat} {s : Scope} {its zs} (h : InOrder t j k s its zs) : OneClock zs := by
  intro before
  induction before generalizing k s its zs with
  | nil =>
    rintro begins within after rfl hb hk z hz z' hz' a ha b hb'
    cases h with
    | cons _ _ h3 h4 =>
      obtain ⟨l, hl, hs⟩ := GoogleSql.Tree.item_begins (Desk.reads_ok h3) hb.choose_spec
      obtain ⟨c, hc⟩ := InOrder.same within h4 hl hs hk
      exact (hc a (.inr ⟨z, hz, ha⟩)).trans (hc b (.inr ⟨z', hz', hb'⟩)).symm
  | cons y before ih =>
    rintro begins within after rfl
    cases h with
    | cons _ _ _ h4 => exact ih h4 begins within after rfl

theorem OneJob.oneClock {t : Desk} {j : Nat} {s : Scope} {texts zs} (h : OneJob t j s texts zs) : OneClock zs := by
  induction h with
  | here _ _ _ h => exact h.oneClock
  | later _ _ _ _ _ ih => exact ih

/-- **The statements of a transaction use one clock.**

題名: 渡された変換のどのスクリプトでも、1 つのトランザクションの中の文は、合わせて 1 種類の現在の時刻しか使わない

CURRENT_TIMESTAMP、CURRENT_DATE、CURRENT_TIME は、トランザクションの始まりの時点を、CURRENT_DATETIME は、文の始まりの時点を使う。書式を指定した CAST がどちらを使うかは、公式の文書に無い。
モデルでは、これらは同じ時刻から決まるので、混ぜて使うトランザクションは断る。文が呼び出すスクリプトの関数の本体の中のものも数える。どの文も、この並びの中にある（`Jobs.oneJob`）。
トランザクションが、始まったスクリプトの中で終わることは、`step_transactions` が述べる。

述べていないこと: どの関数がどの時点を使うか（`GoogleSql.Tree.nowKind?`）が、BigQuery のとおりであること。文が読むビューについては、`step_clock_views` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `before` — スクリプトの最初の文の前に見えるもの
* `texts` — ジョブの文字列の並び
* `zs` — ジョブの 1 つの、読んだ文の並び。例: `BEGIN TRANSACTION`、`INSERT …`、`COMMIT TRANSACTION` -/
theorem step_one_clock {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => ∀ zs, OneJob t 0 before texts zs → OneClock zs) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => hz.oneClock) h

/-! ## What stands in a transaction, and what a computed text makes -/

/-- 意味: 文の並び `zs` で、トランザクションを始める文から、次にトランザクションを始めるか終える文までの間の、どの文も、解析器の答えによれば、トランザクションの中で実行できること。 -/
def OnlyAllowed (zs : List ReadItem) : Prop :=
  ∀ before begins within after, zs = before ++ begins :: (within ++ after) → (∃ u, begins.item.kind = .transaction true u) →
    (∀ z ∈ within, ∀ b u, z.item.kind ≠ .transaction b u) → ∀ z ∈ within, GoogleSql.Tree.allowedInside z.answer = true

private theorem InOrder.allowed {t : Desk} {j : Nat} : ∀ (within : List ReadItem) {k : Nat} {s : Scope} {its after} {l : List NowKind},
    InOrder t j k s its (within ++ after) → s.within = some l → (∀ z ∈ within, ∀ b u, z.item.kind ≠ .transaction b u) →
    ∀ z ∈ within, GoogleSql.Tree.allowedInside z.answer = true := by
  intro within
  induction within with
  | nil => exact fun _ _ _ _ => nofun
  | cons y within ih =>
    intro k s its after l h hw hk z hz
    cases h with
    | cons _ _ h3 h4 =>
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (GoogleSql.Tree.item_expected (Desk.reads_ok h3)).2 (by rw [hw]; rfl)
      · obtain ⟨_, e, -, -⟩ := (GoogleSql.Tree.item_moments (Desk.reads_ok h3) hw).2 (hk _ List.mem_cons_self)
        exact ih h4 e (fun z hz => hk z (List.mem_cons_of_mem _ hz)) z hz

theorem InOrder.onlyAllowed {t : Desk} {j k : Nat} {s : Scope} {its zs} (h : InOrder t j k s its zs) : OnlyAllowed zs := by
  intro before
  induction before generalizing k s its zs with
  | nil =>
    rintro begins within after rfl hb hk
    cases h with
    | cons _ _ h3 h4 =>
      obtain ⟨_, hl, -⟩ := GoogleSql.Tree.item_begins (Desk.reads_ok h3) hb.choose_spec
      exact InOrder.allowed within h4 hl hk
  | cons y before ih =>
    rintro begins within after rfl
    cases h with
    | cons _ _ _ h4 => exact ih h4 begins within after rfl

theorem OneJob.onlyAllowed {t : Desk} {j : Nat} {s : Scope} {texts zs} (h : OneJob t j s texts zs) : OnlyAllowed zs := by
  induction h with
  | here _ _ _ h => exact h.onlyAllowed
  | later _ _ _ _ _ ih => exact ih

/-- **Nothing stands in a transaction that BigQuery does not allow there.**

題名: 渡された変換のどのスクリプトでも、トランザクションの始まりから終わりまでの、どの文も、解析器の答えによれば、トランザクションの中で実行できる種類の文である

種類は、文に書かれた語でなく、解析器の答えの木で決める（`GoogleSql.Tree.allowedInside`）。木に、受け入れると決めた種類のほかのものがあれば、断る。

述べていないこと: 受け入れる種類の一覧が、BigQuery の公式の文書のとおりであること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `before` — スクリプトの最初の文の前に見えるもの
* `texts` — ジョブの文字列の並び
* `zs` — ジョブの 1 つの、読んだ文の並び。例: `BEGIN TRANSACTION`、`INSERT …`、`COMMIT TRANSACTION` -/
theorem step_only_allowed {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d fun t before texts => ∀ zs, OneJob t 0 before texts zs → OnlyAllowed zs) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => hz.onlyAllowed) h

/-- 意味: 文 `z` が、解析器の答えによれば関数か手続きを作るなら、文を切り出したときに、そのような文として、本体に書かれた名前を控えてあること。`EXECUTE IMMEDIATE` の文字列には、控えが無い（`GoogleSql.Tree.Cut.body?`）。 -/
def Foreseen (z : ReadItem) : Prop := GoogleSql.Tree.makesRoutine z.answer = true → z.item.body.isSome = true

/-- **A text that a script computes makes no function and no procedure.**

題名: 渡された変換のどのスクリプトでも、解析器の答えによれば関数か手続きを作る文は、どれも、関数を作る文としてスクリプトから切り出した文であり、`EXECUTE IMMEDIATE` の文字列ではない

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_foreseen {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun _ => Foreseen)) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => (GoogleSql.Tree.item_expected hz.does).1) h

/-! ## Views that use the clock -/

/-- 意味: ノードの並び `done` と、その変換の並び `cs` の `k` 番目がビューのとき、その問い合わせの計画で、読むビューをその計画に開いたもの。ビューでなければ「なし」。期限で行が消えることは、
書き加える前のもの（`Done.asWritten`）。 -/
def openedView? (done : List Done) (cs : List GoogleSql.Tree.Converted) (k : Nat) : Option (String × Rel) :=
  match done[k]?, cs[k]? with
  | some e, some x => match x.stage with
    | .view q _ | .cached q _ => some (x.name, (((done.zip cs).take k).foldl shown []).plan (e.asWritten q))
    | _ => none
  | _, _ => none

theorem momentViews_mono : ∀ (ds : List Done) (xs : List GoogleSql.Tree.Converted) (us : GoogleSql.Core.ViewMarks), us ⊆ momentViews us ds xs
  | [], _, _ | _ :: _, [], _ => by unfold momentViews; exact fun _ h => h
  | d :: ds, x :: xs, us => by
    unfold momentViews
    split
    · exact fun _ h => momentViews_mono ds xs _ (List.mem_cons_of_mem _ h)
    · exact fun _ h => momentViews_mono ds xs _ (List.mem_cons_of_mem _ h)
    · exact momentViews_mono ds xs _

/-- Every view has its answer in the list, and it is the answer for its plan with the views in it. -/
theorem momentViews_mem : ∀ {ds : List Done} {xs : List GoogleSql.Tree.Converted} {k : Nat} {vs : GoogleSql.Core.Views} {us : GoogleSql.Core.ViewMarks} {d : Done}
    {x : GoogleSql.Tree.Converted} {q : Rel}, vs.Marked (Rel.uses atMoment) us → ds[k]? = some d → xs[k]? = some x →
    (∃ cols, x.stage = .view q cols ∨ x.stage = .cached q cols) →
    (x.name, ((((ds.zip xs).take k).foldl shown vs).plan (d.asWritten q)).uses atMoment) ∈ momentViews us ds xs
  | [], _, _, _, _, _, _, _, _, hd, _, _ => by simp at hd
  | _ :: _, [], _, _, _, _, _, _, _, _, hx, _ => by simp at hx
  | d' :: ds, x' :: xs, 0, vs, us, d, x, q, hm, hd, hx, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hx
    subst hd; subst hx
    obtain ⟨cols, hs | hs⟩ := hs
    all_goals
      unfold momentViews
      simp only [hs, List.take_zero, List.foldl_nil, Rel.uses_plan hm]
      exact momentViews_mono ds xs _ List.mem_cons_self
  | d' :: ds, x' :: xs, k + 1, vs, us, d, x, q, hm, hd, hx, hs => by
    simp only [List.getElem?_cons_succ] at hd hx
    simp only [List.zip_cons_cons, List.take_succ_cons, List.foldl_cons]
    unfold momentViews shown
    cases hx' : x'.stage with
    | view q' _ | cached q' _ => exact momentViews_mem (hm.cons x'.name (Rel.uses_plan hm (d'.asWritten q'))) hd hx hs
    | _ => exact momentViews_mem hm hd hx hs

/-- 題名: 時刻の検査を通った並びでは、SQL がトランザクションを開くノードが読むビューの問い合わせは、読むビューを開いても、値が実行の時刻によりうる関数を呼び出さない

変数:
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `e` — ノードの 1 つ
* `k` — ビューの、並びの中の位置
* `v` — ビューの名前と、読むビューを開いた問い合わせの計画 -/
theorem clockFault?_none {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : clockFault? done cs = none) {e : Done} (he : e ∈ done)
    (ht : GoogleSql.Tree.transactionNote ∈ e.notes) {k : Nat} {v : String × Rel} (hv : openedView? done cs k = some v) (hr : v.1 ∈ e.reads) :
    v.2.uses atMoment = false := by
  unfold openedView? at hv
  split at hv
  case h_2 => cases hv
  rename_i b x hb hx
  have key : ∃ q, (∃ cols, x.stage = .view q cols ∨ x.stage = .cached q cols) ∧ v = (x.name, (((done.zip cs).take k).foldl shown []).plan (b.asWritten q)) := by
    split at hv
    · rename_i q cols hs; cases hv; exact ⟨q, ⟨cols, .inl hs⟩, rfl⟩
    · rename_i q cols hs; cases hv; exact ⟨q, ⟨cols, .inr hs⟩, rfl⟩
    · cases hv
  obtain ⟨q, hs, rfl⟩ := key
  have hm := momentViews_mem (us := []) .nil hb hx hs
  rw [Bool.eq_false_iff]
  intro hu
  dsimp only at hr hu
  rw [hu] at hm
  unfold clockFault? at h
  have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) e he
  refine h1 (Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 ht, List.any_eq_true.2 ⟨_, hr, List.contains_iff_mem.2 ?_⟩⟩)
  exact List.mem_filterMap.2 ⟨_, hm, rfl⟩

/-- **A script with a transaction reads no view that uses the current time.**

題名: 渡された変換では、スクリプトがトランザクションを開くノードの読むビューの問い合わせは、読むビューを開いても、値が実行の時刻によりうる関数を呼び出さない

ビューの問い合わせは、読む文の一部として動くが、スクリプトの文には現れないので、`step_one_clock` には数えていない。どの種類の時刻を使うかを問わず断る。ビューが読むビューの中のものも数える。
ビューの問い合わせは、変換した計画で述べる。`openedView?` の計画は、期限で行が消えることを変換が書き加える前のものである。それがどの答えを読み、何を宣言して変換した計画であるかは、`ReadInTurn` が述べる。

述べていないこと: 事実だけが分かっている関数の値が、時刻によらないこと。そう述べる事実が無いもの（`atMoment`）は、よりうるものに数えてある。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `done` — 変換を作った、読み終えたノードの並び
* `xs` — その変換の並び
* `n` — 渡されたノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `before`、`texts` — 最初の文の前に見えるものと、ジョブの文字列の並び
* `z` — トランザクションを始めるか終える文。例: `BEGIN TRANSACTION`
* `u` — `ROLLBACK` で終わるなら、元に戻すテーブル
* `k` — 並びの中の位置
* `v` — ビューの名前と、読むビューを開いた問い合わせの計画 -/
theorem step_clock_views {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs done xs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      d.nodes.map (fun n => (n.name, n.stage)) = xs.map (fun x : GoogleSql.Tree.Converted => (x.name, x.stage)) ∧ d.trees = done.map (fun e => (e.raw.name, e.source)) ∧
      ReadInTurn i d ds cs done ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
        OfScripts i d (fun t before texts => (∃ z b u, JobIn t 0 before texts z ∧ z.item.kind = .transaction b u) →
          ∀ k v, openedView? done xs k = some v → v.1 ∈ n.reads → v.2.uses atMoment = false) ds cs raw := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨xs, hc, hx, -, htr, -⟩ := hd.fits
  unfold crossFault? viewFault? at hc
  have hz := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).1).1).1).2
  refine ⟨_, ds, _, done, xs, hf.report, hds, hf.contracts, hx, htr, hd.inTurn hf, fun n hn => ?_⟩
  have hs := List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.kind, n.reads)) hn
  rw [hd.same] at hs
  obtain ⟨e, he, e1⟩ := List.mem_map.1 hs
  simp only [Prod.mk.injEq] at e1
  obtain ⟨sql, hm, -⟩ := hd.read e he
  refine ⟨e.raw, (hf.nodes _ hm).1, e1.1, fun hq' => ?_⟩
  obtain ⟨hs, -, ha⟩ := hd.scripted hf he hq'
  refine ⟨e.tables, hs, fun path before texts hp ⟨z, b, u, hz1, hz2⟩ k v hv hr => ?_⟩
  obtain ⟨_, _, hj, hk, -⟩ := ha path before texts hp
  exact clockFault?_none hz he (hk.notes ((hj.noted hz1).1 _ (GoogleSql.Tree.item_transaction hz1.does hz2))) hv (e1.2.2 ▸ hr)

end Flowtract.Translate
