import Flowtract.Translate.KeysHold

/-!
# Flowtract.Translate.KeysTold — a premise about the rows of a key is never about rows that the pipeline writes

What the statements of the pipeline leave satisfies the known keys because a check of the model asks it (`step_keys`). Here is the other side: which keys are left to a premise.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql (TableKey)
open Flowtract.GoogleSql.Tree (Scope Command State KeysStand CheckMeant Lasting SteadyParent KeepsKey Tables Meaning Stored)

/-- 意味: テーブル `t` を作る、パイプラインのどのノードも、契約の述べるプログラムであること。パイプラインが読むだけのテーブルなら、作るノードは無い。 -/
def OnlyOutside (done : List Done) (t : String) : Prop := ∀ e ∈ done, e.makes t = true → e.raw.external.isSome = true

theorem outside_or {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) : strayKey? done = none ∧ lateKey? done = none ∧ referredKey? done = none ∧ looseKey? ages done = none := by
  simp only [keyFault?, Option.or_eq_none_iff] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- 題名: ほかの要素が宣言するキーのうち、確かめずに前提として挙げるものは、パイプラインの SQL が書かないテーブルのもので、パイプラインが作るテーブルを指さない

変数:
* `done` — 読み終えたノード
* `x` — 前提を挙げるノード、宣言する要素、テーブル、キー -/
theorem strayKeys_outside {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) {x} (hx : x ∈ strayKeys false done) :
    OnlyOutside done x.2.2.1 ∧ ∀ r, x.2.2.2.refers = some r → ∀ e ∈ done, e.makes r.1 = false := by
  obtain ⟨⟨entry, t, k⟩, h1, h2⟩ := List.mem_filterMap.1 hx
  dsimp only at h2
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.not_false, Bool.true_and] at h2
  split at h2
  · cases h2
  rename_i hc
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 h2
  simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Bool.not_eq_true, Classical.not_not] at hc
  obtain ⟨hc, h5⟩ := hc
  have h3 := List.findSome?_eq_none_iff.1 (outside_or h).1 _ h1
  dsimp only at h3 ⊢
  rw [hc] at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  split at h3
  · cases h3
  rename_i h4
  refine ⟨fun e he hm => ?_, fun r hr e he => ?_⟩
  · refine Classical.byContradiction fun hn => h4 (List.any_eq_true.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, by simpa using hn⟩)
  · rw [hr] at h5
    exact Bool.eq_false_iff.2 fun hm => absurd (List.any_eq_true.2 ⟨e, he, hm⟩) (by rw [show done.any (·.makes r.1) = false from h5]; decide)

/-- 題名: ほかの要素が宣言するキーが、パイプラインの SQL が作るテーブルのものなら、そのテーブルを作るどのノードも、残る行がキーを守ることを確かめるか、そのキーが在りえない

変数:
* `done` — 読み終えたノード
* `x` — 宣言する要素、テーブル、キー
* `e` — テーブルを作る、契約の述べるプログラムでないノード
* `e'` — テーブルを作るノード -/
theorem outsideKeys_asked {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) {x} (hx : x ∈ outsideKeys done) {e : Done} (he : e ∈ done) (hm : e.makes x.2.1 = true) (hs : e.raw.external = none)
    {e' : Done} (he' : e' ∈ done) (hm' : e'.makes x.2.1 = true) : e'.asks x.2.1 x.2.2 = true ∨ e'.barsKey x.2.1 x.2.2 = true := by
  obtain ⟨entry, t, k⟩ := x
  have h3 := List.findSome?_eq_none_iff.1 (outside_or h).1 _ hx
  dsimp only at h3 hm hm' ⊢
  split at h3
  · rename_i hc
    unfold keyCovered at hc
    simp only [Bool.and_eq_true] at hc
    exact Bool.or_eq_true_iff.1 (List.all_eq_true.1 hc.2 e' (List.mem_filter.2 ⟨he', hm'⟩))
  · split at h3
    · cases h3
    · rename_i h4
      exact absurd (List.any_eq_true.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, by rw [hs]; rfl⟩) h4

/-- 題名: 外部キーの指すテーブルの行が主キーを守ることを前提として挙げるのは、パイプラインの SQL が作らないテーブルについてだけである。作るテーブルなら、作るノードが主キーを残すか、確かめる

変数:
* `done` — 読み終えたノード
* `d` — 外部キーを宣言するノード
* `x` — 宣言するもの、指すテーブル、参照先の列 -/
theorem referred_asked {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) {d : Done} (hd : d ∈ done) {x} (hx : x ∈ d.refersTo) :
    keyKept done x.2.1 = true ∨ primaryAsked done x.2.1 x.2.2 = true ∨ OnlyOutside done x.2.1 := by
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (outside_or h).2.2.1 d hd)).2 x hx
  obtain ⟨w, to, cols⟩ := x
  dsimp only at h1 ⊢
  split at h1
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    refine or_assoc.1 (hc.imp id fun hc e he hm => Classical.byContradiction fun hn => ?_)
    have := List.any_eq_false.1 hc e he
    simp_all
  · cases h1

/-- 題名: ほかの要素が、パイプラインの読むだけのテーブルに、パイプラインの作るテーブルを指す外部キーを宣言するなら、両方のテーブルを読むどのノードも、最初の文の前にそれを確かめる

読むことは、ビューを通して読むことを含む（`Done.touchable`）。

変数:
* `done` — 読み終えたノード
* `x` — 宣言する要素、テーブル、外部キー
* `r` — 指すテーブルと、その列
* `e` — 指すテーブルを作るノード
* `d` — 両方のテーブルを読むノード -/
theorem outsideKeys_read {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) {x} (hx : x ∈ outsideKeys done) (ho : OnlyOutside done x.2.1) (hc : keyCovered done x.2.1 x.2.2 = false) {r} (hr : x.2.2.refers = some r)
    {e : Done} (he : e ∈ done) (hm : e.makes r.1 = true) {d : Done} (hd : d ∈ done) (h1 : x.2.1 ∈ d.touchable done) (h2 : r.1 ∈ d.touchable done) : d.asksFirst x.2.1 x.2.2 = true := by
  obtain ⟨entry, t, k⟩ := x
  have h3 := List.findSome?_eq_none_iff.1 (outside_or h).1 _ hx
  dsimp only at h3 hc hr ho h1 ⊢
  rw [hc, hr] at h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  split at h3
  · cases h3
  rw [Option.bind_some, List.any_eq_true.2 ⟨e, he, hm⟩] at h3
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h3
  have h4 := List.find?_eq_none.1 h3 d hd
  simpa [h1, h2] using h4

/-- 題名: 実行の前から在りうるテーブルに、文が残すどのキーも、最初の文の前から在りうるものとして数えてあるか、ノードのどの文も行を読まないテーブルのもので、どの実行も最後に確かめる

変数:
* `done` — 読み終えたノード
* `d` — その 1 つ
* `t` — 前の実行から残るテーブルか、LIKE、COPY、CLONE の元
* `k` — どれかのノードの文が残すキー -/
theorem left_known {ages : List Schema.Table} {done : List Done} (h : keyFault? ages done = none) {d : Done} (hd : d ∈ done) {t : String} (ht : t ∈ d.there ++ (d.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2)) {k : TableKey}
    (hk : k ∈ keysLeft done t) : (t, k) ∈ d.raw.known ∨ (d.asks t k = true ∧ d.leavesUnread done t = true) := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (outside_or h).2.1 d hd) t ht
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) k hk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at this
  exact this.imp id (·.1)

/-! ## What it means that a node asks a key -/

theorem Jobs.known {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : s'.known = s.known :=
  (List.mem_singleton.1 (h.carry (p := fun s => [s.known]) (fun h => by rw [(GoogleSql.Tree.item_knows h).1]; exact fun _ h => h) (fun _ => rfl) (List.mem_singleton.2 rfl))).symm

theorem Sent.known {desk : String → Desk} {n : RawNode} {tables : List Schema.Table} {path before texts} (h : Sent desk (aroundTables n tables) n path before texts) : before.known = n.knownFirst := by
  cases h <;> rfl

theorem lateOn_mem {n : RawNode} {l l' : List String} {t : String} {k : TableKey} (h : (t, k) ∈ n.lateOn l) (ht : t = n.name ∨ t ∈ l') : (t, k) ∈ n.lateOn l' := by
  unfold Adapter.RawNode.lateOn at h ⊢
  split at h
  · cases h
  · rename_i hc
    rw [ite_eq_right hc]
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_eraseDups.1 h)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    refine List.mem_eraseDups.2 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨h1, ?_⟩, e⟩)
    rw [e]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h2 ⊢
    exact ⟨h2.1, ht⟩

theorem ended_told {ages : List Schema.Table} {done : List Done} {d : Done} (hd : d ∈ done) {x : String × String} (h : x ∈ d.endedKeys) : (d.raw.name, GoogleSql.endedText x.1 x.2) ∈ keyPremises ages done :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x, h, rfl⟩))⟩)

/-- 意味: ノード `raw` の、道筋 `path` で送るスクリプト（`before` から見えるものと、文 `texts`）について、走査が行を欠き、文のあいだに行が消える実行も含めて（`Tree.Script.Near`）、文と最後の確認がどれもエラーなく終わり、最初の文の前に在ったキーをそのとき行が守っていたなら、終わりに見えるテーブル `t` の行が、キー `k` を守ること。
操作では、文が書くテーブル（`others`）か、自分のテーブルについて言う。`t` と、`k` の指すテーブルに、`Tree.KeysStand` の挙げる条件（`Lasting`、`SteadyParent`）を求める。 -/
def KeptAt (desk : String → Desk) (raw : RawNode) (path : String) (before : Scope) (texts : List String) (t : String) (k : TableKey) : Prop :=
  ∃ cs s, Jobs (desk path) 0 before texts cs s ∧
    ∀ others, (raw.kind = .operation → t = raw.name ∨ t ∈ others) →
      ∀ (S : Meaning → Tables) (T0 : String → List Stored) (gone still : List String) (st st' : State) (xs : List (Meaning × Command)),
        xs.map (·.2) = cs ++ s.lastChecks (if raw.kind = .operation then raw.lateOn others else raw.late) → (∀ x ∈ xs, CheckMeant x.1) →
        (∀ n, GoogleSql.Tree.ofVariable n = true → Lasting S T0 n ∧ n ∉ gone) → KeysStand S T0 gone still before st → GoogleSql.Tree.Script.Near S gone still st xs st' →
        ∀ u, s.table? t = some u → Lasting S T0 u.name → SteadyParent S T0 gone still k → KeepsKey T0 s u k st'

/-- 意味: ノード `raw` が送るどのスクリプトの終わりにも、残るテーブル `t` の行が、キー `k` を守ること（`KeptAt`）。 -/
def KeptAtEnd (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (raw : RawNode) (t : String) (k : TableKey) : Prop :=
  ∀ path before texts, Sent desk there raw path before texts → KeptAt desk raw path before texts t k

/-- What a script of a node leaves is one of the endings that the node was counted by, and there a key that is counted as asked is kept. -/
theorem kept_at {desk : String → Desk} {e : Done} {tables : List Schema.Table} (hn : AllNoted desk (aroundTables e.raw tables) e.raw e) (hp : AllPass desk (aroundTables e.raw tables) e.raw tables)
    {path : String} {before : Scope} {texts : List String} (ht : Sent desk (aroundTables e.raw tables) e.raw path before texts) (t : String) (k : TableKey) :
    ∃ cs s, Jobs (desk path) 0 before texts cs s ∧ s.keys ∈ e.keys ∧ (e.asksIn t k s.keys = true → KeptAt desk e.raw path before texts t k) := by
  obtain ⟨cs, s, hj, hk, -⟩ := hn.2 path before texts ht
  obtain ⟨cs', s', own, hj', ⟨ex, extra, scopes, -, hm, hc⟩, -⟩ := hp path before texts ht
  obtain ⟨rfl, rfl⟩ := hj.unique hj'
  obtain ⟨-, -, -, -, hg, hs⟩ := checkScopes_ok hc hm
  refine ⟨cs, s, hj, hk.keys, fun h3 => ⟨cs, s, hj, fun others ho S T0 gone still st st' xs hx hM hv hb hr u hu h1 h2 => ?_⟩⟩
  obtain ⟨x1, x2, rfl, e1, e2⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨st1, r1, r2⟩ := hr.split
  have stand := hj.keys S T0 gone still st st1 x1 e1 (fun x hx => hM x (List.mem_append_left _ hx)) hv hb r1
  obtain ⟨k1, k2⟩ := GoogleSql.Tree.last_near e2 (fun x hx => hM x (List.mem_append_right _ hx)) stand hg (fun _ h => h) r2
  have hut : u.name = t := by simpa using List.find?_some hu
  have hum : u ∈ s.tables := List.mem_of_find?_eq_some hu
  have hleft : u ∈ e.leaves.filter (·.name == t) := List.mem_filter.2 ⟨hk.tables hum, by simp [hut]⟩
  unfold Done.asksIn at h3
  rcases Bool.or_eq_true_iff.1 h3 with h3 | h3
  · simp only [Bool.and_eq_true] at h3
    have hcol := List.all_eq_true.1 h3.2 u hleft
    have hl : (t, k) ∈ (if e.raw.kind = .operation then e.raw.lateOn others else e.raw.late) := by
      have h4 := List.contains_iff_mem.1 h3.1.1
      by_cases hop : e.raw.kind = .operation
      · rw [ite_eq_left (by simpa using hop)] at h4
        rw [ite_eq_left hop]
        exact lateOn_mem h4 (ho hop)
      · rw [ite_eq_right (by simpa using hop)] at h4
        rw [ite_eq_right hop]
        exact h4
    have hl' : (t, k) ∈ e.raw.lateOn (s.tables.map (·.name)) := by
      have h5 : t ∈ s.tables.map (·.name) := List.mem_map.2 ⟨u, hum, hut⟩
      split at hl
      · exact lateOn_mem hl (.inr h5)
      · exact lateOn_mem hl (.inr h5)
    exact k2 t k hl u hu hcol (late_seen hs hl' hu hcol) h1 h2
  · have h4 : k ∈ s.mayHave u := by
      refine List.mem_append_left _ ?_
      rw [hj.known, ht.known, hut]
      exact List.contains_iff_mem.1 h3
    exact k1 u hum k h4 (by simp [GoogleSql.Tree.Scope.pending, hg]) (left_seen hg hs u hum k h4) h1 h2

/-- 題名: ノードが確かめると数えたキーは、そのノードのどの実行の終わりにも、残る行が守っている

変数:
* `desk` — 読み取りに渡すもの
* `e` — 読み終えたノード
* `tables` — 依存先のテーブル
* `t` — テーブル
* `k` — キー -/
theorem asked_kept {desk : String → Desk} {e : Done} {tables : List Schema.Table} (hn : AllNoted desk (aroundTables e.raw tables) e.raw e) (hp : AllPass desk (aroundTables e.raw tables) e.raw tables)
    {t : String} {k : TableKey} (ha : e.asks t k = true) : KeptAtEnd desk (aroundTables e.raw tables) e.raw t k := by
  intro path before texts ht
  obtain ⟨cs, s, -, h1, h2⟩ := kept_at hn hp ht t k
  unfold Done.asks at ha
  simp only [Bool.and_eq_true] at ha
  exact h2 (List.all_eq_true.1 ha.2 _ h1)

/-- 題名: 渡された変換では、ほかの要素が宣言するキーと、外部キーの指す主キーを、行が守ることについての前提は、パイプラインの SQL が書かないテーブルだけのものである

SQL が書くテーブルのキーは、モデルの中で確かめる（`step_keys`）。確かめられなければ、変換を断る。

* ほかの要素が宣言するキーは、テーブルを作るどのノードも確かめるか、在りえない。確かめずに挙げるのは、SQL の書かないテーブルのもので、パイプラインが作るテーブルを指さない
* 外部キーの指すテーブルの主キーは、作るノードが残すか確かめる。行について前提を挙げるのは、SQL の書かないテーブルだけである
* ほかの要素が、読むだけのテーブルに宣言する、パイプラインの作るテーブルへの外部キーは、両方を読むどのノードも、最初の文の前に確かめる
* 実行の前から在りうるテーブルに文が残すキーは、最初の文の前から在りうるものとして数えてある。数えていないものでは、ノードのどの文もそのテーブルの行を読まず、どの実行も最後に確かめる
* ノードが確かめると数えたキーは、そのノードのどの実行の終わりにも、残る行が守っている（`KeptAtEnd`）
* キーに頼りうるのに、読む前に確かめたと言えない読み取りは無い（`looseKey?`）

述べていないこと: 実行の前から在る行を、このプロジェクトの文が書いたこと。パイプラインが書くテーブルについての、外で確認する前提である（`GoogleSql.earlierText`）。Flowtract が見つけたもののほかにキーが無いこと。これも前提として挙げる。プロジェクトの文から宣言を漏れなく見つけること（`Adapter.Writer.keysFound`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_told {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      (∀ x ∈ strayKeys false done, OnlyOutside done x.2.2.1 ∧ ∀ r, x.2.2.2.refers = some r → ∀ e ∈ done, e.makes r.1 = false) ∧
      (∀ x ∈ outsideKeys done, ∀ e ∈ done, e.makes x.2.1 = true → e.raw.external = none → ∀ e' ∈ done, e'.makes x.2.1 = true → e'.asks x.2.1 x.2.2 = true ∨ e'.barsKey x.2.1 x.2.2 = true) ∧
      (∀ x ∈ outsideKeys done, OnlyOutside done x.2.1 → keyCovered done x.2.1 x.2.2 = false → ∀ r, x.2.2.refers = some r → ∀ e ∈ done, e.makes r.1 = true →
        ∀ e' ∈ done, x.2.1 ∈ e'.touchable done → r.1 ∈ e'.touchable done → e'.asksFirst x.2.1 x.2.2 = true) ∧
      (∀ e ∈ done, ∀ x ∈ e.refersTo, keyKept done x.2.1 = true ∨ primaryAsked done x.2.1 x.2.2 = true ∨ OnlyOutside done x.2.1) ∧
      (∀ e ∈ done, ∀ t k, e.asks t k = true → Sending (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw ∧
        KeptAtEnd (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw t k) ∧
      (∀ e ∈ done, ∀ t ∈ e.there ++ (e.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2), ∀ k ∈ keysLeft done t, (t, k) ∈ e.raw.known ∨ (e.asks t k = true ∧ e.leavesUnread done t = true)) ∧
      looseKey? i.ages done = none := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  rw [hf.ages.1] at hc
  unfold crossFault? at hc
  have hk := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1
  refine ⟨f, ds, done, hf.report, hd, fun _ hx => strayKeys_outside hk hx, fun _ hx _ he hm hs _ he' hm' => outsideKeys_asked hk hx he hm hs he' hm',
    fun _ hx ho hc _ hr _ he hm _ he' h1 h2 => outsideKeys_read hk hx ho hc hr he hm he' h1 h2, fun _ he _ hx => referred_asked hk he hx, fun e he t k ha => ?_, fun _ he _ ht _ hk' => left_known hk he ht hk', (outside_or hk).2.2.2⟩
  cases hq : queryOnly e.raw with
  | true =>
    obtain ⟨_, _, hr, -⟩ := hd.read e he
    obtain ⟨⟨_, _, _, _, _, _, hn, _⟩, _⟩ := hr.1 hq
    simp [Done.asks, hn] at ha
  | false =>
    obtain ⟨h1, -, h2⟩ := hd.free e he hq
    rw [hf.ages.1] at h1 h2
    exact ⟨h1.1, asked_kept h1 h2 ha⟩

end Flowtract.Translate
