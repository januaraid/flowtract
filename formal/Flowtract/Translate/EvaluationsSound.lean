import Flowtract.GoogleSql.Core.ReadAgain
import Flowtract.GoogleSql.Core.ReadSeveral
import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.EvaluationsSound — of every place where several rows read one row: what is read is fixed, or a premise names the place

`step_read_again` is said of each place of the plan that runs. The plan has the views opened and the conditions moved; `WrittenAt` says what a written place becomes there,
and the premise names the written place, at the node whose SQL has it.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage World Database Decls Choice Site Row Table Marks Columns Callee Opens under under_nil)
open Flowtract.GoogleSql

/-! ## The marks of the views -/

/-- 意味: `pre` の処理の後の、ビューごとの、計算し直すと別の行になりうるかどうか。 -/
def marksAfter (same : Callee → Bool) : ViewMarks → Stages → ViewMarks
  | us, [] => us
  | us, (n, x) :: es => marksAfter same (marked same us n x) es

private theorem marksAfter_snoc {same : Callee → Bool} {n : String} {x : Stage} : ∀ {pre : Stages} {us : ViewMarks},
    marksAfter same us (pre ++ [(n, x)]) = marked same (marksAfter same us pre) n x
  | [], _ => rfl
  | _ :: pre, _ => marksAfter_snoc (pre := pre)

private theorem viewsAfter_snoc {n : String} {x : Stage} : ∀ {pre : Stages} {vs : Views}, viewsAfter vs (pre ++ [(n, x)]) = viewsAfter (viewsAfter vs pre) [(n, x)]
  | [], _ => rfl
  | (m, y) :: pre, vs => by cases y <;> exact viewsAfter_snoc (pre := pre)

/-- 意味: 処理の並び `pre` の後の文について、ビューと契約についての答え。 -/
def marksAt (same : Callee → Bool) (pre : Stages) : Marks := ⟨markOf (marksAfter same [] pre), same⟩

/-! ## WrittenAt places -/

/-- 意味: 計画の所 `y` が、文に書かれた所 `y0` であること。読まれ方は同じで、読まれる問い合わせは、`y0` のもののビュー（`vs` のもの）を開き、いくつかの条件 `cs` を下の場所に置いたものである。
`y` で読まれる列は、どれも `y0` でも読まれる。並べて読むものも、`y0` のものの同じビューを開き、いくつかの条件 `ds` を置いたものである。
どの条件が置かれたかは、ここでは述べない。計画の上のほうの、選択と結合の条件から来る（`Rel.push`）。 -/
structure WrittenAt (vs : Views) (y y0 : Core.Place) : Prop where
  how : y.how = y0.how
  reads : y.reads.Sub y0.reads
  query : ∃ m cs, (∀ n r, m n = some r → vs.lookup n = some r) ∧ y.query = (y0.query.inline m).push cs ∧ ∃ ds, y.other = y0.other.map fun q => (q.inline m).push ds

/-- 意味: 処理の並び `es` の後のノード `n` の問い合わせ `q` を計算するとき、処理 `before` の後のノード `m` の問い合わせ `r` も計算すること。`r` は `q` そのものか、
`q` の読むビューの問い合わせか、そのビューがさらに読むビューの問い合わせである。 -/
inductive OpensTo : Stages → String → Rel → Stages → String → Rel → Prop
  | self {es : Stages} {n : String} {q : Rel} : OpensTo es n q es n q
  | view {es before after es' : Stages} {n k m : String} {x : Stage} {q q' r : Rel} : k ∈ q.tables → es = before ++ (k, x) :: after → q' ∈ (runsOf x).flatten →
      (viewsAfter [] es).lookup k = some ((viewsAfter [] before).plan q') → OpensTo before k q' es' m r → OpensTo es n q es' m r

/-- The node of such a query is the node itself or one before it. -/
private theorem OpensTo.at {es before : Stages} {n m : String} {q r : Rel} (h : OpensTo es n q before m r) :
    (before = es ∧ m = n ∧ r = q) ∨ ∃ x after, es = before ++ (m, x) :: after ∧ r ∈ (runsOf x).flatten := by
  induction h with
  | self => exact .inl ⟨rfl, rfl, rfl⟩
  | @view _ _ after' _ _ k _ z _ _ _ _ e hq _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨x, after, e', hr⟩
    · exact .inr ⟨_, _, e, hq⟩
    · exact .inr ⟨x, after ++ (k, z) :: after', by rw [e, e']; simp, hr⟩

/-- What `WrittenAt` says before the conditions are moved: a place, that can give other values, of a query that is computed with `q`. -/
private def From (same : Callee → Bool) (es : Stages) (n : String) (q : Rel) (y : Core.Place) : Prop :=
  ∃ before m r, OpensTo es n q before m r ∧ ∃ y0 ∈ r.metBy (marksAt same before), y.Opened (fun n => (viewsAfter [] before).lookup n) y0

private theorem From.within {same : Callee → Bool} {es : Stages} {n : String} {q : Rel} {y y1 : Core.Place} (hw : y.Within y1) : From same es n q y1 → From same es n q y
  | ⟨before, m, r, hc, y0, h0, ho⟩ => ⟨before, m, r, hc, y0, h0, hw.how.trans ho.how, fun i hi => ho.reads i (hw.reads i hi),
      ho.query.imp fun _ h => ⟨h.1, hw.query.trans h.2.1, hw.other.trans h.2.2⟩⟩

private abbrev bare (same : Callee → Bool) : Marks := ⟨fun _ => false, same⟩

/-- What is known of the views opened after `es`. -/
private structure Known (same : Callee → Bool) (es : Stages) : Prop where
  closed : ∀ n r, (viewsAfter [] es).lookup n = some r → r.closed = true
  mark : ∀ n r, (viewsAfter [] es).lookup n = some r → r.loose (bare same) .all = true → markOf (marksAfter same [] es) n = true
  named : ∀ n r, (viewsAfter [] es).lookup n = some r → ∃ before x after q, es = before ++ (n, x) :: after ∧ q ∈ (runsOf x).flatten ∧ r = (viewsAfter [] before).plan q ∧
    ∀ y ∈ r.placesIn .all, y.query.loose (bare same) y.reads = true → From same before n q y

private theorem Known.opens {same : Callee → Bool} {es : Stages} (h : Known same es) {m : String → Option Rel} (hm : ∀ n r, m n = some r → (viewsAfter [] es).lookup n = some r) :
    Opens (bare same) (marksAt same es) m := ⟨rfl, fun n r e hl => h.mark n r (hm n r e) hl, fun _ _ h => nomatch h⟩

/-- A place of the plan of `q` that can give other values is one that `q` has, or one of a view that `q` opens. -/
private theorem Known.place {same : Callee → Bool} {es : Stages} (h : Known same es) {n : String} {q : Rel} {y : Core.Place} (hy : y ∈ ((viewsAfter [] es).plan q).placesIn .all)
    (hl : y.query.loose (bare same) y.reads = true) : From same es n q y := by
  rcases Rel.places_inline (R' := .all) h.closed (fun _ h => h) hy with ⟨y0, h0, ho⟩ | ⟨k, hk, r, hr, y1, h1, hw⟩
  · obtain ⟨m, hm, e, -⟩ := ho.query
    have := Rel.loose_inline (h.opens hm) (fun n r e => h.closed n r (hm n r e)) (e ▸ hl)
    exact ⟨es, n, q, .self, y0, List.mem_filter.2 ⟨h0, Rel.loose_mono ⟨fun _ h => h, rfl⟩ ho.reads this⟩, ho⟩
  · obtain ⟨before, x, after, q', e, hq', er, hf⟩ := h.named k r hr
    obtain ⟨b, m, r', hc, hy0⟩ := (hf y1 h1 (hw.query ▸ Rel.loose_mono ⟨fun _ h => h, rfl⟩ hw.reads hl)).within hw
    exact ⟨b, m, r', .view hk e hq' (er ▸ hr) hc, hy0⟩

private theorem Known.snoc {same : Callee → Bool} {es : Stages} (h : Known same es) {n : String} {x : Stage}
    (hx : ∀ q cols, x = .view q cols ∨ x = .cached q cols → q.closed = true) : Known same (es ++ [(n, x)]) := by
  have old : ∀ {k r}, (viewsAfter [] es).lookup k = some r → ∃ before x' after q, es ++ [(n, x)] = before ++ (k, x') :: after ∧ q ∈ (runsOf x').flatten ∧ r = (viewsAfter [] before).plan q ∧
      ∀ y ∈ r.placesIn .all, y.query.loose (bare same) y.reads = true → From same before k q y := fun hk => by
    obtain ⟨before, x', after, q, e, h1⟩ := h.named _ _ hk
    exact ⟨before, x', after ++ [(n, x)], q, by rw [e]; simp, h1⟩
  have opened : ∀ q : Rel, q ∈ (runsOf x).flatten → q.closed = true → viewsAfter [] (es ++ [(n, x)]) = (n, (viewsAfter [] es).plan q) :: viewsAfter [] es →
      marksAfter same [] (es ++ [(n, x)]) = (n, q.loose (marksAt same es) .all) :: marksAfter same [] es → Known same (es ++ [(n, x)]) := fun q hq hc ev em => by
    refine ⟨fun k r hk => ?_, fun k r hk => ?_, fun k r hk => ?_⟩ <;> rw [ev, List.lookup_cons] at hk <;> split at hk
    · cases hk; exact Rel.outers_inline q h.closed hc
    · exact h.closed k r hk
    · cases hk
      rename_i e
      intro hl
      simp only [em, markOf, List.lookup_cons, e, Option.getD_some]
      exact Rel.loose_inline (h.opens fun _ _ h => h) h.closed hl
    · rename_i e
      intro hl
      simp only [em, markOf, List.lookup_cons, e]
      exact h.mark k r hk hl
    · cases hk
      rename_i e
      obtain rfl := eq_of_beq e
      exact ⟨es, x, [], q, rfl, hq, rfl, fun y hy hl => h.place hy hl⟩
    · exact old hk
  have same_ : viewsAfter [] (es ++ [(n, x)]) = viewsAfter [] es → marksAfter same [] (es ++ [(n, x)]) = marksAfter same [] es → Known same (es ++ [(n, x)]) := fun ev em =>
    ⟨fun k r hk => h.closed k r (ev ▸ hk), fun k r hk hl => em ▸ h.mark k r (ev ▸ hk) hl, fun k r hk => old (ev ▸ hk)⟩
  cases x with
  | view q cols | cached q cols => exact opened q (by simp [runsOf]) (hx q cols (by simp)) viewsAfter_snoc marksAfter_snoc
  | result | script | update => exact same_ viewsAfter_snoc marksAfter_snoc

private theorem known_after {same : Callee → Bool} : ∀ {es fs : Stages}, Known same es → (∀ y ∈ fs, ∀ q cols, y.2 = .view q cols ∨ y.2 = .cached q cols → q.closed = true) → Known same (es ++ fs)
  | es, [], h, _ => by simpa using h
  | es, (n, x) :: fs, h, ha => by
    have := known_after (h.snoc (n := n) (x := x) (ha _ List.mem_cons_self)) fun y hy => ha y (List.mem_cons_of_mem _ hy)
    simpa using this

/-! ## The premises -/

theorem crossedIn_mem {same : Callee → Bool} {n : String} {x : Stage} {post : Stages} : ∀ {pre : Stages} {us : ViewMarks}, placesOf same (marksAfter same us pre) x ≠ [] →
    (n, placesOf same (marksAfter same us pre) x) ∈ crossedIn same us (pre ++ (n, x) :: post)
  | [], us, h => by
    simp only [marksAfter] at h
    simp [crossedIn, marksAfter, List.isEmpty_iff, h]
  | (m, y) :: pre, us, h => List.mem_append_right _ (crossedIn_mem (pre := pre) h)

private theorem premises_mem {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ x ∈ evaluationPremises d.contracts d.stages, x ∈ d.statementPremises := by
  obtain ⟨f, p, cs, -, ⟨_, _, _, rfl⟩, -, hnames, -, -, -⟩ := run_assembled (step_done h)
  have hs : (assembled sha i f p cs).stages = cs.map fun x => (x.name, x.stage) := assembled_stages hnames
  intro x hx
  replace hx : x ∈ evaluationPremises (usedContracts f.contracts p.done) (cs.map fun x => (x.name, x.stage)) :=
    (congrArg (fun l => x ∈ evaluationPremises (usedContracts f.contracts p.done) l) hs).mp hx
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))))))

/-- 題名: 文に書かれた、計算し直すと値の変わりうる 1 つの行をいくつもの行が読む所は、どれも、1 回だけ計算するという前提が、ノードの名前とともに挙げる

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`z` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `y` — その中の、いくつもの行が 1 つの行を読む所
* `ps` — 前提が挙げる所の一覧 -/
theorem step_places_named {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ pre n z post, d.stages = pre ++ (n, z) :: post → ∀ q ∈ (runsOf z).flatten, ∀ y ∈ q.placesIn .all, y.query.loose (marksAt (promises d.contracts) pre) y.reads = true →
      ∃ ps, (n, evaluationsPremise ps) ∈ d.statementPremises ∧ placeText (marksAt (promises d.contracts) pre) y ∈ ps := by
  intro pre n z post he q hq y hy hl
  have ht : placeText (marksAt (promises d.contracts) pre) y ∈ placesOf (promises d.contracts) (marksAfter (promises d.contracts) [] pre) z :=
    List.mem_flatten.2 ⟨_, List.mem_eraseDups.2 (List.mem_map.2 ⟨q, hq, rfl⟩), List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hl⟩, rfl⟩⟩
  refine ⟨_, premises_mem h _ (List.mem_map.2 ⟨(n, placesOf (promises d.contracts) (marksAfter (promises d.contracts) [] pre) z), ?_, rfl⟩), ht⟩
  rw [he]
  exact crossedIn_mem (List.ne_nil_of_mem ht)

/-- 意味: 計画の所 `y` を、変換 `d` の前提が挙げていること。処理の並び `pre` の後のノード `n` の問い合わせ `q` を計算するときに計算する問い合わせ（`q` か、`q` の開くビューのもの）の 1 つに、
`y` のもとになった所が書かれていて、それが書かれたノードについての、1 回だけ計算するという前提が、その所の文を含む。 -/
def Delivered.Names (d : Delivered) (pre : Stages) (n : String) (q : Rel) (y : Core.Place) : Prop :=
  ∃ before m r, OpensTo pre n q before m r ∧ ∃ y0 ∈ r.placesIn .all, WrittenAt (viewsAfter [] before) y y0 ∧
    ∃ ps, (m, evaluationsPremise ps) ∈ d.statementPremises ∧ placeText (marksAt (promises d.contracts) before) y0 ∈ ps

private theorem names_of {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
    {pre post : Stages} {n : String} {z : Stage} (he : d.stages = pre ++ (n, z) :: post) {q : Rel} (hq : q ∈ (runsOf z).flatten) {y y1 : Core.Place}
    (hf : From (promises d.contracts) pre n q y1) (hp : y.Pushed y1) : d.Names pre n q y := by
  obtain ⟨before, m, r, hc, y0, hy, ho⟩ := hf
  obtain ⟨x, after, he, hq⟩ : ∃ x after, d.stages = before ++ (m, x) :: after ∧ r ∈ (runsOf x).flatten := by
    rcases hc.at with ⟨rfl, rfl, rfl⟩ | ⟨x, after, e, hr⟩
    · exact ⟨z, post, he, hq⟩
    · exact ⟨x, after ++ (n, z) :: post, by rw [he, e]; simp, hr⟩
  obtain ⟨m', hm, e, e2⟩ := ho.query
  refine ⟨before, m, r, hc, y0, (List.mem_filter.1 hy).1, ⟨hp.1.trans ho.how, fun i hi => ho.reads i (hp.reads i hi), ?_⟩,
    step_places_named h before m x after he r hq y0 (List.mem_filter.1 hy).1 (List.mem_filter.1 hy).2⟩
  obtain ⟨-, cs, -, e', ds, e3⟩ := hp
  exact ⟨m', cs, hm, e'.trans (e ▸ rfl), ds, e3.trans (by rw [e2, Option.map_map]; rfl)⟩

private theorem views_alone {d : Delivered} (h : ∀ p, ∃ D vs, GoogleSql.Core.Closure.typed D vs (d.stages.closure p) = true) :
    ∀ y ∈ d.stages, ∀ q cols, y.2 = .view q cols ∨ y.2 = .cached q cols → q.closed = true := by
  intro y hy q cols e
  obtain ⟨D, vs, ht⟩ := h fun _ => ⟨false, false⟩
  refine GoogleSql.Core.Closure.typed_alone ht (y.1, .view q cols) (List.mem_flatMap.2 ⟨y, hy, ?_⟩) q (.inl ⟨cols, rfl⟩)
  rcases e with e | e <;> simp [e, GoogleSql.Core.Stage.closure]

/-- 題名: 契約の約束のうち、前提を示すかどうかを決めるのに使うものは、証明目標の契約にもある -/
theorem Delivered.promises_same {d : Delivered} {all : List GoogleSql.Core.Contract} (hn : (d.contracts.map (·.callee)).Nodup) (ha : d.ContractsOk all) {D : Decls} (hD : D.contracts = d.contractsOf all) :
    D.SameFor (promises d.contracts) := by
  intro f hf
  obtain ⟨c, hc, hs⟩ : ∃ c, d.contracts.find? (fun c => c.callee = f) = some c ∧ c.same.isSome = true := by
    unfold promises at hf
    cases e : d.contracts.find? (fun c => decide (c.callee = f)) with
    | none => rw [e] at hf; cases hf
    | some c => rw [e] at hf; exact ⟨c, rfl, hf⟩
  have hm := List.mem_of_find?_eq_some hc
  have hf : c.callee = f := by simpa using List.find?_some hc
  have hg : c.apart d.reader ∈ d.goalContracts := List.mem_map_of_mem hm
  obtain ⟨x, h1, h2⟩ := ha _ hg
  have hx : (c.apart d.reader).seen x ∈ D.contracts := hD ▸ List.mem_filterMap.2 ⟨_, hg, by rw [h1]; rfl⟩
  have hcal : ((c.apart d.reader).seen x).callee = f := by
    rw [(ContractDecl.seen_data _ x).1, h2.1, ← hf]; unfold ContractDecl.apart; split <;> rfl
  have hnd : (D.contracts.map (·.callee)).Nodup := hD ▸ d.contractsOf_nodup hn ha
  obtain ⟨c', h3⟩ : ∃ c', D.contract? f = some c' := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hx, by simpa using hcal⟩)
  obtain ⟨h4, h5⟩ := D.contract?_mem h3
  obtain rfl : c' = (c.apart d.reader).seen x := GoogleSql.Tree.nodup_inj hnd h4 hx (h5.trans hcal.symm)
  have hsame : ∃ k, x.same = some k := by
    have := h2.2.2.2.2.2.2.2.1
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
    unfold ContractDecl.apart at this
    split at this <;> simp [hk] at this <;> exact ⟨_, this⟩
  obtain ⟨k, hk⟩ := hsame
  have hk' : ((c.apart d.reader).seen x).same.isSome = true := by unfold ContractDecl.seen; split <;> simp [GoogleSql.Core.Contract.apart, hk]
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 hk'
  exact ⟨_, k', h3, hk'⟩

/-- 題名: いくつもの行が 1 つの行を読むどの所でも、読まれる値は計算し直しても同じか、または、変換が、1 回だけ計算するという前提の中で、その所を挙げる

モデルは、結合の両側を 1 回ずつ計算する。BigQuery の文書は、外側の行に依らない副問い合わせが、クエリの計画によって行ごとに計算し直されうると述べる。

渡された変換の、どの文の、実際に計算する計画（ビューを開き、条件を下の場所に置いたもの）の、どの演算 `p` の、どの入力 `y` についても、次のどちらかである。
* 入力 `y` の行を、いくつもの行が、それぞれ別のものと並べて読むことはない（`Rel.Once`）。
* `y` を読む、`p` の所 `x`（`Rel.placeAt`）は、計画の所として数えてあり（`Rel.sharedIn`）、次のどちらかである。
  * `y` のどの行 `r` についても、`y` を、エンジンのほかの選択で計算し直した結果の中に、いくつもの行に読まれる列（サブクエリの外側の行では、すべての列）の値が `r` と同じ行がある。
  * 変換が示す前提が、文に書かれたその所を、それが書かれたノードの名前とともに挙げる（`Delivered.Names`）。書かれているのは、このノードの文か、それが開くビューである。

所ごとに述べる。ほかの所やほかのノードに前提が示されているかどうかには依らない。演算の種類のすべてについて、既定の場合を置かずに述べる。

述べていないこと: 評価が失敗しうるとき。前提が示されたときに、行が実際に違いうること。所を挙げる文が、同じ書き方の別の所と見分けられること。

契約が同じ引数に同じ結果を約束することは、証明目標の契約 `all` が、変換の読んだ契約と合うという仮定（`Delivered.ContractsOk`）の下で使う。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `all` — プロジェクトの契約の定数
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`z` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `p` — その計画の中の演算と、その結果のうち読まれる列。例: 結合
* `y` — `p` の入力と、その番号と場所
* `x` — `p` の、その入力を読む所
* `D`、`os`、`ts` — 入力の型を決める宣言と、外側の行の型と、入力の行の型
* `w`、`db` — 文を実行する環境と、読むテーブルの内容
* `ch`、`s` — エンジンの選択と、計画の中の場所
* `o` — 外側の行
* `r` — 入力の行 -/
theorem step_read_again {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) :
    ∀ pre n z post, d.stages = pre ++ (n, z) :: post → ∀ q ∈ (runsOf z).flatten, ∀ p ∈ (((viewsAfter [] pre).plan q).push []).partsIn .all,
      ∀ {D : Decls} {w : World} {db : Database} {os : List GoogleSql.Core.SqlType}, D.contracts = d.contractsOf all → w.Conforms D.contracts → D.Given db →
        ∀ (ch : Choice) (s : Site) (o : Row), GoogleSql.Core.CellsTyped o.full os → (p.1.den w db ch s o.full).ok = true →
          ∀ y ∈ p.1.inputs s, ¬ p.1.Once w db ch s o.full y.2.1 → ∀ ts, y.1.type? D os = some ts →
            ∃ x ∈ p.1.sharedIn p.2, p.1.placeAt p.2 y.2.1 = some x ∧ x.query = y.1 ∧
              (((y.1.den w db (ch.kid y.2.1) y.2.2 o.full).errs = [] → ∀ r ∈ (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).rows,
                  ∀ ch' s', s'.node = s.node → (y.1.den w db ch' s' o.full).errs = [] →
                    ∃ r' ∈ (y.1.den w db ch' s' o.full).rows, r.length = r'.length ∧ ∀ i, x.reads i = true → r[i]? = r'[i]?) ∨
                d.Names pre n q x) := by
  intro pre n z post he q hq p hp D w db os hD hw hdb ch s o ho ok y hy hn ts ht
  obtain ⟨x, hs, hx, hpl, e, hr⟩ := Rel.read_again hp hw (d.promises_same (step_checked h).distinct ha hD) hdb ho ok hy hn ht
  refine ⟨x, hs, hpl, e, ?_⟩
  cases hl : x.query.loose (bare (promises d.contracts)) x.reads with
  | false => exact .inl (hr hl)
  | true =>
    refine .inr ?_
    obtain ⟨y1, h1, hp1⟩ := Rel.places_push (R' := .all) (under_nil fun _ h => h) hx
    have known : Known (promises d.contracts) pre := by
      have := known_after (same := promises d.contracts) (es := []) (fs := pre) ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        fun y hy => views_alone (fun p => ⟨_, _, ((step_checked h).typed.closure p).types⟩) y (he ▸ List.mem_append_left _ hy)
      simpa using this
    exact names_of h he hq (known.place h1 (hp1.loose hl)) hp1

end Flowtract.Translate
