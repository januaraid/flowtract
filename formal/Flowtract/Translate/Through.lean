import Flowtract.Translate.KeysTold

/-!
# Flowtract.Translate.Through — a check that looks at what a statement reads looks through every view

BigQuery puts the query of a view in the place of its name. Which nodes these are is said here by the tree of a node alone (`Done.Computes`), while the checks ask `Done.seenAs`, which starts from the kind that the artifact gives:
an operation that makes a view is such a node as well.
-/

namespace Flowtract.Translate

open Proto (Descriptors)

/-- 意味: ノード `d` の行が、読むたびに計算する問い合わせの結果で、ファイルの行ではないこと。処理の木だけによる。成果物の挙げる種別は見ない。 -/
def Done.Computes (d : Done) : Prop := d.source.isRead = true ∧ filesOf? d.raw.name d.source = none

theorem Finished.shown_of {ds : Descriptors} {rs : List Response} {f : Fixed} {d : Delivered} {done : List Done} (hd : Finished ds rs f d done) {e : Done} (he : e ∈ done) (h : e.Computes) : e.shown = true := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem he
  obtain ⟨g, x, snap, -, hN⟩ := hd.facts k e hk
  have other : e.raw.kind.computed = false → e.raw.kind ≠ .operation → False := fun h1 h2 => by
    have := hN.origin.isRead (fun h3 => absurd (h1.symm.trans h3) nofun) h2
    rw [h.1, h1] at this
    simp at this
  unfold Done.shown Done.seenAs
  cases hc : e.raw.kind with
  | view | materializedView => rfl
  | table | incremental | other => exact (other (by rw [hc]; rfl) (by rw [hc]; nofun)).elim
  | operation =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨_, ho⟩ := hN.origin
    dsimp only
    generalize e.source = s at h1 h2 ho ⊢
    cases s with
    | single => simp [h2]
    | script | update => cases h1
    | cached s =>
      generalize hs : GoogleSql.Tree.Stage.cached s = s' at ho
      cases ho with
      | query | view => rw [hc] at hs; cases snap <;> cases hs
      | shown => cases snap <;> cases hs
      | _ => cases hs

/-- **A node through which a reader sees the rows of another one at the time of the reading is followed**, whatever the artifact calls it. What such a node is, is said by its tree alone (`Done.Computes`).

題名: 渡された変換では、ノードが読むか書くテーブルとビューの一覧に、読むたびに計算する問い合わせのノードを何段通して読むテーブルも入る。操作の作るビューも通す

キーに頼りうる所を探す検査（`strayKey?`、`looseKey?`）と、行を読まないことの検査（`Done.leavesUnread`）は、この一覧による。

述べていないこと: 宣言された依存先のほかにビューが読むもの。解析器は、宣言されていないテーブルを名指す文を断る。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_through {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ views : List Done, (∀ v ∈ views, v ∈ done ∧ v.Computes) → ∀ e ∈ done, ∀ u ∈ e.tables, ∀ t, Passing views u.table t → t ∈ e.touchable done ∧
        (t ∉ e.tables.map (·.table) → e.leavesUnread done t = false) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, fun views hv e _ u hu t ht => ?_⟩
  have key : Passing (done.filter (·.shown)) u.table t := by
    induction ht with
    | here => exact .here
    | through _ h1 h2 ih => exact .through ih (List.mem_filter.2 ⟨(hv _ h1).1, hd.shown_of (hv _ h1).1 (hv _ h1).2⟩) h2
  refine ⟨readThrough_all (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hu))) key, fun hn => ?_⟩
  have h1 : u.table ∈ (e.tables.map (·.table)).filter (· != t) := List.mem_filter.2 ⟨List.mem_map_of_mem hu, by
    simp only [bne_iff_ne, ne_eq]; exact fun hc => hn (hc ▸ List.mem_map_of_mem hu)⟩
  simp [Done.leavesUnread, readThrough_all h1 key]

/-- 題名: 渡された変換では、設定が絞り込みを要求するノードのテーブルを、絞らずに読むビューの、分割の列を渡す列のどれかを、そのビューを読むどの文も絞っている。操作の作るビューも、マテリアライズドビューも同じである

ビューの列が分割の列を渡すかと、文がその列を絞っているかの規則は、定義（`GoogleSql.Tree.Stmt.openColumns`、`GoogleSql.Tree.Command.openReads`）である。`openReads` が空であることは、認める絞り込みの無い読み取りが、文のどこにも無いことである。

述べていないこと: ビューを 2 つ以上通す読み取り。同じ検査が断る（`viewReads`）が、命題は 1 つを通すものについてだけである。ビュー自身と、対象として最後に読むビューの読み取り。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_view_filtered {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, e.raw.filterOn.isSome = true → ∀ v ∈ done, v.Computes → ∀ s, (v.source = .single true s ∨ v.source = .cached s) →
        ∀ ks ∈ s.openColumns e.raw.name (e.raw.filterOn.map ([·.toLower])), ∀ x ∈ done, x.shown = false → ∀ a ∈ x.visits, a.1 = v.raw.name → a.2.openReads a.1 (some ks) = [] := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, fun e he hq v hv hc s hs ks hk x hx hx' a ha hn => ?_⟩
  obtain ⟨_, hc', -⟩ := hd.fits
  unfold crossFault? at hc'
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc').2).1 e he
  rw [ite_eq_right (by simp [Option.isSome_iff_ne_none.1 hq])] at h1
  have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) x hx
  have hv' : v.asked? = some s := by
    unfold Done.asked?
    rw [hd.shown_of hv hc]
    rcases hs with hs | hs <;> rw [hs] <;> rfl
  obtain ⟨rs, h3, h4⟩ := viewReads_mem (d := e) hv hv' hk
  refine Classical.byContradiction fun hr => h2 ?_
  simp only [Bool.and_eq_true]
  refine ⟨by simp [hx'], List.any_eq_true.2 ⟨a, ha, ?_⟩⟩
  unfold breaksDemand
  refine Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, h3, Bool.and_eq_true_iff.2 ⟨by simp [hn], List.any_eq_true.2 ⟨ks, h4, by simpa using hr⟩⟩⟩))

end Flowtract.Translate
