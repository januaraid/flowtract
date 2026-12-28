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

/-- 意味: ノードの並び `ds`（依存先が先）の、読むたびに計算するビュー `v` を通すと、`d` のテーブルの行が、分割の列を絞らずに見えること。`ks` は、`v` の出力の列のうち、分割の列の値を渡すもの。

* `table` — `v` の問い合わせが、`d` のテーブルを、絞らずに読む。`m` は、そのテーブルのモデルの中での名前のどれか（`statesOf`。更新の後と、作り直しの後の内容の名前も入る）
* `view` — `v` の問い合わせが、そのような前のビュー `w` を、`w` の `ks` のどれも絞らずに読む
* `later` — 後にノードが続いても、変わらない -/
inductive ShowsOpen (d : Done) : List Done → Done → List String → Prop
  | table {ds : List Done} {v : Done} {s : GoogleSql.Tree.Stmt} {ks : List String} {m : String} : v.Computes → (v.source = .single true s ∨ v.source = .cached s) → m ∈ statesOf d.raw.name →
      ks ∈ s.openColumns m (d.raw.filterOn.map ([·.toLower])) → ShowsOpen d (ds ++ [v]) v ks
  | view {ds : List Done} {w v : Done} {s : GoogleSql.Tree.Stmt} {ks ks' : List String} : ShowsOpen d ds w ks → v.Computes → (v.source = .single true s ∨ v.source = .cached s) →
      ks' ∈ s.openColumns w.raw.name (some ks) → ShowsOpen d (ds ++ [v]) v ks'
  | later {ds : List Done} {v x : Done} {ks : List String} : ShowsOpen d ds v ks → ShowsOpen d (ds ++ [x]) v ks

theorem Done.asked_of {v : Done} {s : GoogleSql.Tree.Stmt} (h : v.shown = true) (hs : v.source = .single true s ∨ v.source = .cached s) : v.asked? = some s := by
  unfold Done.asked?
  rw [h]
  rcases hs with hs | hs <;> rw [hs] <;> rfl

theorem ShowsOpen.found {d : Done} {ds : List Done} {v : Done} {ks : List String} (h : ShowsOpen d ds v ks) (hc : ∀ x ∈ ds, x.Computes → x.shown = true) : ∃ rs, (v.raw.name, rs) ∈ viewReads d ds ∧ ks ∈ rs := by
  induction h with
  | table h1 h2 hm h3 => exact viewReads_table (Done.asked_of (hc _ (by simp) h1) h2) hm h3
  | view _ h1 h2 h3 ih =>
    obtain ⟨rs, h4, h5⟩ := ih fun x hx => hc x (List.mem_append_left _ hx)
    exact viewReads_view h4 h5 (Done.asked_of (hc _ (by simp) h1) h2) h3
  | later _ ih =>
    obtain ⟨rs, h4, h5⟩ := ih fun x hx => hc x (List.mem_append_left _ hx)
    exact ⟨rs, viewReads_keeps h4, h5⟩

/-- **A demanded filter is asked for behind any number of views**, also behind those that an operation makes.

題名: 渡された変換では、設定が絞り込みを要求するノードのテーブルを、ビューを何段通して読むどの文も、分割の列の値を渡す列のどれかを絞っている。操作の作るビューも、マテリアライズドビューも同じである

ビューの列が分割の列を渡すかと、文がその列を絞っているかの規則は、定義（`GoogleSql.Tree.Stmt.openColumns`、`GoogleSql.Tree.Command.openReads`）である。`openReads` が空であることは、認める絞り込みの無い読み取りが、文のどこにも無いことである。

述べていないこと: 並びの中で、ビューが、それを読むビューより先にあること。`ShowsOpen` は、先にあるものだけを通す。読み取りは、依存先を先に並べる。ビュー自身と、対象として最後に読むビューの読み取り。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_view_filtered {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, e.raw.filterOn.isSome = true → ∀ v ks, ShowsOpen e done v ks → ∀ x ∈ done, x.shown = false → ∀ a ∈ x.visits, a.1 = v.raw.name → a.2.openReads a.1 (some ks) = [] := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, fun e he hq v ks hk x hx hx' a ha hn => ?_⟩
  obtain ⟨_, hc', -⟩ := hd.fits
  unfold crossFault? at hc'
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc').2).1 e he
  rw [ite_eq_right (by simp [Option.isSome_iff_ne_none.1 hq])] at h1
  have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) x hx
  obtain ⟨rs, h3, h4⟩ := hk.found fun _ hy => hd.shown_of hy
  refine Classical.byContradiction fun hr => h2 ?_
  simp only [Bool.and_eq_true]
  refine ⟨by simp [hx'], List.any_eq_true.2 ⟨a, ha, ?_⟩⟩
  unfold breaksDemand
  refine Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, h3, Bool.and_eq_true_iff.2 ⟨by simp [hn], List.any_eq_true.2 ⟨ks, h4, by simpa using hr⟩⟩⟩))

end Flowtract.Translate
