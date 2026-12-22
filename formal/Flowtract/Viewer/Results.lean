import Flowtract.Viewer.Contents

/-!
# Flowtract.Viewer.Results — that states, results and premises stand where the reader looks for them

What the pages show of a saved result: the first sentence, the state of a requirement beside its name, the counts of the tree, a
counterexample, the premises.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Std (HashMap)

/-! ## The first sentence about a target -/

/-- 題名: 概要の最初の結論に付く印は、結論が「すべて証明済み」「未証明あり」「反例あり」「形式化なし」のときの、それぞれの状況の印だけである

意味: ほかの結論（再検証が必要、確認できない、異常な終わり方、列の違いなど）には、証明の状況の印を付けず、注意の印を付ける。

変数:
* `h` — 最初に示す結論
* `s` — 証明の状況 -/
theorem headline_sign (h : Verify.Status.Headline) (s : Verify.Status.State) : headSign h.name = some (.state s) ↔
    (h = .allProved ∧ s = .proved) ∨ (h = .notProved ∧ s = .notProved) ∨ (h = .counterexample ∧ s = .counterexample) ∨
      (h = .nothingFormalized ∧ s = .unformalized) := by
  cases h <;> cases s <;> simp [Verify.Status.Headline.name, headSign, Sign.proved, Sign.notProved, Sign.counterexample, Sign.unformalized]

/-- 題名: 保存した検証結果のあるどの検証対象にも、概要に、その結論の文とその印がある

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前
* `title` — 検証対象の題名
* `ts` — 検証対象の状況の記録
* `s` — 結論の印 -/
theorem headline_there (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) :
    Says c.projectPage (J.s ts "headlineJa") ∧
      match headlineSign ts with
        | some s => Has c.projectPage (icon s)
        | none => Has c.projectPage (el .span ["⚠"] "ic" [.silent]) := by
  have hc : c.P.targetStatus.contains name = true := by rw [HashMap.contains_eq_isSome_getElem?, ht]; rfl
  have hd : c.P.targetStatus.getD name .null = ts := by rw [HashMap.getD_eq_getD_getElem?, ht]; rfl
  have hp : ∀ x, Has (c.targetBlock name title c.premiseRows.1) x → Has c.projectPage x := by
    intro x hx
    unfold Ctx.projectPage; dsimp only
    refine has_el ?_ hx
    iterate 6 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ (List.mem_map.mpr ⟨(name, title), List.mem_filter.mpr ⟨List.mem_append_left _ h, ?_⟩, rfl⟩)
    change (J.some? (resultFor c.P name) && c.P.targetStatus.contains name) = true; rw [hr, hc]; rfl
  have hq : ∀ x, Has (el .p [match headlineSign ts with | some s => icon s | none => el .span ["⚠"] "ic" [.silent], " ", .text (J.s ts "headlineJa")]
      ("hline " ++ ((headlineSign ts).map (·.cls)).getD "ng") [.mark .of ("e|" ++ name), .mark .st (J.s ts "headline")]) x →
      Has c.projectPage x := by
    intro x hx
    refine hp x ?_
    unfold Ctx.targetBlock; dsimp only; rw [hd]
    refine has_el ?_ hx
    iterate 4 refine List.mem_append_left _ ?_
    exact .tail _ (.head _)
  refine ⟨hq _ (has_el (.tail _ (.tail _ (.head _))) (has_text _)), ?_⟩
  split <;> rename_i he <;> refine hq _ (has_el (.head _) ?_) <;> rw [he] <;> exact .here _ rfl

/-! ## The state of a requirement, and its counts -/

theorem table_mem (xs : List Json) (key : Json → String) (k : String) (v : Json) :
    ∀ m : Table, (xs.foldl (fun m x => m.insert (key x) x) m)[k]? = some v → m[k]? = some v ∨ (v ∈ xs ∧ key v = k) := by
  induction xs with
  | nil => exact fun _ h => .inl h
  | cons y ys ih =>
    intro m h
    rcases ih _ h with h | ⟨hx, h⟩
    · rw [HashMap.getElem?_insert] at h
      split at h
      · rename_i he; cases h; exact .inr ⟨.head _, by simpa using he⟩
      · exact .inl h
    · exact .inr ⟨.tail _ hx, h⟩

/-- 題名: 要件の状況として示すのは、現在の対象と一致する保存した結果が、その要件について記録した状況だけである

意味: 一致しない結果や、一致するかどうかを確認できない結果の状況は、要件の状況にならない。

変数:
* `id` — プロジェクト
* `cat` — カタログ
* `readings` — 読み下しの語彙
* `results` — 保存した検証結果
* `diff` — 比較対象との差分
* `k` — 要件を表す、検証対象と識別子の組
* `s` — 要件の状況の記録 -/
theorem states_present (id : String) (cat : Json) (readings results diff : Option Json) (k : String) (s : Json)
    (h : (Project.of id cat readings results diff).reqStatus[k]? = some s) :
    ∃ t ∈ J.l (J.get cat "status") "targets", J.s t "correspondence" = Verify.Saved.Correspondence.corresponds.name ∧
      s ∈ J.l t "requirements" ∧ joined (J.get s "key") = k := by
  simp only [Project.of] at h
  have : ∀ (ts : List Json) (m : Table), (ts.foldl (fun m t => (J.l t "requirements").foldl (fun m s => m.insert (joined (J.get s "key")) s) m) m)[k]? = some s →
      m[k]? = some s ∨ ∃ t ∈ ts, s ∈ J.l t "requirements" ∧ joined (J.get s "key") = k := by
    intro ts
    induction ts with
    | nil => exact fun _ h => .inl h
    | cons t ts ih =>
      intro m h
      rcases ih _ h with h | ⟨u, hu, h⟩
      · rcases table_mem _ (fun s => joined (J.get s "key")) k s m h with h | ⟨hx, hk⟩
        · exact .inl h
        · exact .inr ⟨t, .head _, hx, hk⟩
      · exact .inr ⟨u, .tail _ hu, h⟩
  rcases this _ _ h with h | ⟨t, ht, hs, hk⟩
  · simp at h
  · obtain ⟨hm, hc⟩ := List.mem_filter.mp ht
    exact ⟨t, hm, by simpa [corresponds] using hc, hs, hk⟩

/-- 題名: 横の一覧には、状況の分かるどの要件にも、その要件自身の状況の印がある

変数:
* `c` — ページを作る内容
* `pg` — ページ
* `r` — 要件
* `s` — 要件の状況の記録 -/
theorem requirement_state (c : Ctx) (pg : Page) (r : Req) (h : r ∈ c.P.reqs.toList) (s : Json) (hs : c.P.reqStatus[stKey r.item]? = some s) :
    Has (c.screen (.page pg)) (stIcon (signOf s) (ofReq r.item)) := by
  have hq : Has (sideReq c.P (c.content pg).1 r) (stIcon (signOf s) (ofReq r.item)) := by
    unfold sideReq; dsimp only; rw [hs]
    refine has_el (.head _) (has_kid (k := stIcon (signOf s) (ofReq r.item)) ?_ (.here _ rfl) (by split <;> rfl))
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  refine (screen_side c pg (x := el .ul ((c.P.reqs.toList.filter fun q => J.s q.item "target" == J.s r.item "target").map (sideReq c.P (c.content pg).1)) "rq") ?_ rfl).trans
    (has_el (List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simp⟩)) hq)
  unfold sideOf; dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨J.s r.item "target", ?_, List.mem_append_right _ (.head _)⟩))
  exact List.mem_eraseDups.mpr (List.mem_map_of_mem (f := fun r : Req => J.s r.item "target") h)

/-- 題名: 目的ツリーのどの行にも、その目的・目標・手段の条件の件数が、状況ごとに付いている

変数:
* `c` — ページを作る内容
* `n` — 示す段の数の限り
* `g` — 目的、目標、手段
* `x` — 件数の表示 -/
theorem goal_counts (c : Ctx) (n : Nat) (g : Json) (x : Node) (h : x ∈ counts (goalCounts c.P (J.s g "id")) ("g|" ++ J.s g "id")) :
    Has (c.goalRow (n + 1) g) x := by
  have hx : Has x x := by
    unfold counts at h; dsimp only at h; split at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; exact .here _ rfl
  unfold Ctx.goalRow; dsimp only; unfold row
  exact block_head (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))) hx

/-- 題名: 目的ツリーの要件の行にも、その要件の条件の件数が、状況ごとに付いている

変数:
* `c` — ページを作る内容
* `gid` — 要件を挙げている目的・目標・手段
* `r` — 要件
* `x` — 件数の表示 -/
theorem requirement_counts (c : Ctx) (gid : String) (r : Req) (x : Node) (h : x ∈ counts (reqCounts c.P r) s!"q|{r.n}") :
    Has (c.reqRow gid r) x := by
  have hx : Has x x := by
    unfold counts at h; dsimp only at h; split at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; exact .here _ rfl
  unfold Ctx.reqRow; dsimp only; unfold row
  exact block_head (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ h)))) hx

/-- 題名: 目的ツリーの行を開くと、その下の目的・目標・手段と、それが挙げる要件が見える

変数:
* `c` — ページを作る内容
* `n` — 示す段の数の限り
* `g` — 目的、目標、手段
* `x` — その下の目的・目標・手段
* `r` — 挙げている要件 -/
theorem tree_children (c : Ctx) (n : Nat) (g : Json) (ho : c.kept (goalKey (J.s g "id")) (J.s g "parent" == "") = true) :
    (∀ x ∈ J.l c.P.cat "goals", J.s x "parent" = J.s g "id" → Has (c.goalRow (n + 2) g) (c.goalRow (n + 1) x)) ∧
      ∀ r ∈ reqsBelow c.P (J.s g "id"), Has (c.goalRow (n + 1) g) (c.reqRow (J.s g "id") r) := by
  constructor
  · intro x hx hp
    have hs : Has (c.goalRow (n + 1) x) (c.goalRow (n + 1) x) := by
      unfold Ctx.goalRow; dsimp only; unfold row; exact block_seen
    conv => arg 1; unfold Ctx.goalRow
    dsimp only; unfold row
    exact block_body ho (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, by simp [hp]⟩))) hs
  · intro r hr
    have hs : Has (c.reqRow (J.s g "id") r) (c.reqRow (J.s g "id") r) := by
      unfold Ctx.reqRow; dsimp only; unfold row; exact block_seen
    conv => arg 1; unfold Ctx.goalRow
    dsimp only; unfold row
    exact block_body ho (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))) hs

theorem lookup_map (xs : List (String × Nat)) (f : Nat → Bool) (k : String) :
    (xs.map fun x => (x.1, f x.2)).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨a, b⟩ := x; simp only [List.map_cons, List.lookup_cons, ih]; split <;> rfl

/-- 題名: 目的ツリーの条件の行には、その条件自身の状況の印があり、形式命題が無い条件の行には「形式化されていない」の印がある

変数:
* `c` — ページを作る内容
* `gid` — 要件を挙げている目的・目標・手段
* `r` — 要件
* `x` — 条件
* `i` — 条件の位置 -/
theorem tree_condition (c : Ctx) (gid : String) (r : Req) (x : Json) (i : Nat) :
    (∀ s, formal? x = true → condStatus c.P r i = some s → Has (c.condRow gid r x i) (stIcon (signOf s) (ofCond r.item i))) ∧
      (formal? x = false → Has (c.condRow gid r x i) (factMark false)) := by
  constructor
  · intro s hf hs
    unfold Ctx.condRow; dsimp only; simp only [hf, hs, ite_true]
    split
    · exact has_el (.head _) (has_el (.tail _ (.tail _ (.head _))) (.here _ rfl))
    · unfold row; exact block_head (.tail _ (.tail _ (.head _))) (.here _ rfl)
  · intro hf
    unfold Ctx.condRow; dsimp only; simp only [hf, Bool.false_eq_true, ite_false]
    split
    · exact has_el (.head _) (has_el (.tail _ (.tail _ (.head _))) (.here _ rfl))
    · unfold row; exact block_head (.tail _ (.tail _ (.head _))) (.here _ rfl)

/-- 題名: 段ごとに開くボタンは、選んだ段より上の行をすべて開き、ほかの行をすべて閉じる

変数:
* `a` — ページの状態
* `f` — 操作を選んだ所
* `l` — 段
* `P` — 開いているプロジェクト
* `k` — 目的ツリーの行
* `d` — その行の深さ -/
theorem level_opens (a : App) (f : From) (l : Level) (P : Project) (hP : a.store.projects[a.projectId]? = some P) (k : String) (d : Nat)
    (h : (treeRows P).lookup k = some d) :
    (((a.act f (.level l)).1.ui.keeps.lookup a.projectId).getD []).lookup k = some (decide (d < l.depth)) := by
  simp only [App.act, hP, App.keep, List.lookup_cons, beq_self_eq_true, Option.getD_some, turn_lookup]
  unfold openTo
  rw [lookup_map (treeRows P) (fun d => decide (d < l.depth)), h]; rfl

/-! ## Counterexamples -/

/-- 題名: 命題の本体には、その命題についての検証結果が示すどの反例もある

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この命題の名前
* `name` — 命題の宣言の名前
* `q` — 命題を示すための情報
* `d` — 命題の宣言
* `p` — 要件体系の中のこの命題
* `st` — 命題の状況の記録
* `e` — 検証結果の、命題ごとの項目
* `x` — 反例
* `i` — 検証結果の中での、反例の位置 -/
theorem counterexample_there (c : Ctx) (k name : String) (q : PropOf) (d p e x : Json) (st : Json × String) (i : Nat)
    (hd : c.decl name = .ok (some d)) (hr : ∃ r, c.reading name = .ok r) (hg : ∃ g, c.leanSegs (J.get (J.get d "pp") "signature") = .ok g)
    (hq : q.state = some st) (hp : q.prop = some p) (he : e ∈ J.l (resOf q.result) "propositions") (hi : J.s e "id" = J.s p "id")
    (hx : (J.l (resOf q.result) "counterexamples")[i]? = some x) (hy : J.s x "proposition" = J.s p "id") :
    Has (c.propBlock k name q) (c.cxView s!"{k}/cx{i}" x q.result i) := by
  obtain ⟨r, hr⟩ := hr; obtain ⟨g, hg⟩ := hg
  have h1 : Has (c.propResult k q.result (J.s p "id")) (c.cxView s!"{k}/cx{i}" x q.result i) := by
    unfold Ctx.propResult; dsimp only
    refine has_el (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_append_left _ he, by simp [hi]⟩, List.mem_append_right _
      (List.mem_map.mpr ⟨(x, i), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hx, by simp [hy]⟩, rfl⟩)⟩) (.here _ rfl)
  unfold Ctx.propBlock
  simp only [hd, hr, hg, wait, bind, Except.bind, pure, Except.pure, hq, hp]
  refine has_el (k := c.propResult k q.result (J.s p "id")) ?_ h1 (by cases q.run <;> rfl)
  iterate 5 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (.head _)

/-- 題名: 反例の表示には、どの入力テーブルについても、記録された行をすべて並べた表がある

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `t` — 入力テーブル -/
theorem counterexample_input (c : Ctx) (k : String) (x sr : Json) (i : Nat) (t : Json) (ht : t ∈ J.l (J.get x "content") "inputs") :
    ∃ m, Has (c.cxView k x sr i) (rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") m) := by
  let cause := J.get (J.get (J.get x "content") "outcome") "cause"
  refine ⟨if J.some? cause && J.s cause "sourceTable" == J.s t "table" then if J.has cause "confirmedByKernel" then some (rowKey (causeRow cause)) else none
    else none, ?_⟩
  unfold Ctx.cxView; dsimp only
  refine has_el ?_ (.here (rowsTable ..) rfl)
  iterate 6 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, .tail _ (.head _)⟩)

/-- 題名: 反例の行を並べた表には、記録されたどの行のどの値も、行の番号とともにある

変数:
* `cols` — カラムの名前
* `types` — カラムの型
* `rows` — 行
* `m` — 確認された原因の行
* `i` — 行の位置
* `r` — 行
* `v` — 値 -/
theorem rows_there (cols types rows : List Json) (m : Option String) (i : Nat) (r v : Json) (hr : rows[i]? = some r) (hv : v ∈ J.list r) :
    ∃ y, Has (rowsTable cols types rows m) y ∧ Says y (valText v) ∧ Has y (el .td [toString (i + 1) ++ if m == some (rowKey r) then " ◀" else ""] "meta") := by
  refine ⟨el .tr (el .td [toString (i + 1) ++ if m == some (rowKey r) then " ◀" else ""] "meta" :: (J.list r).map fun v => el .td [valText v])
    (if m == some (rowKey r) then "cxrow" else ""), ?_,
    has_el (.tail _ (List.mem_map_of_mem (f := fun v => el .td [tn (valText v)]) hv)) (has_el (.head _) (has_text _)), has_el (.head _) (.here _ rfl)⟩
  unfold rowsTable
  refine has_el (.head _) (has_el ?_ has_self)
  exact .tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨(r, i), List.mem_zipIdx_iff_getElem?.mpr hr, rfl⟩))

/-! ## Premises -/

/-- 題名: 前提の使われ方は 3 つの違う言葉で示し、使われていない前提を、外部で確認する前提とは言わない

変数:
* `u` — 前提の使われ方
* `v` — もう 1 つの使われ方 -/
theorem uses_differ (u v : Verify.Status.Use) (h : useWord u.name = useWord v.name) : u = v := by
  cases u <;> cases v <;> first | rfl | exact absurd h (by decide)

/-- 題名: 命題が立てている前提には、検証結果がその前提について記録した使われ方の言葉が付く

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この命題の名前
* `q` — 命題を示すための情報
* `i` — 前提の位置
* `name` — 前提の名前
* `shared` — 全命題に共通の前提か
* `u` — その前提の使われ方の記録 -/
theorem use_said (c : Ctx) (k : String) (q : PropOf) (i : Nat) (name : String) (shared : Bool) (u : Json) (hq : q.prop.isSome = true)
    (h : (q.common.map (·, true) ++ ((q.prop.map fun p => J.strs (J.get p "assumptions")).getD []).map (·, false))[i]? = some (name, shared))
    (hu : ((q.state.map fun s => J.l s.1 "assumptions").getD [])[i]? = some u) (hn : J.s u "name" = name) (hw : J.has u "use" = true) :
    ∃ n ∈ c.premisesOf k q, Says n ("　" ++ useWord (J.s u "use")) := by
  have he : (q.common.map (·, true) ++ ((q.prop.map fun p => J.strs (J.get p "assumptions")).getD []).map (·, false)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h'; rw [h'] at h; simp at h
  unfold Ctx.premisesOf; dsimp only
  simp only [when, hq, he, Bool.not_false, Bool.and_self, ite_true]
  refine ⟨_, .head _, has_el (.tail _ (.tail _ (.head _))) (has_el (List.mem_map.mpr ⟨((name, shared), i), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩)
    (has_el (k := el .span [tn ("　" ++ useWord (J.s u "use"))] "meta") ?_ (has_el (.head _) (has_text _))))⟩
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  simp only [hu, hn, hw, beq_self_eq_true, Bool.and_self, ite_true]; exact .head _

/-- 題名: 現在の対象についての結果が使われていないと記録した前提は、外部で確認する前提とは別の、使用されなかった前提の表にある

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `p` — 使われていないと記録された前提 -/
theorem unused_apart (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hu : p ∈ J.l (J.get (resOf sr) "assumptions") "unusedInThisRun") (hs : authored p = true) :
    (∃ r ∈ c.premiseRows.2, r.places = placesOf c.P p ∧ r.what = [c.premiseTitle (textOf p)]) ∧ Has c.projectPage (premiseTable c.premiseRows.2) := by
  have hm : ∃ r ∈ c.premiseRows.2, r.places = placesOf c.P p ∧ r.what = [c.premiseTitle (textOf p)] := by
    unfold Ctx.premiseRows; dsimp only
    exact ⟨_, List.mem_flatMap.mpr ⟨sr, List.mem_filter.mpr ⟨h, hp⟩, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu, hs⟩))⟩, rfl, rfl⟩
  refine ⟨hm, ?_⟩
  obtain ⟨r, hr, _⟩ := hm
  unfold Ctx.projectPage; dsimp only
  refine has_el (k := premiseTable c.premiseRows.2) ?_ (.here _ rfl)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  have : c.premiseRows.2.isEmpty = false := by simp [List.ne_nil_of_mem hr]
  simp [when, this]

/-- 題名: 前提の出どころの 4 つ（要件の作成者、入力テーブルのスキーマの宣言、実行環境の容量、外部の処理の契約）は、違う言葉で示す

変数:
* `a` — 前提の出どころ
* `b` — もう 1 つの出どころ -/
theorem origins_differ (a b : PremiseOrigin) (h : originWord (Verify.originName a) = originWord (Verify.originName b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 題名: 現在の対象についての結果が頼る外部の処理の契約、入力テーブルのスキーマ、実行環境の容量は、どれも、外部で確認する前提の表に、その出どころの行がある

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `p` — 検証結果が挙げる、外部の前提 -/
theorem premise_there (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hm : p ∈ J.l (resOf sr) "outsidePremises") :
    ((J.s p "kind" = "contract" → c.contractRow sr p ∈ c.premiseRows.1) ∧ (J.s p "kind" = "inputSchema" → c.schemaRow sr p ∈ c.premiseRows.1) ∧
      (J.s p "kind" = "executionEnvironment" → capacityRow sr p ∈ c.premiseRows.1)) ∧
      ∀ r ∈ c.premiseRows.1, Has c.projectPage (premiseTable c.premiseRows.1) := by
  have hr : sr ∈ presentResults c.P := List.mem_filter.mpr ⟨h, hp⟩
  have ho : ∀ k, J.s p "kind" = k → p ∈ (J.l (resOf sr) "outsidePremises").filter fun p => J.s p "kind" == k :=
    fun k hk => List.mem_filter.mpr ⟨hm, by simp [hk]⟩
  refine ⟨⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩, fun r hr => ?_⟩
  · refine List.mem_flatMap.mpr ⟨sr, hr, ?_⟩
    iterate 4 refine List.mem_append_left _ ?_
    exact List.mem_map_of_mem (ho _ hk)
  · refine List.mem_flatMap.mpr ⟨sr, hr, ?_⟩
    iterate 3 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ (List.mem_map_of_mem (ho _ hk))
  · exact List.mem_flatMap.mpr ⟨sr, hr, List.mem_append_right _ (List.mem_map_of_mem (ho _ hk))⟩
  · unfold Ctx.projectPage; dsimp only
    refine has_el (k := premiseTable c.premiseRows.1) ?_ (.here _ rfl)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    have : c.premiseRows.1.isEmpty = false := by simp [List.ne_nil_of_mem hr]
    simp [when, this]

/-- 題名: 外部の処理の契約に頼る結果について、最初の結論が、契約を添えない「すべての条件を証明済み」になることは無い

変数:
* `h` — 最初に示す結論
* `cs` — 結果が頼る契約の名前 -/
theorem never_unconditional (h : Verify.Status.Headline) (cs : List String) (hc : cs ≠ []) :
    h.textWith cs ≠ Verify.Status.Headline.allProved.textJa := by
  cases h
  case allProved =>
    intro e
    have := congrArg (fun s : String => s.toList[13]?) e
    simp [Verify.Status.Headline.textWith, hc, Verify.Status.Headline.textJa] at this
  case abnormal k => cases k <;> simp [Verify.Status.Headline.textWith, Verify.Status.Headline.textJa, Verify.Status.RunKind.headlineJa]
  all_goals simp [Verify.Status.Headline.textWith, Verify.Status.Headline.textJa]

theorem in_commas {xs : List H} {x : H} {n : Node} (hx : x ∈ xs) (hn : n ∈ x) (b : String) : n ∈ commas xs b := by
  cases hx with
  | head => exact List.mem_append_left _ hn
  | tail _ h => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, h, .tail _ hn⟩)

/-- 題名: 外部の処理の契約に頼る結果を示す要件のページは、契約のもとでの保証であることを、契約の名前とともに述べている

意味: 契約に頼る「証明済み」が、無条件の保証として読まれることを防ぐ。概要の結論の文に契約が付くことは、結論の文を作る側の命題が述べる。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `n` — 結果が頼る契約の名前 -/
theorem contracts_said (c : Ctx) (r : Req) (chosen : Option Nat) (hp : isPresent c.P.targetStatus[J.s r.item "target"]? = true) (n : String)
    (h : n ∈ contractsOf (resultFor c.P (J.s r.item "target"))) :
    Says (c.reqPage r chosen) n ∧
      Says (c.reqPage r chosen) "「証明済み」は、外部の処理の契約のもとでの保証です。実際の処理が契約を満たすことは、外部で確認します。契約: " := by
  have he : (contractsOf (resultFor c.P (J.s r.item "target"))).isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hv : ∀ x ∈ contractNote c.P (J.s r.item "target"), ∀ t, Says x t → Says (c.reqPage r chosen) t := by
    intro x hx t ht
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ ht
    iterate 6 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ hx
  unfold contractNote at hv; dsimp only at hv
  simp only [when, hp, he, Bool.not_false, Bool.and_self, ite_true] at hv
  refine ⟨hv _ (.head _) _ ?_, hv _ (.head _) _ (has_el (.head _) (has_text _))⟩
  exact has_el (.tail _ (in_commas (List.mem_map_of_mem (f := fun n => [code n]) h) (.head _) _)) (has_el (.head _) (has_text _))

/-- 題名: 正常実行が証明済みでないとき、証明済みの条件を示す要件のページは、正常実行の状況と、証明済みが成功する実行についての保証であることを述べている

意味: 実行が失敗しないことが証明されていないのに、「証明済み」が無条件の保証として読まれることを防ぐ。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `ts` — 検証対象の状況の記録
* `q` — 正常実行の要件 -/
theorem normal_said (c : Ctx) (r : Req) (chosen : Option Nat) (ts : Json) (q : Req) (h0 : J.s r.item "target" ≠ "")
    (ht : c.P.targetStatus[J.s r.item "target"]? = some ts) (hp : isPresent (some ts) = true)
    (hs : J.has ts "normalExecution" = true) (hn : J.s ts "normalExecution" ≠ "proved")
    (hq : normalOf c.P (J.s r.item "target") = some q) (hr : q.n ≠ r.n) (hc : J.n (reqCounts c.P r) "proved" ≠ 0) :
    Says (c.reqPage r chosen) " です。「証明済み」の条件は、形式モデルで成功する実行の出力についての保証です。" ∧
      Has (c.reqPage r chosen) (stWord (.of (J.s ts "normalExecution")) (ofReq q.item)) := by
  have hcor : corresponds ts = true := by simp [isPresent] at hp; exact hp.1.1
  have hv : ∀ x ∈ normalNote c.P (J.s r.item "target"), ∀ y, Has x y → Has (c.reqPage r chosen) y := by
    intro x hx y hy
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ hy
    iterate 5 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ ?_
    have ha : (J.s ts "normalExecution" != "proved" && (normalOf c.P (J.s r.item "target")).map (·.n) != some r.n
        && J.n (reqCounts c.P r) "proved" != 0) = true := by simp [hn, hq, hr, hc]
    simp only [h0, ite_false, ht, hcor, hp, Bool.not_true, Bool.false_eq_true, ha, when, ite_true]
    split
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  unfold normalNote at hv; simp only [ht, hq, when, hs, ite_true] at hv
  exact ⟨hv _ (.head _) _ (has_el (.tail _ (.tail _ (.tail _ (.head _)))) (has_text _)),
    hv _ (.head _) _ (has_el (.tail _ (.tail _ (.head _))) (.here _ rfl))⟩

/-- 題名: 検証結果が書いた、証明されていない理由は、どれもその命題の本体にある

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この命題の名前
* `name` — 命題の宣言の名前
* `q` — 命題を示すための情報
* `d` — 命題の宣言
* `p` — 要件体系の中のこの命題
* `st` — 命題の状況の記録
* `e` — 検証結果の、命題ごとの項目。正常実行の項目も含む
* `t` — 証明されていない理由 -/
theorem unproved_why (c : Ctx) (k name : String) (q : PropOf) (d p e t : Json) (st : Json × String)
    (hd : c.decl name = .ok (some d)) (hr : ∃ r, c.reading name = .ok r) (hg : ∃ g, c.leanSegs (J.get (J.get d "pp") "signature") = .ok g)
    (hq : q.state = some st) (hp : q.prop = some p)
    (he : e ∈ J.l (resOf q.result) "propositions" ∨ (J.some? (J.get (resOf q.result) "normalExecution") = true ∧ e = J.get (resOf q.result) "normalExecution"))
    (hi : J.s e "id" = J.s p "id") (ht : t ∈ J.l e "reasons") :
    Has (c.propBlock k name q) (jaInline q.result (textOf t)) := by
  obtain ⟨r, hr⟩ := hr; obtain ⟨g, hg⟩ := hg
  have h1 : Has (c.propResult k q.result (J.s p "id")) (jaInline q.result (textOf t)) := by
    unfold Ctx.propResult; dsimp only
    have hne : (J.l e "reasons").isEmpty = false := by simp [List.ne_nil_of_mem ht]
    have hm : e ∈ J.l (resOf q.result) "propositions" ++ (if J.some? (J.get (resOf q.result) "normalExecution") = true
        then [J.get (resOf q.result) "normalExecution"] else []) := by
      rcases he with he | ⟨h, rfl⟩
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (by simp [h])
    refine has_el (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨hm, by simp [hi]⟩, List.mem_append_left _
      (by simp only [hne, when, Bool.not_false, ite_true]; exact .head _)⟩) ?_
    exact has_el (.tail _ (.head _)) (has_el (List.mem_map_of_mem ht) (has_el (.head _) (.here _ (by unfold jaInline; split <;> rfl))))
  unfold Ctx.propBlock
  simp only [hd, hr, hg, wait, bind, Except.bind, pure, Except.pure, hq, hp]
  refine has_el (k := c.propResult k q.result (J.s p "id")) ?_ h1 (by cases q.run <;> rfl)
  iterate 5 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (.head _)

/-- 題名: SQL に書かれた位置より早い評価に頼る反例は、そのことと、実際の BigQuery がそう評価するとは限らないことを述べている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置 -/
theorem early_said (c : Ctx) (k : String) (x sr : Json) (i : Nat) (h : J.s (J.get (J.get x "content") "evaluation") "reference" = "earlyEvaluation") :
    Says (c.cxView k x sr i) "この実行は、行の条件や式を、SQL に書かれた位置より早く評価することに頼っている可能性があります。実際の BigQuery がそう評価するとは限りません。" := by
  have hp : ∀ t, Says (el .p [.text t] "" [.mark .role "early"]) t := fun t => has_el (.head _) (has_text _)
  unfold Ctx.cxView; dsimp only
  refine has_el ?_ (hp _)
  iterate 2 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (by simp only [h, when, beq_self_eq_true, ite_true]; exact .head _)

/-- 題名: 前提が両立することの証明が、行を持つ入力テーブルの上でないとき、結果はそのことを、どの命題についてかとともに、概要の「別途確認すること」に述べる

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前
* `title` — 検証対象の題名
* `ts` — 検証対象の状況の記録
* `q` — 検証結果の、命題ごとの項目
* `e` — その命題の証明の記録 -/
theorem rows_said (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) (hp : isPresent (some ts) = true)
    (q e : Json) (hq : q ∈ J.l (resOf (resultFor c.P name)) "propositions") (he : e ∈ J.l q "evidence")
    (hw : J.some? (J.get e "witnessRows") = true) (hc : J.s (J.get e "witnessRows") "code" ≠ "nonEmptyTables") :
    Has c.projectPage (jaInline (resultFor c.P name) (J.s (J.get e "witnessRows") "text")) ∧ Has c.projectPage (code (J.s q "id")) := by
  have hcon : c.P.targetStatus.contains name = true := by rw [HashMap.contains_eq_isSome_getElem?, ht]; rfl
  have hd : c.P.targetStatus.getD name .null = ts := by rw [HashMap.getD_eq_getD_getElem?, ht]; rfl
  have hm : ∃ ids, (J.s (J.get e "witnessRows") "text", ids) ∈ rowsUnconfirmed (resultFor c.P name) ∧ J.s q "id" ∈ ids := by
    unfold rowsUnconfirmed; dsimp only
    generalize hs : List.flatMap _ _ = said
    have hx : (J.s (J.get e "witnessRows") "text", J.s q "id") ∈ said := by
      rw [← hs]
      exact List.mem_flatMap.mpr ⟨q, List.mem_append_left _ hq, List.mem_filterMap.mpr ⟨e, he, by simp [hw, hc]⟩⟩
    exact ⟨_, List.mem_map.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map_of_mem (f := (·.1)) hx), rfl⟩,
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩)⟩
  obtain ⟨ids, hm, hi⟩ := hm
  have hv : ∀ x, Has (el .li [jaInline (resultFor c.P name) (J.s (J.get e "witnessRows") "text"),
      el .div (commas (ids.map fun i => [code i])) "meta"] "" [.mark .role "rows"]) x → Has c.projectPage x := by
    intro x hx
    unfold Ctx.projectPage; dsimp only
    refine has_el (k := c.targetBlock name title c.premiseRows.1) ?_ ?_
    · iterate 6 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(name, title), List.mem_filter.mpr ⟨List.mem_append_left _ h, ?_⟩, rfl⟩)
      change (J.some? (resultFor c.P name) && c.P.targetStatus.contains name) = true; rw [hr, hcon]; rfl
    · unfold Ctx.targetBlock; dsimp only; rw [hd]
      have hz : (rowsUnconfirmed (resultFor c.P name)).isEmpty = false := by simp [List.ne_nil_of_mem hm]
      simp only [hp, hz, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_false]
      refine has_el (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (.head _)))) ?_
      unfold dl
      refine has_el (k := el .dd _) (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .tail _ (.head _)⟩) ?_
      refine has_el (.head _) (has_el ?_ hx)
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
  exact ⟨hv _ (has_el (.head _) (.here _ (by unfold jaInline; split <;> rfl))),
    hv _ (has_el (.tail _ (.head _)) (has_el (in_commas (List.mem_map_of_mem (f := fun i => [code i]) hi) (.head _) _) (.here _ rfl)))⟩

/-- 題名: 契約に頼る要件の状況のデータは、要件にも、そのどの条件にも、どの命題にも、契約の名前を付けている

変数:
* `target` — 検証対象
* `n` — 正常実行の結果
* `uses` — 命題ごとの、前提の使われ方
* `r` — 要件の状況 -/
theorem contracts_carried (target : String) (n : Option Verify.Status.Verdict) (uses : Spec.Proposition → Json) (r : Verify.Status.RequirementState)
    (h : r.contracts ≠ []) :
    let x := Verify.Status.requirementJson target n uses r
    J.l x "contracts" ≠ [] ∧ ∀ c ∈ J.l x "conditions", J.l c "contracts" ≠ [] ∧ ∀ p ∈ J.l c "propositions", J.l p "contracts" ≠ [] := by
  have hs : ∀ xs : List (String × Json), (Json.obj xs).get? "contracts" = some (Translate.strs r.contracts) → J.l (.obj xs) "contracts" ≠ [] := by
    intro xs hx
    simpa [J.l, J.get, hx, Translate.strs, J.list] using h
  refine ⟨hs _ rfl, fun c hc => ?_⟩
  obtain ⟨⟨c, k⟩, _, rfl⟩ := List.mem_map.1 (show c ∈ List.map _ _ from hc)
  refine ⟨hs _ rfl, fun p hp => ?_⟩
  obtain ⟨⟨⟨p, v⟩, j⟩, _, rfl⟩ := List.mem_map.1 (show p ∈ List.map _ _ from hp)
  exact hs _ rfl

/-- 題名: 確認された原因の計算には、失敗した呼び出しのオペランドの値が添えてある

意味: 書かれた式がその値そのもの（`1` など）のオペランドは、値を繰り返さない。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `a` — 反例の記録の中の、原因
* `o` — 失敗した呼び出しのオペランドの記録 -/
theorem operand_said (c : Ctx) (k : String) (x sr : Json) (i : Nat) (a o : Json)
    (ha : a = J.get (J.get (J.get x "content") "outcome") "cause") (hk : J.has a "confirmedByKernel" = true)
    (ht : J.has (J.get a "place") "callText" = true) (ho : o ∈ J.l a "operands") (hv : valText (J.get o "value") ≠ J.s o "text") :
    Says (c.cxView k x sr i) (valText (J.get o "value")) := by
  subst ha
  have hf : o ∈ (J.l (J.get (J.get (J.get x "content") "outcome") "cause") "operands").filter
      fun o => valText (J.get o "value") != J.s o "text" := List.mem_filter.mpr ⟨ho, by simpa using hv⟩
  have hm : code (valText (J.get o "value")) ∈ operandsText (J.get (J.get (J.get x "content") "outcome") "cause") := by
    unfold operandsText; dsimp only
    rw [ite_eq_right (by simpa using List.ne_nil_of_mem hf)]
    exact .tail _ (List.mem_append_left _ (in_commas (List.mem_map_of_mem hf) (.tail _ (.tail _ (.head _))) _))
  have hp : ∀ (h : H) (A B D n : Node), Says (el .div ([el .p (h ++ (A :: B :: operandsText (J.get (J.get (J.get x "content") "outcome") "cause") ++ [D]))] ++ [n]))
      (valText (J.get o "value")) := fun h A B D n =>
    has_el (.head _) (has_el (List.mem_append_right _ (List.mem_append_left _ (.tail _ (.tail _ hm)))) (has_el (.head _) (has_text _)))
  unfold Ctx.cxView; dsimp only
  simp only [hk, ht, ite_true]
  exact has_el (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (.tail _ (.head _)))))) (hp (_ :: _) _ _ _ _)

/-- 題名: 契約に頼る「証明済み」の印は、語も記号も、無条件の「証明済み」とは違い、語は外部契約が前提であることを述べる

意味: 要件、条件、命題の印は、横の一覧、目的ツリー、要件一覧、要件のページのどこでも、状況の記録からこの 1 つの規則で決まる。

変数:
* `x` — 状況の記録
* `o` — 何についての印か -/
theorem contract_sign (x : Json) (o : String) (hc : J.l x "contracts" ≠ [])
    (hs : J.s x "status" = Verify.Status.State.proved.name ∨ J.s x "status" = Verify.Status.State.provedWithUnformalized.name) :
    Says (stWord (signOf x) o) (signOf x).word ∧
      (signOf x).word ∈ ["証明済み（外部契約が前提）", "証明済み（外部契約が前提）・未形式化あり"] ∧
      (signOf x).glyph ∉ [Sign.proved.glyph, (Sign.state .provedWithUnformalized).glyph] := by
  have he : (J.l x "contracts").isEmpty = false := by simp [hc]
  refine ⟨has_el (.tail _ (.tail _ (.head _))) (has_text _), ?_⟩
  unfold signOf
  rcases hs with hs | hs <;> rw [hs, he] <;> decide

/-- 題名: 概要の結論の印も、契約に頼るときは、無条件の「証明済み」の印と記号が違う

変数:
* `ts` — 検証対象の状況
* `s` — 結論に付く印 -/
theorem contract_headline (ts : Json) (s : Sign) (hc : J.l ts "contracts" ≠ []) (h : headlineSign ts = some s) :
    s.glyph ∉ [Sign.proved.glyph, (Sign.state .provedWithUnformalized).glyph] := by
  have he : (J.l ts "contracts").isEmpty = false := by simp [hc]
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [he, Bool.false_eq_true, ite_false]
  unfold headSign at ht
  split at ht <;> cases ht <;> decide

/-- 題名: 条件の件数は、契約に頼る証明済みの条件を、無条件に証明済みの条件とは別の印で数える

変数:
* `b` — 件数のデータ
* `n` — 無条件の「証明済み」の印に付いた数 -/
theorem contract_counts (b : Json) :
    (∀ n, (Sign.proved, n) ∈ countedIn b → n = J.n b "proved" - J.n b "underContracts") ∧
      (J.n b "underContracts" ≠ 0 → (Sign.contracted .proved, J.n b "underContracts") ∈ countedIn b) := by
  constructor
  · intro n h
    obtain ⟨s, _, hs⟩ := List.mem_map.1 (List.mem_filter.1 h).1
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp [countOf]
  · intro h
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨.contracted .proved, .tail _ (.head _), ?_⟩, by simp [h]⟩
    simp [countOf, Sign.proved]

/-- 題名: 反例が仮定した外部の処理の答えは、どれも、呼んだ処理の名前とともに反例の表示にあり、観測した値ではないと書かれている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `a` — 仮定した答え -/
theorem assumed_said (c : Ctx) (k : String) (x sr : Json) (i : Nat) (a : Json)
    (h : a ∈ J.l (J.get (J.get x "content") "assumedAnswers") "answers") :
    Says (c.cxView k x sr i) (calleeText (J.get a "callee")) ∧
      Says (c.cxView k x sr i) "観測した値ではありません。契約が許す答えの 1 つとして仮定したもので、実際の処理がこう答えるとは限りません。" := by
  have he : (J.l (J.get (J.get x "content") "assumedAnswers") "answers").isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hv : ∀ n ∈ assumedView (J.get x "content"), ∀ t, Says n t → Says (c.cxView k x sr i) t := by
    intro n hn t ht
    unfold Ctx.cxView; dsimp only
    refine has_el ?_ ht
    iterate 5 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ hn
  unfold assumedView at hv; dsimp only at hv
  simp only [when, he, Bool.not_false, ite_true] at hv
  exact ⟨hv _ (List.mem_append_right _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨a, h, .head _⟩)))) _ (has_el (.head _) (has_el (.head _) (has_text _))),
    hv _ (List.mem_append_right _ (.tail _ (.head _))) _ (has_el (.head _) (has_text _))⟩

/-! ## Requirements that were removed -/

theorem listed (c : Ctx) (title mark : String) (xs : List Listed) (x : Listed) (h : x ∈ xs) :
    ∃ n ∈ reqList c title mark xs, Has n (reqLine c mark x) := by
  have hn : xs.isEmpty = false := by simp [List.ne_nil_of_mem h]
  refine ⟨el .ul ((xs.filter fun y => J.s y.item "target" == J.s x.item "target").map (reqLine c mark)) "dl", ?_,
    has_el (List.mem_map_of_mem (List.mem_filter.mpr ⟨h, beq_self_eq_true (J.s x.item "target")⟩)) (.here _ rfl)⟩
  unfold reqList; dsimp only
  simp only [when, hn, Bool.not_false, ite_true]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨J.s x.item "target", List.mem_eraseDups.mpr (List.mem_map_of_mem (f := fun x : Listed => J.s x.item "target") h), ?_⟩)
  exact List.mem_append_right _ (.head _)

/-- 題名: 比較対象にあって現在は無い要件は、どれも、差分のページの「削除された要件」に、識別子とともに並んでいる

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `x` — 削除された要件の記録 -/
theorem removed_there (c : Ctx) (D : Delta) (x : Json) (h : x ∈ J.l D.df "removed") :
    Has (diffPage c D) (reqLine c "removed" { item := J.get x "item" }) ∧
      Says (diffPage c D) (if isCommon (J.get x "item") then "共通" else J.s (J.get x "item") "id") := by
  have hs : Says (reqLine c "removed" { item := J.get x "item" }) (if isCommon (J.get x "item") then "共通" else J.s (J.get x "item") "id") :=
    has_el (List.mem_append_left _ (List.mem_append_left _ (.head _))) (has_el (.head _) (by dsimp only; split <;> exact has_text _))
  suffices h : Has (diffPage c D) (reqLine c "removed" { item := J.get x "item" }) from ⟨h, h.trans hs⟩
  obtain ⟨n, hn, he⟩ := listed c "削除された要件" "removed" ((J.l D.df "removed").map fun x => { item := J.get x "item" })
    { item := J.get x "item" } (List.mem_map_of_mem (f := fun x => ({ item := J.get x "item" } : Listed)) h)
  unfold diffPage; dsimp only
  refine has_el (k := n) ?_ he
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  split
  · iterate 5 refine List.mem_append_left _ ?_
    exact hn
  · rename_i hne
    refine absurd ?_ hne
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine List.ne_nil_of_mem (a := n) ?_
    iterate 5 refine List.mem_append_left _ ?_
    exact hn

end Flowtract.Viewer
