import Flowtract.Viewer.Contents
import Flowtract.Verify.Status
import Flowtract.Verify.DataText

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

/-- The overview has the part of every target with a saved result. -/
theorem target_block (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) :
    Has c.projectPage (c.targetBlock name title c.premiseRows.1) := by
  have hc : c.P.targetStatus.contains name = true := by rw [HashMap.contains_eq_isSome_getElem?, ht]; rfl
  unfold Ctx.projectPage; dsimp only
  refine has_el (k := c.targetBlock name title c.premiseRows.1) ?_ (by unfold Ctx.targetBlock; exact has_self)
  iterate 7 refine List.mem_append_left _ ?_
  refine List.mem_append_right _ (List.mem_map.mpr ⟨(name, title), List.mem_filter.mpr ⟨List.mem_append_left _ h, ?_⟩, rfl⟩)
  change (J.some? (resultFor c.P name) && c.P.targetStatus.contains name) = true; rw [hr, hc]; rfl

/-- The first line of the part of a target: the sign of the conclusion and its sentence. The line carries the name of the target. -/
def headlineLine (name : String) (ts : Json) : Node :=
  el .p [match headlineSign ts with | some s => icon s | none => el .span ["⚠"] "ic" [.silent], " ", .text (J.s ts "headlineJa")]
    ("hline " ++ ((headlineSign ts).map (·.cls)).getD "ng") [.mark .of ("e|" ++ name), .mark .st (J.s ts "headline")]

/-- 題名: 保存した検証結果のあるどの検証対象にも、概要に、その結論の文とその印がある

意味: 文と印は、概要の中の、その検証対象の部分にある 1 つの行に、並んでいる。

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前
* `title` — 検証対象の題名
* `ts` — 検証対象の状況の記録
* `s` — 結論の印 -/
theorem headline_there (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) :
    Has c.projectPage (c.targetBlock name title c.premiseRows.1) ∧
      Has (c.targetBlock name title c.premiseRows.1) (headlineLine name ts) ∧
      Says (headlineLine name ts) (J.s ts "headlineJa") ∧
      match headlineSign ts with
        | some s => Has (headlineLine name ts) (icon s)
        | none => Has (headlineLine name ts) (el .span ["⚠"] "ic" [.silent]) := by
  have hd : c.P.targetStatus.getD name .null = ts := by rw [HashMap.getD_eq_getD_getElem?, ht]; rfl
  refine ⟨target_block c name title h hr ts ht, ?_, has_el (.tail _ (.tail _ (.head _))) (has_text _), ?_⟩
  · unfold Ctx.targetBlock; dsimp only; rw [hd]
    refine has_el (k := headlineLine name ts) ?_ has_self
    iterate 4 refine List.mem_append_left _ ?_
    exact .tail _ (.head _)
  · unfold headlineLine
    split <;> exact has_el (.head _) (.here _ rfl)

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
    Has (c.propBlock k name q) (c.cxView s!"{k}/cx{i}" (el .span q.condition) x q.result i) := by
  obtain ⟨r, hr⟩ := hr; obtain ⟨g, hg⟩ := hg
  have h1 : Has (c.propResult k (el .span q.condition) q.result (J.s p "id")) (c.cxView s!"{k}/cx{i}" (el .span q.condition) x q.result i) := by
    unfold Ctx.propResult; dsimp only
    refine has_el (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_append_left _ he, by simp [hi]⟩, List.mem_append_right _
      (List.mem_map.mpr ⟨(x, i), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hx, by simp [hy]⟩, rfl⟩)⟩) (.here _ rfl)
  unfold Ctx.propBlock
  simp only [hd, hr, hg, wait, bind, Except.bind, pure, Except.pure, hq, hp]
  refine has_el (k := c.propResult k (el .span q.condition) q.result (J.s p "id")) ?_ h1 (by cases q.run <;> rfl)
  iterate 5 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (.head _)

/-- The line over the rows of an input table of a counterexample: its name, and whether these are its rows before the run. -/
def inputHead (ct t : Json) : Node := el .div (code (J.s t "table") :: when (isBefore ct t) [.text "（実行の前の内容）"]) "meta"

/-- The row of an input table that is marked as the one of the cause, where the cause was confirmed and names this table. -/
def inputMark (ct t : Json) : Option String :=
  let cause := J.get (J.get ct "outcome") "cause"
  if J.some? cause && J.s cause "sourceTable" == J.s t "table" then if J.has cause "confirmedByKernel" then some (rowKey (causeRow cause)) else none else none

/-- The line and the table of an input table, one after the other in the display of a counterexample. -/
theorem inputs_shown (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (t : Json) (ht : t ∈ J.l (J.get x "content") "inputs") (m : Option String)
    (hm : m = inputMark (J.get x "content") t) :
    [inputHead (J.get x "content") t, rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") m] <:+: (c.cxView k v x sr i).kids ∧
      Has (c.cxView k v x sr i) (inputHead (J.get x "content") t) ∧
      Has (c.cxView k v x sr i) (rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") m) := by
  subst hm
  refine ⟨?_, ?_, ?_⟩
  · unfold Ctx.cxView; dsimp only [el, Node.kids]
    iterate 6 refine infix_left _ ?_
    refine infix_right _ ?_
    exact infix_piece (fun t => [inputHead (J.get x "content") t, rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") (inputMark (J.get x "content") t)]) ht
  all_goals
    unfold Ctx.cxView; dsimp only
    refine has_el ?_ has_self
    iterate 6 refine List.mem_append_left _ ?_
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, .head _⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, .tail _ (.head _)⟩)

/-- 題名: 反例の表示には、どの入力テーブルについても、記録された行をすべて並べた表がある

意味: 表のすぐ上の行に、そのテーブルの名前がある。印の付く行は、確認された原因の行だけで、原因がこのテーブルの行でなければ、どの行にも付かない。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `t` — 入力テーブル
* `rows` — そのテーブルの行の表 -/
theorem counterexample_input (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (t : Json) (ht : t ∈ J.l (J.get x "content") "inputs") :
    let rows := rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") (inputMark (J.get x "content") t)
    [inputHead (J.get x "content") t, rows] <:+: (c.cxView k v x sr i).kids ∧ Says (inputHead (J.get x "content") t) (J.s t "table") ∧ Has (c.cxView k v x sr i) rows := by
  obtain ⟨h1, _, h3⟩ := inputs_shown c k v x sr i t ht _ rfl
  exact ⟨h1, has_el (.head _) (has_el (.head _) (has_text _)), h3⟩

/-- The line that says in which case of a run a table that keeps its content was taken. -/
def caseLine (s : Json) : Node := el .li [code (J.s s "table"), .text ("　" ++ caseWord s)]

/-- 題名: 反例の表示は、実行をまたいで内容を保つテーブルごとに、初回の作成か、更新か、全件更新かを述べる

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `s` — 内容を保つテーブルの、この実行での場合の記録 -/
theorem case_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (s : Json) (h : s ∈ caseTables (J.get x "content")) :
    Has (c.cxView k v x sr i) (caseLine s) ∧ Says (caseLine s) (J.s s "table") ∧ Says (caseLine s) ("　" ++ caseWord s) := by
  have he : (caseTables (J.get x "content")).isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hv : ∀ n ∈ caseView (J.get x "content"), ∀ y, Has n y → Has (c.cxView k v x sr i) y := by
    intro n hn y hy
    unfold Ctx.cxView; dsimp only
    refine has_el ?_ hy
    iterate 5 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ (List.mem_append_left _ hn)
  unfold caseView at hv; dsimp only at hv
  simp only [when, he, Bool.not_false, ite_true] at hv
  exact ⟨hv _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))) _
      (has_el (List.mem_map_of_mem (f := caseLine) h) (.here _ rfl)),
    has_el (.head _) (has_el (.head _) (has_text _)), has_el (.tail _ (.head _)) (has_text _)⟩

/-- 題名: 反例の表示は、実行の前にテーブルが在るかどうかと、全件更新かどうかの 4 つの場合を、違う言葉で示す

変数:
* `t` — 内容を保つテーブル
* `u` — もう 1 つの、内容を保つテーブル
* `p` — 実行の前にテーブルが在るか
* `q` — もう 1 つの場合で、実行の前にテーブルが在るか
* `a` — 全件更新か
* `b` — もう 1 つの場合で、全件更新か -/
theorem cases_differ (t u : String) (p q a b : Bool) :
    let record (t : String) (p a : Bool) : Json :=
      .obj [("table", .str t), ("beforeTheRun", .str (if p then "present" else "absent")), ("fullRefresh", .bool a)]
    caseWord (record t p a) = caseWord (record u q b) → p = q ∧ a = b := by
  have h : ∀ (t : String) (p a : Bool), caseWord (.obj [("table", .str t), ("beforeTheRun", .str (if p then "present" else "absent")), ("fullRefresh", .bool a)]) =
      caseWord (.obj [("beforeTheRun", .str (if p then "present" else "absent")), ("fullRefresh", .bool a)]) := by
    intro t p a; cases p <;> cases a <;> rfl
  intro record he
  rw [show caseWord (record t p a) = _ from h t p a, show caseWord (record u q b) = _ from h u q b] at he
  revert he; revert p q a b; decide +kernel

/-- 題名: 命題が実行の時点を名指しすることを検証結果が記録していれば、命題の本体は、その文を述べている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この命題の名前
* `condition` — 命題の属する条件の文
* `sr` — 検証結果
* `q` — 検証結果の、命題ごとの項目 -/
theorem moment_said (c : Ctx) (k : String) (condition : Node) (sr q : Json) (hq : q ∈ J.l (resOf sr) "propositions") (hm : J.has q "momentOfRun" = true) :
    Has (c.propResult k condition sr (J.s q "id")) (jaInline sr (J.s q "momentOfRun")) := by
  unfold Ctx.propResult; dsimp only
  refine has_el (List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_append_left _ hq, by simp⟩, List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by simp only [hm, when, ite_true]; exact .head _)))⟩) ?_
  exact has_el (.head _) (.here _ (by unfold jaInline; split <;> rfl))

/-- The line of a statement of which a result does not guarantee the success: its node, and what is said of it. -/
def passedLine (sr p : Json) : Node := el .li [code (J.s p "table"), ": ", jaInline sr (J.s p "text")]

/-- The fold of the statements of which a result does not guarantee the success. -/
def Ctx.passedFold (c : Ctx) (k : String) (sr : Json) (ps : List Json) : Node :=
  c.fold (k ++ "/passed") [.text "この結果が成功を保証しない文"] (fun _ => [el .ul (ps.map (passedLine sr))]) "sm"

/-- 題名: 正常実行の結果のところの、開いた「この結果が成功を保証しない文」に、読み飛ばしたどの文も、ノードとともにある

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この命題の名前
* `condition` — 命題の属する条件の文
* `sr` — 検証結果
* `p` — 検証結果が挙げる、読み飛ばした文
* `F` — 「この結果が成功を保証しない文」の塊 -/
theorem passed_said (c : Ctx) (k : String) (condition : Node) (sr p : Json) (hn : J.some? (J.get (resOf sr) "normalExecution") = true)
    (hp : p ∈ J.l (J.get (resOf sr) "normalExecution") "passedOver") (ho : c.isOpen (k ++ "/passed") = true) :
    let F := c.passedFold k sr (J.l (J.get (resOf sr) "normalExecution") "passedOver")
    Has (c.propResult k condition sr (J.s (J.get (resOf sr) "normalExecution") "id")) F ∧ Says F "この結果が成功を保証しない文" ∧ Has F (passedLine sr p) ∧
      Has (passedLine sr p) (jaInline sr (J.s p "text")) ∧ Says (passedLine sr p) (J.s p "table") := by
  have hne : (J.l (J.get (resOf sr) "normalExecution") "passedOver").isEmpty = false := by simp [List.ne_nil_of_mem hp]
  refine ⟨?_, by unfold Ctx.passedFold Ctx.fold; exact block_head (.head _) (has_text _),
    by unfold Ctx.passedFold Ctx.fold; exact block_body ho (.head _) (has_el (List.mem_map_of_mem hp) has_self), has_el (.tail _ (.tail _ (.head _))) (.here _ (by unfold jaInline; split <;> rfl)), has_el (.head _) (has_el (.head _) (has_text _))⟩
  unfold Ctx.propResult; dsimp only
  refine has_el (List.mem_flatMap.mpr ⟨J.get (resOf sr) "normalExecution", List.mem_filter.mpr ⟨List.mem_append_right _ (by simp [hn]), by simp⟩,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp only [hne, when, Bool.not_false, ite_true]; exact .head _)))⟩) ?_
  exact block_seen

/-- 題名: 反例の表示は、実行をまたいで内容を保つテーブルの行に、実行の前の内容であることを添える

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `t` — 反例のデータのテーブル -/
theorem before_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (t : Json) (ht : t ∈ J.l (J.get x "content") "inputs")
    (h : isBefore (J.get x "content") t = true) :
    Has (c.cxView k v x sr i) (inputHead (J.get x "content") t) ∧
      Says (inputHead (J.get x "content") t) (J.s t "table") ∧ Says (inputHead (J.get x "content") t) "（実行の前の内容）" := by
  refine ⟨(inputs_shown c k v x sr i t ht _ rfl).2.1, has_el (.head _) (has_el (.head _) (has_text _)), ?_⟩
  unfold inputHead; simp only [when, h, ite_true]
  exact has_el (.tail _ (.head _)) (has_text _)

/-- A row of a table of rows: its number, with the mark where it is the row of the cause (`m`), and its values. -/
def valueRow (m : Option String) (r : Json) (i : Nat) : Node :=
  el .tr (el .td [toString (i + 1) ++ if m == some (rowKey r) then " ◀" else ""] "meta" :: (J.list r).map fun v => el .td [valText v])
    (if m == some (rowKey r) then "cxrow" else "")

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
    Has (rowsTable cols types rows m) (valueRow m r i) ∧
      Has (valueRow m r i) (el .td [toString (i + 1) ++ if m == some (rowKey r) then " ◀" else ""] "meta") ∧ Has (valueRow m r i) (el .td [valText v]) := by
  refine ⟨?_, has_el (.head _) (.here _ rfl), has_el (.tail _ (List.mem_map_of_mem (f := fun v => el .td [tn (valText v)]) hv)) has_self⟩
  unfold rowsTable
  refine has_el (.head _) (has_el (k := valueRow m r i) ?_ has_self)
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

theorem row_there (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true) (hm : p ∈ rowed sr) :
    c.outsideRow sr p ∈ c.premiseRows.1 := by
  refine List.mem_flatMap.mpr ⟨sr, List.mem_filter.mpr ⟨h, hp⟩, ?_⟩
  have ho : ∀ f : String → Bool, f (J.s p "kind") = true → c.outsideRow sr p ∈ ((rowed sr).filter fun p => f (J.s p "kind")).map (c.outsideRow sr) :=
    fun f hf => List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, hf⟩)
  cases h1 : J.s p "kind" == "contract" with
  | true => iterate 5 refine List.mem_append_left _ ?_
            exact ho (· == "contract") h1
  | false =>
    cases h2 : J.s p "kind" == "inputSchema" with
    | true => iterate 4 refine List.mem_append_left _ ?_
              exact List.mem_append_right _ (ho (· == "inputSchema") h2)
    | false => exact List.mem_append_left _ (List.mem_append_right _ (ho (fun k => !(k == "contract" || k == "inputSchema")) (by simp only [h1, h2]; rfl)))

theorem placed_there (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hs : c.placed sr p = true) : ∃ r ∈ c.premiseRows.1, r.origin = J.s p "origin" ∧ J.s p "origin" ≠ "author" := by
  unfold Ctx.placed at hs
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hb
  exact ⟨_, row_there c sr q h hp hq, by simpa using he, fun e => by simp [e] at ha⟩

/-- 題名: 現在の対象についての結果が、外部で確認するか、使われたかどうかを確定できないと記録した前提は、どの出どころのものも、外部で確認する前提の表に行がある

意味: その前提そのものの行か、同じ出どころの外部の前提の行である。画面が知らない出どころの前提も、落とさない。

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `p` — 検証結果が挙げる前提 -/
theorem stated_there (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hm : p ∈ J.l (J.get (resOf sr) "assumptions") "needingOutsideConfirmation" ∨ p ∈ J.l (J.get (resOf sr) "assumptions") "undetermined") :
    (∃ r ∈ c.premiseRows.1, r.origin = J.s p "origin" ∧ J.s p "origin" ≠ "author") ∨
      ∃ r ∈ c.premiseRows.1, r.places = placesOf c.P p ∧ c.premiseTitle (textOf p) ∈ r.what ∧
        ∀ t ∈ saidOf p, el .div [jaInline sr t] "meta" ∈ r.what := by
  cases hs : c.placed sr p with
  | true => exact .inl (placed_there c sr p h hp hs)
  | false =>
    have hr : sr ∈ presentResults c.P := List.mem_filter.mpr ⟨h, hp⟩
    refine .inr ?_
    have hw : ∀ note, (c.statedRow sr note p).places = placesOf c.P p ∧ c.premiseTitle (textOf p) ∈ (c.statedRow sr note p).what ∧
        ∀ t ∈ saidOf p, el .div [jaInline sr t] "meta" ∈ (c.statedRow sr note p).what :=
      fun _ => ⟨rfl, .head _, fun t ht => List.mem_append_right _ (List.mem_map_of_mem (f := fun t => el .div [jaInline sr t] "meta") ht)⟩
    rcases hm with hm | hm
    · refine ⟨c.statedRow sr "" p, List.mem_flatMap.mpr ⟨sr, hr, ?_⟩, hw _⟩
      iterate 3 refine List.mem_append_left _ ?_
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, by simp [hs]⟩))
    · refine ⟨c.statedRow sr "証明に使われたかどうかを確定できない" p, List.mem_flatMap.mpr ⟨sr, hr, ?_⟩, hw _⟩
      iterate 2 refine List.mem_append_left _ ?_
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, by simp [hs]⟩))

/-- 題名: 現在の対象についての結果が使われていないと記録した前提は、その出どころの行が外部で確認する前提の表にある場合を除いて、使用されなかった前提の表にある

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `p` — 使われていないと記録された前提 -/
theorem unused_apart (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hu : p ∈ J.l (J.get (resOf sr) "assumptions") "unusedInThisRun") :
    (∃ r ∈ c.premiseRows.1, r.origin = J.s p "origin" ∧ J.s p "origin" ≠ "author") ∨
      (∃ r ∈ c.premiseRows.2, r.places = placesOf c.P p ∧ c.premiseTitle (textOf p) ∈ r.what) ∧ Has c.projectPage (premiseTable c.premiseRows.2) := by
  cases hs : c.placed sr p with
  | true => exact .inl (placed_there c sr p h hp hs)
  | false =>
    have hm : ∃ r ∈ c.premiseRows.2, r.places = placesOf c.P p ∧ c.premiseTitle (textOf p) ∈ r.what := by
      exact ⟨c.statedRow sr "" p, List.mem_flatMap.mpr ⟨sr, List.mem_filter.mpr ⟨h, hp⟩, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu, by simp [hs]⟩))⟩,
        rfl, .head _⟩
    refine .inr ⟨hm, ?_⟩
    obtain ⟨r, hr, _⟩ := hm
    unfold Ctx.projectPage; dsimp only
    refine has_el (k := premiseTable c.premiseRows.2) ?_ (.here _ rfl)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    have : c.premiseRows.2.isEmpty = false := by simp [List.ne_nil_of_mem hr]
    simp [when, this]

/-- 題名: 前提の出どころの 6 つ（要件の作成者、入力テーブルのスキーマの宣言、SQL から決まる既にあるテーブルの列、実行環境の容量、実行の時点、外部の処理の契約）は、違う言葉で示す

変数:
* `a` — 前提の出どころ
* `b` — もう 1 つの出どころ -/
theorem origins_differ (a b : PremiseOrigin) (h : originWord (Verify.originName a) = originWord (Verify.originName b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 題名: 現在の対象についての結果が挙げる外部の前提は、どの種類でも、形式モデル全体の条件としてまとめるもの以外は、外部で確認する前提の表に 1 件ずつ行がある

意味: 種類についての仮定は、まとめる種類でないことだけである。画面が知らない種類の前提にも行がある。まとめる種類の前提がページに在ることは、`environment_there` が述べる。

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `p` — 検証結果が挙げる、外部の前提 -/
theorem premise_there (c : Ctx) (sr p : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hm : p ∈ J.l (resOf sr) "outsidePremises") (hk : Verify.ModelConditions.general p = false) :
    c.outsideRow sr p ∈ c.premiseRows.1 :=
  row_there c sr p h hp (List.mem_filter.mpr ⟨hm, by simp [hk]⟩)

/-- The rows of the table that show one premise, one per table or node concerned; what to confirm and where the premise comes from stand
in the first and reach over all of them. -/
def premiseLines (r : PremiseRow) : H := r.drawn.zipIdx.map fun (x, i) =>
  el .tr ([el .td [if x.1 == "特定できない" then x.1 else code x.1], el .td x.2] ++ when (i == 0) [el .td r.what "" [.rowspan r.drawn.length],
    el .td [originWord r.origin] "meta" [.rowspan r.drawn.length]])

/-- 題名: 外部で確認する前提の表のどの行も、確認内容と前提の出どころと、関わるテーブルやノードの名前を、概要のページに示している

意味: 1 つの前提の行は、表の中で続いている。関わるものの名前が 1 つも記録されていない前提も、行として示す。

変数:
* `c` — ページを作る内容
* `r` — 前提の表の行 -/
theorem row_drawn (c : Ctx) (r : PremiseRow) (hr : r ∈ c.premiseRows.1) :
    (∃ pre post, Has c.projectPage (table' "st prem" ["対象", "対象カラム", "確認内容", "前提の出どころ"] (pre ++ premiseLines r ++ post))) ∧
      (∃ n ∈ premiseLines r, Has n (el .td r.what "" [.rowspan r.drawn.length]) ∧ Says n (originWord r.origin)) ∧
      ∀ x ∈ r.places, ∃ n ∈ premiseLines r, Says n x.1 := by
  have ht : Has c.projectPage (premiseTable c.premiseRows.1) := by
    unfold Ctx.projectPage; dsimp only
    refine has_el (k := premiseTable c.premiseRows.1) ?_ (.here _ rfl)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
    have : c.premiseRows.1.isEmpty = false := by simp [List.ne_nil_of_mem hr]
    simp [when, this]
  have hl : ∀ (x : String × H) (i : Nat), r.drawn[i]? = some x →
      el .tr ([el .td [if x.1 == "特定できない" then x.1 else code x.1], el .td x.2] ++ when (i == 0) [el .td r.what "" [.rowspan r.drawn.length],
        el .td [originWord r.origin] "meta" [.rowspan r.drawn.length]]) ∈ premiseLines r := fun x i hx =>
    List.mem_map.mpr ⟨(x, i), List.mem_zipIdx_iff_getElem?.mpr hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨pre, post, he⟩ := infix_piece premiseLines hr
    refine ⟨pre, post, ?_⟩
    rw [he]; exact ht
  · have hd : ∃ x, r.drawn[0]? = some x := by
      unfold PremiseRow.drawn; split
      · exact ⟨_, rfl⟩
      · rename_i he
        cases hx : r.places with
        | nil => simp [hx] at he
        | cons x xs => exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := hd
    exact ⟨_, hl x 0 hx, has_el (.tail _ (.tail _ (.head _))) (.here _ rfl), has_el (.tail _ (.tail _ (.tail _ (.head _)))) (has_el (.head _) (has_text _))⟩
  · intro x hx
    have he : r.places.isEmpty = false := by simp [List.ne_nil_of_mem hx]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (show x ∈ r.drawn by unfold PremiseRow.drawn; simp only [he, Bool.false_eq_true, ite_false]; exact hx)
    refine ⟨_, hl x i hi, has_el (.head _) (has_el (.head _) ?_)⟩
    split
    · exact has_text _
    · exact has_el (.head _) (has_text _)

/-- 題名: 画面が形を持たない種類の前提の行には、前提の文、記録された種類、記録されたどのテーブルとノードもある

変数:
* `c` — ページを作る内容
* `sr` — 検証結果
* `p` — 検証結果が挙げる、外部の前提 -/
theorem unknown_kind_said (c : Ctx) (sr p : Json) (hk : J.s p "kind" ∉ ["", "contract", "inputSchema", "existingSchema", "executionEnvironment", "currentTime"]) :
    jaInline sr (textOf p) ∈ (c.outsideRow sr p).what ∧ (∃ n ∈ (c.outsideRow sr p).what, Says n ("この画面が知らない種類の前提: " ++ J.s p "kind")) ∧
      ∀ t, t ≠ "" → t ∈ J.strs (J.get p "tables") ++ J.s p "table" :: J.strs (J.get p "nodes") ++ [J.s p "node"] → t ∈ (c.outsideRow sr p).places.map (·.1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  have hr : c.outsideRow sr p = otherRow sr p := by unfold Ctx.outsideRow; split <;> simp_all
  rw [hr]; unfold otherRow; dsimp only
  refine ⟨.head _, ⟨_, .tail _ (.head _), has_el (.head _) ?_⟩, fun t h1 h2 => ?_⟩
  · simp only [hk.1, ite_false]; exact has_text _
  · exact List.mem_map.mpr ⟨_, List.mem_map_of_mem (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨h2, by simpa using h1⟩)), rfl⟩

/-- 題名: 成果物の読み取りが確認を求めることは、どれも、その対象の名前と文のある行として、外部で確認する前提の表にある

意味: マクロ、設定、ツールの版、ほかの処理が行を入れる入力テーブルなど、種類を問わない。同じ文は 1 行にまとめ、対象をすべて並べる。

変数:
* `c` — ページを作る内容
* `sr` — 現在の対象についての検証結果
* `w` — 検証結果に記録された、読み取りの警告 -/
theorem reading_there (c : Ctx) (sr w : Json) (h : sr ∈ c.P.results) (hp : isPresent c.P.targetStatus[J.s sr "target"]? = true)
    (hw : w ∈ J.l (resOf sr) "warnings") :
    ∃ r ∈ c.premiseRows.1, r.what = [jaInline sr (J.s w "confirm")] ∧ (J.s w "subject" ≠ "" → J.s w "subject" ∈ r.places.map (·.1)) := by
  refine ⟨_, List.mem_flatMap.mpr ⟨sr, List.mem_filter.mpr ⟨h, hp⟩, List.mem_append_right _
    (List.mem_map_of_mem (List.mem_eraseDups.mpr (List.mem_map_of_mem (f := (J.s · "confirm")) hw)))⟩, rfl, fun hs => ?_⟩
  exact List.mem_map.mpr ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, by simp⟩), by simp [hs]⟩

theorem in_commas {xs : List H} {x : H} {n : Node} (hx : x ∈ xs) (hn : n ∈ x) (b : String) : n ∈ commas xs b := by
  cases hx with
  | head => exact List.mem_append_left _ hn
  | tail _ h => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, h, .tail _ hn⟩)

theorem environment_item (r p : Json) (hm : p ∈ J.l r "outsidePremises") (hk : Verify.ModelConditions.general p = true)
    (s : String) (hs : p.get? "text" = some (.str s)) :
    ∃ m ∈ J.list (Verify.ModelConditions.json r), .str s ∈ J.l m "sources" ∧
      ∀ t ∈ Verify.ModelConditions.tablesIn p, t ∈ J.strs (J.get m "tables") := by
  have he : (⟨(p.getStr? "kind").getD "", s, Verify.ModelConditions.tablesIn p⟩ : Verify.ModelConditions.Entry) ∈ Verify.ModelConditions.entriesIn r := by
    have hm : p ∈ ((r.get? "outsidePremises").bind Json.items?).getD [] := by
      unfold J.l J.get at hm
      cases h : r.get? "outsidePremises" with
      | none => simp [h, J.list] at hm
      | some x => cases x <;> simp_all [J.list, Json.items?]
    exact List.mem_filterMap.mpr ⟨p, hm, by simp [hk, Verify.ModelConditions.entryOf, Json.getStr?, hs, Json.str?]⟩
  obtain ⟨i, hi, -, h1, h2⟩ := (Verify.ModelConditions.itemsOf_covers _).1 _ he
  refine ⟨_, List.mem_map_of_mem hi, List.mem_map_of_mem (f := Json.str) h1, fun t ht => ?_⟩
  exact List.mem_map.mpr ⟨.str t, List.mem_map_of_mem (f := Json.str) (h2 t ht), rfl⟩

/-- The fold 「実行環境について確認すること」 of a target, with the number and the names of what it lists. -/
def Ctx.environmentFold (c : Ctx) (name : String) (ts : Json) : Node :=
  c.kfold ("model|" ++ name) [.text (s!"実行環境について確認すること（{(J.l ts "modelConditions").length} 件）: " ++ "、".intercalate ((J.l ts "modelConditions").map (J.s · "name")))]
    (fun _ => c.modelView ("model|" ++ name) ts (resultFor c.P name)) [.id s!"mc{c.P.results.findIdx fun x => J.s x "target" == name}"]

/-- The line that says what a proof that the premises can hold together does not show, with the propositions it is about. -/
def unconfirmedLine (sr : Json) (text : String) (ids : List String) : Node :=
  el .li [jaInline sr text, el .div (commas (ids.map fun i => [code i])) "meta"] "" [.mark .role "rows"]

/-- What stands beside 「別途確認すること」 in the part of a target. -/
def Ctx.confirmPart (c : Ctx) (name : String) (ts : Json) : Node :=
  let sr := resultFor c.P name
  let mine := (c.premiseRows.1.filter (·.target == name)).length
  el .dd [el .ul (when (mine != 0) [el .li [hereLink c.P "prem" s!"外部で確認する前提 {mine} 件"]] ++ (rowsUnconfirmed sr).map (fun (t, ids) => unconfirmedLine sr t ids)
    ++ when (!(J.l ts "modelConditions").isEmpty) [el .li [c.environmentFold name ts]]) "plain"]

/-- In the part of a target with a present result, 「別途確認すること」 stands right before its content, where there is something of the environment or of the witnesses to confirm. -/
theorem confirm_there (c : Ctx) (name title : String) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) (hp : isPresent (some ts) = true)
    (hn : (J.l ts "modelConditions").isEmpty = false ∨ (rowsUnconfirmed (resultFor c.P name)).isEmpty = false) :
    ∃ facts, Has (c.targetBlock name title c.premiseRows.1) facts ∧ [el .dt ["別途確認すること"], c.confirmPart name ts] <:+: facts.kids ∧ Has facts (c.confirmPart name ts) := by
  have hd : c.P.targetStatus.getD name .null = ts := by rw [HashMap.getD_eq_getD_getElem?, ht]; rfl
  have he : ((c.premiseRows.1.filter (·.target == name)).length == 0 && (J.l ts "modelConditions").isEmpty && (rowsUnconfirmed (resultFor c.P name)).isEmpty) = false := by
    rcases hn with h | h <;> simp [h]
  unfold Ctx.targetBlock; dsimp only; rw [hd]
  simp only [hp, he, Bool.not_true, Bool.false_eq_true, ite_false]
  refine ⟨_, has_el (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (.head _)))) (by unfold dl; exact has_self), ?_, ?_⟩
  · exact infix_piece (a := (("別途確認すること", (c.confirmPart name ts).kids) : String × H)) (fun r : String × H => [el .dt [.text r.1], el .dd r.2]) (List.mem_append_right _ (.head _))
  · exact has_el (k := c.confirmPart name ts) (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .tail _ (.head _)⟩) has_self

/-- 題名: 形式モデル全体の条件としてまとめる外部の前提は、どれも、概要の、開いた「実行環境について確認すること」に、文とテーブルが残っている

意味: 前提をまとめた項目があり、その項目の部分に、前提のどのテーブルもある。項目がまとめた文の 1 つが、前提の文である。どちらも、その検証対象の部分の「別途確認すること」にある「実行環境について確認すること」の塊の中にある。
まとめた項目の名前は、閉じているときにも見出しにある。ここで仮定するのは、カタログの項目 `modelConditions` が、その検証結果から作られたことである。

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前
* `title` — 検証対象の題名
* `ts` — 検証対象の状況の記録
* `p` — 検証結果が挙げる、外部の前提
* `s` — 前提の文
* `m` — 前提をまとめた項目
* `l` — その項目の部分
* `t` — 前提のテーブル
* `B` — その検証対象の部分
* `F` — 「実行環境について確認すること」の塊
* `n` — 塊の中身の 1 つ -/
theorem environment_there (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) (hp : isPresent (some ts) = true)
    (hc : J.get ts "modelConditions" = Verify.ModelConditions.json (resOf (resultFor c.P name)))
    (p : Json) (hm : p ∈ J.l (resOf (resultFor c.P name)) "outsidePremises") (hk : Verify.ModelConditions.general p = true)
    (s : String) (hs : p.get? "text" = some (.str s))
    (ho : c.kept ("f:" ++ ("model|" ++ name)) = true) (hx : c.isOpen ("model|" ++ name ++ "/texts") = true) :
    let B := c.targetBlock name title c.premiseRows.1
    let F := c.environmentFold name ts
    let content := c.modelView ("model|" ++ name) ts (resultFor c.P name)
    (Has c.projectPage B ∧ Has B (c.confirmPart name ts) ∧ Has (c.confirmPart name ts) F ∧
        Says F (s!"実行環境について確認すること（{(J.l ts "modelConditions").length} 件）: " ++ "、".intercalate ((J.l ts "modelConditions").map (J.s · "name")))) ∧
      ∃ m ∈ J.l ts "modelConditions",
      (s ∈ (J.l m "sources").map textOf ∧ ∃ n ∈ content, Has F n ∧ Has n (el .li [jaInline (resultFor c.P name) s])) ∧
      ∃ l, (∃ n ∈ content, Has F n ∧ Has n l) ∧ .mark .condition (J.s m "name") ∈ l.attrs ∧ ∀ t ∈ Verify.ModelConditions.tablesIn p, Has l (code t) := by
  intro B F content
  obtain ⟨m, hmi, hmt, hmx⟩ := environment_item _ p hm hk s hs
  rw [← hc] at hmi
  have hne : (J.l ts "modelConditions").isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (a := m) hmi)
  obtain ⟨facts, h1, _, h2⟩ := confirm_there c name title ts ht hp (.inl hne)
  have hf : Has (c.confirmPart name ts) F := by
    refine has_el (.head _) (has_el (k := el .li [F]) (List.mem_append_right _ (by simp only [when, hne, Bool.not_false, ite_true]; exact .head _)) (has_el (.head _) ?_))
    unfold F Ctx.environmentFold Ctx.kfold; exact block_seen
  have hv : ∀ n ∈ content, ∀ x, Has n x → ∃ n ∈ content, Has F n ∧ Has n x := fun n hn x hx => ⟨n, hn, by unfold F Ctx.environmentFold Ctx.kfold; exact block_body ho hn hx.self, hx⟩
  refine ⟨⟨target_block c name title h hr ts ht, h1.trans h2, hf, by unfold F Ctx.environmentFold Ctx.kfold; exact block_head (.head _) (has_text _)⟩, m, hmi, ⟨List.mem_map.mpr ⟨.str s, hmt, rfl⟩, ?_⟩,
    _, hv _ (.head _) _ (has_el (List.mem_map_of_mem hmi) has_self), ?_, ?_⟩
  · refine hv _ (.tail _ (.head _)) _ ?_
    unfold Ctx.fold
    exact block_body hx (k := el .ul _ "tb") (.head _) (has_el (List.mem_map.mpr ⟨s, List.mem_flatMap.mpr ⟨m, hmi, List.mem_map.mpr ⟨.str s, hmt, rfl⟩⟩, rfl⟩) has_self)
  · simp [el, Node.attrs]
  · intro t ht'
    have htt := hmx t ht'
    refine has_el (k := el .div ("対象: " :: commas ((J.strs (J.get m "tables")).map fun t => [code t])) "meta") (List.mem_append_left _ (List.mem_append_right _ ?_)) ?_
    · have : (J.strs (J.get m "tables")).isEmpty = false := by simp [List.ne_nil_of_mem htt]
      simp only [when, this, Bool.not_false, ite_true]; exact .head _
    · exact has_el (.tail _ (in_commas (List.mem_map_of_mem (f := fun t => [code t]) htt) (.head _) _)) has_self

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

/-- 題名: 外部の処理の契約に頼り、証明済みの命題か証明済みの正常実行がある結果を示す要件のページは、契約のもとでの保証であることを、契約の名前とともに述べている

意味: 契約に頼る「証明済み」が、無条件の保証として読まれることを防ぐ。概要の結論の文に契約が付くことは、結論の文を作る側の命題が述べる。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `n` — 結果が頼る契約の名前
* `x` — ページの中の、契約についての文 -/
theorem contracts_said (c : Ctx) (r : Req) (chosen : Option Nat) (hp : isPresent c.P.targetStatus[J.s r.item "target"]? = true) (n : String)
    (h : n ∈ contractsOf (resultFor c.P (J.s r.item "target"))) 
    (hy : (∃ p ∈ J.l (resOf (resultFor c.P (J.s r.item "target"))) "propositions", J.s p "result" = "proved") ∨
      J.s (J.get (resOf (resultFor c.P (J.s r.item "target"))) "normalExecution") "result" = "proved") :
    ∃ x ∈ contractNote c.P (J.s r.item "target"), Has (c.reqPage r chosen) x ∧ Says x n ∧
      Says x "「証明済み」は、外部の処理の契約のもとでの保証です。実際の処理が契約を満たすことは、外部で確認します。契約: " := by
  replace hy : provedAny (resultFor c.P (J.s r.item "target")) = true := by
    unfold provedAny
    rcases hy with ⟨p, hp, h⟩ | h
    · exact List.any_eq_true.mpr ⟨p, List.mem_append_left _ hp, by rw [h]; rfl⟩
    · exact List.any_eq_true.mpr ⟨_, List.mem_append_right _ (.head _), by rw [h]; rfl⟩
  have he : (contractsOf (resultFor c.P (J.s r.item "target"))).isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hv : ∀ x ∈ contractNote c.P (J.s r.item "target"), Has x x → Has (c.reqPage r chosen) x := by
    intro x hx hs
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ hs
    iterate 6 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ hx
  have hm : el .p (Node.text "「証明済み」は、外部の処理の契約のもとでの保証です。実際の処理が契約を満たすことは、外部で確認します。契約: "
      :: commas ((contractsOf (resultFor c.P (J.s r.item "target"))).map fun n => [code n])) "" [.mark .role "contracts"] ∈ contractNote c.P (J.s r.item "target") := by
    unfold contractNote; dsimp only
    simp only [when, hp, he, hy, Bool.not_false, Bool.and_self, ite_true]; exact .head _
  exact ⟨_, hm, hv _ hm has_self, has_el (.tail _ (in_commas (List.mem_map_of_mem (f := fun n => [code n]) h) (.head _) _)) (has_el (.head _) (has_text _)),
    has_el (.head _) (has_text _)⟩

/-- 題名: 正常実行が証明済みでないとき、証明済みの条件を示す要件のページは、正常実行の状況と、証明済みが成功する実行についての保証であることを述べている

意味: 実行が失敗しないことが証明されていないのに、「証明済み」が無条件の保証として読まれることを防ぐ。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `ts` — 検証対象の状況の記録
* `q` — 正常実行の要件
* `x` — ページの中の、正常実行についての文 -/
theorem normal_said (c : Ctx) (r : Req) (chosen : Option Nat) (ts : Json) (q : Req) (h0 : J.s r.item "target" ≠ "")
    (ht : c.P.targetStatus[J.s r.item "target"]? = some ts) (hp : isPresent (some ts) = true)
    (hs : J.has ts "normalExecution" = true) (hn : J.s ts "normalExecution" ≠ "proved")
    (hq : normalOf c.P (J.s r.item "target") = some q) (hr : q.n ≠ r.n) (hc : J.n (reqCounts c.P r) "proved" ≠ 0) :
    ∃ x ∈ normalNote c.P (J.s r.item "target"), Has (c.reqPage r chosen) x ∧ Has x (stWord (.of (J.s ts "normalExecution")) (ofReq q.item)) ∧
      Says x " です。「証明済み」の条件は、形式モデルで成功する実行の出力についての保証です。" := by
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
  have he : normalNote c.P (J.s r.item "target") = [warn [link (.project c.P.id (.req q.n none)) ["正常実行"], " は ",
      stWord (.of (J.s ts "normalExecution")) (ofReq q.item), " です。「証明済み」の条件は、形式モデルで成功する実行の出力についての保証です。"]] := by
    unfold normalNote; simp only [ht, hq, when, hs, ite_true]
  rw [he] at hv ⊢
  exact ⟨_, .head _, hv _ (.head _) _ has_self, has_el (.tail _ (.tail _ (.head _))) (.here _ rfl), has_el (.tail _ (.tail _ (.tail _ (.head _)))) (has_text _)⟩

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
  have h1 : Has (c.propResult k (el .span q.condition) q.result (J.s p "id")) (jaInline q.result (textOf t)) := by
    unfold Ctx.propResult; dsimp only
    have hne : (J.l e "reasons").isEmpty = false := by simp [List.ne_nil_of_mem ht]
    have hm : e ∈ J.l (resOf q.result) "propositions" ++ (if J.some? (J.get (resOf q.result) "normalExecution") = true
        then [J.get (resOf q.result) "normalExecution"] else []) := by
      rcases he with he | ⟨h, rfl⟩
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (by simp [h])
    refine has_el (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨hm, by simp [hi]⟩, List.mem_append_left _ (List.mem_append_right _
      (by simp only [hne, when, Bool.not_false, ite_true]; exact .head _))⟩) ?_
    exact has_el (.tail _ (.head _)) (has_el (List.mem_map_of_mem ht) (has_el (.head _) (.here _ (by unfold jaInline; split <;> rfl))))
  unfold Ctx.propBlock
  simp only [hd, hr, hg, wait, bind, Except.bind, pure, Except.pure, hq, hp]
  refine has_el (k := c.propResult k (el .span q.condition) q.result (J.s p "id")) ?_ h1 (by cases q.run <;> rfl)
  iterate 5 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (.head _)

/-- 題名: 書かれた順の評価を主張しない反例は、MERGE の対応の失敗でも、書かれた順でも起こると計算できたものでもなければ、早い評価に頼りうることと、実際の BigQuery がそう評価するとは限らないことを述べている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置 -/
theorem early_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (h : J.s (J.get (J.get x "content") "evaluation") "reference" = "earlyEvaluation")
    (hm : isMerge (J.get (J.get (J.get x "content") "outcome") "cause") = false)
    (hw : J.s (J.get (J.get (J.get x "content") "evaluation") "writtenOrder") "code" ≠ "alsoAsWritten") :
    Says (c.cxView k v x sr i) "この実行は、行の条件や式を、SQL に書かれた位置より早く評価することに頼っている可能性があります。実際の BigQuery がそう評価するとは限りません。" := by
  have hp : ∀ t, Says (el .p [.text t] "" [.mark .role "early"]) t := fun t => has_el (.head _) (has_text _)
  unfold Ctx.cxView; dsimp only
  refine has_el ?_ (hp _)
  iterate 2 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (by simp only [h, hm, when, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true, beq_eq_false_iff_ne.mpr hw, Bool.false_eq_true, ite_false]; exact .head _)

/-- 題名: 書かれた順でも起こると Flowtract が計算した反例は、MERGE の対応の失敗でなければ、早い評価に頼らなくても起こることと、それが計算であることを述べている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置 -/
theorem also_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (h : J.s (J.get (J.get x "content") "evaluation") "reference" = "earlyEvaluation")
    (hm : isMerge (J.get (J.get (J.get x "content") "outcome") "cause") = false)
    (hw : J.s (J.get (J.get (J.get x "content") "evaluation") "writtenOrder") "code" = "alsoAsWritten") :
    Says (c.cxView k v x sr i) "行の条件や式を SQL に書かれた位置より早く評価することに頼らなくても、この反例と同じことが起こります。これは Flowtract がデータから計算したことで、Lean のカーネルは確認していません（反例のデータが、書かれた順の評価を主張していません）。" := by
  have hp : ∀ t, Says (el .p [.text t] "" [.mark .role "early"]) t := fun t => has_el (.head _) (has_text _)
  unfold Ctx.cxView; dsimp only
  refine has_el ?_ (hp _)
  iterate 2 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (by simp only [h, hm, hw, when, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true]; exact .head _)

/-- 題名: 前提が両立することの証明が、行を持つ入力テーブルの上でないとき、結果はそのことを、どの命題についてかとともに、概要の「別途確認すること」に述べる

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前
* `title` — 検証対象の題名
* `ts` — 検証対象の状況の記録
* `q` — 検証結果の、命題ごとの項目
* `e` — その命題の証明の記録
* `ids` — その文が当たる命題の識別子の一覧
* `facts` — その検証対象の部分の、「別途確認すること」のある一覧 -/
theorem rows_said (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hr : J.some? (resultFor c.P name) = true) (ts : Json) (ht : c.P.targetStatus[name]? = some ts) (hp : isPresent (some ts) = true)
    (q e : Json) (hq : q ∈ J.l (resOf (resultFor c.P name)) "propositions") (he : e ∈ J.l q "evidence")
    (hw : J.some? (J.get e "witnessRows") = true) (hc : J.s (J.get e "witnessRows") "code" ≠ "nonEmptyTables") :
    let sr := resultFor c.P name
    Has c.projectPage (c.targetBlock name title c.premiseRows.1) ∧
      (∃ facts, Has (c.targetBlock name title c.premiseRows.1) facts ∧ [el .dt ["別途確認すること"], c.confirmPart name ts] <:+: facts.kids ∧ Has facts (c.confirmPart name ts)) ∧
      ∃ ids, (J.s (J.get e "witnessRows") "text", ids) ∈ rowsUnconfirmed sr ∧ J.s q "id" ∈ ids ∧
        Has (c.confirmPart name ts) (unconfirmedLine sr (J.s (J.get e "witnessRows") "text") ids) ∧
        Has (unconfirmedLine sr (J.s (J.get e "witnessRows") "text") ids) (code (J.s q "id")) := by
  intro sr
  have hm : ∃ ids, (J.s (J.get e "witnessRows") "text", ids) ∈ rowsUnconfirmed (resultFor c.P name) ∧ J.s q "id" ∈ ids := by
    unfold rowsUnconfirmed; dsimp only
    generalize hs : List.flatMap _ _ = said
    have hx : (J.s (J.get e "witnessRows") "text", J.s q "id") ∈ said := by
      rw [← hs]
      exact List.mem_flatMap.mpr ⟨q, List.mem_append_left _ hq, List.mem_filterMap.mpr ⟨e, he, by simp [hw, hc]⟩⟩
    exact ⟨_, List.mem_map.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map_of_mem (f := (·.1)) hx), rfl⟩,
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩)⟩
  obtain ⟨ids, hm, hi⟩ := hm
  have hz : (rowsUnconfirmed (resultFor c.P name)).isEmpty = false := by simp [List.ne_nil_of_mem hm]
  refine ⟨target_block c name title h hr ts ht, confirm_there c name title ts ht hp (.inr hz), ids, hm, hi, ?_,
    has_el (.tail _ (.head _)) (has_el (in_commas (List.mem_map_of_mem (f := fun i => [code i]) hi) (.head _) _) (.here _ rfl))⟩
  refine has_el (.head _) (has_el (k := unconfirmedLine sr (J.s (J.get e "witnessRows") "text") ids) ?_ has_self)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))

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

/-- What was confirmed about the violation is in every counterexample. -/
theorem cause_there (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) : ∀ n ∈ causeView (J.get x "content")
    (mayFail (J.get x "content")), n ∈ (c.cxView k v x sr i).kids := by
  intro n hn
  unfold Ctx.cxView; dsimp only [el, Node.kids]
  iterate 3 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ hn

/-- An operand of the call that failed: what is written, and its value. -/
def operandText (o : Json) : H := [code (J.s o "text"), " = ", code (valText (J.get o "value"))]

/-- 題名: 確認された原因の計算には、失敗した呼び出しのオペランドの値が添えてある

意味: 書かれた式と値は、失敗した呼び出しと同じ文の中に、続けて並ぶ。書かれた式がその値そのもの（`1` など）のオペランドは、値を繰り返さない。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `a` — 反例の記録の中の、原因
* `o` — 失敗した呼び出しのオペランドの記録
* `n` — 確認された原因の部分
* `ks` — 原因の文の中身 -/
theorem operand_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (a o : Json)
    (ha : a = J.get (J.get (J.get x "content") "outcome") "cause") (hk : J.has a "confirmedByKernel" = true) (he : assumedFailure a = false)
    (ht : J.has (J.get a "place") "callText" = true) (ho : o ∈ J.l a "operands") (hv : valText (J.get o "value") ≠ J.s o "text") :
    ∃ n ∈ causeView (J.get x "content") (mayFail (J.get x "content")), Has (c.cxView k v x sr i) n ∧
      ∃ ks, Has n (el .p ks) ∧ code (J.s (J.get a "place") "callText") "cxval" ∈ ks ∧ operandText o <:+: ks := by
  have hf : o ∈ (J.l a "operands").filter fun o => valText (J.get o "value") != J.s o "text" := List.mem_filter.mpr ⟨ho, by simpa using hv⟩
  have hm : operandText o <:+: operandsText a := by
    unfold operandsText; dsimp only
    rw [ite_eq_right (by simpa using List.ne_nil_of_mem hf)]
    exact infix_left _ (List.infix_cons (infix_commas (List.mem_map_of_mem (f := operandText) hf) _))
  have hp : ∀ (h rest : H) (A B D : Node), Has (el .div ([el .p (h ++ (A :: B :: operandsText a ++ [D]))] ++ rest)) (el .div ([el .p (h ++ (A :: B :: operandsText a ++ [D]))] ++ rest)) ∧
      ∃ ks, Has (el .div ([el .p (h ++ (A :: B :: operandsText a ++ [D]))] ++ rest)) (el .p ks) ∧ B ∈ ks ∧ operandText o <:+: ks :=
    fun h rest A B D => ⟨has_self, _, has_el (.head _) has_self, List.mem_append_right _ (.tail _ (.head _)),
      infix_right _ (List.infix_cons (List.infix_cons (infix_left _ hm)))⟩
  obtain ⟨n, hn, h1, h2⟩ : ∃ n ∈ causeView (J.get x "content") (mayFail (J.get x "content")), Has n n ∧
      ∃ ks, Has n (el .p ks) ∧ code (J.s (J.get a "place") "callText") "cxval" ∈ ks ∧ operandText o <:+: ks := by
    unfold causeView; dsimp only
    rw [← ha]; simp only [hk, he, ht, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    exact ⟨_, .tail _ (.head _), hp (_ :: _) _ _ _ _⟩
  exact ⟨n, hn, has_el (cause_there c k v x sr i n hn) h1, h2⟩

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

/-- What a counterexample shows of an assumed answer: the processing that was called with its place, the rows it was given, and the answer. -/
def answerParts (a : Json) : H :=
  let row (t : Json) : Node := rowsTable (((J.l t "rows").head?.map J.list).getD [] |>.zipIdx.map fun (_, i) => .str s!"{i + 1} 番目") [] (J.l t "rows") none
  let ans := J.get a "answer"
  [el .div (code (calleeText (J.get a "callee")) :: "　" :: code (J.s a "node")
      :: when (!(J.l a "constants").isEmpty) [tn ("　定数の引数: " ++ "、".intercalate ((J.l a "constants").map valText))]) "meta",
    el .div ["渡した行"] "meta", row (.obj [("rows", .arr (J.l a "input"))]), el .div ["答え"] "meta",
    if J.s ans "kind" == "failure" then el .p ["失敗"] else row ans]

/-- What stands above the assumed answers. -/
def ASSUMED : String := "観測した値ではありません。契約が許す答えの 1 つとして仮定したもので、実際の処理がこう答えるとは限りません。"

/-- 題名: 反例が仮定した外部の処理の答えは、どれも、呼んだ処理の名前とともに反例の表示にあり、観測した値ではないと書かれている

意味: 見出し「仮定した外部の処理の答え」、観測した値ではないという文、仮定した答えの全部が、この順に続けて並ぶ。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `a` — 仮定した答え
* `answers` — 仮定した答えの全部 -/
theorem assumed_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (a : Json)
    (h : a ∈ J.l (J.get (J.get x "content") "assumedAnswers") "answers") :
    let answers := J.l (J.get (J.get x "content") "assumedAnswers") "answers"
    (h5 "仮定した外部の処理の答え" :: el .p [ASSUMED] :: answers.flatMap answerParts) <:+: (c.cxView k v x sr i).kids ∧ answerParts a <:+: answers.flatMap answerParts ∧
      (∀ n ∈ answerParts a, Has (c.cxView k v x sr i) n) ∧
      (∃ n, (answerParts a).head? = some n ∧ Says n (calleeText (J.get a "callee"))) ∧
      Has (c.cxView k v x sr i) (el .p [ASSUMED]) := by
  intro answers
  have he : (J.l (J.get (J.get x "content") "assumedAnswers") "answers").isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hi : assumedView (J.get x "content") <:+: (c.cxView k v x sr i).kids := by
    unfold Ctx.cxView; dsimp only [el, Node.kids]
    iterate 5 refine infix_left _ ?_
    exact infix_right _ (infix_right _ (List.infix_refl _))
  have hv : ∀ n ∈ assumedView (J.get x "content"), ∀ y, Has n y → Has (c.cxView k v x sr i) y := by
    intro n hn y hy
    unfold Ctx.cxView; dsimp only
    refine has_el ?_ hy
    iterate 5 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ (List.mem_append_right _ hn)
  have hl : (h5 "仮定した外部の処理の答え" :: el .p [ASSUMED] :: answers.flatMap answerParts) <:+: assumedView (J.get x "content") := by
    unfold assumedView; dsimp only
    rw [when, when, ite_eq_left (show (!(J.l (J.get (J.get x "content") "assumedAnswers") "answers").isEmpty) = true by rw [he]; rfl)]
    exact infix_right _ (List.infix_refl _)
  have ha : answerParts a <:+: answers.flatMap answerParts := infix_piece answerParts h
  refine ⟨hl.trans hi, ha, fun n hn => hv n (hl.subset (.tail _ (.tail _ (ha.subset hn)))) _ (.here _ ?_), ⟨_, rfl, has_el (.head _) (has_el (.head _) (has_text _))⟩,
    hv _ (hl.subset (.tail _ (.head _))) _ has_self⟩
  · unfold answerParts at hn; dsimp only at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (split <;> rfl)

/-- 題名: 「確認された原因」の見出しは、形式モデルで確認したエラーだけに付き、仮定した応答による失敗には付かない

意味: 契約が許すために仮定した外部の処理の失敗は、反例の作成者が置いた応答であり、確認された原因ではない。別の見出しのもとで、契約が
失敗を許していることと、仮定した応答であることを述べる。

変数:
* `ct` — 反例の内容の記録
* `early` — 早い評価に頼るか -/
theorem confirmed_heading (ct : Json) (early : Bool) :
    let cause := J.get (J.get ct "outcome") "cause"
    (h5 "確認された原因" ∈ causeView ct early ↔ J.has cause "confirmedByKernel" = true ∧ J.s (J.get cause "error") "code" ≠ Verify.errorCode .external) ∧
      (J.has cause "confirmedByKernel" = true → J.s (J.get cause "error") "code" = Verify.errorCode .external →
        h5 "契約が許す失敗" ∈ causeView ct early ∧ ∃ n ∈ causeView ct early, Says n "仮定した応答です。" ∧
          Says n " の契約は失敗を許しているため、この入力に対して実行が失敗し得ます。実際の処理が失敗したことを観測したものではありません。") := by
  intro cause
  have hc : Verify.errorCode .external = "externalFailure" := rfl
  rw [hc]
  unfold causeView assumedFailure; dsimp only
  change (_ ∈ (if (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true then _ else _) ↔ _) ∧ _
  by_cases hk : J.has cause "confirmedByKernel" = true
  · by_cases he : J.s (J.get cause "error") "code" = "externalFailure"
    · have hb : (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true := by simp [hk, he]
      refine ⟨?_, fun _ _ => ?_⟩
      · rw [ite_eq_left hb]; simp [he, h5, el]
      · change (_ ∈ (if (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true then _ else _)) ∧
          ∃ n ∈ (if (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true then _ else _), _
        rw [ite_eq_left hb]
        exact ⟨.head _, _, .tail _ (.head _), has_el (.head _) (has_el (.head _) (has_text _)),
          has_el (.head _) (has_el (.tail _ (List.mem_append_right _ (.head _))) (has_text _))⟩
    · have hb : ¬ (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true := by simp [he]
      refine ⟨?_, fun _ h => absurd h he⟩
      rw [ite_eq_right hb, ite_eq_left hk]; simp [hk, he]
  · have hb : ¬ (J.has cause "confirmedByKernel" && J.s (J.get cause "error") "code" == "externalFailure") = true := by simp [hk]
    refine ⟨?_, fun h => absurd h hk⟩
    rw [ite_eq_right hb, ite_eq_right hk]
    by_cases hq : J.s (J.get ct "outcome") "kind" = "success" <;> simp [hk, h5, el, hq]

/-- 題名: 宣言されたキーの確認を除き、確認した原因の文は、早い評価か、仮定した答えや実行日に頼る反例では「なり得ます」とし、「印の行から」は印の付いた行があるときだけ述べる

意味: 早い評価に頼る反例では、実際の BigQuery が同じエラーになるとは限らない。外部の処理の答えや実行日を仮定した反例では、仮定と違う実行がエラーになるとは限らない。
どちらも、エラーになると言い切らない。宣言されたキーを破る行が原因である反例（`Verify.brokenKeyCode`）は除く。それについては、`broken_key_said` が述べる。ほかの反例では、複数の行が対応する MERGE の失敗を除いて、除かれる行やグループについて BigQuery が計算しないことがあると
添える（畳まれていないことは、この命題は述べない）。入力の行に印が無いときは、
途中の行からか、行の無い処理の途中でと述べる。

変数:
* `ct` — 反例の内容の記録
* `early` — 早い評価に頼るか -/
theorem cause_said (ct : Json) (early : Bool) :
    let cause := J.get (J.get ct "outcome") "cause"
    J.has cause "confirmedByKernel" = true → J.s (J.get cause "error") "code" ≠ Verify.errorCode .external →
      J.s (J.get cause "error") "code" ≠ Verify.brokenKeyCode → ∃ n ∈ causeView ct early,
        (early = true ∨ assumesRun ct = true → Says n " がこのエラーになり得ます。" ∨ Says n " を計算するときに、このエラーになり得ます。") ∧
        (early = false → assumesRun ct = false → Says n " がこのエラーになります。" ∨ Says n " を計算するときに、このエラーになります。") ∧
        (rowMarked ct cause = true → Says n "印（◀）の行から ") ∧
        (rowMarked ct cause = false → Says n "処理の途中で、" ∨ Says n "処理の途中の次の行から ") ∧
        (early = false → isMerge cause = false → ∃ m ∈ causeView ct early, Says m "これは、SQL を解析した結果の順に計算した場合です。HAVING、QUALIFY、LIMIT などが除く行やグループについては、BigQuery がこの計算をせず、エラーにならないことがあります。") := by
  intro cause hk he hq
  have hc : Verify.errorCode .external = "externalFailure" := rfl
  rw [hc] at he
  have hy : (J.s (J.get (J.get (J.get ct "outcome") "cause") "error") "code" == "declaredKeyBroken") = false := by simpa [Verify.brokenKeyCode] using hq
  have hb : ¬ (J.has cause "confirmedByKernel" && assumedFailure cause) = true := by simp [assumedFailure, he]
  have ho : early = false → isMerge cause = false → ∃ m ∈ causeView ct early, Says m orderNote := by
    intro h hm
    refine ⟨el .p [orderNote] "" [.mark .role "order"], ?_, has_el (.head _) (has_text _)⟩
    unfold causeView; dsimp only
    change _ ∈ (if (J.has cause "confirmedByKernel" && assumedFailure cause) = true then _ else _)
    rw [ite_eq_right hb, ite_eq_left hk]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    have hm : isMerge (J.get (J.get ct "outcome") "cause") = false := hm
    subst h; simp only [hm, hy, Bool.not_false, Bool.and_self, when, ite_true]; exact .head _
  suffices hn : ∃ n ∈ causeView ct early,
      (early = true ∨ assumesRun ct = true → Says n " がこのエラーになり得ます。" ∨ Says n " を計算するときに、このエラーになり得ます。") ∧
      (early = false → assumesRun ct = false → Says n " がこのエラーになります。" ∨ Says n " を計算するときに、このエラーになります。") ∧
      (rowMarked ct cause = true → Says n "印（◀）の行から ") ∧
      (rowMarked ct cause = false → Says n "処理の途中で、" ∨ Says n "処理の途中の次の行から ") by
    obtain ⟨n, h0, h1, h2, h3, h4⟩ := hn
    exact ⟨n, h0, h1, h2, h3, h4, ho⟩
  unfold causeView; dsimp only
  change ∃ n ∈ (if (J.has cause "confirmedByKernel" && assumedFailure cause) = true then _ else _), _
  rw [ite_eq_right hb, ite_eq_left hk]
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))), ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : (early || assumesRun ct) = true := by simpa using h
    simp only [hm, hy, Bool.false_eq_true, ite_false, ite_true]
    by_cases hp : J.has (J.get cause "place") "callText" = true
    · refine .inl (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_left hp]; exact .tail _ (.tail _ (List.mem_append_right _ (.head _)))
    · refine .inr (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_right hp]; exact .head _
  · intro h h'
    have hm : (early || assumesRun ct) = false := by simp [h, h']
    simp only [hm, hy, Bool.false_eq_true, ite_false]
    by_cases hp : J.has (J.get cause "place") "callText" = true
    · refine .inl (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_left hp]; exact .tail _ (.tail _ (List.mem_append_right _ (.head _)))
    · refine .inr (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_right hp]; exact .head _
  · intro hm
    refine has_el (.head _) (has_el (.head _) ?_)
    rw [ite_eq_left hm]; exact has_text _
  · intro hm
    have hm' : ¬ rowMarked ct cause = true := by simp [hm]
    by_cases hr : (J.l cause "row").isEmpty = true
    · refine .inl (has_el (.head _) (has_el (.head _) ?_))
      rw [ite_eq_right hm', ite_eq_left hr]; exact has_text _
    · refine .inr (has_el (.head _) (has_el (.head _) ?_))
      rw [ite_eq_right hm', ite_eq_right hr]; exact has_text _

set_option maxRecDepth 2000 in
/-- 題名: 宣言されたキーを破ることが確認された原因の文は、文のエラーではないと述べ、早い評価か、仮定した答えや実行日に頼る反例では「見つかり得ます」とする

意味: 早い評価か仮定に頼る反例では、そのような行が必ず見つかるとは言い切らない。どちらでも、文のエラーではないと述べる。

変数:
* `ct` — 反例の内容の記録
* `early` — 早い評価に頼るか -/
theorem broken_key_said (ct : Json) (early : Bool) :
    let cause := J.get (J.get ct "outcome") "cause"
    J.has cause "confirmedByKernel" = true → J.s (J.get cause "error") "code" = Verify.brokenKeyCode → ∃ n ∈ causeView ct early,
      (early = true ∨ assumesRun ct = true →
        Says n " で、宣言されたキーを破る行が見つかり得ます。文のエラーではありません。" ∨ Says n " を計算するときに、宣言されたキーを破る行が見つかり得ます。文のエラーではありません。") ∧
      (early = false → assumesRun ct = false →
        Says n " で、宣言されたキーを破る行が見つかります。文のエラーではありません。" ∨ Says n " を計算するときに、宣言されたキーを破る行が見つかります。文のエラーではありません。") := by
  intro cause hk hq
  have hq : J.s (J.get (J.get (J.get ct "outcome") "cause") "error") "code" = "declaredKeyBroken" := hq
  have hb : ¬ (J.has cause "confirmedByKernel" && assumedFailure cause) = true := by simp [assumedFailure, cause, hq]
  unfold causeView; dsimp only
  change ∃ n ∈ (if (J.has cause "confirmedByKernel" && assumedFailure cause) = true then _ else _), _
  rw [ite_eq_right hb, ite_eq_left hk]
  refine ⟨_, List.mem_append_left _ (.tail _ (.head _)), fun h => ?_, fun h h' => ?_⟩
  · have hm : (early || assumesRun ct) = true := by simpa using h
    simp only [hm, hq, beq_self_eq_true, ite_true]
    by_cases hp : J.has (J.get cause "place") "callText" = true
    · refine .inl (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_left hp]; exact .tail _ (.tail _ (List.mem_append_right _ (.head _)))
    · refine .inr (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_right hp]; exact .head _
  · have hm : (early || assumesRun ct) = false := by simp [h, h']
    simp only [hm, hq, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
    by_cases hp : J.has (J.get cause "place") "callText" = true
    · refine .inl (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_left hp]; exact .tail _ (.tail _ (List.mem_append_right _ (.head _)))
    · refine .inr (has_el (.head _) (has_el (.tail _ (List.mem_append_right _ ?_)) (has_text _)))
      rw [ite_eq_right hp]; exact .head _

/-- 題名: 原因が確認されていない反例は、失敗する実行については、許される実行の 1 つであることと、失敗する箇所を特定していないことを述べ、出力については、違反した行と原因を特定できないことを述べる

意味: 原因を確認していないのに、必ず失敗するとも、原因が分かっているとも読ませない。

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置 -/
theorem unconfirmed_said (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat)
    (h : J.has (J.get (J.get (J.get x "content") "outcome") "cause") "confirmedByKernel" = false) :
    (J.s (J.get (J.get x "content") "outcome") "kind" = "failure" →
      Says (c.cxView k v x sr i) "許される実行の 1 つが失敗し、その実行に成功した結果はありません。失敗した文より前の文が書いたものは、残ることがあります（取り消されるトランザクションの中を除く）。" ∧
        Says (c.cxView k v x sr i) "この入力に対して、実行が失敗し得ます。失敗する箇所は特定していません。") ∧
      (J.s (J.get (J.get x "content") "outcome") "kind" = "success" →
        Says (c.cxView k v x sr i) "この入力に対して、上の出力は許される結果で、条件を満たしません。どの行が違反したか、SQL のどの処理が原因かは、この検証では特定できません。") := by
  have hv : ∀ n ∈ causeView (J.get x "content") (mayFail (J.get x "content")),
      ∀ t, Says n t → Says (c.cxView k v x sr i) t := fun n hn t ht => has_el (cause_there c k v x sr i n hn) ht
  unfold causeView at hv; dsimp only at hv
  simp only [h, Bool.false_and, Bool.false_eq_true, ite_false] at hv
  refine ⟨fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩
  · unfold Ctx.cxView; dsimp only
    refine has_el (k := el .p [.text "許される実行の 1 つが失敗し、その実行に成功した結果はありません。失敗した文より前の文が書いたものは、残ることがあります（取り消されるトランザクションの中を除く）。"]) ?_ (has_el (.head _) (has_text _))
    iterate 4 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ ?_
    simp [hk, h]
  · refine hv _ (.tail _ (.head _)) _ ?_
    simp only [hk]; exact has_el (.head _) (has_text _)
  · refine hv _ (.tail _ (.head _)) _ ?_
    simp only [hk]; exact has_el (.head _) (has_text _)

/-- The row of a table of input rows that carries the mark of the cause: its number with the mark, and its values. -/
def markedRow (r : Json) (n : Nat) : Node :=
  el .tr (el .td [toString (n + 1) ++ " ◀"] "meta" :: (J.list r).map fun v => el .td [valText v]) "cxrow"

/-- 題名: 確認した原因の文が「印の行から」と述べる反例では、原因の行と同じ値を持つ、同じテーブルの入力の行に印が付いている

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置
* `cause` — 反例の記録の中の、原因
* `t` — 入力テーブル
* `T` — そのテーブルの行を並べた表
* `p` — 行と、その位置 -/
theorem marked_there (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (cause : Json)
    (ha : cause = J.get (J.get (J.get x "content") "outcome") "cause") (hk : J.has cause "confirmedByKernel" = true)
    (hm : rowMarked (J.get x "content") cause = true) :
    ∃ t ∈ J.l (J.get x "content") "inputs", J.s t "table" = J.s cause "sourceTable" ∧
      let T := rowsTable (J.l t "columns") (J.l t "columnTypes") (J.l t "rows") (some (rowKey (causeRow cause)))
      [inputHead (J.get x "content") t, T] <:+: (c.cxView k v x sr i).kids ∧ Has (c.cxView k v x sr i) T ∧
        ∃ p ∈ (J.l t "rows").zipIdx, rowKey p.1 = rowKey (causeRow cause) ∧ Has T (markedRow p.1 p.2) := by
  have hs : J.some? cause = true := by
    cases cause <;> first | rfl | (exact absurd hk Bool.false_ne_true)
  unfold rowMarked at hm
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp hm
  rw [Bool.and_eq_true] at h
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h.2
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
  have hb : (some (rowKey (causeRow cause)) == some (rowKey r)) = true := by
    have := eq_of_beq he; simp [this]
  have hsrc : (J.s cause "sourceTable" == J.s t "table") = true := by
    have := eq_of_beq h.1; simp [this]
  obtain ⟨h1, _, h3⟩ := inputs_shown c k v x sr i t ht (some (rowKey (causeRow cause))) (by unfold inputMark; dsimp only; rw [← ha]; simp only [hs, hsrc, hk, Bool.and_self, ite_true])
  refine ⟨t, ht, eq_of_beq h.1, h1, h3, (r, n), List.mem_zipIdx_iff_getElem?.mpr hn, eq_of_beq he, ?_⟩
  unfold rowsTable
  refine has_el (.head _) (has_el (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨(r, n), List.mem_zipIdx_iff_getElem?.mpr hn, rfl⟩))) ?_)
  simp only [hb, ite_true]; exact .here _ rfl

/-- The condition that was violated stands right under its heading. -/
theorem condition_headed (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) :
    [h5 "違反した条件", el .p [v]] <:+: (c.cxView k v x sr i).kids ∧ Has (c.cxView k v x sr i) (h5 "違反した条件") ∧ Has (c.cxView k v x sr i) (el .p [v]) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Ctx.cxView
  · dsimp only [el, Node.kids]
    iterate 7 refine infix_left _ ?_
    exact ⟨[_], [_], rfl⟩
  all_goals
    dsimp only
    refine has_el ?_ (.here _ rfl)
    iterate 7 refine List.mem_append_left _ ?_
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- 題名: 一致しない検証結果の記録の中の反例は、「違反した条件」として、保存した結果に記録された条件の文を示す

意味: 現在の要件の条件の文を、保存した時点の対象の反例が違反した条件として示すことは無い。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `ts` — 検証対象の状況の記録
* `rec` — 保存した結果の、この要件の記録
* `x` — 反例
* `m` — 検証結果の中での、反例の位置 -/
theorem past_condition (c : Ctx) (r : Req) (chosen : Option Nat) (ts rec x : Json) (m : Nat) (h0 : J.s r.item "target" ≠ "")
    (ht : c.P.targetStatus[J.s r.item "target"]? = some ts) (hc : corresponds ts = false) (hr : c.P.recStatus[stKey r.item]? = some rec)
    (ho : c.isOpen "past" = true) (hx : (J.l (resOf (resultFor c.P (J.s r.item "target"))) "counterexamples")[m]? = some x)
    (hq : J.s x "requirement" = J.s r.item "id") :
    let sr := resultFor c.P (J.s r.item "target")
    ∃ n, Has (c.reqPage r chosen) n ∧ n = c.cxView s!"past/cx{m}" (jaInline sr (J.s x "condition")) x sr m ∧
      [h5 "違反した条件", el .p [jaInline sr (J.s x "condition")]] <:+: n.kids ∧ Has n (h5 "違反した条件") ∧ Has n (el .p [jaInline sr (J.s x "condition")]) := by
  intro sr
  have hp : Has (c.pastView r ts sr) (c.cxView s!"past/cx{m}" (jaInline sr (J.s x "condition")) x sr m) := by
    unfold Ctx.pastView; dsimp only
    simp only [hr]
    refine has_el (.tail _ (.head _)) ?_
    unfold Ctx.fold
    rw [ho]
    refine block_body rfl (List.mem_append_right _ (List.mem_map.mpr ⟨(x, m), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hx, by simp [hq]⟩, rfl⟩)) (.here _ rfl)
  have hv : Has (c.reqPage r chosen) (c.pastView r ts sr) := by
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ (.here _ rfl)
    iterate 5 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ ?_
    simp only [h0, ite_false, ht, hc, Bool.not_false, ite_true]
    split
    · exact List.mem_append_left _ (.head _)
    · exact List.mem_append_right _ (.head _)
  exact ⟨_, hv.trans hp, rfl, condition_headed ..⟩

/-- 題名: 要件のページが反例の「違反した条件」として示す文は、反例の挙げる命題を今持っている条件の文である

意味: 検証結果を保存した後に条件が増えたり並べ替えられたりしても、記録された位置で別の条件を指すことは無い。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが選んだ条件の番号
* `i` — 条件の位置
* `x` — 条件
* `j` — 条件の中での命題の位置
* `dg` — 命題の宣言の識別値
* `s` — 命題の宣言の項目
* `d` — 命題の宣言
* `p` — 要件体系の中の、この条件のこの命題
* `st` — 命題の状況の記録
* `e` — 検証結果の、命題ごとの項目
* `y` — 反例
* `m` — 検証結果の中での、反例の位置 -/
theorem violated_condition (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true)
    (j : Nat) (dg : String) (s : Json) (hj : (condStatements r x)[j]? = some (dg, some s)) (ha : J.has s "available" = true)
    (hb : ((condStatements r x).length ≤ 2 ∧ (parts r).length ≤ MANY) ∨ c.isOpen (propKey i j) (j == 0) = true)
    (d p st e y : Json) (m : Nat) (hd : c.decl (J.s s "name") = .ok (some d)) (hr : ∃ q, c.reading (J.s s "name") = .ok q)
    (hg : ∃ g, c.leanSegs (J.get (J.get d "pp") "signature") = .ok g) (hs : propStatus c.P r i j = some st) (hp : propOf x j = some p)
    (he : e ∈ J.l (resOf (resultFor c.P (J.s r.item "target"))) "propositions") (hi : J.s e "id" = J.s p "id")
    (hx : (J.l (resOf (resultFor c.P (J.s r.item "target"))) "counterexamples")[m]? = some y) (hy : J.s y "proposition" = J.s p "id") :
    ∃ n, Has (c.reqPage r chosen) n ∧ n = c.cxView s!"{propKey i j}/cx{m}" (el .span (tx (J.s x "title"))) y (resultFor c.P (J.s r.item "target")) m ∧
      [h5 "違反した条件", el .p [el .span (tx (J.s x "title"))]] <:+: n.kids ∧ Has n (h5 "違反した条件") ∧ Has n (el .p [el .span (tx (J.s x "title"))]) := by
  obtain ⟨q, hq, hqp, hqs, hqr, hqc⟩ := proposition_there c r chosen i x h ho j dg s hj ha hb
  have := counterexample_there c (propKey i j) (J.s s "name") q d p e y (st, ofProp r.item i j) m hd hr hg (by rw [hqs, hs]; rfl) (by rw [hqp, hp])
    (by rw [hqr]; exact he) hi (by rw [hqr]; exact hx) hy
  rw [hqc, hqr] at this
  exact ⟨_, hq.trans this, rfl, condition_headed ..⟩

/-! ## Declared contracts -/

/-- The line of a declared contract: the processing it is about, and the contract. -/
def declaredLine (c : Ctx) (x : Json) : Node :=
  el .li (code (calleeText (J.get x "callee")) :: "　" :: c.nameOr (J.s x "name") [termBtn (.decl (J.s x "name")) [J.s x "name"] "code"])

/-- What stands above the declared contracts. -/
def DECLARED : String := "これらの処理を呼び出す検証対象の前提です。どの検証対象が呼び出すかは SQL で決まり、検証結果に示されます。実際の処理が契約を満たすことは、外部で確認します。"

/-- 題名: 現在の検証結果が無い検証対象があるとき、宣言した外部の処理の契約は、どれも、処理の名前とともに概要にある

意味: 見出し、呼び出す検証対象の前提であるという文、契約の一覧が、この順に続けて並ぶ。

変数:
* `c` — ページを作る内容
* `x` — 宣言した契約
* `list` — 契約の一覧 -/
theorem contracts_declared (c : Ctx) (x : Json) (h : x ∈ J.l (J.get c.P.cat "contracts") "contracts") (hw : J.has (J.get c.P.cat "contracts") "why" = false)
    (t : Json) (ht : t ∈ J.l c.P.cat "targets") (hp : isPresent c.P.targetStatus[J.s t "name"]? = false) :
    let list := el .ul ((J.l (J.get c.P.cat "contracts") "contracts").map (declaredLine c)) "plain"
    [sect ["宣言した外部の処理の契約"] "" [.id "contracts"], el .p [DECLARED], list] <:+: c.projectPage.kids ∧ Has c.projectPage (el .p [DECLARED]) ∧ Has c.projectPage list ∧
      Has list (declaredLine c x) ∧ Says (declaredLine c x) (calleeText (J.get x "callee")) := by
  intro list
  have he : (J.l (J.get c.P.cat "contracts") "contracts").isEmpty = false := by simp [List.ne_nil_of_mem h]
  have hl : c.declaredContracts = [sect ["宣言した外部の処理の契約"] "" [.id "contracts"], el .p [DECLARED], list] := by
    unfold Ctx.declaredContracts; dsimp only
    simp only [hw, Bool.false_eq_true, ite_false, when, he, Bool.not_false, ite_true]
    rfl
  have hi : c.declaredContracts <:+: c.projectPage.kids := by
    unfold Ctx.projectPage; dsimp only [el, Node.kids]
    refine infix_left _ (infix_left _ (infix_right _ ?_))
    generalize hq : (List.isEmpty _ || List.any _ _) = q
    have : q = true := by
      rw [← hq, Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨(J.s t "name", J.s t "title"), List.mem_append_left _ (List.mem_map_of_mem (f := fun t => (J.s t "name", J.s t "title")) ht), by simp [hp]⟩)
    rw [this]; exact List.infix_refl _
  rw [hl] at hi
  have hk : ∀ n ∈ c.projectPage.kids, Has n n → Has c.projectPage n := fun n hn h => by unfold Ctx.projectPage at hn ⊢; exact has_el hn h
  exact ⟨hi, hk _ (hi.subset (.tail _ (.head _))) has_self, hk _ (hi.subset (.tail _ (.tail _ (.head _)))) has_self,
    has_el (List.mem_map_of_mem h) has_self, has_el (.head _) (has_el (.head _) (has_text _))⟩

/-- 題名: 宣言した外部の処理の契約が比較対象と違うとき、差分のページは、前提が変わったことと、違いのある契約のどれもを、処理の名前とともに述べている

意味: 契約が強くなったときも弱くなったときも、加わったときも無くなったときも、「前提に違いはない」とは読ませない。保証の範囲が狭くなっている可能性と、それが
証明されていないことを、ページの初めに述べる。処理の名前は、現在の宣言があれば現在のもので、対象の処理が変わった契約では、以前の処理も並べる。違いの
ある要件が 1 件も無いときのための文（`noneListed`）も、契約に違いがあることを打ち消さない。最後の結論はその文の定義についてだけ述べ、
ページがその文を示すことは述べない。

変数:
* `c` — ページを作る内容
* `D` — 比較の結果
* `x` — 違いのある契約 -/
theorem contract_change_said (c : Ctx) (D : Delta) (x : Json) (h : x ∈ J.l (J.get D.df "contracts") "contracts")
    (hc : J.has (J.get D.df "contracts") "compared" = true) (hp : J.has (J.get D.df "contracts") "premiseChanged" = true) :
    Says (diffPage c D) "前提が変わっています。" ∧
      Says (diffPage c D) "前提が増えたり強くなったりした場合、保証される入力の範囲が狭くなっている可能性があります。狭くなったかどうかは証明されていないため、内容を確認してください。" ∧
      Has (diffPage c D) (contractLine c D x) ∧
      (J.some? (J.get x "new") = true → Says (contractLine c D x) (calleeText (J.get x "new"))) ∧
      (J.some? (J.get x "old") = true → Says (contractLine c D x) (calleeText (J.get x "old"))) ∧
      noneListed D.df = "要件の条件、形式命題、前提の書かれ方に違いはありません。" := by
  have hl : Has (diffPage c D) (contractLine c D x) := by
    unfold diffPage; dsimp only
    refine has_el (k := el .ul ((J.l (J.get D.df "contracts") "contracts").map (contractLine c D)) "plain") ?_ (has_el (List.mem_map_of_mem h) (.here _ rfl))
    iterate 4 refine List.mem_append_left _ ?_
    refine List.mem_append_right _ ?_
    have hn : (J.get D.df "contracts").isNull = false := by
      cases hq : J.get D.df "contracts" <;> first | rfl | (rw [hq] at h; exact absurd h List.not_mem_nil)
    have he : (J.l (J.get D.df "contracts") "contracts").isEmpty = false := by simp [List.ne_nil_of_mem h]
    unfold contractDiff; dsimp only
    simp only [hn, hc, he, Bool.or_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ite_false]
    exact .tail _ (.tail _ (.head _))
  have hw : ∀ (names more : H) (t : String), Says (el .p [el .b ["前提が変わっています。"], "前提が増えたり強くなったりした場合、保証される入力の範囲が狭くなっている可能性があります。狭くなったかどうかは証明されていないため、内容を確認してください。"]) t →
      Says (premiseWarning names more) t := fun _ _ _ ht => has_el (.head _) ht
  have hv : ∀ t, (∀ names more, Says (premiseWarning names more) t) → Says (diffPage c D) t := by
    intro t ht
    unfold diffPage; dsimp only
    refine has_el (k := premiseWarning ?n ?m) ?z (ht ?n ?m)
    case z =>
      iterate 7 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      simp only [hp, hc, Bool.and_self, Bool.or_true, when, ite_true]
      exact .head _
  refine ⟨hv _ fun n m => hw n m _ (has_el (.head _) (has_el (.head _) (has_text _))), hv _ fun n m => hw n m _ (has_el (.tail _ (.head _)) (has_text _)), hl, fun hn => ?_, fun ho => ?_,
    by unfold noneListed; simp [hp]⟩
  · have : contractCallee x = calleeText (J.get x "new") := by unfold contractCallee; rw [ite_eq_left hn]
    rw [← this]
    exact has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _))
  · by_cases hn : J.some? (J.get x "new") = true
    · by_cases he : calleeText (J.get x "old") = calleeText (J.get x "new")
      · have : contractCallee x = calleeText (J.get x "old") := by unfold contractCallee; rw [ite_eq_left hn, he]
        rw [← this]
        exact has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _))
      · unfold contractLine; dsimp only
        refine has_el (k := el .span ["　比較対象での対象: ", code (calleeText (J.get x "old"))] "meta") (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
          (has_el (.tail _ (.head _)) (has_el (.head _) (has_text _)))
        simp only [ho, hn, bne_iff_ne.mpr he, Bool.and_self, when, ite_true]
        exact .head _
    · have : contractCallee x = calleeText (J.get x "old") := by unfold contractCallee; rw [ite_eq_right hn]
      rw [← this]
      exact has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _))

/-- 題名: 前提にしている入力テーブルの宣言か外部の処理の契約が変わった要件は、その差分のページの初めに、前提が変わったと述べている

変数:
* `c` — ページを作る内容
* `D` — 比較の結果
* `r` — 要件
* `s` — 変わったものの種類 -/
theorem premise_warned (c : Ctx) (D : Delta) (r : Req) (s : String) (hs : s = "inputSchemas" ∨ s = "externalContracts")
    (h : s ∈ substanceOf D (keyOf r.item)) : Says (reqDiffPage c D r) "前提が変わっています。" := by
  have hp : premiseOf D (keyOf r.item) = true := by
    unfold premiseOf; rcases hs with rfl | rfl <;> simp [h]
  have hw : Says (premiseWarning []) "前提が変わっています。" := has_el (.head _) (has_el (.head _) (has_el (.head _) (has_text _)))
  unfold reqDiffPage
  refine has_el (k := premiseWarning []) (List.mem_append_right _ ?_) hw
  unfold reqDiff; dsimp only
  simp only [hp]
  split
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  · iterate 10 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ (.head _)

/-- 題名: 差分の概要の「関係する要件」の件数には、入力テーブルの宣言か外部の処理の契約が変わった要件が、すべて入っている

意味: 件数は、確かめ直す要件のうち、前提が変わったものの数に等しい。確かめ直す要件の一覧に、同じ要件の行が 2 つ無ければ、同じ要件を 2 度は数えない。数えるのは、入力テーブルの宣言か外部の処理の契約が変わったもの、
書かれた前提の違うもの、参照する宣言のうち前提の中身が違うもののどれかに当てはまる要件であり、当てはまらない要件は数えない。一覧に同じ要件の行が
2 つ無いことは、一覧を作る定義について、`Catalog.reviewList_once` が証明している。その一覧をカタログのデータに書き出すことは、証明していない。

変数:
* `c` — ページを作る内容
* `D` — 比較の結果
* `x` — 確かめ直す要件の記録
* `s` — 変わったものの種類
* `y` — 確かめ直す要件の、任意の記録
* `key` — 記録から、要件を表す文字列を取り出す関数
* `related` — 確かめ直す要件のうち、前提が変わったもの -/
theorem premises_counted (c : Ctx) (D : Delta) (x : Json) (s : String) (hs : s = "inputSchemas" ∨ s = "externalContracts")
    (hx : x ∈ J.l D.df "review") (h : s ∈ substanceOf D (joined (J.get x "key"))) :
    let key (y : Json) := joined (J.get y "key")
    let related := (J.l D.df "review").filter fun y => premiseOf D (key y)
    x ∈ related ∧ Says (diffPage c D) s!"関係する要件: {related.length} 件" ∧ (((J.l D.df "review").map key).Nodup → (related.map key).Nodup) ∧
      ∀ y ∈ J.l D.df "review", y ∈ related ↔ "inputSchemas" ∈ substanceOf D (key y) ∨ "externalContracts" ∈ substanceOf D (key y) ∨
        (∃ ch, D.change[key y]? = some ch ∧ "premises" ∈ kindsOf ch) ∨ ∃ im, D.impact[key y]? = some im ∧ ∃ z ∈ J.l im "causes", J.has z "premise" = true := by
  intro key related
  have hp : ∀ k, (substanceOf D k).contains s = true → premiseOf D k = true := by
    intro k hk; unfold premiseOf; rcases hs with rfl | rfl <;> simp only [hk, Bool.true_or, Bool.or_true]
  refine ⟨List.mem_filter.mpr ⟨hx, hp _ (by simpa using h)⟩, ?_, fun hd => hd.sublist (List.filter_sublist.map key), fun y hy => ?_⟩
  · have hn : (((J.l D.df "review").filter fun y => premiseOf D (joined (J.get y "key"))).length != 0) = true := by
      have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hp _ (by simpa using h)⟩ : x ∈ (J.l D.df "review").filter fun y => premiseOf D (joined (J.get y "key")))
      simp; exact List.ne_nil_of_length_pos this |> fun h => by simpa using h
    unfold diffPage; dsimp only
    refine has_el (k := premiseWarning ?a ?b) ?z ?w
    case z =>
      iterate 7 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      simp only [hn, Bool.or_true, Bool.true_or, when, ite_true]
      exact .head _
    case w =>
      unfold premiseWarning
      refine has_el (k := el .p [tn s!"関係する要件: {((J.l D.df "review").filter fun y => premiseOf D (joined (J.get y "key"))).length} 件"])
        (.tail _ (List.mem_append_right _ (List.mem_append_right _ ?_))) (has_el (.head _) (has_text _))
      exact .head _
  · simp only [related, List.mem_filter, hy, true_and]
    unfold premiseOf
    simp only [Bool.or_eq_true, List.contains_iff_mem, Option.any_eq_true, List.any_eq_true, or_assoc]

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
* `x` — 削除された要件の記録
* `n` — 「削除された要件」の一覧
* `line` — その要件の行 -/
theorem removed_there (c : Ctx) (D : Delta) (x : Json) (h : x ∈ J.l D.df "removed") :
    let line := reqLine c "removed" { item := J.get x "item" }
    (∃ n ∈ reqList c "削除された要件" "removed" ((J.l D.df "removed").map fun x => { item := J.get x "item" }), Has (diffPage c D) n ∧ Has n line) ∧
      Says line (if isCommon (J.get x "item") then "共通" else J.s (J.get x "item") "id") := by
  intro line
  have hs : Says (reqLine c "removed" { item := J.get x "item" }) (if isCommon (J.get x "item") then "共通" else J.s (J.get x "item") "id") :=
    has_el (List.mem_append_left _ (List.mem_append_left _ (.head _))) (has_el (.head _) (by dsimp only; split <;> exact has_text _))
  obtain ⟨n, hn, he⟩ := listed c "削除された要件" "removed" ((J.l D.df "removed").map fun x => { item := J.get x "item" })
    { item := J.get x "item" } (List.mem_map_of_mem (f := fun x => ({ item := J.get x "item" } : Listed)) h)
  refine ⟨⟨n, hn, ?_, he⟩, hs⟩
  have hself := he.self
  unfold diffPage; dsimp only
  refine has_el (k := n) ?_ hself
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  split
  · iterate 6 refine List.mem_append_left _ ?_
    exact hn
  · rename_i hne
    refine absurd ?_ hne
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine List.ne_nil_of_mem (a := n) ?_
    iterate 6 refine List.mem_append_left _ ?_
    exact hn

end Flowtract.Viewer
