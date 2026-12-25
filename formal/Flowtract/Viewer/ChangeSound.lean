import Flowtract.Viewer.ReadingDiffSound

/-!
# Flowtract.Viewer.ChangeSound — what the page of a changed requirement says of its propositions, and the narrowed list

About the pages the module runs, when the data they need are there (`Ctx.declDiffOf`).
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## Blocks -/

theorem fold_seen {c : Ctx} {k : String} {t : H} {f : Unit → H} {cls : String} {o : Bool} : Has (c.fold k t f cls o) (c.fold k t f cls o) := block_seen

theorem fold_head {c : Ctx} {k : String} {t : H} {f : Unit → H} {cls : String} {o : Bool} {m x : Node} (h : m ∈ t) (hx : Has m x) :
    Has (c.fold k t f cls o) x := block_head h hx

theorem fold_body {c : Ctx} {k : String} {t : H} {f : Unit → H} {cls : String} {o : Bool} {m x : Node} (ho : c.isOpen k o = true)
    (h : m ∈ f ()) (hx : Has m x) : Has (c.fold k t f cls o) x := block_body ho h hx

/-! ## The difference of one declaration -/

section
variable (c : Ctx) (D : Delta) (k name : String) (outside : Bool) (new : Option Json) (note : H) (r : Option Reading)

/-- What the readings tell of a declaration of the catalog. -/
def readingsTell : Told := told ((D.oldReading[name]?).map Reading.of) r

theorem told_mem (m : Node) (h : m ∈ toldView (D.declMark[name]? == some "changed") (readingsTell D name r)) :
    m ∈ declDiffOf c D k name outside new note r := by
  unfold declDiffOf; dsimp only
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

/-- The table of the source of a declaration that has rows of a difference. -/
theorem table_there (rows new' : Json) (h : D.text[name]? = some rows) (h1 : (J.get (D.oldDecl.getD name .null) "source").isNull = false)
    (h2 : (J.get new' "source").isNull = false) :
    c.diffTable (k ++ "/src") (J.list rows) (J.s (D.oldDecl.getD name .null) "source") (J.s new' "source") ∈ sourceView c D k name (some new') note := by
  unfold sourceView; dsimp only
  refine List.mem_append_right _ ?_
  rw [h]; simp only [Option.getD_some, Option.isSome_some, h1, h2, Bool.not_false, Bool.and_self, ite_true]
  exact .head _

/-- Where the readings do not show the difference, the source stands in the open. -/
theorem source_open (hd : (readingsTell D name r).shown = false) (m : Node) (h : m ∈ sourceView c D k name new note) :
    m ∈ declDiffOf c D k name outside new note r := by
  unfold readingsTell at hd
  unfold declDiffOf; dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [hd, Bool.false_and]; exact h

/-- Where they do, it stands in a block. -/
theorem source_folded (hc : D.declMark[name]? = some "changed") (hd : (readingsTell D name r).shown = true) :
    c.fold (k ++ "/source") [.text SOURCEDIFF] (fun _ => sourceView c D k name new note) "sm" ∈ declDiffOf c D k name outside new note r := by
  unfold readingsTell at hd
  unfold declDiffOf; dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  simp only [hd, hc, BEq.rfl, Bool.and_self, ite_true]; exact .head _

end

/-! ## The page of a changed requirement -/

theorem some_there {α : Type} : ∀ (xs : List α) (x : α), x ∈ xs → (!xs.isEmpty) = true
  | _ :: _, _, _ => rfl

theorem more_there {α : Type} (xs : List α) : ∀ ys : List α, ys ≠ [] → (!(xs ++ ys).isEmpty) = true
  | [], h => absurd rfl h
  | y :: _, _ => some_there _ y (List.mem_append_right _ (.head _))

/-- The data the difference of a declaration needs are there. -/
structure Ready (c : Ctx) (name : String) (place : Option Nat) (decl : Option Json) (note : H) (r : Option Reading) : Prop where
  place : c.origin name = .ok place
  decl : c.decl name = .ok decl
  note : c.sourceNote name = .ok note
  reading : c.reading name = .ok r

theorem declDiff_ready (c : Ctx) (D : Delta) (k name : String) {pl d nt r} (h : Ready c name pl d nt r) :
    declDiff c D k name = declDiffOf c D k name (pl == some 2) d nt r := by
  unfold declDiff; rw [h.place, h.decl, h.note, h.reading]; rfl

/-- The block of a statement on the page of the difference of its requirement. -/
def statementBlock (c : Ctx) (D : Delta) (name : String) (first : Bool) : Node :=
  c.fold ("decl/" ++ name) [c.titleEl name] (fun _ => declDiff c D ("dd/" ++ name) name) "sm" first

section
variable (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
include hs hn ha

/-- A statement whose content changed stands on the page of the difference of its requirement. -/
theorem changed_block (hc : D.declMark[J.s s "name"]? = some "changed") :
    ∃ first, Has (reqDiffPage c D r) (statementBlock c D (J.s s "name") first) := by
  have hm : s ∈ (r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? == some "changed" := by simp [hs, hn, hc]
  have hr : ∃ first, statementBlock c D (J.s s "name") first ∈ reqDiff c D r := by
    unfold reqDiff; dsimp only
    rw [ha]; simp only [Bool.false_eq_true, ite_false]
    apply Exists.intro
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    rw [when, ite_eq_left (some_there _ _ hm)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hm, rfl⟩)
  obtain ⟨first, hr⟩ := hr
  exact ⟨first, has_el (List.mem_append_right _ hr) fold_seen⟩

/-- A statement that is the same and reads with other words stands in the block of the texts. -/
theorem reworded_block (hc : D.reworded (J.s s "name") = true) (ho : c.isOpen "texts" = true) :
    Has (reqDiffPage c D r) (statementBlock c D (J.s s "name") false) := by
  have hm : s ∈ (r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" &&
      (D.textChange.contains (J.s s "name") || D.oldReading.contains (J.s s "name")) := by
    simp only [Delta.reworded, Bool.and_eq_true] at hc
    simp [hs, hn, hc.1, hc.2]
  have hw : wordsOnly D (((r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" &&
      (D.textChange.contains (J.s s "name") || D.oldReading.contains (J.s s "name"))).map (J.s · "name")) ≠ [] := by
    unfold wordsOnly
    have : (((r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" &&
      (D.textChange.contains (J.s s "name") || D.oldReading.contains (J.s s "name"))).map (J.s · "name")).any D.reworded = true :=
      List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hm, hc⟩
    rw [this]; simp [wordsOnly.when']
  have hr : ∃ (t : H) (f : Unit → H), c.fold "texts" t f ∈ reqDiff c D r ∧ statementBlock c D (J.s s "name") false ∈ f () := by
    unfold reqDiff; dsimp only
    rw [ha]; simp only [Bool.false_eq_true, ite_false]
    apply Exists.intro
    apply Exists.intro
    constructor
    · refine List.mem_append_right _ ?_
      rw [when, ite_eq_left (more_there _ _ hw)]
      exact .head _
    · refine List.mem_append_right _ ?_
      rw [when, ite_eq_left (some_there _ _ hm)]
      exact .tail _ (List.mem_map.mpr ⟨s, hm, rfl⟩)
  obtain ⟨t, f, h1, h2⟩ := hr
  exact has_el (List.mem_append_right _ h1) (fold_body ho h2 fold_seen)

end

/-- What a block of a statement has when it is open and its data are there. -/
theorem block_has (c : Ctx) (D : Delta) (name : String) (first : Bool) (ho : c.ui.opens.lookup ("decl/" ++ name) = some true)
    {pl d nt r} (h : Ready c name pl d nt r) (m : Node) (hm : m ∈ declDiffOf c D ("dd/" ++ name) name (pl == some 2) d nt r) (y : Node) (hy : Has m y) :
    Has (statementBlock c D name first) y :=
  fold_body (by simp [Ctx.isOpen, ho]) (by rw [declDiff_ready c D _ name h]; exact hm) hy

/-- 題名: 変わった命題は、その要件の差分のページに塊があり、開くと、前後の読み下しが違えばその比較があり、Lean の原文の違いへは塊 1 つで進める

意味: 比較が何を示すかは、読み下しの比較についての文が述べる。

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `r` — 要件
* `s` — その要件の命題
* `o` — 比較対象の読み下しの行
* `n` — 現在の読み下しの行 -/
theorem changed_compared (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
    (hc : D.declMark[J.s s "name"]? = some "changed") :
    (∃ first, Has (reqDiffPage c D r) (statementBlock c D (J.s s "name") first)) ∧
    ∀ (pl : Option Nat) (d : Option Json) (nt : H) (rd : Option Reading) (o n : List Line), Ready c (J.s s "name") pl d nt rd →
      c.ui.opens.lookup ("decl/" ++ J.s s "name") = some true → readingsTell D (J.s s "name") rd = .differ o n →
      Has (reqDiffPage c D r) (readingDiff o n) ∧ Says (reqDiffPage c D r) SOURCEDIFF ∧
      ∀ rows new, D.text[J.s s "name"]? = some rows → d = some new → (J.get (D.oldDecl.getD (J.s s "name") .null) "source").isNull = false →
        (J.get new "source").isNull = false → c.isOpen ("dd/" ++ J.s s "name" ++ "/source") = true →
        Has (reqDiffPage c D r) (c.diffTable ("dd/" ++ J.s s "name" ++ "/src") (J.list rows) (J.s (D.oldDecl.getD (J.s s "name") .null) "source") (J.s new "source")) := by
  obtain ⟨first, hb⟩ := changed_block c D r s hs hn ha hc
  refine ⟨⟨first, hb⟩, fun pl d nt rd o n hr ho hd => ⟨?_, ?_, fun rows new h1 h2 h3 h4 h5 => ?_⟩⟩
  · refine hb.trans (block_has c D _ first ho hr _ (told_mem c D _ _ _ _ _ _ (readingDiff o n) ?_) _ has_self)
    rw [hd, hc]; simp [toldView, when]
  · exact hb.trans (block_has c D _ first ho hr _ (source_folded c D _ _ _ _ _ _ hc (by rw [hd]; rfl)) _ (fold_head (.head _) (has_text _)))
  · exact hb.trans (block_has c D _ first ho hr _ (source_folded c D _ _ _ _ _ _ hc (by rw [hd]; rfl)) _
      (fold_body h5 (h2 ▸ table_there c D _ _ _ rows new h1 h3 h4) has_self))

/-- 題名: 変わった命題の読み下しが前と同じか、どちらかが無いとき、その命題の所に、読み下しに現れない変更があると書かれ、原文の違いの表があればそこに見えている

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `r` — 要件
* `s` — その要件の命題
* `pl` — その命題がどこで宣言されているか
* `d` — その命題の、現在の宣言
* `nt` — 原文についての注意
* `rd` — その命題の、現在の読み下し -/
theorem unseen_said (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
    (hc : D.declMark[J.s s "name"]? = some "changed") (pl : Option Nat) (d : Option Json) (nt : H) (rd : Option Reading)
    (hr : Ready c (J.s s "name") pl d nt rd) (ho : c.ui.opens.lookup ("decl/" ++ J.s s "name") = some true)
    (hd : ∀ o n, readingsTell D (J.s s "name") rd ≠ .differ o n) :
    Says (reqDiffPage c D r) UNSEEN ∧
    ∀ rows new, D.text[J.s s "name"]? = some rows → d = some new → (J.get (D.oldDecl.getD (J.s s "name") .null) "source").isNull = false →
      (J.get new "source").isNull = false →
      Has (reqDiffPage c D r) (c.diffTable ("dd/" ++ J.s s "name" ++ "/src") (J.list rows) (J.s (D.oldDecl.getD (J.s s "name") .null) "source") (J.s new "source")) := by
  obtain ⟨first, hb⟩ := changed_block c D r s hs hn ha hc
  have hs' : (readingsTell D (J.s s "name") rd).shown = false := by
    cases h : readingsTell D (J.s s "name") rd with
    | differ o n => exact absurd h (hd o n)
    | same => rfl
    | unread => rfl
  refine ⟨?_, fun rows new h1 h2 h3 h4 => hb.trans (block_has c D _ first ho hr _ (source_open c D _ _ _ _ _ _ hs' _ (h2 ▸ table_there c D _ _ _ rows new h1 h3 h4)) _ has_self)⟩
  have : ∃ m ∈ toldView (D.declMark[J.s s "name"]? == some "changed") (readingsTell D (J.s s "name") rd), Says m UNSEEN := by
    rw [hc]
    cases h : readingsTell D (J.s s "name") rd with
    | differ o n => exact absurd h (hd o n)
    | same => exact ⟨_, .head _, has_el (.head _) (has_text _)⟩
    | unread => exact ⟨_, .head _, has_el (.head _) (has_text _)⟩
  obtain ⟨m, hm, hy⟩ := this
  exact hb.trans (block_has c D _ first ho hr m (told_mem c D _ _ _ _ _ _ m hm) _ hy)

/-- 題名: 命題は同じで読み下しだけが違うとき、そのことが、言い回しだけの印と前後の比較とともに、表示の文の変更の中に書かれている

意味: 形式命題が変わったものとは、別の見出しの下に、別の印の言葉で示す。

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `r` — 要件
* `s` — その要件の命題
* `pl` — その命題がどこで宣言されているか
* `d` — その命題の、現在の宣言
* `nt` — 原文についての注意
* `rd` — その命題の、現在の読み下し
* `o` — 比較対象の読み下しの行
* `n` — 現在の読み下しの行 -/
theorem reworded_said (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
    (hc : D.reworded (J.s s "name") = true) (pl : Option Nat) (d : Option Json) (nt : H) (rd : Option Reading)
    (hr : Ready c (J.s s "name") pl d nt rd) (ht : c.isOpen "texts" = true) (ho : c.ui.opens.lookup ("decl/" ++ J.s s "name") = some true)
    (o n : List Line) (hd : readingsTell D (J.s s "name") rd = .differ o n) :
    Says (reqDiffPage c D r) WORDING ∧ Has (reqDiffPage c D r) (markSpan "wording") ∧ Has (reqDiffPage c D r) (readingDiff o n) ∧
      diffWord "wording" ≠ diffWord "changed" := by
  have hb := reworded_block c D r s hs hn ha hc ht
  have hm : (D.declMark[J.s s "name"]? == some "changed") = false := by
    simp only [Delta.reworded, Bool.and_eq_true, bne_iff_ne] at hc; simpa using hc.1
  have go : ∀ m ∈ toldView false (.differ o n), ∀ y, Has m y → Has (reqDiffPage c D r) y := fun m h y hy =>
    hb.trans (block_has c D _ false ho hr m (told_mem c D _ _ _ _ _ _ m (by rw [hd, hm]; exact h)) y hy)
  exact ⟨go _ (.head _) _ (has_el (.tail _ (.tail _ (.head _))) (has_text _)), go _ (.head _) _ (has_el (.head _) has_self),
    go _ (.tail _ (.head _)) _ has_self, by decide⟩

/-! ## Only the requirements that differ -/

theorem marks_known (xs : List Json) (key val : Json → String) (m : Std.HashMap String String) (k : String) :
    ((xs.foldl (fun m x => m.insert (key x) (val x)) m)[k]?).isSome = true ↔ (∃ x ∈ xs, key x = k) ∨ (m[k]?).isSome = true := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Std.HashMap.getElem?_insert, List.mem_cons, exists_eq_or_imp]
    by_cases h : key x = k <;> simp [h]

/-- 題名: 要件に差分の印が付くのは、比較の判定が、保証に関わる違いから表示の文だけの違いまでのどれかに挙げたか、追加された要件に挙げたとき、かつそのときに限る

変数:
* `id` — プロジェクト
* `cat` — カタログ
* `readings` — 読み下しの語彙
* `results` — 保存した検証結果
* `d` — 比較の判定のデータ
* `it` — 要件のデータ -/
theorem marked_judged (id : String) (cat : Json) (readings results : Option Json) (d it : Json) :
    ((Project.of id cat readings results (some d)).mark? it).isSome = true ↔
      (∃ x ∈ J.l (J.get d "diff") "review", joined (J.get x "key") = keyOf it) ∨
        ∃ x ∈ J.l (J.get d "diff") "added", keyOf (J.get x "item") = keyOf it := by
  have e : (Project.of id cat readings results (some d)).mark? it = (Delta.of d).mark[keyOf it]? := rfl
  rw [e]
  unfold Delta.of; dsimp only
  rw [marks_known _ (fun x => joined (J.get x "key")) (fun x => groupMark (J.s x "group")),
    marks_known _ (fun x => keyOf (J.get x "item")) (fun _ => "added")]
  simp

/-- 題名: 絞った要件一覧は、差分の印のある要件だけの一覧で、そのどれにも要件のページへのリンクがあり、隠した件数と、すべてを表示するボタンが見えている

意味: 件数は、差分の印の無い要件の数である。

変数:
* `P` — プロジェクト
* `D` — 比較対象との差分 -/
theorem only_marked (P : Project) (D : Delta) (h : P.delta = some D) :
    (∀ r ∈ P.reqs.toList, r ∈ P.listed true ↔ (P.mark? r.item).isSome = true) ∧
    (∀ r ∈ P.listed true, Links (reqsPage P true) (.project P.id (.req r.n none))) ∧
    Says (reqsPage P true) s!"差分の印がある要件だけを表示しています。印の無い要件 {(P.reqs.toList.filter fun r => !(P.mark? r.item).isSome).length} 件を隠しています。" ∧
    Offers (reqsPage P true) (.keep ONLY false) := by
  have hl : P.listed true = P.marked := by simp [Project.listed, h]
  have hcount : (P.reqs.toList.filter fun r => !(P.mark? r.item).isSome).length = P.reqs.size - P.marked.length := by
    have key : ∀ (p : Req → Bool) (xs : List Req), (xs.filter fun r => !p r).length + (xs.filter p).length = xs.length := by
      intro p xs
      induction xs with
      | nil => rfl
      | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega
    have h1 : (P.reqs.toList.filter fun r => !(P.mark? r.item).isSome).length + P.marked.length = P.reqs.size :=
      (key (fun r => (P.mark? r.item).isSome) P.reqs.toList).trans Array.length_toList
    omega
  have hb : ∀ n ∈ onlyBar P true, ∀ y, Has n y → Has (reqsPage P true) y := fun n hn y hy => by
    unfold reqsPage; dsimp only
    exact has_el (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ hn)))) hy
  unfold onlyBar at hb; rw [h] at hb
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hb
  refine ⟨fun r hr => by rw [hl]; simp only [Project.marked, List.mem_filter, hr, true_and], fun r hr => list_shown P true r hr, ?_, ?_⟩
  · rw [hcount]; exact hb _ (List.mem_append_left _ (.head _)) _ (has_el (.tail _ (.head _)) (has_el (.head _) (has_text _)))
  · exact ⟨_, hb _ (List.mem_append_left _ (.head _)) _ (has_el (.head _) has_self), by simp [el, Node.on]⟩

/-- 題名: 比較対象があれば、要件一覧に、差分の印のある要件だけに絞るボタンがあり、絞るボタンと、すべてを表示するボタンは、そのとおりに一覧を切り替える

変数:
* `P` — プロジェクト
* `D` — 比較対象との差分
* `a` — ページの状態
* `f` — 選ばれた要素
* `b` — 絞るか
* `c` — 選んだ後のページを作る内容 -/
theorem only_turns (P : Project) (D : Delta) (h : P.delta = some D) (a : App) (f : From) (b : Bool) (c : Ctx)
    (hc : c.ui = (a.act f (.keep ONLY b)).1.ui) (hp : c.P.id = a.projectId) :
    Offers (reqsPage P) (.keep ONLY true) ∧ (c.content .reqs).2 = reqsPage c.P b := by
  constructor
  · refine ⟨button [.keep ONLY true] [.text s!"差分の印がある要件だけを表示（{P.marked.length} 件）"], ?_, by simp [button, el, Node.on]⟩
    unfold reqsPage; dsimp only
    have hm : el .div [button [.keep ONLY true] [.text s!"差分の印がある要件だけを表示（{P.marked.length} 件）"]] "dbar" ∈ onlyBar P false := by
      unfold onlyBar; rw [h]; exact .head _
    exact has_el (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ hm)))) (has_el (.head _) has_self)
  · have : c.kept ONLY = b := by
      unfold Ctx.kept; rw [hc, hp]
      simp [App.act, App.keep, turn]
    show reqsPage c.P (c.kept ONLY) = _
    rw [this]

end Flowtract.Viewer
