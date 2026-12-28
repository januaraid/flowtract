import Flowtract.Viewer.ReadingDiffSound
import Flowtract.Viewer.Reference
import Flowtract.ReadingBasis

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
variable (c : Ctx) (D : Delta) (k name : String) (outside : Bool) (new : Option Json) (note : H) (r : Option Reading) (under : Option Bool)

/-- What the readings tell of a declaration of the catalog. -/
def readingsTell : Told := told ((D.oldReading[name]?).map Reading.of) r

theorem told_mem (m : Node) (h : m ∈ toldView (D.declMark[name]? == some "changed") (D.under name) (readingsTell D name r)) :
    m ∈ declDiffOf c D k name outside new note r under := by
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
    m ∈ declDiffOf c D k name outside new note r under := by
  unfold readingsTell at hd
  unfold declDiffOf; dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [hd, Bool.false_and]; exact h

/-- Where they do, it stands in a block. -/
theorem source_folded (hc : D.declMark[name]? = some "changed") (hd : (readingsTell D name r).shown = true) :
    c.fold (k ++ "/source") [.text SOURCEDIFF] (fun _ => sourceView c D k name new note) "sm" ∈ declDiffOf c D k name outside new note r under := by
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

theorem declDiff_ready (c : Ctx) (D : Delta) (k name : String) (under : Option Bool) {pl d nt r} (h : Ready c name pl d nt r) :
    declDiff c D k name under = declDiffOf c D k name (pl == some 2) d nt r under := by
  unfold declDiff; rw [h.place, h.decl, h.note, h.reading]; rfl

section
variable (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
include hs hn ha

/-- A statement whose content changed stands on the page of the difference of its requirement. -/
theorem changed_block (hc : D.declMark[J.s s "name"]? = some "changed") :
    Has (reqDiffPage c D r) (statementBlock c D (J.s s "name") (fewChanged D r) (premiseOf D (keyOf r.item))) := by
  have hm : s ∈ changedOf D r := by simp [changedOf, hs, hn, hc]
  have hr : statementBlock c D (J.s s "name") (fewChanged D r) (premiseOf D (keyOf r.item)) ∈ reqDiff c D r := by
    unfold reqDiff; dsimp only
    rw [ha]; simp only [Bool.false_eq_true, ite_false]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
    rw [when, ite_eq_left (some_there _ _ hm)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hm, rfl⟩)
  exact has_el (List.mem_append_right _ hr) fold_seen

/-- The propositions of a requirement that are the same and read differently for more than their words. -/
def rereadOf : List Json := (r.statements.filter (J.has · "name")).filter fun s => D.reread (J.s s "name")

/-- The heading of these propositions, and right under it the block of each. -/
def rereadPart : H := sect [.text REREADS] :: (rereadOf D r).map fun s => statementBlock c D (J.s s "name") ((rereadOf D r).length ≤ FEW) (premiseOf D (keyOf r.item))

/-- Such a statement stands on the page under a heading of its own, outside the block of the texts. -/
theorem reread_block (hc : D.reread (J.s s "name") = true) :
    Has (reqDiffPage c D r) (statementBlock c D (J.s s "name") ((rereadOf D r).length ≤ FEW) (premiseOf D (keyOf r.item))) ∧ Says (reqDiffPage c D r) REREADS ∧
      statementBlock c D (J.s s "name") ((rereadOf D r).length ≤ FEW) (premiseOf D (keyOf r.item)) ∈ rereadPart c D r ∧ rereadPart c D r <:+: reqDiff c D r := by
  have hm : s ∈ rereadOf D r := by simp [rereadOf, hs, hn, hc]
  have hi : rereadPart c D r <:+: reqDiff c D r := by
    unfold reqDiff; dsimp only
    rw [ha]; simp only [Bool.false_eq_true, ite_false]
    refine infix_left _ (infix_left _ (infix_left _ (infix_left _ (infix_right _ ?_))))
    show rereadPart c D r <:+: when (!(rereadOf D r).isEmpty) _
    rw [when, ite_eq_left (some_there _ _ hm)]
    exact List.infix_refl _
  have hr : ∀ m ∈ rereadPart c D r, m ∈ reqDiff c D r := fun m h => hi.subset h
  exact ⟨has_el (List.mem_append_right _ (hr _ (.tail _ (List.mem_map.mpr ⟨s, hm, rfl⟩)))) fold_seen,
    has_el (List.mem_append_right _ (hr _ (.head _))) (has_el (.head _) (has_text _)), .tail _ (List.mem_map.mpr ⟨s, hm, rfl⟩), hi⟩

/-- The line of a proposition of which one side only has a reading: its title, and which side has none. -/
def oneSidedLine (n : String) : Node :=
  let gone := D.oneSided.getD n ""
  el .li ([c.titleEl n, el .div [.text (missingWhy (gone == "old") (gone == "new"))] "meta"]
    ++ when (gone == "new") [el .div [link (.project c.P.id (.req r.n none)) ["作れなかった理由は、要件のページの命題にあります。"]] "meta"])

/-- The sentence that no reading was compared, and right under it the list of the propositions of which one side only has a reading. -/
def oneSidedPart : H :=
  [warn [.text ONESIDED], el .ul ((((r.statements.filter (J.has · "name")).map (J.s · "name")).filter D.oneSided.contains).map (oneSidedLine c D r)) "plain"]

omit hs hn ha in
/-- The difference of a requirement is the content of its page, after the way back and the heading. -/
theorem diff_content : reqDiff c D r <:+: (reqDiffPage c D r).kids := by
  unfold reqDiffPage; dsimp only [el, Node.kids]
  exact infix_right _ (List.infix_refl _)

/-- A statement that is the same and of which one side only has a reading is named on the page, with that no reading was compared. -/
theorem oneSided_there (hc : D.oneSided.contains (J.s s "name") = true) :
    oneSidedPart c D r <:+: (reqDiffPage c D r).kids ∧ (∃ n ∈ oneSidedPart c D r, Has n (oneSidedLine c D r (J.s s "name"))) ∧
      Says (reqDiffPage c D r) ONESIDED ∧ Has (reqDiffPage c D r) (oneSidedLine c D r (J.s s "name")) ∧ Has (oneSidedLine c D r (J.s s "name")) (c.titleEl (J.s s "name")) ∧
      Says (oneSidedLine c D r (J.s s "name")) (missingWhy (D.oneSided.getD (J.s s "name") "" == "old") (D.oneSided.getD (J.s s "name") "" == "new")) := by
  have hm : J.s s "name" ∈ ((r.statements.filter (J.has · "name")).map (J.s · "name")).filter D.oneSided.contains := by
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem (f := (J.s · "name")) (List.mem_filter.mpr ⟨hs, hn⟩), hc⟩
  have hl : oneSidedPart c D r <:+: (reqDiffPage c D r).kids := by
    refine List.IsInfix.trans ?_ (diff_content c D r)
    unfold reqDiff; dsimp only
    rw [ha]; simp only [Bool.false_eq_true, ite_false]
    refine infix_left _ (infix_left _ (infix_left _ (infix_right _ ?_)))
    unfold oneSidedList
    rw [when, ite_eq_left (some_there _ _ hm)]
    exact List.infix_refl _
  have hk : ∀ n ∈ (reqDiffPage c D r).kids, ∀ y, Has n y → Has (reqDiffPage c D r) y := fun n hn y h => by unfold reqDiffPage at hn ⊢; exact has_el hn h
  have h1 : Has (el .ul ((((r.statements.filter (J.has · "name")).map (J.s · "name")).filter D.oneSided.contains).map (oneSidedLine c D r)) "plain") (oneSidedLine c D r (J.s s "name")) :=
    has_el (List.mem_map_of_mem hm) has_self
  exact ⟨hl, ⟨_, .tail _ (.head _), h1⟩, hk _ (hl.subset (.head _)) _ (has_el (.head _) (has_text _)), hk _ (hl.subset (.tail _ (.head _))) _ h1,
    has_el (.head _) has_self, has_el (.tail _ (.head _)) (has_el (.head _) (has_text _))⟩

/-- A statement that is the same and reads with other words only stands in the block of the texts. -/
theorem reworded_block (hc : D.reworded (J.s s "name") = true) (ho : c.isOpen "texts" = true) :
    ∃ t f, Says (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) ("表示の文の変更: " ++ t) ∧ Has (reqDiffPage c D r) (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) ∧
      Has (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) (statementBlock c D (J.s s "name") false (premiseOf D (keyOf r.item))) := by
  have hm : s ∈ (r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" && !D.reread (J.s s "name") &&
      (D.textChange.contains (J.s s "name") || D.reworded (J.s s "name")) := by
    have h2 := hc
    simp only [Delta.reworded, Delta.rereads, Bool.and_eq_true] at h2
    simp [hs, hn, hc, h2.1.1, Delta.reread, h2.2]
  have hw : wordsOnly D (((r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" && !D.reread (J.s s "name") &&
      (D.textChange.contains (J.s s "name") || D.reworded (J.s s "name"))).map (J.s · "name")) ≠ [] := by
    unfold wordsOnly
    have : (((r.statements.filter (J.has · "name")).filter fun s => D.declMark[J.s s "name"]? != some "changed" && !D.reread (J.s s "name") &&
      (D.textChange.contains (J.s s "name") || D.reworded (J.s s "name"))).map (J.s · "name")).any D.reworded = true :=
      List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hm, hc⟩
    rw [this]; simp [wordsOnly.when']
  have hr : ∃ (t : String) (f : Unit → H), c.fold "texts" [tn ("表示の文の変更: " ++ t)] f ∈ reqDiff c D r ∧ statementBlock c D (J.s s "name") false (premiseOf D (keyOf r.item)) ∈ f () := by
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
  exact ⟨t, f, fold_head (.head _) (has_text _), has_el (List.mem_append_right _ h1) fold_seen, fold_body ho h2 fold_seen⟩

end

/-- What a block of a statement has when it is open and its data are there. -/
theorem block_has (c : Ctx) (D : Delta) (name : String) (first warned : Bool) (ho : c.isOpen ("decl/" ++ name) first = true)
    {pl d nt r} (h : Ready c name pl d nt r) (m : Node) (hm : m ∈ declDiffOf c D ("dd/" ++ name) name (pl == some 2) d nt r (some warned)) (y : Node) (hy : Has m y) :
    Has (statementBlock c D name first warned) y :=
  fold_body ho (by rw [declDiff_ready c D _ name _ h]; exact hm) hy

/-- 題名: 変わった命題は、その要件の差分のページに塊があり、開いていれば、前後の読み下しが違うときはその比較と、現れない違いがほかにもあり得るという文があり、Lean の原文の違いへは塊 1 つで進める

意味: 比較が何を示すかは、読み下しの比較についての文が述べる。変わった命題が 3 つまでなら、塊は初めから開いている。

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
    let B := statementBlock c D (J.s s "name") (fewChanged D r) (premiseOf D (keyOf r.item))
    Has (reqDiffPage c D r) B ∧
    ∀ (pl : Option Nat) (d : Option Json) (nt : H) (rd : Option Reading) (o n : List Line), Ready c (J.s s "name") pl d nt rd →
      c.isOpen ("decl/" ++ J.s s "name") (fewChanged D r) = true → readingsTell D (J.s s "name") rd = .differ o n →
      Has B (readingDiff o n) ∧ Says B MAYBEUNSEEN ∧ Says B SOURCEDIFF ∧
      ∀ rows new, D.text[J.s s "name"]? = some rows → d = some new → (J.get (D.oldDecl.getD (J.s s "name") .null) "source").isNull = false →
        (J.get new "source").isNull = false → c.isOpen ("dd/" ++ J.s s "name" ++ "/source") = true →
        Has B (c.diffTable ("dd/" ++ J.s s "name" ++ "/src") (J.list rows) (J.s (D.oldDecl.getD (J.s s "name") .null) "source") (J.s new "source")) := by
  refine ⟨changed_block c D r s hs hn ha hc, fun pl d nt rd o n hr ho hd => ⟨?_, ?_, ?_, fun rows new h1 h2 h3 h4 h5 => ?_⟩⟩
  · refine (block_has c D _ _ _ ho hr _ (told_mem c D _ _ _ _ _ _ _ (readingDiff o n) ?_) _ has_self)
    rw [hd, hc]; simp [toldView, when]
  · refine (block_has c D _ _ _ ho hr _ (told_mem c D _ _ _ _ _ _ _ (meta' [.text MAYBEUNSEEN]) ?_) _ (has_el (.head _) (has_text _)))
    rw [hd, hc]; simp [toldView, when]
  · exact (block_has c D _ _ _ ho hr _ (source_folded c D _ _ _ _ _ _ _ hc (by rw [hd]; rfl)) _ (fold_head (.head _) (has_text _)))
  · exact (block_has c D _ _ _ ho hr _ (source_folded c D _ _ _ _ _ _ _ hc (by rw [hd]; rfl)) _
      (fold_body h5 (h2 ▸ table_there c D _ _ _ rows new h1 h3 h4) has_self))

/-- 題名: 変わった命題の読み下しが前と同じなら、変更が読み下しに現れないことが、比べていなければ、比べていないこととその理由が、その命題の所に書かれ、どちらでも、原文の違いの表があればそこに見えている

意味: 比べていないのは、比較対象か現在の読み下しが無いときである。そのときは、変更が読み下しに現れないとは書かない。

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
    (hr : Ready c (J.s s "name") pl d nt rd) (ho : c.isOpen ("decl/" ++ J.s s "name") (fewChanged D r) = true)
    (hd : ∀ o n, readingsTell D (J.s s "name") rd ≠ .differ o n) :
    let B := statementBlock c D (J.s s "name") (fewChanged D r) (premiseOf D (keyOf r.item))
    Has (reqDiffPage c D r) B ∧ (readingsTell D (J.s s "name") rd = .same → Says B UNSEEN) ∧
    (∀ o n, readingsTell D (J.s s "name") rd = .uncompared o n → Says B UNCOMPARED ∧ Says B (missingWhy o n)) ∧
    ∀ rows new, D.text[J.s s "name"]? = some rows → d = some new → (J.get (D.oldDecl.getD (J.s s "name") .null) "source").isNull = false →
      (J.get new "source").isNull = false →
      Has B (c.diffTable ("dd/" ++ J.s s "name" ++ "/src") (J.list rows) (J.s (D.oldDecl.getD (J.s s "name") .null) "source") (J.s new "source")) := by
  intro B
  have hs' : (readingsTell D (J.s s "name") rd).shown = false := by
    cases h : readingsTell D (J.s s "name") rd with
    | differ o n => exact absurd h (hd o n)
    | same => rfl
    | uncompared o n => rfl
  have go : ∀ m ∈ toldView true (D.under (J.s s "name")) (readingsTell D (J.s s "name") rd), ∀ y, Has m y → Has B y := fun m h y hy =>
    (block_has c D _ _ _ ho hr m (told_mem c D _ _ _ _ _ _ _ m (by rw [hc]; exact h)) y hy)
  refine ⟨changed_block c D r s hs hn ha hc, fun h => ?_, fun o n h => ⟨?_, ?_⟩, fun rows new h1 h2 h3 h4 => (block_has c D _ _ _ ho hr _ (source_open c D _ _ _ _ _ _ _ hs' _ (h2 ▸ table_there c D _ _ _ rows new h1 h3 h4)) _ has_self)⟩
  · rw [h] at go; exact go _ (.head _) _ (has_el (.head _) (has_text _))
  · rw [h] at go; exact go _ (.head _) _ (has_el (.head _) (has_text _))
  · rw [h] at go; exact go _ (.head _) _ (has_el (.tail _ (.head _)) (has_text _))

/-- 題名: 変わった宣言のページでも、前後の読み下しが違えばその比較と、現れない違いがほかにもあり得るという文があり、比べていなければ、比べていないこととその理由が書かれている

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `name` — 宣言の名前
* `pl` — その宣言がどこにあるか
* `d` — 現在の宣言
* `nt` — 原文についての注意
* `rd` — 現在の読み下し -/
theorem declaration_told (c : Ctx) (D : Delta) (name : String) (h : c.P.delta = some D) (hc : D.declMark[name]? = some "changed")
    (pl : Option Nat) (d : Json) (nt : H) (rd : Option Reading) (hr : Ready c name pl (some d) nt rd) :
    (∀ o n, readingsTell D name rd = .differ o n → Has (c.declPage name) (readingDiff o n) ∧ Says (c.declPage name) MAYBEUNSEEN) ∧
    (readingsTell D name rd = .same → Says (c.declPage name) UNSEEN) ∧
    ∀ o n, readingsTell D name rd = .uncompared o n → Says (c.declPage name) UNCOMPARED ∧ Says (c.declPage name) (missingWhy o n) := by
  have hk : D.declMark.contains name = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, hc]; rfl
  have hd : Has (c.declPage name) (el .div (declDiff c D "dd" name)) := by
    unfold Ctx.declPage; dsimp only
    refine has_el (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)) has_self
    rw [hr.decl, hr.reading, h]
    have hm : el .div (declDiff c D "dd" name) ∈ when (D.declMark.contains name || D.textChange.contains name) [sect ["比較対象との違い"], el .div (declDiff c D "dd" name)] := by
      simp only [hk, Bool.true_or]; exact .tail _ (.head _)
    -- a declaration shown with its content, and one of which only the name and the difference are shown
    dsimp only [bind, Except.bind, pure, Except.pure]
    split
    · exact List.mem_append_left _ hm
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
  have go : ∀ m ∈ toldView true (D.under name) (readingsTell D name rd), ∀ y, Has m y → Has (c.declPage name) y := fun m hm y hy => by
    refine hd.trans (has_el (k := m) ?_ hy)
    rw [declDiff_ready c D "dd" name none hr]
    exact told_mem c D _ _ _ _ _ _ _ m (by rw [hc]; exact hm)
  refine ⟨fun o n e => ?_, fun e => ?_, fun o n e => ?_⟩ <;> rw [e] at go
  · exact ⟨go (readingDiff o n) (by simp [toldView, when]) _ has_self, go (meta' [.text MAYBEUNSEEN]) (by simp [toldView, when]) _ (has_el (.head _) (has_text _))⟩
  · exact go _ (.head _) _ (has_el (.head _) (has_text _))
  · exact ⟨go _ (.head _) _ (has_el (.head _) (has_text _)), go _ (.head _) _ (has_el (.tail _ (.head _)) (has_text _))⟩

/-! ## When the comparison gives which answer -/

/-- 題名: 読み下しの比較が「違う」と答えるのは、前と後の両方に読み下しがあり、行の文のどれかが違うとき、かつそのときに限り、答えに付くのはその前後の行である

変数:
* `old` — 比較対象の読み下し
* `new` — 現在の読み下し
* `a` — 比較対象の読み下しの行
* `b` — 現在の読み下しの行 -/
theorem told_differ (old new : Option Reading) (a b : List Line) :
    told old new = .differ a b ↔ ∃ o n, old = some o ∧ new = some n ∧ o.read = true ∧ n.read = true ∧
      a = o.text ∧ b = n.text ∧ o.text.map Line.text ≠ n.text.map Line.text := by
  unfold told
  rcases old with _ | o <;> rcases new with _ | n <;> simp only [Option.filter]
  · simp
  · by_cases hn : n.read = true <;> simp [hn]
  · by_cases ho : o.read = true <;> simp [ho]
  · by_cases ho : o.read = true <;> by_cases hn : n.read = true <;> simp [ho, hn]
    split
    · rename_i h; simp [h]
    · rename_i h
      simp only [Told.differ.injEq]
      exact ⟨fun e => ⟨e.1.symm, e.2.symm, h⟩, fun e => ⟨e.1.symm, e.2.1.symm⟩⟩

/-- 題名: 読み下しの比較が「同じ」と答えるのは、前と後の両方に読み下しがあり、行の文がすべて同じとき、かつそのときに限る

変数:
* `old` — 比較対象の読み下し
* `new` — 現在の読み下し -/
theorem told_same (old new : Option Reading) :
    told old new = .same ↔ ∃ o n, old = some o ∧ new = some n ∧ o.read = true ∧ n.read = true ∧ o.text.map Line.text = n.text.map Line.text := by
  unfold told
  rcases old with _ | o <;> rcases new with _ | n <;> simp only [Option.filter]
  · simp
  · by_cases hn : n.read = true <;> simp [hn]
  · by_cases ho : o.read = true <;> simp [ho]
  · by_cases ho : o.read = true <;> by_cases hn : n.read = true <;> simp [ho, hn]

/-- 題名: 読み下しの比較が「比べていない」と答えるのは、前か後の読み下しが無いとき、かつそのときに限り、答えに付くのは、どちらが無いかである

変数:
* `old` — 比較対象の読み下し
* `new` — 現在の読み下し
* `a` — 比較対象の読み下しが無いか
* `b` — 現在の読み下しが無いか -/
theorem told_uncompared (old new : Option Reading) (a b : Bool) :
    told old new = .uncompared a b ↔ (a = true ∨ b = true) ∧ a = !old.any (·.read) ∧ b = !new.any (·.read) := by
  unfold told
  rcases old with _ | o <;> rcases new with _ | n <;> simp only [Option.filter, Option.any]
  · cases a <;> cases b <;> simp
  · by_cases hn : n.read = true <;> simp only [hn] <;> cases a <;> cases b <;> simp
  · by_cases ho : o.read = true <;> simp only [ho] <;> cases a <;> cases b <;> simp
  · by_cases ho : o.read = true <;> by_cases hn : n.read = true <;> cases a <;> cases b <;> simp [ho, hn] <;> split <;> simp

/-! ## Only the words, or more -/

theorem under_of (D : Delta) (name : String) (us : List ReadingBasis.Under) (h : D.basis[name]? = some (ReadingBasis.json us)) :
    D.under name = some (us.map ReadingBasis.Under.json) := by
  unfold Delta.under; rw [h]; rfl

/-- 題名: 「読み下しの言い回しだけが違う」と書かれるのは、内容の変わっていない命題で、命題の文、そこからたどる定義、入力テーブルの宣言、出力の列、外部の処理の契約が、どれも 2 つの版で同じときに限る

意味: 比べられなかったときも、書かない。同じであるので、どのテーブルの列も、2 つの版の読み下しで、同じ位置が同じ名前で呼ばれる。カタログのデータが、この判定の結果をそのまま持つことは仮定である。

変数:
* `D` — 比較対象との差分
* `name` — 命題の名前
* `limit` — 定義をたどる歩数の上限
* `po` — 比較対象のプロジェクト
* `pn` — 現在のプロジェクト
* `a` — 命題の、比較対象での内容識別子
* `b` — 命題の、現在の内容識別子
* `o` — 比較対象の、列の名前と契約
* `n` — 現在の、列の名前と契約
* `changed` — 内容が変わった宣言か
* `t` — 読み下しの比較の結果
* `table` — テーブルの名前 -/
theorem words_only (D : Delta) (name : String) (limit : Nat) (po pn : Catalog.Project) (a b : Digest) (o n : ReadingBasis.Names)
    (h : D.basis[name]? = some (ReadingBasis.json (ReadingBasis.under limit po pn a b o n))) (changed : Bool) (t : Told)
    (hw : wordingNote ∈ toldView changed (D.under name) t) :
    changed = false ∧ ReadingBasis.Same po pn a b o n ∧
      ∀ table, Reading.columnsFor? (o.inputs ++ o.outputs) table = Reading.columnsFor? (n.inputs ++ n.outputs) table := by
  have hs : changed = false ∧ onlyWords (D.under name) = true := by
    cases t with
    | differ x y =>
      cases changed with
      | true => simp [toldView, when, wordingNote, readingDiff, meta', el] at hw
      | false =>
        refine ⟨rfl, ?_⟩
        cases hu : onlyWords (D.under name) with
        | true => rfl
        | false => simp [toldView, when, hu, wordingNote, rereadNote, warn, readingDiff, el] at hw
    | same => cases changed <;> simp [toldView, when, wordingNote, warn, el] at hw
    | uncompared x y => cases changed <;> simp [toldView, when, wordingNote, warn, el] at hw
  refine ⟨hs.1, ?_⟩
  have hu : ReadingBasis.under limit po pn a b o n = [] := by
    have := hs.2
    rw [under_of D name _ h] at this
    cases hc : ReadingBasis.under limit po pn a b o n with
    | nil => rfl
    | cons x xs => rw [hc] at this; simp [onlyWords] at this
  have := ReadingBasis.under_nil limit po pn a b o n hu
  exact ⟨this, ReadingBasis.columns_same this⟩

/-- 題名: 言い回しだけが変わったと数える命題は、内容が変わっておらず、命題の文も、それが拠るものも、2 つの版で同じである

意味: 要件一覧の件数と、「表示の文の変更」の見出しが使う判定についての命題である。カタログのデータが、判定の結果をそのまま持つことは仮定である。

変数:
* `D` — 比較対象との差分
* `name` — 命題の名前
* `limit` — 定義をたどる歩数の上限
* `po` — 比較対象のプロジェクト
* `pn` — 現在のプロジェクト
* `a` — 命題の、比較対象での内容識別子
* `b` — 命題の、現在の内容識別子
* `o` — 比較対象の、列の名前と契約
* `n` — 現在の、列の名前と契約 -/
theorem reworded_same (D : Delta) (name : String) (limit : Nat) (po pn : Catalog.Project) (a b : Digest) (o n : ReadingBasis.Names)
    (h : D.basis[name]? = some (ReadingBasis.json (ReadingBasis.under limit po pn a b o n))) (hr : D.reworded name = true) :
    D.declMark[name]? ≠ some "changed" ∧ ReadingBasis.Same po pn a b o n := by
  simp only [Delta.reworded, Delta.rereads, Bool.and_eq_true, bne_iff_ne] at hr
  have hw : wordingNote ∈ toldView false (D.under name) (.differ [] []) := by simp [toldView, when, hr.2]
  exact ⟨hr.1.1, (words_only D name limit po pn a b o n h false _ hw).2.1⟩

/-- 題名: 見出しに「読み下しの言い回し」と書かれるのは、言い回しだけが変わった命題があるとき、かつそのときに限り、要件一覧が表示の文だけの変更と数える要件には、題名か説明文か言い回しだけが変わった命題がある

変数:
* `D` — 比較対象との差分
* `names` — 命題の名前の一覧
* `P` — プロジェクト
* `r` — 要件 -/
theorem words_counted (D : Delta) (names : List String) (P : Project) (r : Req) :
    ("読み下しの言い回し" ∈ wordsOnly D names ↔ ∃ n ∈ names, D.reworded n = true) ∧
      (r ∈ P.quiet D → ∃ s ∈ r.statements, D.textChange.contains (J.s s "name") = true ∧ D.declMark.contains (J.s s "name") = false ∨
        D.reworded (J.s s "name") = true) := by
  constructor
  · unfold wordsOnly wordsOnly.when'
    cases h1 : names.any D.textChange.contains <;> cases h2 : names.any D.reworded <;> simp_all
  · intro h
    simp only [Project.quiet, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨-, -, s, hs, -, ht⟩ := h
    refine ⟨s, hs, ?_⟩
    simpa [Delta.texts] using ht

theorem diff_there (u : Option (List Json)) (o n : List Line) : readingDiff o n ∈ toldView false u (.differ o n) :=
  List.mem_append_left _ (List.mem_append_right _ (.head _))

/-- 題名: 命題の文は同じで読み下しが違い、読み下しが拠るものも違うか比べられないときは、言い回しだけの違いとは言えないことと、何が違うかが、前後の比較とともに、独立した見出しの下に書かれている

意味: 「表示の文の変更」の中には置かない。そのような命題が 3 つまでなら、塊は初めから開いている。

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
theorem reread_said (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false)
    (hc : D.reread (J.s s "name") = true) (pl : Option Nat) (d : Option Json) (nt : H) (rd : Option Reading)
    (hr : Ready c (J.s s "name") pl d nt rd) (ho : c.isOpen ("decl/" ++ J.s s "name") ((rereadOf D r).length ≤ FEW) = true)
    (o n : List Line) (hd : readingsTell D (J.s s "name") rd = .differ o n) :
    let B := statementBlock c D (J.s s "name") ((rereadOf D r).length ≤ FEW) (premiseOf D (keyOf r.item))
    (Says (reqDiffPage c D r) REREADS ∧ B ∈ rereadPart c D r ∧ rereadPart c D r <:+: (reqDiffPage c D r).kids) ∧ Has (reqDiffPage c D r) B ∧
      Says B REREAD ∧ Says B (underText (D.under (J.s s "name"))) ∧ Has B (readingDiff o n) := by
  intro B
  have hb := reread_block c D r s hs hn ha hc
  simp only [Delta.reread, Delta.rereads, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
  have hm : (D.declMark[J.s s "name"]? == some "changed") = false := by simpa using hc.1.1
  have go : ∀ m ∈ toldView false (D.under (J.s s "name")) (.differ o n), ∀ y, Has m y → Has B y := fun m h y hy =>
    (block_has c D _ _ _ ho hr m (told_mem c D _ _ _ _ _ _ _ m (by rw [hd, hm]; exact h)) y hy)
  have hu : rereadNote (D.under (J.s s "name")) ∈ toldView false (D.under (J.s s "name")) (.differ o n) := by simp [toldView, when, hc.2]
  exact ⟨⟨hb.2.1, hb.2.2.1, hb.2.2.2.trans (diff_content c D r)⟩, hb.1, go _ hu _ (has_el (.head _) (has_text _)), go _ hu _ (has_el (.tail _ (.head _)) (has_text _)), go _ (diff_there _ _ _) _ has_self⟩

/-- 題名: 変わっていない命題の読み下しが片方の版にしか無ければ、要件の差分のページに、読み下しを比べていないことと、その命題と、どちらの版に読み下しが無いかが書かれている

意味: 読み下しを比べていないという文のすぐ下に、そのような命題の一覧が続く。

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `r` — 要件
* `s` — その要件の命題 -/
theorem oneSided_said (c : Ctx) (D : Delta) (r : Req) (s : Json) (hs : s ∈ r.statements) (hn : J.has s "name" = true)
    (ha : ((J.l D.df "added").any fun x => keyOf (J.get x "item") == keyOf r.item) = false) (hc : D.oneSided.contains (J.s s "name") = true) :
    oneSidedPart c D r <:+: (reqDiffPage c D r).kids ∧ (∃ n ∈ oneSidedPart c D r, Has n (oneSidedLine c D r (J.s s "name"))) ∧
      Says (reqDiffPage c D r) ONESIDED ∧ Has (reqDiffPage c D r) (oneSidedLine c D r (J.s s "name")) ∧ Has (oneSidedLine c D r (J.s s "name")) (c.titleEl (J.s s "name")) ∧
      Says (oneSidedLine c D r (J.s s "name")) (missingWhy (D.oneSided.getD (J.s s "name") "" == "old") (D.oneSided.getD (J.s s "name") "" == "new")) := oneSided_there c D r s hs hn ha hc

/-- 題名: 言い回しだけの違いとは言えない命題のある要件に差分の印が無いときは、そのことと件数が、要件一覧と、差分のページに書かれている

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `only` — 要件一覧を絞っているか -/
theorem unsettled_said (c : Ctx) (D : Delta) (only : Bool) (h : c.P.delta = some D) (hu : c.P.unsettled D ≠ []) :
    Says (reqsPage c.P only) (unsettledText (c.P.unsettled D).length) ∧ Says (diffPage c D) s!"{UNSETTLED} {(c.P.unsettled D).length} 件" := by
  constructor
  · have hm : warn [.text (unsettledText (c.P.unsettled D).length), link (.project c.P.id .diff) ["差分を見る"]] ∈ onlyBar c.P only := by
      unfold onlyBar; rw [h]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [when, ite_eq_left (by simpa using hu)]; exact .head _
    unfold reqsPage; dsimp only
    exact has_el (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ hm)))) (has_el (.head _) (has_text _))
  · have hm : sect [tn s!"{UNSETTLED} {(c.P.unsettled D).length} 件"] ∈
        reqList c UNSETTLED "text" ((c.P.unsettled D).map fun r => { item := r.item, below := metaLine (unsettledWhy D r) }) := by
      unfold reqList; dsimp only
      rw [when, ite_eq_left (by simpa using hu)]
      refine List.mem_append_left _ ?_
      rw [when, ite_eq_left (by simp [UNSETTLED]), List.length_map]; exact .head _
    unfold diffPage; dsimp only
    refine has_el (k := sect [tn s!"{UNSETTLED} {(c.P.unsettled D).length} 件"]) ?_ (has_el (.head _) (has_text _))
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [ite_eq_left (some_there _ _ (List.mem_append_right _ hm))]
    exact List.mem_append_right _ hm

/-- 題名: 命題の文と、それが拠るものが同じで、読み下しだけが違うとき、そのことが、言い回しだけの印と前後の比較とともに、表示の文の変更の中に書かれている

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
    (hr : Ready c (J.s s "name") pl d nt rd) (ht : c.isOpen "texts" = true) (ho : c.isOpen ("decl/" ++ J.s s "name") = true)
    (o n : List Line) (hd : readingsTell D (J.s s "name") rd = .differ o n) :
    let B := statementBlock c D (J.s s "name") false (premiseOf D (keyOf r.item))
    (∃ t f, Says (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) ("表示の文の変更: " ++ t) ∧ Has (reqDiffPage c D r) (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) ∧
      Has (c.fold "texts" [tn ("表示の文の変更: " ++ t)] f) B) ∧
      Says B WORDING ∧ Has B (markSpan "wording") ∧ Has B (readingDiff o n) ∧
      diffWord "wording" ≠ diffWord "changed" := by
  intro B
  have hb := reworded_block c D r s hs hn ha hc ht
  have hm : (D.declMark[J.s s "name"]? == some "changed") = false := by
    simp only [Delta.reworded, Delta.rereads, Bool.and_eq_true, bne_iff_ne] at hc; simpa using hc.1.1
  have hu : onlyWords (D.under (J.s s "name")) = true := by
    simp only [Delta.reworded, Bool.and_eq_true] at hc; exact hc.2
  have hw : wordingNote ∈ toldView false (D.under (J.s s "name")) (.differ o n) := by simp [toldView, when, hu]
  have go : ∀ m ∈ toldView false (D.under (J.s s "name")) (.differ o n), ∀ y, Has m y → Has B y := fun m h y hy =>
    (block_has c D _ _ _ ho hr m (told_mem c D _ _ _ _ _ _ _ m (by rw [hd, hm]; exact h)) y hy)
  exact ⟨hb, go _ hw _ (has_el (.tail _ (.tail _ (.head _))) (has_text _)), go _ hw _ (has_el (.head _) has_self),
    go _ (diff_there _ _ _) _ has_self, by decide⟩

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

意味: 件数は、差分の印の無い要件の数である。比較対象から削除された要件と、命題の題名・説明文や読み下しの言い回しだけが違うものとは、この一覧に無いので、あれば件数を書く。

変数:
* `P` — プロジェクト
* `D` — 比較対象との差分 -/
theorem only_marked (P : Project) (D : Delta) (h : P.delta = some D) :
    (∀ r ∈ P.reqs.toList, r ∈ P.listed true ↔ (P.mark? r.item).isSome = true) ∧
    (∀ r ∈ P.listed true, Links (reqsPage P true) (.project P.id (.req r.n none))) ∧
    Says (reqsPage P true) s!"差分の印がある要件だけを表示しています。印の無い要件 {(P.reqs.toList.filter fun r => !(P.mark? r.item).isSome).length} 件を隠しています。" ∧
    Offers (reqsPage P true) (.keep ONLY false) ∧
    (J.l D.df "removed" ≠ [] → Says (reqsPage P true) (goneText (J.l D.df "removed").length)) ∧
    (P.quiet D ≠ [] → Says (reqsPage P true) (quietText (P.quiet D).length)) := by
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
  refine ⟨fun r hr => by rw [hl]; simp only [Project.marked, List.mem_filter, hr, true_and], fun r hr => list_shown P true r hr, ?_, ?_, fun hg => ?_, fun hq => ?_⟩
  · rw [hcount]; exact hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))) _ (has_el (.tail _ (.head _)) (has_el (.head _) (has_text _)))
  · exact ⟨_, hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))) _ (has_el (.head _) has_self), by simp [el, Node.on]⟩
  · refine hb (meta' [.text (goneText (J.l D.df "removed").length), link (.project P.id .diff) ["差分を見る"]]) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))) _ (has_el (.head _) (has_text _))
    rw [when, ite_eq_left (by simpa using hg)]; exact .head _
  · refine hb (meta' [.text (quietText (P.quiet D).length), link (.project P.id .diff) ["差分を見る"]]) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))) _ (has_el (.head _) (has_text _))
    rw [when, ite_eq_left (by simpa using hq)]; exact .head _

/-- 題名: 比較対象か現在の読み下しを作れなかったときは、読み下しを比べていないことが、差分のページ、要件の差分のページ、要件一覧に書かれている

変数:
* `c` — ページを作る内容
* `D` — 比較対象との差分
* `r` — 要件
* `only` — 要件一覧を絞るか -/
theorem unmade_said (c : Ctx) (D : Delta) (r : Req) (only : Bool) (h : c.P.delta = some D) (hu : D.unmade ≠ []) :
    Says (diffPage c D) (unmadeText D) ∧ Says (reqDiffPage c D r) (unmadeText D) ∧ Says (reqsPage c.P only) (unmadeText D) := by
  have hm : warn [.text (unmadeText D)] ∈ D.unmadeWarn := by
    unfold Delta.unmadeWarn; rw [when, ite_eq_left (by simpa using hu)]; exact .head _
  have hs : Has (warn [.text (unmadeText D)]) (.text (unmadeText D)) := has_el (.head _) (has_text _)
  refine ⟨?_, ?_, ?_⟩
  · unfold diffPage; dsimp only
    refine has_el (k := warn [.text (unmadeText D)]) ?_ hs
    repeat (first | exact List.mem_append_right _ hm | refine List.mem_append_left _ ?_)
  · unfold reqDiffPage
    refine has_el (k := warn [.text (unmadeText D)]) (List.mem_append_right _ ?_) hs
    unfold reqDiff; dsimp only
    split
    · exact List.mem_append_left _ (List.mem_append_right _ hm)
    · repeat (first | exact List.mem_append_right _ hm | refine List.mem_append_left _ ?_)
  · unfold reqsPage; dsimp only
    refine has_el (k := warn [.text (unmadeText D)]) (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ ?_)))) hs
    unfold onlyBar; rw [h]; exact List.mem_append_right _ hm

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
      unfold onlyBar; rw [h]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))
    exact has_el (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ hm)))) (has_el (.head _) has_self)
  · have : c.kept ONLY = b := by
      unfold Ctx.kept; rw [hc, hp]
      simp [App.act, App.keep, turn]
    show reqsPage c.P (c.kept ONLY) = _
    rw [this]

end Flowtract.Viewer
