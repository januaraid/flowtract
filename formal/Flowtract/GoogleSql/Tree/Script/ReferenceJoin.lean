import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.GoogleSql.Tree.Script.ReferenceStraight

/-!
# From the script as it is written to the statements that were read

`straight_sim` compares a written script with a read one whose places are told apart. What the reader delivers is a list of statements in the order of the text (`stmtsOf`), and the script made of them
(`Control.Flow.Reads`) says at every place which of them stand there. `job_permits` joins the two: a run of the written script is a run of the list, under one time and one meaning for each statement of the list, where
the times do not go back along the list (`Timed`). That is what the goals ask of the clock.

The places are told apart by where they stand (`numbered`), and the statement of a place is recognised by a mark that stands in the position of its meaning (`mark`): the script of `Reads` depends on the
meanings only by carrying them along (`Reads.moved`), so a script read with marks shows for every place the number of its statement.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)
open Control (Flow Out)

variable {α β γ : Type}

/-! ## The meanings are carried along -/

/-- 意味: 読んだ部分の、関数の意味を `f` で変えたもの。 -/
def _root_.Flowtract.GoogleSql.Tree.Reading.move (f : Meaning → Meaning) (x : Reading α) : Reading α := { x with meaning := f x.meaning }

/-- 意味: 読んだ文に付けた、関数の意味を `f` で変えたもの。 -/
def movedAll (f : Meaning → Meaning) (es : List (Meaning × ReadStmt)) : List (Meaning × ReadStmt) := es.map fun x => (f x.1, x.2)

theorem partsRead_moved (f : Meaning → Meaning) (u : Bool) (a : α) : ∀ es, partsRead u a (movedAll f es) = (partsRead u a es).map (Reading.move f)
  | [] => rfl
  | [_] => rfl
  | x :: y :: es => by
    have h1 := partsRead_moved f u a es
    have h2 := partsRead_moved f u a (y :: es)
    simp only [movedAll, List.map_cons] at h1 h2 ⊢
    unfold partsRead
    split
    · rw [List.map_cons, h1]; rfl
    · rw [List.map_cons, h2]; rfl

theorem condRead_moved (f : Meaning → Meaning) (M : Meaning) (u : Bool) (aim : Aim) (n : Nat) (c : α) (es) : condRead (f M) u aim n c (movedAll f es) = (condRead M u aim n c es).move f := by
  unfold condRead movedAll
  rw [List.getElem?_map]
  cases es[n]? <;> rfl

theorem map_map (f : α → β) (g : β → γ) : ∀ p : Flow α, (p.map f).map g = p.map (g ∘ f)
  | .done => rfl
  | .stmt _ r => by simp only [Control.Flow.map, map_map f g r, Function.comp]
  | .raise _ r => by simp only [Control.Flow.map, map_map f g r, Function.comp]
  | .ifs _ _ _ yes no r => by simp only [Control.Flow.map, map_map f g yes, map_map f g no, map_map f g r, Function.comp]
  | .guarded b _ hd r => by simp only [Control.Flow.map, map_map f g b, map_map f g hd, map_map f g r, Function.comp]

theorem map_stmts (f : α → β) (r : Flow α) : ∀ ls : List α, (ls.foldr Flow.stmt r).map f = (ls.map f).foldr Flow.stmt (r.map f)
  | [] => rfl
  | a :: ls => by simp only [List.foldr_cons, List.map_cons, Control.Flow.map, map_stmts f r ls]

theorem Reads.moved (f : Meaning → Meaning) {M : Meaning} {u : Bool} {p : Flow α} {gs} {r : Flow (Reading α)} (h : p.Reads M u gs r) :
    p.Reads (f M) u (gs.map (movedAll f)) (r.map (Reading.move f)) := by
  have off : ∀ q : Flow α, (q.map (Reading.off M)).map (Reading.move f) = q.map (Reading.off (f M)) := fun q => map_map ..
  induction h with
  | done => exact .done
  | @stmt u a _ es _ _ _ ih => rw [map_stmts, ← partsRead_moved]; exact .stmt ih
  | @raise u a _ es _ _ _ ih =>
    have := Control.Flow.Reads.raise (a := a) (es := movedAll f es) ih
    rwa [condRead_moved] at this
  | @ifs u c y n _ _ _ es _ _ _ _ _ _ h1 h2 _ _ _ i1 i2 i3 =>
    have := Control.Flow.Reads.ifs (c := c) (y := y) (n := n) (es := movedAll f es) h1 h2 i1 i2 i3
    rw [condRead_moved] at this
    simp only [List.map_cons, List.map_append] at this ⊢
    exact this
  | @failsYes u c y n _ _ _ es e' _ _ _ _ h1 _ _ i2 i3 =>
    have := Control.Flow.Reads.failsYes (c := c) (y := y) (n := n) (es := movedAll f es) (e' := movedAll f e') h1 i2 i3
    rw [condRead_moved, ← off] at this
    simp only [List.map_cons, List.map_append] at this ⊢
    exact this
  | @failsNo u c y n _ _ _ es e' _ _ _ _ h1 h2 _ _ i1 i3 =>
    have := Control.Flow.Reads.failsNo (c := c) (y := y) (n := n) (es := movedAll f es) (e' := movedAll f e') h1 h2 i1 i3
    rw [condRead_moved, ← off] at this
    simp only [List.map_cons, List.map_append, List.map_nil] at this ⊢
    exact this
  | @guarded u _ h _ _ e' _ _ _ _ h1 _ _ i1 i3 =>
    have := Control.Flow.Reads.guarded (h := h) (e' := movedAll f e') h1 i1 i3
    rw [← off] at this
    simp only [List.map_cons, List.map_append, List.map_nil] at this ⊢
    exact this

theorem withMeanings_moved (f : Meaning → Meaning) : ∀ (gs : List (List ReadStmt)) (Ms : List Meaning), withMeanings (Ms.map f) gs = (withMeanings Ms gs).map (movedAll f)
  | [], _ => rfl
  | es :: gs, Ms => by
    simp only [withMeanings, List.map_cons, ← List.map_take, ← List.map_drop, withMeanings_moved f gs, movedAll]
    rw [List.zip_map_left]; rfl

theorem withMeanings_sublist : ∀ (gs : List (List ReadStmt)) (Ms : List Meaning), ((withMeanings Ms gs).flatten.map (·.1)).Sublist Ms
  | [], _ => List.nil_sublist _
  | es :: gs, Ms => by
    simp only [withMeanings, List.flatten_cons, List.map_append]
    conv => rhs; rw [← List.take_append_drop es.length Ms]
    refine .append ?_ (withMeanings_sublist gs _)
    exact zip_sublist _ _
where zip_sublist : ∀ (Ms : List Meaning) (es : List ReadStmt), ((Ms.zip es).map (·.1)).Sublist Ms
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.nil_sublist _
  | M :: Ms, e :: es => by rw [List.zip_cons_cons, List.map_cons]; exact .cons_cons _ (zip_sublist Ms es)

/-! ## The places of the read script -/

theorem places_map (f : α → β) : ∀ p : Flow α, (p.map f).places = p.places.map f
  | .done | .raise .. => rfl
  | .stmt _ r => by simp only [Control.Flow.map, Flow.places, places_map f r, List.map_cons]
  | .ifs _ _ _ yes no r => by simp only [Control.Flow.map, Flow.places, places_map f yes, places_map f no, places_map f r, List.map_cons, List.map_append]
  | .guarded b _ hd r => by simp only [Control.Flow.map, Flow.places, places_map f b, places_map f hd, places_map f r, List.map_append]

theorem places_stmts (r : Flow α) : ∀ ls : List α, (ls.foldr Flow.stmt r).places = ls ++ r.places
  | [] => rfl
  | a :: ls => by simp only [List.foldr_cons, Flow.places, places_stmts r ls, List.cons_append]

/-- 意味: 読んだ場所の並び `l` のうち、実際に読んだものの意味の並び。 -/
def marksOf (l : List (Reading α)) : List Meaning := (l.filter (·.on)).map (·.meaning)

theorem marksOf_app {l l' : List (Reading α)} : marksOf (l ++ l') = marksOf l ++ marksOf l' := by simp [marksOf]

theorem marksOf_off {M : Meaning} (l : List α) : marksOf (l.map (Reading.off M)) = [] := by
  simp [marksOf, Reading.off]

theorem partsRead_marks (u : Bool) (a : α) : ∀ es, (marksOf (partsRead u a es)).Sublist (es.map (·.1))
  | [] => List.nil_sublist _
  | [_] => List.Sublist.refl _
  | x :: y :: es => by
    have h1 := partsRead_marks u a es
    have h2 := partsRead_marks u a (y :: es)
    unfold partsRead
    split
    · exact .cons _ (.cons_cons _ h1)
    · exact .cons_cons _ h2

theorem partsRead_on {u : Bool} {a : α} : ∀ {es}, ∀ x ∈ partsRead u a es, x.on = true
  | [], _, h => nomatch h
  | [_], _, h => by cases List.mem_singleton.1 h; rfl
  | x :: y :: es, z, h => by
    unfold partsRead at h
    split at h <;> rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact partsRead_on z h
    · rfl
    · exact partsRead_on z h

theorem condRead_marks (M : Meaning) (u : Bool) (aim : Aim) (n : Nat) (c : α) (es : List (Meaning × ReadStmt)) : (marksOf [condRead M u aim n c es]).Sublist (es.map (·.1)) := by
  unfold condRead
  cases h : es[n]? with
  | none => exact List.nil_sublist _
  | some x => exact List.singleton_sublist.2 (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem condRead_off {M : Meaning} {u : Bool} {aim : Aim} {n : Nat} {c : α} {es : List (Meaning × ReadStmt)} (h : (condRead M u aim n c es).on = false) : (condRead M u aim n c es).meaning = M := by
  unfold condRead at h ⊢
  cases e : es[n]? with
  | none => rfl
  | some x => rw [e] at h; cases h

/-- **Every statement stands at one place at most, and the places are in the order of the text.**

題名: 読んだスクリプトの場所にある文は、読んだ文の並びから、いくつかを除いただけのものである。読まない場所は、読まない部分の意味を持つ

変数:
* `p` — もとのスクリプト
* `gs` — 要素ごとに読んだ文
* `r` — 読んだスクリプト -/
theorem Reads.places {M : Meaning} {u : Bool} {p : Flow α} {gs} {r : Flow (Reading α)} (h : p.Reads M u gs r) :
    (marksOf r.places).Sublist (gs.flatten.map (·.1)) ∧ ∀ x ∈ r.places, x.on = false → x.meaning = M := by
  have none : ∀ {q : Flow α}, ∀ x ∈ (q.map (Reading.off M)).places, x.on = false → x.meaning = M := fun x hx _ => by
    rw [places_map] at hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
  have none' : ∀ {q : Flow α}, marksOf (q.map (Reading.off M)).places = [] := by intro q; rw [places_map]; exact marksOf_off _
  have cons : ∀ {a : Reading α} {l}, marksOf (a :: l) = marksOf [a] ++ marksOf l := fun {a l} => marksOf_app (l := [a])
  induction h with
  | done => exact ⟨List.nil_sublist _, nofun⟩
  | stmt _ ih =>
    rw [places_stmts, marksOf_app, List.flatten_cons, List.map_append]
    refine ⟨.append (partsRead_marks ..) ih.1, fun x hx ho => (List.mem_append.1 hx).elim (fun h => ?_) fun h => ih.2 x h ho⟩
    rw [partsRead_on x h] at ho; cases ho
  | raise => exact ⟨List.nil_sublist _, nofun⟩
  | ifs _ _ _ _ _ i1 i2 i3 =>
    simp only [Flow.places, List.flatten_cons, List.flatten_append, List.map_append, List.cons_append, List.append_assoc]
    rw [cons, marksOf_app, marksOf_app]
    refine ⟨.append (condRead_marks ..) (.append i1.1 (.append i2.1 i3.1)), fun x hx ho => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact condRead_off ho
    · rcases List.mem_append.1 hx with h | h
      · exact i1.2 x h ho
      · exact (List.mem_append.1 h).elim (i2.2 x · ho) (i3.2 x · ho)
  | failsYes _ _ _ i2 i3 =>
    simp only [Flow.places, List.flatten_cons, List.flatten_append, List.map_append, List.cons_append]
    rw [cons, marksOf_app, marksOf_app, none', List.nil_append]
    refine ⟨.append (condRead_marks ..) (.trans (.append i2.1 i3.1) (List.sublist_append_right ..)), fun x hx ho => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact condRead_off ho
    · rcases List.mem_append.1 hx with h | h
      · exact none x h ho
      · exact (List.mem_append.1 h).elim (i2.2 x · ho) (i3.2 x · ho)
  | failsNo _ _ _ _ i1 i3 =>
    simp only [Flow.places, List.flatten_cons, List.flatten_append, List.flatten_nil, List.map_append, List.cons_append, List.append_assoc]
    rw [cons, marksOf_app, marksOf_app, none', List.nil_append]
    refine ⟨.append (condRead_marks ..) (.append i1.1 (.trans i3.1 (List.sublist_append_right ..))), fun x hx ho => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact condRead_off ho
    · rcases List.mem_append.1 hx with h | h
      · exact i1.2 x h ho
      · exact (List.mem_append.1 h).elim (none x · ho) (i3.2 x · ho)
  | guarded _ _ _ i1 i3 =>
    simp only [Flow.places, List.flatten_cons, List.flatten_append, List.flatten_nil, List.map_append, List.append_assoc]
    rw [marksOf_app, marksOf_app, none', List.nil_append]
    refine ⟨.append i1.1 (.trans i3.1 (List.sublist_append_right ..)), fun x hx ho => ?_⟩
    rcases List.mem_append.1 hx with h | h
    · exact i1.2 x h ho
    · exact (List.mem_append.1 h).elim (none x · ho) (i3.2 x · ho)

/-! ## Telling the places apart -/

/-- 意味: スクリプトの部分のそれぞれに、それがどこにあるかを書き添えたもの。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Flow.numbered : Flow α → Flow (List Nat × α)
  | .done => .done
  | .stmt a r => .stmt ([0], a) (r.numbered.map fun x => (1 :: x.1, x.2))
  | .raise a r => .raise ([0], a) (r.numbered.map fun x => (1 :: x.1, x.2))
  | .ifs c y n yes no r => .ifs ([0], c) ([1], y) ([2], n) (yes.numbered.map fun x => (3 :: x.1, x.2)) (no.numbered.map fun x => (4 :: x.1, x.2)) (r.numbered.map fun x => (5 :: x.1, x.2))
  | .guarded b h hd r => .guarded (b.numbered.map fun x => (0 :: x.1, x.2)) ([1], h) (hd.numbered.map fun x => (2 :: x.1, x.2)) (r.numbered.map fun x => (3 :: x.1, x.2))

theorem numbered_map (f : α → β) : ∀ p : Flow α, p.numbered.map (fun x => f x.2) = p.map f
  | .done => rfl
  | .stmt _ r | .raise _ r => by simp only [Flow.numbered, Control.Flow.map, map_map]; exact congrArg _ (numbered_map f r)
  | .ifs _ _ _ yes no r => by
    simp only [Flow.numbered, Control.Flow.map, map_map]
    exact congr (congr (congrArg _ (numbered_map f yes)) (numbered_map f no)) (numbered_map f r)
  | .guarded b _ hd r => by
    simp only [Flow.numbered, Control.Flow.map, map_map]
    have h1 := numbered_map f b; have h2 := numbered_map f hd; have h3 := numbered_map f r
    simp only [Function.comp_def] at h1 h2 h3 ⊢
    rw [h1, h2, h3]

theorem numbered_nodup : ∀ p : Flow α, p.numbered.places.Nodup
  | .done | .raise .. => .nil
  | .stmt _ r => by
    simp only [Flow.numbered, Flow.places, places_map]
    exact List.nodup_cons.2 ⟨by simp, under 1 (numbered_nodup r)⟩
  | .ifs _ _ _ yes no r => by
    simp only [Flow.numbered, Flow.places, places_map]
    refine List.nodup_cons.2 ⟨by simp, List.nodup_append.2 ⟨under 3 (numbered_nodup yes), List.nodup_append.2 ⟨under 4 (numbered_nodup no), under 5 (numbered_nodup r), ?_⟩, ?_⟩⟩
    · intro a h b h'; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h'; simp
    · intro a h b h'; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      rcases List.mem_append.1 h' with h' | h' <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 h' <;> simp
  | .guarded b _ hd r => by
    simp only [Flow.numbered, Flow.places, places_map]
    refine List.nodup_append.2 ⟨under 0 (numbered_nodup b), List.nodup_append.2 ⟨under 2 (numbered_nodup hd), under 3 (numbered_nodup r), ?_⟩, ?_⟩
    · intro a h b h'; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h'; simp
    · intro a h b h'; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      rcases List.mem_append.1 h' with h' | h' <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 h' <;> simp
where under (k : Nat) {l : List (List Nat × α)} (h : l.Nodup) : (l.map fun x => (k :: x.1, x.2)).Nodup :=
  List.Pairwise.map _ (fun a b hab e => hab (by simp only [Prod.mk.injEq, List.cons.injEq, true_and] at e; exact Prod.ext e.1 e.2)) h

theorem ends_map {σ : Type} (W : Control.World β σ) (f : α → β) : ∀ p : Flow α, (p.map f).Ends W = p.Ends ⟨fun a => W.step (f a), fun c => W.test (f c)⟩
  | .done => rfl
  | .raise .. => rfl
  | .stmt _ r => by funext s; simp only [Control.Flow.map, Flow.Ends, ends_map W f r]
  | .ifs _ _ _ yes no r => by funext s; simp only [Control.Flow.map, Flow.Ends, ends_map W f yes, ends_map W f no, ends_map W f r]; rfl
  | .guarded b _ hd r => by funext s; simp only [Control.Flow.map, Flow.Ends, ends_map W f b, ends_map W f hd, ends_map W f r]

/-! ## Marks -/

/-- 意味: 番号 `i` を表す印。関数の意味の代わりに置く。 -/
def mark (i : Nat) : Meaning where
  scalar _ ps _ _ _ := ps = [(i : Int)]
  form _ _ _ _ := False
  cast _ _ _ _ _ := False
  agg _ _ _ _ := False
  win _ _ _ _ := False
  pos _ _ _ _ _ := False
  tvf _ _ _ _ _ := False
  apart _ := False

theorem mark_inj {i j : Nat} (h : mark i = mark j) : i = j := by
  have h1 : (mark j).scalar ⟨"", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩ [(i : Int)] default [] (.ok none) := h ▸ (rfl : [(i : Int)] = [(i : Int)])
  have h1 : [(i : Int)] = [(j : Int)] := h1
  exact Int.ofNat.inj (List.cons.inj h1).1

/-- 意味: 番号が 1 からの、`n` 個の印。0 は、読まない部分の印である。 -/
def marks (n : Nat) : List Meaning := (List.range n).map fun i => mark (i + 1)

/-- 意味: `i` 番目（先頭が 0）の文の印を、`μ i` に変えること。印でないものと、読まない部分の印は、そのままにする。 -/
noncomputable def unmark (μ : Nat → Meaning) (N : Meaning) : Meaning := by
  classical exact if h : ∃ i, N = mark (i + 1) then μ h.choose else N

theorem unmark_mark (μ : Nat → Meaning) (i : Nat) : unmark μ (mark (i + 1)) = μ i := by
  have h : ∃ j, mark (i + 1) = mark (j + 1) := ⟨i, rfl⟩
  unfold unmark
  rw [dite_eq_left h]
  exact congrArg μ (Nat.succ.inj (mark_inj h.choose_spec)).symm

theorem unmark_none (μ : Nat → Meaning) : unmark μ (mark 0) = mark 0 := by
  unfold unmark
  rw [dite_eq_right (fun ⟨i, h⟩ => by cases mark_inj h)]

theorem marks_moved (μ : Nat → Meaning) (n : Nat) : (marks n).map (unmark μ) = (List.range n).map μ := by
  unfold marks
  rw [List.map_map]
  exact List.map_congr_left fun i _ => unmark_mark μ i

/-! ## One time and one meaning for every statement of the list -/

/-- The statements that have no place in the script get the time of the statement before them. -/
theorem fill {Can : Nat → Nat → Meaning → Prop} (hC : ∀ i k, ∃ M, Can i k M) {κ : Nat → Nat × Meaning} : ∀ {ls is : List Nat}, ls.Sublist is → is.Nodup → (∀ i ∈ ls, Can i (κ i).1 (κ i).2) →
    ∀ {n : Nat}, (n :: ls.map fun i => (κ i).1).Pairwise (· ≤ ·) → ∃ κ' : Nat → Nat × Meaning, (∀ i, Can i (κ' i).1 (κ' i).2) ∧ (n :: is.map fun i => (κ' i).1).Pairwise (· ≤ ·) ∧ (∀ i ∈ ls, κ' i = κ i) ∧
      ∀ B, n ≤ B → (∀ i ∈ ls, (κ i).1 ≤ B) → ∀ i ∈ is, (κ' i).1 ≤ B := by
  have put : ∀ {n : Nat} {x : Nat × Meaning} {i : Nat} {is : List Nat} {κ' : Nat → Nat × Meaning}, i ∉ is → n ≤ x.1 → (x.1 :: is.map fun j => (κ' j).1).Pairwise (· ≤ ·) →
      (n :: (i :: is).map fun j => (if j = i then x else κ' j).1).Pairwise (· ≤ ·) := fun {n x i is κ'} hi hx h => by
    have e : (is.map fun j => (if j = i then x else κ' j).1) = is.map fun j => (κ' j).1 :=
      List.map_congr_left fun j hj => by
        have : j ≠ i := fun e => hi (e ▸ hj)
        simp only [this, ite_false]
    rw [List.map_cons, e, ite_eq_left rfl]
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact Nat.le_trans hx ((List.pairwise_cons.1 h).1 y hy)
  intro ls is h
  induction h with
  | slnil =>
    intro _ _ n _
    exact ⟨fun i => (n, (hC i n).choose), fun i => (hC i n).choose_spec, List.pairwise_singleton .., nofun, nofun⟩
  | @cons ls is i h ih =>
    intro hd hc n hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    obtain ⟨κ', h3, h4, h5, h8⟩ := ih h2 hc hn
    refine ⟨fun j => if j = i then (n, (hC i n).choose) else κ' j, fun j => ?_, put h1 (Nat.le_refl _) h4, fun j hj => ?_, fun B hB hb j hj => ?_⟩
    · dsimp only
      split
      · rename_i e; rw [e]; exact (hC i n).choose_spec
      · exact h3 j
    · dsimp only
      rw [ite_eq_right fun e : j = i => h1 (e ▸ h.subset hj)]; exact h5 j hj
    · dsimp only
      split
      · exact hB
      · rename_i e; exact h8 B hB hb j ((List.mem_cons.1 hj).resolve_left e)
  | @cons_cons ls is i h ih =>
    intro hd hc n hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    rw [List.map_cons] at hn
    obtain ⟨h6, h7⟩ := List.pairwise_cons.1 hn
    obtain ⟨κ', h3, h4, h5, h8⟩ := ih h2 (fun i hi => hc i (List.mem_cons_of_mem _ hi)) h7
    refine ⟨fun j => if j = i then κ i else κ' j, fun j => ?_, put h1 (h6 _ List.mem_cons_self) h4, fun j hj => ?_, fun B _ hb j hj => ?_⟩
    · dsimp only
      split
      · rename_i e; rw [e]; exact hc i List.mem_cons_self
      · exact h3 j
    · dsimp only
      split
      · rename_i e; rw [e]
      · rename_i e; exact h5 j ((List.mem_cons.1 hj).resolve_left e)
    · dsimp only
      split
      · exact hb i List.mem_cons_self
      · rename_i e; exact h8 B (hb i List.mem_cons_self) (fun k hk => hb k (List.mem_cons_of_mem _ hk)) j ((List.mem_cons.1 hj).resolve_left e)

/-! ## The script that was read, under one choice -/

variable {g : Nat → String → List Value → Prop} {G : Meaning → String → List Value → Prop}

/-- 意味: 場所 `a` に選べる意味。読んだ文の場所では、その番号の文に選べるもので、読まない場所では、読まない部分の印だけである。どの場所のものも、どれかの番号の文に選べる。 -/
def Placed (Can : Nat → Nat → Meaning → Prop) (a : List Nat × Reading α) (k : Nat) (M : Meaning) : Prop :=
  if a.2.on then (∃ i, Can i k M) ∧ ∀ i, a.2.meaning = mark (i + 1) → Can i k M else M = mark 0

theorem placed_some {Can : Nat → Nat → Meaning → Prop} (hC : ∀ i k, ∃ M, Can i k M) (a : List Nat × Reading α) (k : Nat) : ∃ M, Placed Can a k M := by
  unfold Placed
  split
  · by_cases h : ∃ i, a.2.meaning = mark (i + 1)
    · obtain ⟨i, h⟩ := h
      obtain ⟨M, hM⟩ := hC i k
      exact ⟨M, ⟨i, hM⟩, fun j hj => Nat.succ.inj (mark_inj (h.symm.trans hj)) ▸ hM⟩
    · obtain ⟨M, hM⟩ := hC 0 k; exact ⟨M, ⟨0, hM⟩, fun i hi => absurd ⟨i, hi⟩ h⟩
  · exact ⟨_, rfl⟩

/-- 意味: 場所を書き添えた、読んだ部分の読み方。 -/
def places (α : Type) : Parts (List Nat × Reading α) := ⟨fun a => a.2.on = true, (·.2.meaning), (·.2.vars), (·.2.stmt), (·.2.cond)⟩

theorem placed_drops {Can : Nat → Nat → Meaning → Prop} (hG : ∀ i k M, Can i k M → ∀ n r, g k n r → G M n r) : Drops (Placed Can) (places α) g G := fun a k M h hr n r hn => by
  unfold Placed at h
  rw [ite_eq_left (show a.2.on = true from hr)] at h
  obtain ⟨⟨i, hi⟩, _⟩ := h
  exact hG i k M hi n r hn

theorem ends_same {σ : Type} {W W' : Control.World α σ} : ∀ (f : Flow α), (∀ a ∈ f.places, W.step a = W'.step a ∧ W.test a = W'.test a) → f.Ends W = f.Ends W'
  | .done, _ | .raise .., _ => rfl
  | .stmt a r, h => by
    funext s
    simp only [Flow.Ends, (h a List.mem_cons_self).1, ends_same r fun a h' => h a (List.mem_cons_of_mem _ h')]
  | .ifs c _ _ yes no r, h => by
    funext s
    have e := (h c List.mem_cons_self).2
    have h1 := ends_same yes fun a h' => h a (by simp [Flow.places, h'])
    have h2 := ends_same no fun a h' => h a (by simp [Flow.places, h'])
    have h3 := ends_same r fun a h' => h a (by simp [Flow.places, h'])
    simp only [Flow.Ends, h1, h2, h3]
    have : ∀ y n, Control.choice W c y n s = Control.choice W' c y n s := fun y n => by unfold Control.choice; rw [e]
    simp only [this]
  | .guarded b _ g r, h => by
    funext s
    have h1 := ends_same b fun a h' => h a (by simp [Flow.places, h'])
    have h2 := ends_same g fun a h' => h a (by simp [Flow.places, h'])
    have h3 := ends_same r fun a h' => h a (by simp [Flow.places, h'])
    simp only [Flow.Ends, h1, h2, h3]

theorem map_same : ∀ p : Flow α, p.map (fun a => a) = p
  | .done => rfl
  | .stmt _ r | .raise _ r => by simp only [Control.Flow.map, map_same r]
  | .ifs _ _ _ yes no r => by simp only [Control.Flow.map, map_same yes, map_same no, map_same r]
  | .guarded b _ hd r => by simp only [Control.Flow.map, map_same b, map_same hd, map_same r]

theorem nodup_same {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => nomatch h
  | x :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h1
    · exact nodup_same h2 ha' hb' e

/-- 意味: `n` 個の文に、1 つずつ選んだ時刻と意味で、時刻が `s` から、文の順に後戻りしないもの。 -/
structure Timed (Can : Nat → Nat → Meaning → Prop) (s n : Nat) (κ : Nat → Nat × Meaning) : Prop where
  can : ∀ i, Can i (κ i).1 (κ i).2
  ordered : (s :: (List.range n).map fun i => (κ i).1).Pairwise (· ≤ ·)

/-- **One choice for the places is one choice for the statements of the list.**

題名: 読んだスクリプトの場所ごとに選んだ時刻と意味は、読んだ文の並びの 1 つ 1 つに選んだ時刻と意味であり、その時刻は、並びの順に後戻りしない

変数:
* `Can` — 文の番号と時刻ごとの、選べる意味
* `p` — もとのスクリプト
* `gs` — 要素ごとに読んだ文
* `r` — 印を付けて読んだスクリプト
* `τ` — 場所ごとの時刻
* `μ` — 場所ごとの意味
* `o` — 終わり方 -/
theorem chosen_list {Can : Nat → Nat → Meaning → Prop} (hC : ∀ i k, ∃ M, Can i k M) {p : Flow α} {gs : List (List ReadStmt)} {n : Nat} {r : Flow (Reading α)}
    (hr : p.Reads (mark 0) false (withMeanings (marks n) gs) r) {t : Nat} {τ : List Nat × Reading α → Nat} {μ : List Nat × Reading α → Meaning} (h : Chosen (Placed Can) t r.numbered.places τ μ)
    {E : String → Option Bool} {S : Meaning → Tables} {s : State} {o : Out State} (hs : r.numbered.Ends (losing G (Parts.under (places α) μ) E S) s o) :
    ∃ κ, Timed Can t n κ ∧ ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map fun i => (κ i).2) gs) r' ∧ r'.Ends (losing G (readings α) E S) s o ∧
      ∀ B, t ≤ B → (∀ a ∈ r.numbered.places, τ a ≤ B) → ∀ i < n, (κ i).1 ≤ B := by
  classical
  obtain ⟨h1, h2⟩ := Reads.places hr
  have h1 := h1.trans (withMeanings_sublist gs (marks n))
  obtain ⟨ls, h3, h4⟩ := List.sublist_map_iff.1 h1
  have e0 : r.numbered.places.map (·.2) = r.places := by
    rw [← places_map]; exact congrArg _ ((numbered_map (fun a => a) r).trans (map_same r))
  let B := r.numbered.places.filter (·.2.on)
  have e1 : B.map (·.2.meaning) = ls.map fun i => mark (i + 1) := by
    rw [← h4, ← e0, marksOf, List.filter_map, List.map_map]; rfl
  have hd : ls.Nodup := h3.nodup List.nodup_range
  have hi : ∀ a ∈ B, ∃ i, a.2.meaning = mark (i + 1) := fun a ha => by
    have := List.mem_map_of_mem (f := fun a : List Nat × Reading α => a.2.meaning) ha
    rw [e1] at this
    obtain ⟨i, _, h⟩ := List.mem_map.1 this; exact ⟨i, h.symm⟩
  let idx : List Nat × Reading α → Nat := fun a => if h : ∃ i, a.2.meaning = mark (i + 1) then h.choose else 0
  have hx : ∀ a ∈ B, a.2.meaning = mark (idx a + 1) := fun a ha => by
    show _ = mark ((if h : ∃ i, a.2.meaning = mark (i + 1) then h.choose else 0) + 1)
    rw [dite_eq_left (hi a ha)]; exact (hi a ha).choose_spec
  have e2 : B.map idx = ls := by
    refine (List.map_inj_right (f := fun i => mark (i + 1)) fun i j h => Nat.succ.inj (mark_inj h)).1 ?_
    rw [← e1, List.map_map]; exact List.map_congr_left fun a ha => (hx a ha).symm
  let pick : Nat → Nat × Meaning := fun i => if h : ∃ a ∈ B, idx a = i then (τ h.choose, μ h.choose) else (0, mark 0)
  have hp : ∀ a ∈ B, pick (idx a) = (τ a, μ a) := fun a ha => by
    have h : ∃ b ∈ B, idx b = idx a := ⟨a, ha, rfl⟩
    show (if h : ∃ b ∈ B, idx b = idx a then (τ h.choose, μ h.choose) else (0, mark 0)) = _
    rw [dite_eq_left h, nodup_same (e2 ▸ hd) h.choose_spec.1 ha h.choose_spec.2]
  have hc : ∀ i ∈ ls, Can i (pick i).1 (pick i).2 := fun i hi => by
    rw [← e2] at hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    rw [hp a ha]
    have h5 := h.can a
    unfold Placed at h5
    rw [ite_eq_left (List.mem_filter.1 ha).2] at h5
    exact h5.2 _ (hx a ha)
  have ho : (t :: ls.map fun i => (pick i).1).Pairwise (· ≤ ·) := by
    rw [← e2, List.map_map, List.map_congr_left (g := τ) fun a ha => by show (pick (idx a)).1 = _; rw [hp a ha]]
    exact h.ordered.sublist (.cons_cons _ (List.filter_sublist.map _))
  obtain ⟨κ, h5, h6, h7, h9⟩ := fill hC h3 List.nodup_range hc ho
  refine ⟨κ, ⟨h5, h6⟩, r.map (Reading.move (unmark fun i => (κ i).2)), ?_, ?_, fun B hB hb i hi => h9 B hB (fun j hj => ?_) i (List.mem_range.2 hi)⟩
  · have := Reads.moved (unmark fun i => (κ i).2) hr
    rwa [← withMeanings_moved, marks_moved, unmark_none] at this
  · rw [← numbered_map, ends_map]
    refine (congrFun (congrFun (ends_same r.numbered fun a ha => ?_) s) o).mp hs
    have e : (a.2.move (unmark fun i => (κ i).2)).meaning = μ a := by
      show unmark (fun i => (κ i).2) a.2.meaning = _
      cases hon : a.2.on with
      | true =>
        have ha : a ∈ B := List.mem_filter.2 ⟨ha, hon⟩
        rw [hx a ha, unmark_mark, h7 _ (e2 ▸ List.mem_map_of_mem ha), hp a ha]
      | false =>
        have h8 := h.can a
        unfold Placed at h8
        rw [hon] at h8
        rw [h2 a.2 (e0 ▸ List.mem_map_of_mem ha) hon, unmark_none]; exact h8.symm
    have e3 : ∀ M, (a.2.move (unmark fun i => (κ i).2)).meaning = M → (losing G (Parts.under (places α) fun _ => M) E S).step a = (losing G (readings α) E S).step (a.2.move (unmark fun i => (κ i).2)) ∧
        (losing G (Parts.under (places α) fun _ => M) E S).test a = (losing G (readings α) E S).test (a.2.move (unmark fun i => (κ i).2)) := fun M h => by subst h; exact ⟨rfl, rfl⟩
    exact e3 _ e
  · rw [← e2] at hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    rw [hp a ha]; exact hb a (List.mem_filter.1 ha).1

/-! ## One job -/

/-- **A job that fails, or does not end.** `job_permits` is about the ways to end; a script that is still going at the depth `deep` is met by a failure too.

題名: 読んだ文から作ったスクリプトが、書かれたスクリプトと 1 つずつ対応するなら、書かれたスクリプトの、失敗で終わる実行と、定まった深さまで追っても終わらない実行のどれにも、読んだ文ごとに 1 つずつの、並びの順に後戻りしない時刻と、
その時刻に選べる意味があって、その意味の下で、読んだスクリプトが失敗しうる

変数:
* `W` — スクリプトの周り
* `Can` — 文の番号と時刻ごとの、選べる意味
* `rd` — 読んでよい名前
* `wr` — 書いてよい名前
* `p` — ジョブの文字列から作ったスクリプト
* `gs` — 要素ごとに読んだ文
* `r` — 印を付けて読んだスクリプト
* `code` — 書かれたスクリプト
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `m` — 始まりの状態
* `s` — 読んだものの始まりの状態と時刻
* `k` — 追う深さ
* `o` — 終わり方 -/
theorem job_halts {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Can : Nat → Nat → Meaning → Prop} (hG : ∀ i k M, Can i k M → ∀ n r, W.Off P k n r → G M n r) (hC : ∀ i k, ∃ M, Can i k M) (hS : W.Still rd wr S)
    (hP : ∀ M n r, P n = true → ¬ S M n r) {p : Flow α} {gs : List (List ReadStmt)} {n : Nat} {r : Flow (Reading α)} (hr : p.Reads (mark 0) false (withMeanings (marks n) gs) r)
    {code : Code} {Γ Γ' : Scene} (h : Matched W S P rd wr (Placed Can) (places α) Γ code.trail r.numbered Γ') {m : Memory} {s : State × Nat} (h0 : Level W S P wr Γ m s) (k : Nat) :
    ∀ o, code.Run W k m o → o.halts (deep r.numbered m ≤ k) → (∀ t, o ≠ .returned t) → ∃ κ, Timed Can s.2 n κ ∧ ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map fun i => (κ i).2) gs) r' ∧
        ∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.fail u) := by
  intro o ho hh hn
  replace ho : code.trail.Run W k m o := (run_trail ho).resolve_right fun ⟨t, e, _⟩ => hn t e
  obtain ⟨_, h4⟩ := straight_choice (straight_sim (placed_some hC) hS hP h) (placed_drops hG) (placed_some hC) (numbered_nodup r) (n := k) h0
  obtain ⟨τ, μ, h5, u, h6⟩ := h4 o ho hh
  obtain ⟨κ, h7, r', h8, h9, _⟩ := chosen_list hC hr h5 h6
  exact ⟨κ, h7, r', h8, u, h9⟩

/-- **From a written script to the statements that were read for it.** `Matched` compares the written script with the script made of the statements that were read; the marks only say which of them stands where.

題名: 読んだ文から作ったスクリプトが、書かれたスクリプトと 1 つずつ対応するなら、書かれたスクリプトのどの実行にも、読んだ文ごとに 1 つずつの、並びの順に後戻りしない時刻と、その時刻に選べる意味があって、
その意味の下で、読んだスクリプトも、同じテーブルで終わりうるか、失敗しうる。書かれたスクリプトが失敗するとき、読んだスクリプトも失敗しうる

変数:
* `W` — スクリプトの周り
* `Can` — 文の番号と時刻ごとの、選べる意味
* `rd` — 読んでよい名前
* `wr` — 書いてよい名前
* `p` — ジョブの文字列から作ったスクリプト
* `gs` — 要素ごとに読んだ文
* `r` — 印を付けて読んだスクリプト
* `code` — 書かれたスクリプト
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `m` — 始まりの状態
* `s` — 読んだものの始まりの状態と時刻
* `k` — 追う深さ -/
theorem job_permits {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Can : Nat → Nat → Meaning → Prop} (hG : ∀ i k M, Can i k M → ∀ n r, W.Off P k n r → G M n r) (hC : ∀ i k, ∃ M, Can i k M) (hS : W.Still rd wr S)
    (hP : ∀ M n r, P n = true → ¬ S M n r) {p : Flow α} {gs : List (List ReadStmt)} {n : Nat} {r : Flow (Reading α)} (hr : p.Reads (mark 0) false (withMeanings (marks n) gs) r)
    {code : Code} {Γ Γ' : Scene} (h : Matched W S P rd wr (Placed Can) (places α) Γ code.trail r.numbered Γ') {m : Memory} {s : State × Nat} (h0 : Level W S P wr Γ m s) (k : Nat) :
    (∀ t, code.Succeeds W k m t → ∃ κ, Timed Can s.2 n κ ∧ ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map fun i => (κ i).2) gs) r' ∧
        ((∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.on u) ∧ ∃ j, Level W S P wr Γ' t (u, j) ∧ s.2 ≤ j ∧ ∀ i < n, (κ i).1 ≤ j) ∨ ∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.fail u))) ∧
      ∀ t, code.Run W k m (.failed t) → ∃ κ, Timed Can s.2 n κ ∧ ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map fun i => (κ i).2) gs) r' ∧
        ∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.fail u) := by
  obtain ⟨h3, h4⟩ := straight_choice (straight_sim (placed_some hC) hS hP h) (placed_drops hG) (placed_some hC) (numbered_nodup r) (n := k) h0
  have last : ∀ o, code.trail.Run W k m o → o.halts (deep r.numbered m ≤ k) → ∃ κ, Timed Can s.2 n κ ∧ ∃ r', p.Reads (mark 0) false (withMeanings ((List.range n).map fun i => (κ i).2) gs) r' ∧
      ∃ u, r'.Ends (losing G (readings α) W.there S) s.1 (.fail u) := fun o ho hh => by
    obtain ⟨τ, μ, h5, u, h6⟩ := h4 o ho hh
    obtain ⟨κ, h7, r', h8, h9, _⟩ := chosen_list hC hr h5 h6
    exact ⟨κ, h7, r', h8, u, h9⟩
  refine ⟨fun t ht => ?_, fun t ht => last _ (failed_trail ht) trivial⟩
  rcases succeeds_trail ht with ht | ⟨o, ho, hh⟩
  · obtain ⟨τ, μ, h5, h6⟩ := h3 t ht
    rcases h6 with ⟨u, h6, h10, h11, h12⟩ | ⟨u, h6⟩ <;> obtain ⟨κ, h7, r', h8, h9, h13⟩ := chosen_list hC hr h5 h6
    · exact ⟨κ, h7, r', h8, .inl ⟨u.1, h9, u.2, h10, h11, h13 _ h11 h12⟩⟩
    · exact ⟨κ, h7, r', h8, .inr ⟨u, h9⟩⟩
  · obtain ⟨κ, h7, r', h8, h9⟩ := last o ho (hh.mono False.elim)
    exact ⟨κ, h7, r', h8, .inr h9⟩

end Flowtract.GoogleSql.Tree.Reference
