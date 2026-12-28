import Flowtract.GoogleSql.Core.NameTree
import Flowtract.GoogleSql.Core.PathTypes

/-!
# Flowtract.GoogleSql.Core.PathCheck — checking the form of a pipeline, at a cost in proportion to its size

A certificate asks the kernel for `Stages.WellTyped`. `Stages.wellTypedIn` answers it with the names in a `NameTree`: every name is
looked up once per use. `Stages.wellTypedIn_iff` says that the answer is that of the definition. Where a table takes the name of an earlier one, or
a view reads the working table of a recursion from outside, the plain form goes on, as in `Stages.typedBy`.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 前に作られたもの。テーブルなら `stored` は真、ビューなら偽。どちらも、列の型を持つ。 -/
structure Known where
  stored : Bool
  cols : List SqlType

/-- 意味: 木に在るものを、ビューも含めて、列の型を持つ表として読む宣言。 -/
def Decls.known (D : Decls) (T : NameTree Known) : Decls := { D with tables := fun n => (T.find n).map (·.cols) }

/-- 意味: 木 `T` が、宣言 `D` のテーブルと、ビューの列 `cs` を述べていること。 -/
structure Knows (T : NameTree Known) (D : Decls) (cs : ViewCols) : Prop where
  all : ∀ n, (T.find n).map (·.cols) = (cs.lookup n).or (D.tables n)
  tables : ∀ n, (T.find n).isNone = true → D.tables n = none

variable {T : NameTree Known} {D : Decls} {vs : Views} {cs : ViewCols}

theorem Knows.over (h : Knows T D cs) : D.known T = D.over cs := by
  unfold Decls.known Decls.over; congr 1; exact funext h.all

theorem Knows.none (h : Knows T D cs) {n : String} (hn : (T.find n).isNone = true) : cs.lookup n = none ∧ D.tables n = none := by
  have := h.all n
  rw [Option.isNone_iff_eq_none.1 hn] at this
  exact Option.or_eq_none_iff.1 this.symm

theorem Knows.set (h : Knows T D cs) {n : String} (hn : (T.find n).isNone = true) (ts : List SqlType) :
    Knows (T.insert n ⟨true, ts⟩) (D.set n ts) cs where
  all m := by
    rw [NameTree.find_insert]
    by_cases e : m = n
    · subst e; simp [Decls.set, (h.none hn).1]
    · simp [Decls.set, e, h.all]
  tables m hm := by
    rw [NameTree.find_insert] at hm
    by_cases e : m = n
    · simp [e] at hm
    · simpa [Decls.set, e] using h.tables m (by simpa [e] using hm)

theorem Knows.view (h : Knows T D cs) (n : String) (ts : List SqlType) :
    Knows (T.insert n ⟨false, ts⟩) D ((n, ts) :: cs) where
  all m := by
    rw [NameTree.find_insert, List.lookup_cons]
    by_cases e : m = n
    · simp [e]
    · simp [e, h.all, show (m == n) = false by simpa using e]
  tables m hm := by
    rw [NameTree.find_insert] at hm
    by_cases e : m = n
    · simp [e] at hm
    · exact h.tables m (by simpa [e] using hm)

/-- A table that is only read leaves nothing for the nodes after it. -/
theorem Knows.left (h : Knows T D cs) {n : String} (hn : (T.find n).isNone = true) (d : Delivery) :
    Knows (if d.asRead then T else T.insert n ⟨true, d.types⟩) (D.left n d) cs := by
  obtain ⟨ts, _ | _, g⟩ := d
  · exact h.set hn ts
  · have e : (D.left n ⟨ts, true, g⟩).tables = D.tables := by
      funext m; rw [Decls.left_tables]; by_cases e : m = n
      · simp [e, (h.none hn).2]
      · simp [e]
    exact ⟨fun m => by rw [e]; exact h.all m, fun m hm => by rw [e]; exact h.tables m hm⟩

namespace Closure

/-- 意味: `Closure.typed` と同じ判定。`T` は、入力と前のノードの、名前と列の型。 -/
def typedIn (D : Decls) (vs : Views) (T : NameTree Known) : Closure → Bool
  | [] => true
  | (n, .view q cols) :: rest => decide (q.type? (D.known T) [] = some cols) &&
      if q.readsWork then typed D ((n, vs.plan q) :: vs) rest
      else typedIn D ((n, vs.plan q) :: vs) (T.insert n ⟨false, cols⟩) rest
  | (n, .result q cols) :: rest => decide (q.type? (D.known T) [] = some cols.types) && cols.typed D &&
      if (T.find n).isNone then typedIn (D.left n cols) vs (if cols.asRead then T else T.insert n ⟨true, cols.types⟩) rest
      else typed (D.left n cols) vs rest

theorem typedIn_eq : ∀ (nodes : Closure) {D : Decls} {vs : Views} {cs : ViewCols} {T : NameTree Known}, vs.Typed D cs → Knows T D cs →
    typedIn D vs T nodes = typed D vs nodes
  | [], _, _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed, Rel.type_plan h, k.over]
    by_cases ht : q.type? (D.over cs) [] = some cols
    · split
      · rfl
      · rename_i hw
        rw [typedIn_eq rest (h.cons (Bool.eq_false_iff.2 hw) ((Rel.type_plan h q []).trans ht)) (k.view n cols)]
    · simp only [ht, decide_false, Bool.false_and]
  | (n, .result q cols) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed, Rel.type_plan h, k.over]
    split
    · rename_i hn; rw [typedIn_eq rest (h.within (Decls.within_left (k.none hn).2)) (k.left hn cols)]
    · rfl

end Closure

/-- 意味: 組 `o` が、文の並びが作る表の名前と列の型として在ること。名前を先に比べる。 -/
def Segment.makes (s : Segment) (o : String × List SqlType) : Bool :=
  s.any fun x => @decide (x.1 = o.1) (nameEq x.1 o.1) && decide (x.2.cols = o.2)

theorem Segment.makes_eq (s : Segment) (o : String × List SqlType) : s.makes o = decide (o ∈ s.map fun x => (x.1, x.2.cols)) := by
  rw [Bool.eq_iff_iff]
  simp only [Segment.makes, List.any_eq_true, decide_nameEq, Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
  exact exists_congr fun x => and_congr Iff.rfl ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- 意味: `Segment.ok` と同じ判定。名前が互いに異なるかは、木で確かめる。 -/
def Segment.okIn (D : Decls) (vs : Views) (T : NameTree Known) (outs : List (String × List SqlType)) (s : Segment) : Bool :=
  Closure.typedIn D vs T s.closure && NameTree.leaf.fresh () (s.map (·.1)) && outs.all s.makes

theorem Segment.okIn_eq (h : vs.Typed D cs) (k : Knows T D cs) (outs : List (String × List SqlType)) (s : Segment) :
    s.okIn D vs T outs = s.ok D vs outs := by
  unfold Segment.okIn Segment.ok
  rw [Closure.typedIn_eq _ h k, funext s.makes_eq]
  congr 2
  rw [Bool.eq_iff_iff, NameTree.fresh_iff, decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- 意味: 表をすべて加えた木。加える名前のどれかが既に在れば「なし」。 -/
def NameTree.sets (T : NameTree Known) : List (String × List SqlType) → Option (NameTree Known)
  | [] => some T
  | o :: rest => bif (T.find o.1).isNone then (T.insert o.1 ⟨true, o.2⟩).sets rest else none

theorem Knows.sets : ∀ {outs : List (String × List SqlType)} {T T' : NameTree Known} {D : Decls}, Knows T D cs → T.sets outs = some T' →
    Knows T' (D.sets outs) cs ∧ D.Within (D.sets outs)
  | [], _, _, _, k, h => by cases h; exact ⟨k, ⟨fun _ _ h => h, fun _ _ h => h⟩⟩
  | o :: rest, T, T', D, k, h => by
    simp only [NameTree.sets, cond_eq_ite] at h
    split at h
    · rename_i hn
      obtain ⟨h1, h2⟩ := (k.set hn o.2).sets h
      have h3 : D.Within (D.set o.1 o.2) := Decls.within_set (k.none hn).2
      exact ⟨h1, ⟨fun n ts e => h2.tables n ts (h3.tables n ts e), fun f c e => h2.contracts f c (h3.contracts f c e)⟩⟩
    · cases h

namespace Stages

/-- 意味: `Stages.typed` と同じ判定。`T` は、入力と前のノードの、名前と列の型。 -/
def typedIn (D : Decls) (vs : Views) (T : NameTree Known) : Stages → Bool
  | [] => true
  | (n, .view q cols) :: rest | (n, .cached q cols) :: rest => decide (q.type? (D.known T) [] = some cols) &&
      if q.readsWork then typed D ((n, vs.plan q) :: vs) rest
      else typedIn D ((n, vs.plan q) :: vs) (T.insert n ⟨false, cols⟩) rest
  | (n, .result q cols) :: rest => decide (q.type? (D.known T) [] = some cols.types) && cols.typed D &&
      if (T.find n).isNone then typedIn (D.left n cols) vs (if cols.asRead then T else T.insert n ⟨true, cols.types⟩) rest
      else typed (D.left n cols) vs rest
  | (_, .script s outs) :: rest => s.okIn D vs T (outs.map Output.told) &&
      match T.sets (outs.map Output.told) with
      | some T' => typedIn (D.sets (outs.map Output.told)) vs T' rest
      | none => typed (D.sets (outs.map Output.told)) vs rest
  | (n, .kept u) :: rest =>
    u.create.okIn D vs T [(after n, u.cols)] &&
      (if (T.find n).isNone then u.update.okIn (D.set n u.cols) vs (T.insert n ⟨true, u.cols⟩) [(after n, u.cols)]
          && (u.rebuild.all fun s => s.okIn (D.set n u.cols) vs (T.insert n ⟨true, u.cols⟩) [(after n, u.cols)])
        else u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) &&
      (u.refresh.all fun s => s.okIn D vs T [(after n, u.cols)]) &&
      if (T.find (after n)).isNone then typedIn (D.set (after n) u.cols) vs (T.insert (after n) ⟨true, u.cols⟩) rest
      else typed (D.set (after n) u.cols) vs rest

/-- 題名: 名前を木から引く型の判定は、名前を一覧から探す判定と同じである -/
theorem typedIn_eq : ∀ (es : Stages) {D : Decls} {vs : Views} {cs : ViewCols} {T : NameTree Known}, vs.Typed D cs → Knows T D cs →
    typedIn D vs T es = typed D vs es
  | [], _, _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, vs, cs, T, h, k | (n, .cached q cols) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed, Rel.type_plan h, k.over]
    by_cases ht : q.type? (D.over cs) [] = some cols
    · split
      · rfl
      · rename_i hw
        rw [typedIn_eq rest (h.cons (Bool.eq_false_iff.2 hw) ((Rel.type_plan h q []).trans ht)) (k.view n cols)]
    · simp only [ht, decide_false, Bool.false_and]
  | (n, .result q cols) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed, Rel.type_plan h, k.over]
    split
    · rename_i hn; rw [typedIn_eq rest (h.within (Decls.within_left (k.none hn).2)) (k.left hn cols)]
    · rfl
  | (n, .script s outs) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed, Segment.okIn_eq h k]
    split
    · rename_i T' ht; rw [typedIn_eq rest (h.within (k.sets ht).2) (k.sets ht).1]
    · rfl
  | (n, .kept u) :: rest, D, vs, cs, T, h, k => by
    rw [typedIn, typed]
    have h1 : (if (T.find n).isNone then u.update.okIn (D.set n u.cols) vs (T.insert n ⟨true, u.cols⟩) [(after n, u.cols)]
          && (u.rebuild.all fun s => s.okIn (D.set n u.cols) vs (T.insert n ⟨true, u.cols⟩) [(after n, u.cols)])
        else u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) =
          (u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) := by
      split
      · rename_i hn
        have e := fun s : Segment => Segment.okIn_eq (D := D.set n u.cols) (h.within (Decls.within_set (k.none hn).2)) (k.set hn u.cols) [(after n, u.cols)] s
        rw [e, show (fun s : Segment => s.okIn (D.set n u.cols) vs (T.insert n ⟨true, u.cols⟩) [(after n, u.cols)]) = _ from funext e]
      · rfl
    have h2 : (if (T.find (after n)).isNone then typedIn (D.set (after n) u.cols) vs (T.insert (after n) ⟨true, u.cols⟩) rest
        else typed (D.set (after n) u.cols) vs rest) = typed (D.set (after n) u.cols) vs rest := by
      split
      · rename_i hn; exact typedIn_eq rest (h.within (Decls.within_set (k.none hn).2)) (k.set hn _)
      · rfl
    rw [h1, h2, Segment.okIn_eq h k, show (fun s : Segment => s.okIn D vs T [(after n, u.cols)]) = fun s => s.ok D vs [(after n, u.cols)] from
      funext (Segment.okIn_eq h k _)]

/-- 意味: ノードの名前を、まとまりに分けたもの。1 つのまとまりの中の同じ名前は、1 つの名前である。 -/
def groups : Stages → List (List String)
  | [] => []
  | (n, .result ..) :: rest | (n, .view ..) :: rest => [n] :: groups rest
  | (n, .cached ..) :: rest => [refreshOf n] :: [n] :: groups rest
  | (_, .script s _) :: rest => s.map (·.1) :: groups rest
  | (n, .kept u) :: rest => [n] :: u.every.map (·.1) :: groups rest

theorem names_groups : ∀ es : Stages, es.names = es.groups.flatMap List.eraseDups
  | [] => rfl
  | (n, .result ..) :: rest | (n, .view ..) :: rest | (n, .cached ..) :: rest | (n, .script ..) :: rest | (n, .kept _) :: rest => by
    rw [show names (_ :: rest) = Stage.names n _ ++ names rest from rfl, names_groups rest]
    simp only [groups, Stage.names, List.flatMap_cons, List.eraseDups_cons, List.filter_nil, List.eraseDups_nil, List.cons_append, List.nil_append]

/-- 意味: `Stages.WellTyped` の判定。`T` は、宣言された入力テーブルの、名前と列の型。 -/
def wellTypedIn (D : Decls) (T : NameTree Known) (es : Stages) : Bool :=
  T.apart ⟨true, []⟩ es.groups && typedIn D [] T es && es.all fun x => x.2.written.all SqlType.exists

/-- 題名: 名前を木から引く判定が真であることは、パイプラインの形が整っていることと同じである

**The check that looks a name up in a tree decides the definition**, for a tree that says what the declarations say.

変数:
* `T` — 名前から、宣言されたテーブルの列の型を引く木 -/
theorem wellTypedIn_iff {es : Stages} (hT : ∀ n, (T.find n).map (·.cols) = D.tables n) : es.wellTypedIn D T = true ↔ WellTyped D es := by
  have k : Knows T D [] := ⟨fun n => by simp [hT], fun n hn => by rw [← hT, Option.isNone_iff_eq_none.1 hn]; rfl⟩
  have e (n : String) : (T.find n).isNone = true ↔ D.tables n = none := by rw [← hT]; simp
  unfold wellTypedIn
  rw [Bool.and_eq_true, Bool.and_eq_true, NameTree.apart_iff, ← names_groups, typedIn_eq es .nil k, List.all_eq_true]
  simp only [e]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩⟩

end Stages

end Flowtract.GoogleSql.Core
