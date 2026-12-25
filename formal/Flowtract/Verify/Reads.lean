import Flowtract.Verify.Cases

/-!
# Flowtract.Verify.Reads — assumptions about an input that several statements of a run read

An input table is outside the pipeline, and somebody may write it at any time. So each statement that reads it may find another content.

* If one statement reads the input `t`, its content is the entry `t` of the input database.
* If several do, every reading has a name of its own, `t@<reader>`, the last one too. A requirement says which reading it is about. The
  plain name is then the name of no reading: nothing is known of the entry `t`, so a requirement that is proved with it holds whichever
  reading is meant (`plain_any`), and a statement added later never changes what a requirement says.

A goal assumes nothing about how the readings are related: a requirement proved without one of the assumptions below holds however the input
changes. An author who needs more states the weakest that suffices, and names the readings it is about:

* `everyRead rs P` — `P` holds of each of the readings `rs`.
* `fixedRows rs f` — the rows with the property `f` are the same in all of them (closed days, finished orders).
* `rowsOnlyAdded rs` — from one to the next, in the order of the list, rows are added and never changed or removed.
* `unchanged t rs` — all have the same rows, and the plain name `t` means these.

Whether they are true of the real table is confirmed outside.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

/-- 意味: 行の並び `new` が、`old` のどの行も失わず、変えずに持ち、ほかにも行を持ってよいこと。同じ行が何行あるかも数える。行の順序は問わない。 -/
def Added (old new : Table) : Prop := ∃ more, new.Perm (old ++ more)

theorem Added.mem {old new : Table} (h : Added old new) {r : Row} (hr : r ∈ old) : r ∈ new := by
  obtain ⟨more, h⟩ := h; exact h.mem_iff.2 (List.mem_append_left _ hr)

theorem Added.trans {a b c : Table} : Added a b → Added b c → Added a c := by
  rintro ⟨x, h⟩ ⟨y, k⟩
  exact ⟨x ++ y, k.trans (by simpa only [List.append_assoc] using h.append_right y)⟩

/-- 意味: 入力の読み取り `rs` のどの内容も `P` を満たす、という前提。

例: `rs` が `raw.orders@mart.sales` と `raw.orders@mart.customers` で、`P` が「注文 ID は重複しない」。 -/
def everyRead (rs : List String) (P : Table → Prop) : AssumptionDef where
  tables := rs
  pred db := ∀ r ∈ rs, ∀ rows, db r = some rows → P rows

/-- 意味: 入力の行のうち、`fixed` が真の行は、読み取り `rs` のどれでも同じである、という前提。ほかの行については、何も述べない。

例: 「受注日が 30 日より前の注文は、もう変わらない」。 -/
def fixedRows (rs : List String) (fixed : Row → Bool) : AssumptionDef where
  tables := rs
  pred db := ∀ r ∈ rs, ∀ s ∈ rs, ∀ a b, db r = some a → db s = some b → (a.filter fixed).Perm (b.filter fixed)

/-- 意味: 読み取り `rs` の、一覧の順で先のものから後のものへは、行が加わることだけがある、という前提。先に読まれた行は、後で消えも変わりもしない。

例: 書き足すだけの、出来事の記録のテーブル。一覧の順序は、実際に読まれる順序として、作成者が述べる。 -/
def rowsOnlyAdded (rs : List String) : AssumptionDef where
  tables := rs
  pred db := rs.Pairwise fun r s => ∀ old new, db r = some old → db s = some new → Added old new

/-- 意味: 入力 `t` の読み取り `rs` は、どれも同じ行の集まりである、という前提。テーブル名だけの名前 `t` は、その内容を指す。

例: 夜間に 1 度だけ書かれ、パイプラインの実行中は書かれないことを、運用で確かめられるテーブル。 -/
def unchanged (t : String) (rs : List String) : AssumptionDef where
  tables := t :: rs
  pred db := ∀ r ∈ rs, ∀ a b, db t = some a → db r = some b → a.Perm b

section
variable {_ : RunMoment} {t : String} {rs : List String} {db : Database}

/-- An assumption that speaks about the declared tables says the same of the whole input. -/
theorem declared_holds {ts : List String} {Q : Database → Prop} (h : ∀ db', (∀ n ∈ ts, db' n = db n) → (Q db' ↔ Q db)) (there : ∀ n ∈ ts, (db n).isSome) :
    (AssumptionDef.mk ts Q).holds db ↔ Q db := by
  have e := h (restrictTo db ts) fun n hn => by simp only [restrictTo, hn, ↓reduceIte]
  exact ⟨fun k => e.1 (k there), fun k _ => e.2 k⟩

theorem everyRead_holds {P : Table → Prop} (there : ∀ r ∈ rs, (db r).isSome) :
    (everyRead rs P).holds db ↔ ∀ r ∈ rs, ∀ rows, db r = some rows → P rows :=
  declared_holds (fun _ h => forall_congr' fun r => forall_congr' fun hr => by rw [h r hr]) there

theorem fixedRows_holds {f : Row → Bool} (there : ∀ r ∈ rs, (db r).isSome) : (fixedRows rs f).holds db ↔
    ∀ r ∈ rs, ∀ s ∈ rs, ∀ a b, db r = some a → db s = some b → (a.filter f).Perm (b.filter f) :=
  declared_holds (fun _ h => forall_congr' fun r => forall_congr' fun hr => forall_congr' fun s => forall_congr' fun hs => by rw [h r hr, h s hs]) there

theorem rowsOnlyAdded_holds (there : ∀ r ∈ rs, (db r).isSome) : (rowsOnlyAdded rs).holds db ↔
    rs.Pairwise fun r s => ∀ old new, db r = some old → db s = some new → Added old new :=
  declared_holds (fun _ h => List.Pairwise.iff_of_mem fun hr hs => by rw [h _ hr, h _ hs]) there

theorem unchanged_holds (there : ∀ r ∈ t :: rs, (db r).isSome) : (unchanged t rs).holds db ↔
    ∀ r ∈ rs, ∀ a b, db t = some a → db r = some b → a.Perm b :=
  declared_holds (fun _ h => forall_congr' fun r => forall_congr' fun hr => by
    rw [h t List.mem_cons_self, h r (List.mem_cons_of_mem _ hr)]) there

/-! ## Weaker from stronger

A requirement proved under a weak assumption holds under a strong one, so the weakest that suffices is the one to state. -/

/-- 題名: 入力が変わらないなら、どの 2 つの読み取りの内容も同じである -/
theorem unchanged_same (there : ∀ r ∈ t :: rs, (db r).isSome) (h : (unchanged t rs).holds db) :
    ∀ r ∈ rs, ∀ s ∈ rs, ∀ a b, db r = some a → db s = some b → a.Perm b := by
  intro r hr s hs a b ha hb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (there t List.mem_cons_self)
  have := (unchanged_holds there).1 h
  exact (this r hr c a hc ha).symm.trans (this s hs c b hc hb)

/-- 題名: 入力が変わらないなら、行が加わるだけだと言える -/
theorem unchanged_added (there : ∀ r ∈ t :: rs, (db r).isSome) (h : (unchanged t rs).holds db) : (rowsOnlyAdded rs).holds db :=
  (rowsOnlyAdded_holds fun r hr => there r (List.mem_cons_of_mem _ hr)).2 <| List.pairwise_of_forall_mem_list fun r hr s hs a b ha hb =>
    ⟨[], by simpa using (unchanged_same there h r hr s hs a b ha hb).symm⟩

/-- 題名: 入力が変わらないなら、どの行を選んでも、選んだ行は変わらないと言える -/
theorem unchanged_fixed {f : Row → Bool} (there : ∀ r ∈ t :: rs, (db r).isSome) (h : (unchanged t rs).holds db) : (fixedRows rs f).holds db :=
  (fixedRows_holds fun r hr => there r (List.mem_cons_of_mem _ hr)).2 fun r hr s hs a b ha hb => (unchanged_same there h r hr s hs a b ha hb).filter f

/-! ## The plain name of an input with several readings -/

/-- 意味: データベース `db` の、名前 `t` の内容だけを、名前 `r` の内容に替えたもの。 -/
def meaning (t r : String) (db : Database) : Database := fun n => if n = t then db r else db n

theorem meaning_self {r : String} : meaning t r db t = db r := by simp only [meaning, ↓reduceIte]

theorem meaning_other {r n : String} (h : n ≠ t) : meaning t r db n = db n := by simp only [meaning, h, ↓reduceIte]

/-- 題名: 名前 `t` について何も分からないまま示した文は、`t` がどの読み取りを指すと読んでも成り立つ

**The plain name is no hidden choice.** `Given` is what the premises of a goal say of the readings and of the other tables; it says nothing
of the entry `t`. -/
theorem plain_any {Given Q : Database → Prop} (free : ∀ {db db' : Database}, (∀ n, n ≠ t → db n = db' n) → Given db → Given db')
    (h : ∀ db, Given db → Q db) (r : String) {db : Database} (hg : Given db) : Q (meaning t r db) :=
  h _ (free (fun _ hn => (meaning_other hn).symm) hg)

/-- 題名: 読み取りの内容がどれも同じなら、その 1 つを `t` の内容として、`unchanged` の前提が成り立つ

What has to be confirmed outside is only that the readings agree: the plain name brings no further condition. -/
theorem unchanged_realized (ht : t ∉ rs) {r : String} (hr : r ∈ rs) (there : ∀ s ∈ rs, (db s).isSome)
    (h : ∀ s ∈ rs, ∀ a b, db r = some a → db s = some b → a.Perm b) : (unchanged t rs).holds (meaning t r db) := by
  have ne : ∀ {s}, s ∈ rs → s ≠ t := fun hs e => ht (e ▸ hs)
  refine (unchanged_holds fun s hs => ?_).2 fun s hs a b ha hb => ?_
  · rcases List.mem_cons.1 hs with rfl | hs
    · rw [meaning_self]; exact there r hr
    · rw [meaning_other (ne hs)]; exact there s hs
  · rw [meaning_self] at ha; rw [meaning_other (ne hs)] at hb
    exact h s hs a b ha hb

end

/-! The assumptions can be satisfied by data in which the input really changes, and they differ. -/

example : ∃ db : Database, (@AssumptionDef.holds ⟨.sample⟩ (rowsOnlyAdded ["a@x", "a@y"]) db) ∧
    ¬ @AssumptionDef.holds ⟨.sample⟩ (unchanged "a" ["a@x", "a@y"]) db := by
  letI : RunMoment := ⟨.sample⟩
  have there : ∀ r ∈ ["a", "a@x", "a@y"], ((fun n => if n = "a@y" then some [[none]] else some [] : Database) r).isSome := by decide
  refine ⟨_, (rowsOnlyAdded_holds fun r hr => there r (List.mem_cons_of_mem _ hr)).2 ?_, fun h => ?_⟩
  · refine .cons (fun s hs => ?_) (List.pairwise_singleton _ _)
    rintro old new ⟨⟩ -; exact ⟨new, by simp⟩
  · have := (unchanged_same there h "a@x" (by decide) "a@y" (by decide) [] [[none]] rfl rfl).length_eq
    simp at this

end Flowtract.Verify
