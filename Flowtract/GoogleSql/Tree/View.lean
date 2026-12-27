import Flowtract.GoogleSql.Tree.DocClean
import Flowtract.GoogleSql.Core.Tables

/-!
# Flowtract.GoogleSql.Tree.View — plans with the queries of the views in place

`Source.over`: the names of a pipeline as a statement reads them. A view gives, at every
reference, what its query may give there; so reading through it is the same as putting the query
in the place of the name (`Rel.doc_inline`), which is what the core does.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {node : String}

/-- 意味: 読む表について同じことを言う 2 つの内容。 -/
def Source.SameAt (db db' : Source) (n : String) : Prop := (∀ o t, db.gives n o t ↔ db'.gives n o t) ∧ ∀ o, db.clean n o ↔ db'.clean n o

theorem Source.SameAt.alike {db db' : Source} {n : String} (h : db.SameAt db' n) : db.AlikeAt db' n := ⟨fun o t => by simp only [h.1], h.2⟩

/-- **Reading depends on the tables that are read only.** -/
theorem Rel.doc_same {db db' : Source} (q : Rel) (h : ∀ n ∈ q.tables, db.SameAt db' n) :
    (∀ o t, q.Doc w db node o t ↔ q.Doc w db' node o t) ∧ ∀ o, q.DocClean w db node o ↔ q.DocClean w db' node o :=
  ⟨Rel.doc_alike q fun n hn => (h n hn).alike.1, Rel.docClean_alike q fun n hn => (h n hn).alike⟩

/-- 意味: 文から見える名前の内容。ビューは、その問い合わせに許される結果のどれか。ほかは、保存された表。 -/
def Source.over (w : World) (node : String) (vs : Views) (db : Database) : Source where
  gives n o t := ((vs.lookup n).getD (.scan n)).Doc w db node o t
  clean n o := ((vs.lookup n).getD (.scan n)).DocClean w db node o
  total h := Flowtract.GoogleSql.Tree.doc_exists _ h

/-- A name other than the working table is read as outside of the recursion. -/
theorem Source.bind_alike {db : Source} {x : Table} {n : String} (h : n ≠ workName) : db.AlikeAt (db.bind x) n :=
  ⟨fun o t => by simp only [Source.bind, ite_eq_right h], fun o => by simp only [Source.bind, ite_eq_right h]⟩

/-- 意味: `S` が、`v` が問い合わせを決めている名前を、その問い合わせに許される結果として、ほかの名前を `db` のとおりに読むこと。 -/
def Source.Puts (w : World) (node : String) (v : String → Option Rel) (S db : Source) : Prop := ∀ n,
  (∀ o t, (∃ u, S.gives n o u ∧ u.Perm t) ↔ ((v n).getD (.scan n)).Doc w db node o t) ∧ ∀ o, S.clean n o ↔ ((v n).getD (.scan n)).DocClean w db node o

/-- What stands for a name does not read the working table of a recursion around it. -/
theorem Rel.unread {v : String → Option Rel} (hv : ∀ n p, v n = some p → workName ∉ p.tables) {n : String} (e : n ≠ workName) :
    workName ∉ ((v n).getD (.scan n)).tables := by
  cases hn : v n with
  | none => simpa [Rel.tables] using Ne.symm e
  | some p => exact hv n p hn

theorem Source.Puts.bind {v : String → Option Rel} {S db : Source} (hv : ∀ n p, v n = some p → workName ∉ p.tables) (h : S.Puts w node v db) (x : Table) :
    (S.bind x).Puts w node (fun n => if n = workName then none else v n) (db.bind x) := by
  intro n
  by_cases e : n = workName
  · subst e; simp only [↓reduceIte, Option.getD_none, Rel.Doc, Rel.DocClean, Source.bind, implies_true, and_self]
  · have ha : ∀ m ∈ ((v n).getD (.scan n)).tables, db.AlikeAt (db.bind x) m := fun m hm => Source.bind_alike fun he => Rel.unread hv e (he ▸ hm)
    simp only [ite_eq_right e]
    exact ⟨fun o t => Iff.trans (by simp only [Source.bind, ite_eq_right e]) (((h n).1 o t).trans (Rel.doc_alike _ (fun m hm => (ha m hm).1) o t)),
      fun o => Iff.trans (by simp only [Source.bind, ite_eq_right e]) (((h n).2 o).trans (Rel.docClean_alike _ ha o))⟩

theorem Rel.unread_step {v : String → Option Rel} (hv : ∀ n p, v n = some p → workName ∉ p.tables) :
    ∀ n p, (fun n => if n = workName then none else v n) n = some p → workName ∉ p.tables := fun n p hn => by
  by_cases e : n = workName
  · simp [e] at hn
  · simp only [ite_eq_right e] at hn; exact hv n p hn

/-- **Reading a name is evaluating in its place what stands for it.** -/
theorem Rel.doc_put (q : Rel) : ∀ {v : String → Option Rel} {S db : Source}, (∀ n p, v n = some p → workName ∉ p.tables) → S.Puts w node v db →
    (∀ o t, q.Doc w S node o t ↔ (q.inline v).Doc w db node o t) ∧ ∀ o, q.DocClean w S node o ↔ (q.inline v).DocClean w db node o := by
  induction q with
  | scan n => exact fun _ h => h n
  | values ts rows => exact fun _ _ => ⟨fun _ _ => .rfl, fun _ => .rfl⟩
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro v S db hv h
    obtain ⟨h1, h2⟩ := ihl hv h
    obtain ⟨h3, h4⟩ := ihr hv h
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, h1, h3], fun o => by simp only [Rel.inline, Rel.DocClean, h1, h2, h3, h4]⟩
  | apply k n sub q ihs ih =>
    intro v S db hv h
    obtain ⟨h1, h2⟩ := ihs hv h
    obtain ⟨h3, h4⟩ := ih hv h
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, h1, h3], fun o => by simp only [Rel.inline, Rel.DocClean, h1, h2, h3, h4]⟩
  | recur d b st ihb ihs =>
    intro v S db hv h
    obtain ⟨h1, h2⟩ := ihb hv h
    have hs := fun x => ihs (Rel.unread_step hv) (h.bind hv x)
    have hl : ∀ o f seen new t, Den.Loop d (fun x y => st.Doc w (S.bind x) node o y) f seen new t ↔
        Den.Loop d (fun x y => (st.inline fun n => if n = workName then none else v n).Doc w (db.bind x) node o y) f seen new t :=
      fun o _ _ _ _ => Den.Loop.congr fun x y => (hs x).1 o y
    have ha : ∀ o j s t i seen new, Den.LoopAt d (fun x y => st.Doc w (S.bind x) node o y) j s t i seen new ↔
        Den.LoopAt d (fun x y => (st.inline fun n => if n = workName then none else v n).Doc w (db.bind x) node o y) j s t i seen new :=
      fun o _ _ _ _ _ _ => Den.LoopAt.congr fun x y => (hs x).1 o y
    have hc := fun x => (hs x).2
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, h1, hl], fun o => by simp only [Rel.inline, Rel.DocClean, h1, h2, ha, hc]⟩
  | _ =>
    rename_i ih
    intro v S db hv h
    obtain ⟨h1, h2⟩ := ih hv h
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, h1], fun o => by simp only [Rel.inline, Rel.DocClean, h1, h2]⟩

/-- **Reading a view is evaluating its query in its place**, where no view reads the working table of a recursion. -/
theorem Rel.doc_inline {vs : Views} {db : Database} (hv : ∀ n p, vs.lookup n = some p → workName ∉ p.tables) (q : Rel) :
    (∀ o t, q.Doc w (.over w node vs db) node o t ↔ (vs.plan q).Doc w db node o t) ∧
      ∀ o, q.DocClean w (.over w node vs db) node o ↔ (vs.plan q).DocClean w db node o :=
  q.doc_put (v := fun n => vs.lookup n) hv fun _ => ⟨fun _ t => ⟨fun ⟨_, h, hp⟩ => h.perm w _ node hp, fun h => ⟨t, h, .refl _⟩⟩, fun _ => .rfl⟩

end Flowtract.GoogleSql.Core
