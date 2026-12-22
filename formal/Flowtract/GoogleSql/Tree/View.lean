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

/-- **Reading depends on the tables that are read only.** -/
theorem Rel.doc_same {db db' : Source} (q : Rel) : (∀ n ∈ q.tables, db.SameAt db' n) →
    (∀ o t, q.Doc w db node o t ↔ q.Doc w db' node o t) ∧ ∀ o, q.DocClean w db node o ↔ q.DocClean w db' node o := by
  induction q with
  | scan n => exact fun h => ⟨fun o t => by simp only [Rel.Doc, (h n (List.mem_singleton.2 rfl)).1], (h n (List.mem_singleton.2 rfl)).2⟩
  | values ts rows => exact fun _ => ⟨fun _ _ => .rfl, fun _ => .rfl⟩
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro h
    obtain ⟨h1, h2⟩ := ihl fun n hn => h n (List.mem_append_left _ hn)
    obtain ⟨h3, h4⟩ := ihr fun n hn => h n (List.mem_append_right _ hn)
    exact ⟨fun o t => by simp only [Rel.Doc, h1, h3], fun o => by simp only [Rel.DocClean, h1, h2, h3, h4]⟩
  | apply k n sub q ihs ih =>
    intro h
    obtain ⟨h1, h2⟩ := ihs fun n hn => h n (List.mem_append_left _ hn)
    obtain ⟨h3, h4⟩ := ih fun n hn => h n (List.mem_append_right _ hn)
    exact ⟨fun o t => by simp only [Rel.Doc, h1, h3], fun o => by simp only [Rel.DocClean, h1, h2, h3, h4]⟩
  | _ =>
    rename_i ih
    exact fun h => ⟨fun o t => by simp only [Rel.Doc, (ih h).1], fun o => by simp only [Rel.DocClean, (ih h).1, (ih h).2]⟩

/-- 意味: 文から見える名前の内容。ビューは、その問い合わせに許される結果のどれか。ほかは、保存された表。 -/
def Source.over (w : World) (node : String) (vs : Views) (db : Database) : Source where
  gives n o t := ((vs.lookup n).getD (.scan n)).Doc w db node o t
  clean n o := ((vs.lookup n).getD (.scan n)).DocClean w db node o
  total h := Flowtract.GoogleSql.Tree.doc_exists _ h

/-- **Reading a view is evaluating its query in its place.** -/
theorem Rel.doc_inline {vs : Views} {db : Database} (q : Rel) :
    (∀ o t, q.Doc w (.over w node vs db) node o t ↔ (vs.plan q).Doc w db node o t) ∧
      ∀ o, q.DocClean w (.over w node vs db) node o ↔ (vs.plan q).DocClean w db node o := by
  unfold Views.plan
  induction q with
  | scan n =>
    exact ⟨fun o t => ⟨fun ⟨_, h, hp⟩ => h.perm w _ node hp, fun h => ⟨t, h, .refl _⟩⟩, fun o => .rfl⟩
  | values ts rows => exact ⟨fun _ _ => .rfl, fun _ => .rfl⟩
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, ihl.1, ihr.1], fun o => by simp only [Rel.inline, Rel.DocClean, ihl, ihr]⟩
  | apply k n sub q ihs ih =>
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, ihs.1, ih.1], fun o => by simp only [Rel.inline, Rel.DocClean, ihs, ih]⟩
  | _ =>
    rename_i ih
    exact ⟨fun o t => by simp only [Rel.inline, Rel.Doc, ih.1], fun o => by simp only [Rel.inline, Rel.DocClean, ih]⟩

end Flowtract.GoogleSql.Core
