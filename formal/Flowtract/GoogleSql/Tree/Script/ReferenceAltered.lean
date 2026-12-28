import Flowtract.GoogleSql.Tree.Script.ReferenceMany
import Flowtract.GoogleSql.Tree.Script.Alter
import Flowtract.GoogleSql.Tree.Script.Fading

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceAltered — what is read for ALTER TABLE does what the written statement does

The reader applies the actions to the columns it knows (`alterStep`) and replaces the table by a query on its present content (`ScopeTable.remake`). Here both are compared with the statement as it is written (`Altered`):

* `alters_read`: an accepted statement does not fail because of its columns, and the columns after it are the ones the next statement is read with, whichever way BigQuery takes two names that differ in the case of other letters.
* `altered_read`: every content the written statement can leave, the query can leave; and where the written one ends with an error, so can the query.

So that the statement succeeds is no premise, as far as the columns decide it. What stays outside is `World.refuses`.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-! ## The written statement, from what the reader has -/

/-- 意味: 名前、型、読み取った制限から、列について分かっていること。 -/
def heldOf (name : String) (type : Ty) (l : Limit) : HeldColumn := ⟨name, type, l.length, l.digits.isSome || l.inside.isSome⟩

/-- 意味: 文の前に見えているテーブルの列。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.before (t : ScopeTable) : List HeldColumn := t.cols.zipIdx.map fun (c, i) => heldOf c.1 c.2 ((t.limits[i]?).getD {})

/-- 意味: 解析器の答えから読んだ操作が表す、書かれた操作。制限を読めなければ、分からない制限（`detailed`）とする。行も列も変えない操作では「なし」。 -/
def _root_.Flowtract.GoogleSql.Tree.RawAction.written (even : Option Bool) : RawAction → Option Alteration
  | .add q (name, type, said, hidden, col, initial) => some (.add (q.getD false) (match columnLimit even (name, type, said, hidden, col, initial) with
      | .ok l => heldOf name type l
      | .error _ => ⟨name, type, none, true⟩) (said.any fun a => a.1.getD false))
  | .drop q n => some (.drop (q.getD false) n)
  | .rename q n m => some (.rename (q.getD false) n m)
  | .retype q n t p _ => some (.retype (q.getD false) (match columnLimit none (n, t, some (none, [], [], p), none, ⟨0, "", n, t⟩, none) with
      | .ok l => heldOf n t l
      | .error _ => ⟨n, t, none, true⟩))
  | _ => none

/-- 意味: 読み取った列 `c` と、書かれた文の列 `d` が、同じ名前と型を持ち、値を同じ所から同じように得ること。`full` なら、制限も同じであること。 -/
def Agrees (t : ScopeTable) (full : Bool) (c : AlteredColumn) (d : Column) : Prop :=
  d.name = c.name ∧ d.type = c.type ∧ (full = true → d.length = c.limit.length ∧ d.detailed = (c.limit.digits.isSome || c.limit.inside.isSome)) ∧ match c.source with
    | .kept i => i < t.cols.length ∧ d.origin = some i ∧ d.casts = [] ∧ c.type = (t.col i).type
    | .cast i => i < t.cols.length ∧ d.origin = some i ∧ d.casts = [((t.col i).type, c.type)]
    | .fresh => d.origin = none ∧ d.casts = []

variable {t : ScopeTable} {full : Bool} {E : Naming}

theorem Agrees.less {c : AlteredColumn} {d : Column} (h : Agrees t full c d) : Agrees t false c d := ⟨h.1, h.2.1, nofun, h.2.2.2⟩

/-- Before the statement both have the columns of the table. -/
theorem starting_agrees (t : ScopeTable) : Each (Agrees t true) t.altered (starting t.before) := by
  unfold ScopeTable.altered starting ScopeTable.before
  have key : ∀ (l : List (String × Ty)) (k : Nat), (∀ i c, l[i]? = some c → t.cols[k + i]? = some c) →
      Each (Agrees t true) ((l.zipIdx k).map fun (c, i) => (⟨c.1, c.2, (t.limits[i]?).getD {}, t.initial i, .kept i⟩ : AlteredColumn))
        ((((l.zipIdx k).map fun (c, i) => heldOf c.1 c.2 ((t.limits[i]?).getD {})).zipIdx k).map fun (b, i) => ({ b with origin := some i } : Column)) := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons c l ih =>
      intro k h
      refine ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, (List.getElem?_eq_some_iff.1 (h 0 c rfl)).1, rfl, rfl, ?_⟩, ih (k + 1) fun i d hd => ?_⟩
      · have h0 := h 0 c rfl
        rw [Nat.add_zero] at h0
        simp only [ScopeTable.col, h0, Option.map_some, Option.getD_some]
      · rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) d hd
  exact key t.cols 0 fun i c h => by rw [Nat.zero_add]; exact h

/-! ## Names -/

/-- Where the reader lets a name pass, every way to take names finds the same columns. -/
theorem fair_name (hE : E.Fair) {n : String} {cs : List AlteredColumn} (h : (cs.any fun c => sameColumn c.name n && !sameName c.name n) = false) : ∀ c ∈ cs, E c.name n = sameName c.name n := by
  intro c hc
  have h1 := (List.any_eq_false.1 h) c hc
  cases h2 : sameName c.name n with
  | true => exact (hE _ _).1 (beq_iff_eq.1 h2)
  | false =>
    cases h3 : E c.name n with
    | false => rfl
    | true => rw [h2] at h1; exact absurd (by simp [sameColumn, (hE _ _).2 h3]) h1

theorem any_agrees {cs : List AlteredColumn} {ds : List Column} (h : Each (Agrees t full) cs ds) {p : String → Bool} {q : String → Bool} (hp : ∀ c ∈ cs, q c.name = p c.name) :
    (ds.any fun d => q d.name) = cs.any fun c => p c.name := by
  induction cs generalizing ds with
  | nil => cases ds with | nil => rfl | cons => exact h.elim
  | cons c cs ih => match ds, h with
    | d :: ds, ⟨h1, h2⟩ => rw [List.any_cons, List.any_cons, h1.1, hp c List.mem_cons_self, ih h2 fun c hc => hp c (List.mem_cons_of_mem _ hc)]

/-- 意味: `onColumn` が確かめることと、すること。 -/
theorem onColumn_ok {q : Option Bool} {n : String} {cs ds : List AlteredColumn} {f : AlteredColumn → V AlteredColumn} (h : onColumn q n cs f = .ok ds) :
    (cs.any fun c => sameColumn c.name n && !sameName c.name n) = false ∧
      (((cs.any fun c => sameName c.name n) = true ∧ Each (fun c d => if sameName c.name n then f c = .ok d else d = c) cs ds) ∨
        (cs.any fun c => sameName c.name n) = false ∧ q.getD false = true ∧ ds = cs) := by
  unfold onColumn at h
  split at h
  · cases h
  rename_i h0
  refine ⟨Bool.eq_false_iff.2 h0, ?_⟩
  split at h
  · rename_i h1
    refine .inl ⟨h1, ?_⟩
    clear h0 h1
    induction cs generalizing ds with
    | nil => cases h; trivial
    | cons c cs ih =>
      obtain ⟨p, h1, rfl⟩ := map_ok.1 h
      obtain ⟨h2, h3⟩ := both_ok.1 h1
      refine ⟨?_, ih h3⟩
      dsimp only at h2
      split at h2
      · rename_i h4; exact (ite_eq_left h4).mpr h2
      · rename_i h4; cases h2; exact (ite_eq_right h4).mpr rfl
  · rename_i h1
    split at h
    · rename_i h2; cases h; exact .inr ⟨Bool.eq_false_iff.2 h1, h2, rfl⟩
    · cases h

/-! ## The actions -/

/-- What every action but ADD begins with: the same columns are found, or none and IF EXISTS is written. -/
theorem found_read (hE : E.Fair) {q : Option Bool} {n : String} {cs ds : List AlteredColumn} {es : List Column} {f : AlteredColumn → V AlteredColumn} (h : onColumn q n cs f = .ok ds)
    (hs : Each (Agrees t full) cs es) : (∀ c ∈ cs, E c.name n = sameName c.name n) ∧
      (((es.any fun d => E d.name n) = true ∧ Each (fun c d => if sameName c.name n then f c = .ok d else d = c) cs ds) ∨
        (es.any fun d => E d.name n) = false ∧ (cs.any fun c => sameName c.name n) = false ∧ q.getD false = true ∧ ds = cs) := by
  obtain ⟨h1, h2⟩ := onColumn_ok h
  have h3 := fair_name hE h1
  rw [any_agrees (p := (sameName · n)) (q := (E · n)) hs h3]
  exact ⟨h3, h2.imp_right fun ⟨h4, h5⟩ => ⟨h4, h4, h5⟩⟩

theorem each_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} : ∀ {l : List α} {m : List β}, Each R l m → (∀ a ∈ l, ∀ b, R a b → q b = p a) → Each R (l.filter p) (m.filter q)
  | [], [], _, _ => trivial
  | a :: l, b :: m, ⟨h1, h3⟩, h => by
    rw [List.filter_cons, List.filter_cons, h a List.mem_cons_self b h1]
    have h4 := each_filter h3 fun a ha => h a (List.mem_cons_of_mem _ ha)
    split
    · exact ⟨h1, h4⟩
    · exact h4

theorem unmoved {n : String} {f : AlteredColumn → V AlteredColumn} (hf : ∀ c d, f c = .ok d → d = c) : ∀ {cs ds : List AlteredColumn},
    Each (fun c d => if sameName c.name n then f c = .ok d else d = c) cs ds → ds = cs
  | [], [], _ => rfl
  | c :: cs, d :: ds, ⟨h1, h2⟩ => by
    rw [unmoved hf h2]
    dsimp only at h1
    split at h1
    · rw [hf _ _ h1]
    · rw [h1]

theorem drop_read (hE : E.Fair) {even : Option Bool} {x y : List AlteredColumn × List String} {q : Option Bool} {n : String} (h : alterStep even x (.drop q n) = .ok y) {es : List Column}
    (hs : Each (Agrees t full) x.1 es) {r : Option (List Column)} (hr : (Alteration.drop (q.getD false) n).Does E es r) : ∃ ds, r = some ds ∧ Each (Agrees t full) y.1 ds := by
  obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
  obtain ⟨h0, ⟨h2, h4⟩ | ⟨h2, h3, h4, rfl⟩⟩ := found_read hE h1 hs
  · refine ⟨_, hr.trans (ite_eq_left h2), ?_⟩
    cases unmoved (fun c d h => by cases h; rfl) h4
    exact each_filter hs fun c hc d hd => by rw [hd.1, h0 c hc]
  · refine ⟨_, hr.trans ((ite_eq_right (by rw [h2]; exact nofun)).trans (ite_eq_left h4)), ?_⟩
    dsimp only
    rw [List.filter_eq_self.2 fun c hc => by have := (List.any_eq_false.1 h3) c hc; simpa using this]
    exact hs

theorem rename_read (hE : E.Fair) {even : Option Bool} {x y : List AlteredColumn × List String} {q : Option Bool} {n m : String} (h : alterStep even x (.rename q n m) = .ok y) {es : List Column}
    (hs : Each (Agrees t full) x.1 es) {r : Option (List Column)} (hr : (Alteration.rename (q.getD false) n m).Does E es r) : ∃ ds, r = some ds ∧ Each (Agrees t full) y.1 ds := by
  simp only [alterStep] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h5 h6
  obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
  obtain ⟨h0, ⟨h2, h4⟩ | ⟨h2, -, h4, rfl⟩⟩ := found_read hE h1 hs
  · have hr := (ite_eq_left (α := Prop) h2).mp hr
    have h7 : (x.1.any fun c => sameName c.name n) = true := by rw [← h2, any_agrees (p := (sameName · n)) (q := (E · n)) hs h0]
    have h8 : (es.any fun d => E d.name m) = false := by
      rw [any_agrees (p := (E · m)) (q := (E · m)) hs fun _ _ => rfl, List.any_eq_false]
      intro c hc he
      exact h6 (by rw [h7, Bool.true_and, List.any_eq_true]; exact ⟨c, hc, decide_eq_true ((hE _ _).2 he)⟩)
    rw [h8] at hr
    rcases hr with ⟨h9, _⟩ | ⟨_, rfl⟩
    · cases h9
    refine ⟨_, rfl, ?_⟩
    dsimp only
    refine Each.map_right.1 ?_
    refine Each.flip (Each.join (Each.with_mem_left hs) h4 fun c e d ⟨h9, h10⟩ h11 => ?_)
    rw [h9.1, h0 c h10]
    split at h11
    · rename_i h12; cases h11; rw [ite_eq_left h12]; exact ⟨rfl, h9.2⟩
    · rename_i h12; cases h11; rw [ite_eq_right h12]; exact h9
  · exact ⟨_, ((ite_eq_right (α := Prop) (by rw [h2]; exact nofun)).mp hr).trans (ite_eq_left h4), hs⟩

theorem add_read (hE : E.Fair) {even : Option Bool} {x y : List AlteredColumn × List String} {q : Option Bool} {c : RawColumn} (h : alterStep even x (.add q c) = .ok y) {es : List Column}
    (hs : Each (Agrees t full) x.1 es) {w : Alteration} (hw : (RawAction.add q c).written even = some w) {r : Option (List Column)} (hr : w.Does E es r) :
    ∃ ds, r = some ds ∧ Each (Agrees t full) y.1 ds := by
  obtain ⟨name, type, said, hidden, col, initial⟩ := c
  cases hw
  have hn : ∀ b : HeldColumn, b = (match columnLimit even (name, type, said, hidden, col, initial) with | .ok l => heldOf name type l | .error _ => ⟨name, type, none, true⟩) → b.name = name := by rintro _ rfl; split <;> rfl
  simp only [Alteration.Does, hn _ rfl] at hr
  simp only [alterStep] at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      cases h
      have h3 : (es.any fun d => E d.name name) = true := by
        rw [any_agrees (p := (E · name)) (q := (E · name)) hs fun _ _ => rfl]
        obtain ⟨c, hc, h4⟩ := List.any_eq_true.1 h1
        exact List.any_eq_true.2 ⟨c, hc, (hE _ _).1 (beq_iff_eq.1 h4)⟩
      rw [ite_eq_left h3, ite_eq_left h2] at hr
      exact ⟨_, hr, hs⟩
    · cases h
  split at h
  · cases h
  rename_i h2
  have h3 : (es.any fun d => E d.name name) = false := by
    rw [any_agrees (p := (E · name)) (q := (E · name)) hs fun _ _ => rfl, List.any_eq_false]
    intro c hc he
    exact h2 (List.any_eq_true.2 ⟨c, hc, decide_eq_true ((hE _ _).2 he)⟩)
  rw [h3] at hr
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rw [ite_eq_right nofun, ite_eq_right h4] at hr
  refine ⟨_, hr, ?_⟩
  obtain ⟨_, h5⟩ := withReasons_ok.1 h
  obtain ⟨l, h6, rfl⟩ := map_ok.1 h5
  rw [h6]
  exact Each.app hs ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩, trivial⟩

/-- 意味: 広げられる数の型の、構文木での名前。 -/
def numberName : Core.SqlType → Option String
  | .int64 => some "INT64"
  | .numeric => some "NUMERIC"
  | .bignumeric => some "BIGNUMERIC"
  | .float64 => some "DOUBLE"
  | _ => none

theorem number_simple {t : Ty} {a : Core.SqlType} {n : String} (h : t.sql? = some a) (ha : numberName a = some n) : t = .simple n := by
  unfold Ty.sql? at h
  split at h <;> first
    | (cases h; done)
    | (cases h; cases ha; try rfl)
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; cases ha)

theorem widening_simple {t u : Ty} {a b : Core.SqlType} (ht : t.sql? = some a) (hu : u.sql? = some b) (h : widening.contains (a, b) = true) : widens t u = some true := by
  have h1 : (a, b) ∈ widening := List.contains_iff_mem.1 h
  simp only [widening, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [number_simple ht rfl, number_simple hu rfl] <;> decide +kernel

/-- What the reader keeps of a column whose type is changed is what the statement as written gives it, and nothing but that. -/
theorem retyped_read {c d : AlteredColumn} {e : Column} (hs : Agrees t true c e) {u : Ty} {l : Limit} (hi : c.limit.inside = none) (hp : c.limit.digits = none) (h : c.retyped u l.length = .ok d)
    {n : String} {b : HeldColumn} (hb : b = ⟨n, u, l.length, false⟩) {x : Option Column} (hx : Retyped b e x) : ∃ f, x = some f ∧ Agrees t false d f := by
  subst hb
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨h3, h5⟩ := h3 rfl
  have h5 : e.detailed = false := by rw [h5, hi, hp]; rfl
  unfold AlteredColumn.retyped at h
  extract_lets initial longer at h
  split at h
  · rename_i h6
    have h6 : c.type = u := beq_iff_eq.1 h6
    split at h
    · rename_i h7
      cases h
      have h8 : widens e.type u = some true := by rw [h2, h6]; exact ite_eq_left rfl
      have h9 : loosens e.toHeldColumn ⟨n, u, l.length, false⟩ = some true := by
        simp only [loosens, h5, h2, h6, Bool.or_false, ne_eq, not_true_eq_false, ite_false, h3]
        revert h7
        simp only [longer]
        cases c.limit.length <;> cases l.length <;> simp
      rcases hx with ⟨_, _, rfl⟩ | ⟨h10 | h10, _⟩
      · refine ⟨_, rfl, h1, h6.symm, nofun, ?_⟩
        dsimp only
        rw [ite_eq_left (h2.trans h6)]
        exact h4
      · exact absurd h8 h10
      · exact absurd h9 h10
    · cases h
  · rename_i h6
    have h6 : c.type ≠ u := fun h => h6 (beq_iff_eq.2 h)
    split at h
    · rename_i a b i ha hb hsrc
      split at h
      · rename_i h7
        cases h
        rw [hsrc] at h4
        obtain ⟨h14, h11, h12, h13⟩ := h4
        have h8 : widens e.type u = some true := by rw [h2]; exact widening_simple ha hb h7
        have h9 : loosens e.toHeldColumn ⟨n, u, l.length, false⟩ = some true := by
          simp only [loosens, h5, h2, h6, Bool.or_false, ne_eq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false]
        rcases hx with ⟨_, _, rfl⟩ | ⟨h10 | h10, _⟩
        · refine ⟨_, rfl, h1, rfl, nofun, h14, h11, ?_⟩
          dsimp only
          rw [ite_eq_right (h2 ▸ h6), h12, h2, h13]
          rfl
        · exact absurd h8 h10
        · exact absurd h9 h10
      · cases h
    · cases h

/-- 意味: 列ごとの結果が、どれも成功で、読んだ列に対応するなら、並びとしてもそうであること。 -/
theorem mapM_agrees {cs : List AlteredColumn} {xs : List (Option Column)} (h : Each (fun c x => ∃ f, x = some f ∧ Agrees t full c f) cs xs) : ∃ ds, xs.mapM id = some ds ∧ Each (Agrees t full) cs ds := by
  induction cs generalizing xs with
  | nil => cases xs with | nil => exact ⟨[], rfl, trivial⟩ | cons => exact h.elim
  | cons c cs ih => match xs, h with
    | x :: xs, ⟨⟨f, h1, h2⟩, h3⟩ =>
      obtain ⟨ds, h4, h5⟩ := ih h3
      exact ⟨f :: ds, by rw [List.mapM_cons, h4, h1]; rfl, h2, h5⟩

theorem columnLimit_plain {even : Option Bool} {n : String} {u : Ty} {p} {l : Limit} (h : columnLimit even (n, u, some (none, [], [], p), none, ⟨0, "", n, u⟩, none) = .ok l) : l.inside = none := by
  unfold columnLimit at h
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem retype_read (hE : E.Fair) {even : Option Bool} {x y : List AlteredColumn × List String} {q : Option Bool} {n : String} {u : Ty} {p said} (h : alterStep even x (.retype q n u p said) = .ok y)
    {es : List Column} (hs : Each (Agrees t true) x.1 es) {w : Alteration} (hw : (RawAction.retype q n u p said).written even = some w) {r : Option (List Column)} (hr : w.Does E es r) :
    ∃ ds, r = some ds ∧ Each (Agrees t false) y.1 ds := by
  simp only [alterStep] at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨l, h1, h2⟩ := bind_ok.1 h
  obtain ⟨cs, h3, h4⟩ := bind_ok.1 h2
  cases h4
  cases hw
  rw [h1] at hr
  obtain ⟨h0, ⟨h5, h6⟩ | ⟨h5, -, h6, rfl⟩⟩ := found_read hE h3 hs
  · obtain ⟨xs, h7, rfl⟩ := (ite_eq_left (α := Prop) h5).mp hr
    refine mapM_agrees ?_
    clear h h2 h3 h5 hr
    generalize x.1 = l0 at hs h6 h0
    induction l0 generalizing cs es xs with
    | nil => cases es <;> cases cs <;> cases xs <;> first | trivial | exact hs.elim | exact h6.elim | exact h7.elim
    | cons c l0 ih => match es, cs, xs, hs, h6, h7 with
      | e :: es, d :: ds, x :: xs, ⟨h8, h9⟩, ⟨h10, h11⟩, ⟨h12, h13⟩ =>
        refine ⟨?_, ih ds xs h13 h9 h11 (fun c hc => h0 c (List.mem_cons_of_mem _ hc))⟩
        have h14 : E e.name n = sameName c.name n := by rw [h8.1]; exact h0 c List.mem_cons_self
        dsimp only at h10 h12
        by_cases h15 : sameName c.name n = true
        · rw [ite_eq_left h15] at h10
          have h12 := (ite_eq_left (α := Prop) (h14.trans h15)).mp h12
          split at h10
          · cases h10
          rename_i h16
          split at h10
          · cases h10
          rename_i h17
          simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Classical.not_not] at h16 h17
          refine retyped_read (n := n) h8 h16 h17.2 h10 ?_ h12
          simp only [heldOf, h17.1, columnLimit_plain h1]
          rfl
        · rw [ite_eq_right h15] at h10
          cases h10
          exact ⟨e, (ite_eq_right (α := Prop) (fun h => h15 (h14.symm.trans h))).mp h12, h8.less⟩
  · exact ⟨_, ((ite_eq_right (α := Prop) (by dsimp only [heldOf]; rw [h5]; exact nofun)).mp hr).trans (ite_eq_left h6), Each.mono (fun _ _ h => h.less) hs⟩

/-! ## The statement -/

/-- 意味: 操作が、列の型を変えるものであること。 -/
def _root_.Flowtract.GoogleSql.Tree.RawAction.isRetype : RawAction → Bool
  | .retype .. => true
  | _ => false

/-- 意味: 列を変える文に書かれた操作。 -/
def writtenActions (even : Option Bool) (actions : List RawAction) : List Alteration := actions.filterMap (·.written even)

theorem step_read (hE : E.Fair) {even : Option Bool} {x y : List AlteredColumn × List String} {a : RawAction} (ha : a.isRetype = false) (h : alterStep even x a = .ok y) {es : List Column}
    (hs : Each (Agrees t full) x.1 es) {w : Alteration} (hw : a.written even = some w) {r : Option (List Column)} (hr : w.Does E es r) : ∃ ds, r = some ds ∧ Each (Agrees t full) y.1 ds := by
  cases a with
  | add q c => exact add_read hE h hs hw hr
  | drop q n => cases hw; exact drop_read hE h hs hr
  | rename q n m => cases hw; exact rename_read hE h hs hr
  | retype => cases ha
  | _ => cases hw

theorem steps_read (hE : E.Fair) {even : Option Bool} : ∀ {actions : List RawAction} {x y : List AlteredColumn × List String}, (∀ a ∈ actions, a.reshapes = true ∧ a.isRetype = false) →
    actions.foldlM (alterStep even) x = .ok y → ∀ {es : List Column}, Each (Agrees t full) x.1 es → ∀ {r : Option (List Column)}, Reshapes E (writtenActions even actions) es r →
      ∃ ds, r = some ds ∧ Each (Agrees t full) y.1 ds
  | [], x, y, _, h, es, hs, r, hr => by cases h; exact ⟨es, hr, hs⟩
  | a :: as, x, y, ha, h, es, hs, r, hr => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, h1, h2⟩ := bind_ok.1 h
    obtain ⟨h3, h4⟩ := ha a List.mem_cons_self
    obtain ⟨w, hw⟩ : ∃ w, a.written even = some w := by cases a <;> first | exact ⟨_, rfl⟩ | cases h3
    rw [writtenActions, List.filterMap_cons, hw] at hr
    obtain ⟨u, h5, h6⟩ := hr
    obtain ⟨ds, rfl, h7⟩ := step_read hE h4 h1 hs hw h5
    exact steps_read hE (fun b hb => ha b (List.mem_cons_of_mem _ hb)) h2 h7 h6

theorem rename_kind {even : Option Bool} {a : RawAction} (h : a.isRename = true) : a.isRetype = false ∧ ∀ w, a.written even = some w → (match w with | .rename .. => true | _ => false) = true := by
  cases a <;> first | exact ⟨rfl, fun w h => by cases h; rfl⟩ | exact absurd h nofun

theorem add_kind {even : Option Bool} {a : RawAction} (h : a.isAdd = true) : a.isRetype = false ∧ ∀ w, a.written even = some w → (match w with | .add .. => true | _ => false) = true := by
  cases a <;> first | exact ⟨rfl, fun w h => by cases h; rfl⟩ | exact absurd h nofun

theorem drop_kind {even : Option Bool} {a : RawAction} (h : a.isDrop = true) : a.isRetype = false ∧ ∀ w, a.written even = some w → (match w with | .drop .. => true | _ => false) = true := by
  cases a <;> first | exact ⟨rfl, fun w h => by cases h; rfl⟩ | exact absurd h nofun

theorem reshapes_only {a : RawAction} (h : a.reshapes = true) : a.annotates = false ∧ a.keys = false := by
  cases a <;> first | exact ⟨rfl, rfl⟩ | exact absurd h nofun

/-- What `combined` lets pass, the documents show. -/
theorem combined_shown {even : Option Bool} {actions : List RawAction} (hc : combined actions = true) (hr : actions.all (·.reshapes) = true) :
    shown (writtenActions even actions) = true ∧ (actions.length ≤ 1 ∨ ∀ a ∈ actions, a.isRetype = false) := by
  have hn : (writtenActions even actions).length ≤ actions.length := List.length_filterMap_le _ _
  have back : ∀ {p : Alteration → Bool} {q : RawAction → Bool}, (∀ a, q a = true → a.isRetype = false ∧ ∀ w, a.written even = some w → p w = true) → (∀ a ∈ actions, q a = true) →
      (∀ w ∈ writtenActions even actions, p w = true) ∧ ∀ a ∈ actions, a.isRetype = false := fun h h' =>
    ⟨fun w hw => by obtain ⟨a, h1, h2⟩ := List.mem_filterMap.1 hw; exact (h a (h' a h1)).2 w h2, fun a ha => (h a (h' a ha)).1⟩
  unfold combined at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hc hr
  replace hc := hc.2
  simp only [shown, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  have none_left : ∀ {q : RawAction → Bool}, (∀ a, a.reshapes = true → q a = false) → (∀ a ∈ actions, q a = true) → actions.length ≤ 1 := fun h h' => by
    cases actions with
    | nil => exact Nat.zero_le _
    | cons a as => have h1 := h a (hr a List.mem_cons_self); rw [h' a List.mem_cons_self] at h1; exact absurd h1 nofun
  rcases hc with ((((h | h) | h) | h) | h) | h
  · exact ⟨.inl (.inl (.inl (Nat.le_trans hn h))), .inl h⟩
  · have h1 := back (fun a => rename_kind) h; exact ⟨.inr h1.1, .inr h1.2⟩
  · have h1 := back (fun a => add_kind) h; exact ⟨.inl (.inl (.inr h1.1)), .inr h1.2⟩
  · have h1 := back (fun a => drop_kind) h; exact ⟨.inl (.inr h1.1), .inr h1.2⟩
  · have h1 := none_left (fun a h => (reshapes_only h).1) h; exact ⟨.inl (.inl (.inl (Nat.le_trans hn h1))), .inl h1⟩
  · have h1 := none_left (fun a h => (reshapes_only h).2) h; exact ⟨.inl (.inl (.inl (Nat.le_trans hn h1))), .inl h1⟩

theorem alone {β : Type} : ∀ {l : List β} {a : β}, l.length ≤ 1 → a ∈ l → l = [a]
  | [_], _, _, h => by rw [List.mem_singleton.1 h]
  | _ :: _ :: _, _, h, _ => absurd h (by simp)

theorem one_read (hE : E.Fair) {actions : List RawAction} {a : RawAction} (ha : a.isRetype = true) (e : actions = [a]) {even : Option Bool} {y : List AlteredColumn × List String}
    (h : actions.foldlM (alterStep even) (t.altered, []) = .ok y) {r : Option (List Column)} (hr : Reshapes E (writtenActions even actions) (starting t.before) r) :
    ∃ ds, r = some ds ∧ Each (Agrees t false) y.1 ds := by
  subst e
  rw [List.foldlM_cons] at h
  obtain ⟨z, h4, h5⟩ := bind_ok.1 h
  rw [List.foldlM_nil] at h5
  obtain rfl := Except.ok.inj h5
  cases a with
  | retype q n u p said =>
    obtain ⟨u, h6, h7⟩ := hr
    obtain ⟨ds, rfl, h8⟩ := retype_read hE h4 (starting_agrees t) rfl h6
    exact ⟨ds, h7, h8⟩
  | _ => exact absurd ha nofun

/-- **An accepted ALTER TABLE does not fail because of its columns.**

題名: 受け入れた ALTER TABLE は、列のことでは失敗せず、文の後の列は、読み取ったとおりである。大文字と小文字の違う名前を、BigQuery がどう扱っても、そうなる

変数:
* `t` — 文の前のテーブル
* `actions` — 読んだ操作。例: `ADD COLUMN c INT64`
* `y` — 読んだ、文の後の列と、文が消した列の名前
* `r` — 書かれた文の後に許される列か、失敗（「なし」） -/
theorem alters_read {actions : List RawAction} {y : List AlteredColumn × List String} (hc : combined actions = true) (ha : actions.all (·.reshapes) = true)
    (h : actions.foldlM (alterStep t.even) (t.altered, []) = .ok y) (hy : y.1.isEmpty = false) {r : Option (List Column)} (hr : Alters t.before (writtenActions t.even actions) r) :
    ∃ ds, r = some ds ∧ Each (Agrees t false) y.1 ds := by
  obtain ⟨h1, h2⟩ := combined_shown (even := t.even) hc ha
  obtain ⟨E, hE, hr⟩ := hr
  have key : ∀ {r}, Reshapes E (writtenActions t.even actions) (starting t.before) r → ∃ ds, r = some ds ∧ Each (Agrees t false) y.1 ds := by
    intro r hr
    have full : (∀ a ∈ actions, a.isRetype = false) → ∃ ds, r = some ds ∧ Each (Agrees t false) y.1 ds := fun h3 =>
      (steps_read hE (fun a h => ⟨List.all_eq_true.1 ha a h, h3 a h⟩) h (starting_agrees t) hr).imp fun _ h => ⟨h.1, Each.mono (fun _ _ h => h.less) h.2⟩
    rcases h2 with h2 | h2
    · cases h3 : actions.any (·.isRetype) with
      | false => exact full fun b hb => by have := List.any_eq_false.1 h3 b hb; simpa using this
      | true =>
        obtain ⟨a, h4, h5⟩ := List.any_eq_true.1 h3
        exact one_read hE h5 (alone h2 h4) h hr
    · exact full h2
  rcases hr with hr | ⟨hr, -⟩ | ⟨hr, -⟩
  · exact key hr
  · obtain ⟨ds, h3, h4⟩ := key hr
    cases h3
    cases hy1 : y.1 with
    | nil => rw [hy1] at hy; cases hy
    | cons c cs => rw [hy1] at h4; exact h4.elim
  · rw [h1] at hr; cases hr

/-! ## The rows -/

section Rows
variable {M : Meaning} {x : Ctx} {o : Asn} {row : Nat → Option Value}

theorem of_place : ∀ {l : List Nat} {vs : List Value}, l.mapM row = some vs → ∀ j ∈ l, Asn.of (l.map (· + 1)) vs (j + 1) = row j
  | a :: l, vs, h, j, hj => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, ws, h2, rfl⟩ := h
    show (if j + 1 = a + 1 then some v else Asn.of (l.map (· + 1)) ws (j + 1)) = row j
    by_cases e : j = a
    · rw [ite_eq_left (by rw [e]), e, h1]
    · rw [ite_eq_right (by omega)]
      exact of_place h2 j ((List.mem_cons.1 hj).resolve_left e)

/-- 意味: テーブルのどの列の型にも、値の意味があること。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.meant (t : ScopeTable) : Bool := t.cols.all (·.2.sql?.isSome)

theorem col_meant (hm : t.meant = true) {i : Nat} (hi : i < t.cols.length) : (t.col i).type.sql?.isSome = true := by
  simp only [ScopeTable.col, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  exact List.all_eq_true.1 hm _ (List.getElem_mem hi)

theorem all_kept (hm : t.meant = true) : kept ((List.range t.cols.length).map t.col) = (List.range t.cols.length).map t.col :=
  List.filter_eq_self.2 fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact col_meant hm (List.mem_range.1 hi)

theorem scan_ids (hm : t.meant = true) : Head.ids ⟨(List.range t.cols.length).map t.col, false, []⟩ = (List.range t.cols.length).map (· + 1) := by
  rw [Head.ids, Head.cols, all_kept hm, List.map_map]; rfl

theorem scan_at (hm : t.meant = true) : Head.at ⟨(List.range t.cols.length).map t.col, false, []⟩ (List.range t.cols.length) = List.range t.cols.length := by
  have key : ∀ l : List Nat, (∀ i ∈ l, i < t.cols.length) → (((l.map t.col).zip l).filter (·.1.type.sql?.isSome)).map (·.2) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro h
      rw [List.map_cons, List.zip_cons_cons, List.filter_cons, ite_eq_left (col_meant hm (h i List.mem_cons_self)), List.map_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
  exact key _ fun i hi => List.mem_range.1 hi

/-- 意味: テーブルの行から、すべての列を読む走査が渡す行。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.pick (t : ScopeTable) (row : Nat → Option Value) : Asn := Head.pick ⟨(List.range t.cols.length).map t.col, false, []⟩ (List.range t.cols.length) row

theorem places_some (hr : ∀ i < t.cols.length, (row i).isSome = true) : ∃ vs, (List.range t.cols.length).mapM row = some vs := by
  have key : ∀ l : List Nat, (∀ i ∈ l, (row i).isSome = true) → ∃ vs, l.mapM row = some vs := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons i l ih =>
      intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h i List.mem_cons_self)
      obtain ⟨vs, hs⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      exact ⟨v :: vs, by rw [List.mapM_cons, hv, hs]; rfl⟩
  exact key _ fun i hi => hr i (List.mem_range.1 hi)

theorem pick_at (hm : t.meant = true) (hr : ∀ i < t.cols.length, (row i).isSome = true) {i : Nat} (hi : i < t.cols.length) : t.pick row (i + 1) = row i := by
  obtain ⟨vs, h⟩ := places_some hr
  unfold ScopeTable.pick Head.pick
  rw [scan_ids hm, scan_at hm, h]
  exact of_place h i (List.mem_range.2 hi)

/-- What the written statement gives for a column, the expression of the query gives. -/
theorem value_gives (hm : t.meant = true) (hr : ∀ i < t.cols.length, (row i).isSome = true) {c : AlteredColumn} {d : Column} (h : Agrees t full c d) {r : Except Err Value} (hg : d.Gives M row r) :
    Expr.Ev M x o (t.pick row) (c.value t) r := by
  obtain ⟨-, -, -, h⟩ := h
  obtain ⟨v, h1, h2⟩ := hg
  unfold AlteredColumn.value
  cases hs : c.source with
  | kept i =>
    rw [hs] at h
    obtain ⟨hi, h3, h4, -⟩ := h
    rw [h3] at h1; rw [h4] at h2; cases h2
    exact .col ((pick_at hm hr hi).trans h1)
  | cast i =>
    rw [hs] at h
    obtain ⟨hi, h3, h4⟩ := h
    rw [h3] at h1; rw [h4] at h2
    obtain ⟨y, h5, h6⟩ := h2
    have e : r = y := by cases y <;> exact h6
    subst e
    exact .cast (.col ((pick_at hm hr hi).trans h1)) h5
  | fresh =>
    rw [hs] at h
    rw [h.1] at h1; rw [h.2] at h2; cases h2; cases h1
    exact (is_lit rfl _).2 rfl

/-- 意味: 文の後の列の番号。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.newIds (t : ScopeTable) (cs : List AlteredColumn) : List ColId := (t.parts cs).map (·.1.id)

theorem newIds_nodup (cs : List AlteredColumn) : (t.newIds cs).Nodup := by
  have h : t.newIds cs = (cs.zipIdx.map (·.2)).map (t.cols.length + 1 + ·) := by simp only [ScopeTable.newIds, ScopeTable.parts, List.map_map]; rfl
  rw [h, List.zipIdx_map_snd, ← List.range_eq_range']
  exact (List.nodup_range).map _ fun a b h h' => h (Nat.add_left_cancel h')

theorem newIds_length (cs : List AlteredColumn) : (t.newIds cs).length = cs.length := by simp [ScopeTable.newIds, ScopeTable.parts]

theorem parts_values (cs : List AlteredColumn) : (t.parts cs).map (·.2) = cs.map (·.value t) := by
  simp only [ScopeTable.parts, List.map_map]
  exact map_zipIdx_left (fun c : AlteredColumn => c.value t) cs 0

theorem new_head {cs : List AlteredColumn} (hc : (cs.all (·.type.sql?.isSome)) = true) : (Build.hd ((t.parts cs).map (·.1))).ids = t.newIds cs := by
  have : kept ((t.parts cs).map (·.1)) = (t.parts cs).map (·.1) := List.filter_eq_self.2 fun c h => by
    obtain ⟨y, h1, rfl⟩ := List.mem_map.1 h
    obtain ⟨z, h2, rfl⟩ := List.mem_map.1 h1
    exact List.all_eq_true.1 hc _ (List.fst_mem_of_mem_zipIdx h2)
  rw [Head.ids, Head.cols]
  show (kept ((t.parts cs).map (·.1))).map _ = _
  rw [this, List.map_map]; rfl

theorem same_types {cs : List AlteredColumn} {ds : List Column} (h : Each (Agrees t full) cs ds) : cs.map (·.type) = ds.map (·.type) := by
  induction cs generalizing ds with
  | nil => cases ds with | nil => rfl | cons => exact h.elim
  | cons c cs ih => match ds, h with | d :: ds, ⟨h1, h2⟩ => rw [List.map_cons, List.map_cons, h1.2.1, ih h2]

theorem new_types {cs : List AlteredColumn} {ds : List Column} (h : Each (Agrees t full) cs ds) : (t.remake cs).types = heldTypes ds := by
  have h1 : (t.remake cs).types = (cs.map (·.type)).filterMap (·.sql?) := by
    have h2 := congrArg (List.map (·.2)) (remake_columns t cs)
    simp only [List.map_map] at h2
    rw [show cs.map (·.type) = cs.map ((·.2) ∘ fun c : AlteredColumn => (c.name, c.type)) from rfl, ← h2, Stmt.types, List.filterMap_map]
    rfl
  rw [h1, same_types h, heldTypes, List.filterMap_map]
  rfl

theorem exprs_give (hm : t.meant = true) (hr : ∀ i < t.cols.length, (row i).isSome = true) : ∀ {cs : List AlteredColumn} {ds : List Column} {vs : List Value}, Each (Agrees t full) cs ds →
    Each (fun c v => c.Gives M row (.ok v)) ds vs → Exprs.Ev M x o (t.pick row) (cs.map (·.value t)) (.ok vs)
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ => .cons (value_gives hm hr h1 h3) (exprs_give hm hr h2 h4)

theorem rows_give (hm : t.meant = true) {cs : List AlteredColumn} {ds : List Column} (hs : Each (Agrees t full) cs ds) : ∀ {rows : List (Nat → Option Value)} {news : List (List Value)},
    (∀ row ∈ rows, ∀ i < t.cols.length, (row i).isSome = true) → Each (fun row new => Each (fun c v => c.Gives M row (.ok v)) ds new) rows news →
      ∃ k, Computed.Ev M x o (t.parts cs) (rows.map t.pick) (.ok k) ∧ (k.map (Asn.only (t.newIds cs))).mapM (Asn.vals · (t.newIds cs)) = some news
  | [], [], _, _ => ⟨[], .nil, rfl⟩
  | row :: rows, new :: news, hr, ⟨h1, h2⟩ => by
    obtain ⟨k, h3, h4⟩ := rows_give hm hs (fun r h => hr r (List.mem_cons_of_mem _ h)) h2
    have h5 := exprs_give (x := x) (o := o) hm (hr row List.mem_cons_self) hs h1
    refine ⟨_, .cons (by rw [parts_values]; exact h5) h3, ?_⟩
    have h6 : (Asn.only (t.newIds cs) ((t.pick row).with (.of (t.newIds cs) new))).vals (t.newIds cs) = some new := by
      refine Eq.trans (vals_same fun i hi => ite_eq_left hi) (vals_with (newIds_nodup cs) ?_)
      rw [newIds_length, Each.length hs, Each.length h1]
    rw [List.map_cons, List.mapM_cons, h4]
    refine (congrArg (· >>= _) h6).trans rfl

/-- 題名: 書かれた ALTER TABLE が残しうるどの内容も、読んだ問い合わせが作りうる。書かれた文が値の変換で失敗しうるなら、読んだ問い合わせも失敗しうる

変数:
* `M`、`T` — 関数の意味と、テーブルの内容
* `t` — 文の前のテーブル
* `cs`、`ds` — 読んだ文の後の列と、書かれた文の後の列
* `rows` — 文の前の行 -/
theorem remake_gives {T : Tables} (hm : t.meant = true) {cs : List AlteredColumn} {ds : List Column} (hc : (cs.all (·.type.sql?.isSome)) = true) (hs : Each (Agrees t full) cs ds)
    {rows : List (Nat → Option Value)} (hT : T t.name (.ok rows)) (hr : ∀ row ∈ rows, ∀ i < t.cols.length, (row i).isSome = true) :
    (∀ news out out', Each (fun row new => Each (fun c v => c.Gives M row (.ok v)) ds new) rows news → stored (heldTypes ds) news = .ok out → out'.Perm out →
      Put (t.remake cs).types (Stmt.Ev M T (t.remake cs)) (.ok out')) ∧
      ∀ row ∈ rows, ∀ d ∈ ds, ∀ e, d.Gives M row (.error e) → Put (t.remake cs).types (Stmt.Ev M T (t.remake cs)) (.error e) := by
  have scan : Scan.Ev M (.mk T []) .empty t.scan (.ok (rows.map t.pick)) :=
    table_ok (x := .mk T []) (fun r h => by rw [scan_at hm]; exact places_some (hr r h)) hT (.refl _)
  constructor
  · intro news out out' h1 h2 h3
    obtain ⟨k, h4, h5⟩ := rows_give (x := .mk T []) (o := .empty) hm hs hr h1
    have h6 : Each (fun new w => Core.Row.write new (heldTypes ds) = some w) news out := by
      unfold stored at h2
      split at h2 <;> cases h2
      rename_i h; exact mapM_some.1 h
    obtain ⟨news', h7, h8⟩ := Each.perm h3.symm (Each.flip h6)
    refine ⟨.ok news', .rows (l := k.map (Asn.only (t.newIds cs))) (.project scan h4 ?_) ?_ h7.symm, ?_⟩
    · rw [← new_head hc]; exact ite_eq_left rfl |>.mpr rfl
    · simp only [ScopeTable.remake, List.map_map]; exact h5
    · rw [new_types hs]
      show _ = stored _ news'
      rw [stored, writeAll, mapM_some.2 (Each.flip h8)]
  · intro row h1 d h2 e h3
    obtain ⟨c, h4, h5⟩ := Each.of_mem hs d h2
    refine ⟨.error e, .err (.projectErr scan (.err (List.mem_map_of_mem h1) (.err (a := c.value t) ?_ (value_gives hm (hr row h1) h5 h3)))), rfl⟩
    rw [parts_values]; exact List.mem_map_of_mem h4

end Rows

/-! ## The statement that was read -/

/-- 意味: 読んだ列が、値を得る所と、受ける変換。 -/
def _root_.Flowtract.GoogleSql.Tree.AlteredColumn.origin (t : ScopeTable) (c : AlteredColumn) : Option Nat × List (Ty × Ty) := match c.source with
  | .kept i => (some i, [])
  | .cast i => (some i, [((t.col i).type, c.type)])
  | .fresh => (none, [])

theorem origins_agree {cs : List AlteredColumn} {ds : List Column} (h : Each (Agrees t full) cs ds) :
    ds.map (fun d => (d.name, d.type, d.origin, d.casts)) = cs.map fun c => (c.name, c.type, c.origin t) := by
  induction cs generalizing ds with
  | nil => cases ds with | nil => rfl | cons => exact h.elim
  | cons c cs ih => match ds, h with
    | d :: ds, ⟨⟨h1, h2, _, h3⟩, h4⟩ =>
      rw [List.map_cons, List.map_cons, ih h4, h1, h2]
      congr 3
      unfold AlteredColumn.origin
      cases hs : c.source <;> rw [hs] at h3
      · exact Prod.ext h3.2.1 h3.2.2.1
      · exact Prod.ext h3.2.1 h3.2.2
      · exact Prod.ext h3.1 h3.2

theorem origin_source {c c' : AlteredColumn} (h : (c.name, c.type, c.origin t) = (c'.name, c'.type, c'.origin t)) : c.source = c'.source := by
  have h := (Prod.mk.inj (Prod.mk.inj h).2).2
  unfold AlteredColumn.origin at h
  cases h1 : c.source <;> cases h2 : c'.source <;> rw [h1, h2] at h <;> simp_all

theorem map_pair {α β γ : Type} {f : α → β} {g : α → γ} : ∀ {l m : List α}, (l.map f = m.map f ∧ l.map g = m.map g) ↔ l.map (fun a => (f a, g a)) = m.map fun a => (f a, g a)
  | [], [] => by simp
  | [], _ :: _ | _ :: _, [] => by simp
  | a :: l, b :: m => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, ← map_pair (l := l) (m := m)]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩⟩

/-- 意味: 文の後の列が、文の前と同じ名前、型、並びで、どの列の値もそのままであること。読み取りは、このとき文を残さない。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.sameAs (t : ScopeTable) (cs : List AlteredColumn) : Bool :=
  decide (cs.map (fun c => (c.name, c.type)) = t.cols) && decide (cs.map (·.source) = (List.range t.cols.length).map ValueSource.kept)

theorem same_iff {cs : List AlteredColumn} {ds : List Column} (h : Each (Agrees t full) cs ds) : t.sameAs cs = true ↔ Unchanged t.before ds := by
  have h1 : t.altered.map (fun c => (c.name, c.type)) = t.cols := by
    unfold ScopeTable.altered
    rw [List.map_map]
    exact (map_zipIdx_left (fun c : String × Ty => (c.1, c.2)) t.cols 0).trans (List.map_id _)
  have h2 : t.altered.map (·.source) = (List.range t.cols.length).map ValueSource.kept := by
    unfold ScopeTable.altered
    rw [List.map_map]
    refine Eq.trans (b := (t.cols.zipIdx.map (·.2)).map ValueSource.kept) (by rw [List.map_map]; rfl) ?_
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
  unfold ScopeTable.sameAs Unchanged
  rw [origins_agree h, origins_agree (starting_agrees t), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  conv => lhs; rw [← h2]; lhs; rhs; rw [← h1]
  constructor
  · intro ⟨h3, h4⟩
    have h5 := map_pair.1 ⟨h3, h4⟩
    have h6 := congrArg (List.map fun p : (String × Ty) × ValueSource => (p.1.1, p.1.2, (⟨p.1.1, p.1.2, {}, .none, p.2⟩ : AlteredColumn).origin t)) h5
    simp only [List.map_map] at h6
    exact h6
  · intro h3
    clear h h1 h2
    generalize t.altered = l at h3
    induction cs generalizing l with
    | nil => cases l with | nil => exact ⟨rfl, rfl⟩ | cons => cases h3
    | cons c cs ih => cases l with
      | nil => cases h3
      | cons b l =>
        rw [List.map_cons, List.map_cons] at h3
        obtain ⟨h4, h5⟩ := List.cons.inj h3
        obtain ⟨h6, h7⟩ := ih l h5
        have h8 := origin_source h4
        have h9 := (Prod.mk.inj h4).1
        have h10 := (Prod.mk.inj (Prod.mk.inj h4).2).1
        simp only [List.map_cons, h6, h7, h8, h9, h10, and_self]

/-- 意味: 列を変える文を読んだもの。列も値も変わらなければ、無い。 -/
def _root_.Flowtract.GoogleSql.Tree.ScopeTable.replaced (t : ScopeTable) (temp : Bool) (cs : List AlteredColumn) : List Command := if t.sameAs cs then [] else [.create t.name .replace temp (t.remake cs)]

/-- 題名: 列を変える ALTER TABLE を読んだ文は、書かれた文のすることをする。書かれた文が失敗するなら、読んだ文も失敗しうる

変数:
* `S`、`E` — 前からあるものの内容と、テーブルが前からあるか
* `t` — 文の前のテーブル
* `actions` — 読んだ操作。例: `ADD COLUMN c INT64`
* `y` — 読んだ、文の後の列と、文が消した列の名前
* `temp` — スクリプトの間だけのテーブルであること -/
theorem altered_read {S : Meaning → Tables} {E : String → Option Bool} {actions : List RawAction} {y : List AlteredColumn × List String} (temp : Bool) (hm : t.meant = true) (hc : combined actions = true)
    (ha : actions.all (·.reshapes) = true) (h : actions.foldlM (alterStep t.even) (t.altered, []) = .ok y) (hy : y.1.isEmpty = false) (hk : (y.1.all (·.type.sql?.isSome)) = true) :
    CoversBy S E (fun _ N st => t.sameAs y.1 = true → ∀ e, ¬ st.tables (S N) t.name (.error e)) (fun M N st => Altered M (S N) t.name t.before (writtenActions t.even actions) st) (t.replaced temp y.1) := by
  intro M N st hi
  have hl : t.before.length = t.cols.length := by simp [ScopeTable.before]
  have fails : ∀ {e}, t.sameAs y.1 = false → Put (t.remake y.1).types (Stmt.Ev M (st.tables (S N)) (t.remake y.1)) (.error e) → Did E S M N st (t.replaced temp y.1) (.error e) := fun h1 h2 => by
    rw [ScopeTable.replaced, h1]
    exact .inr ⟨_, rfl, .fail (.inl rfl) (.createErr h2)⟩
  constructor
  · rintro t' (⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨cs, h1, h2⟩)
    · cases h1
    · cases h1
    obtain ⟨ds, h3, h4⟩ := alters_read hc ha h hy h1
    cases h3
    rcases h2 with ⟨h2, h5⟩ | ⟨h2, rows, h5, h6, ⟨news, out, out', h7, h8, h9, h10⟩ | ⟨_, _, _, _, _, _, h7⟩⟩
    · cases h5
      refine .inl ⟨st, ?_, fun _ => rfl⟩
      rw [ScopeTable.replaced, (same_iff h4).2 h2]
      rfl
    · cases h10
      have h11 : t.sameAs y.1 = false := Bool.eq_false_iff.2 fun h => h2 ((same_iff h4).1 h)
      refine .inl ⟨_, ?_, fun _ => rfl⟩
      rw [ScopeTable.replaced, h11]
      exact .inl ⟨_, .run (.inl rfl) (.create ((remake_gives hm hk h4 h5 (hl ▸ h6)).1 news out out' h7 h8 h9)), rfl⟩
    · cases h7
  · rintro e (⟨e', h1, h2⟩ | ⟨h1, _⟩ | ⟨cs, h1, h2⟩)
    · cases h2
      have h3 : t.sameAs y.1 = false := Bool.eq_false_iff.2 fun h => hi h e h1
      exact ⟨e, fails h3 ⟨.error e, .err (.input (i := t.scan) (List.mem_singleton_self _) (.tableErr h1)), rfl⟩⟩
    · obtain ⟨ds, h3, _⟩ := alters_read hc ha h hy h1
      cases h3
    · obtain ⟨ds, h3, h4⟩ := alters_read hc ha h hy h1
      cases h3
      rcases h2 with ⟨_, h5⟩ | ⟨h2, rows, h5, h6, ⟨_, _, _, _, _, _, h7⟩ | ⟨row, h7, d, h8, e', h9, h10⟩⟩
      · cases h5
      · cases h7
      · cases h10
        exact ⟨e, fails (Bool.eq_false_iff.2 fun h => h2 ((same_iff h4).1 h)) ((remake_gives hm hk h4 h5 (hl ▸ h6)).2 row h7 d h8 e h9)⟩

/-- 題名: 受け入れた、列を変える ALTER TABLE の読んだ文は、`altered_read` が述べるものである

変数:
* `s`、`place`、`quiet` — 文の前に見えるもの、文の場所、IF EXISTS と書かれていること
* `name`、`t` — テーブルの名前と、文の前のテーブル
* `actions` — 読んだ操作。例: `ADD COLUMN c INT64`
* `r` — 文を読んだ結果 -/
theorem alterOf_replaced {s : Tree.Scope} {place : Option String} {name : String} {quiet : Bool} {t : ScopeTable} {actions : List RawAction} {r : List Command × Tree.Scope} (ht : s.table? name = some t)
    (h : s.alterOf place name quiet actions = .ok r) : t.name = name ∧ combined actions = true ∧ ∃ y temp, actions.foldlM (alterStep t.even) (t.altered, []) = .ok y ∧ y.1.isEmpty = false ∧ r.1 = t.replaced temp y.1 := by
  refine ⟨by simpa using List.find?_some ht, ?_⟩
  have hn : t.name = name := by simpa using List.find?_some ht
  unfold Scope.alterOf at h
  rw [ht] at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i hc
  obtain ⟨y, h1, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i hy
  cases h
  refine ⟨by simpa using hc, y, name != s.target && (Analyzer.nameParts? name).isNone, h1, by simpa using hy, ?_⟩
  rw [ScopeTable.replaced, hn]
  rfl

/-! ## The leaf -/

/-- 題名: 列を変える ALTER TABLE の後の内容は、読んだ文が作りうる。書かれた文が失敗するなら、読んだ文も失敗しうる

変数:
* `W`、`S`、`P` — スクリプトの周り、前からあるものの内容、変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `R`、`Can` — 読んだ部分と、場所ごとの、選べる意味
* `as`、`cs'` — 読んだ文の場所と、読んだ文
* `name`、`before`、`acts` — テーブル、文の前の列、書かれた操作
* `I` — 起こる意味と状態
* `wr` — 書いてよい名前 -/
theorem sim_altered {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {as : List α}
    {name : String} {before : List HeldColumn} {acts : List Alteration} {cs' : List Command} {I : Meaning → Meaning → State → Prop} (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r)
    (hs : Γ.saved = none) (hq : ∀ m, ¬ W.refuses m (.altered name acts))
    (hW : W.Timely Γ (fun k M => ∀ a ∈ as, Can a k M) fun N m => Altered (m.meaning N) (S N) name before acts m.tables)
    (hc : CoversBy S W.there I (fun M N st => Altered M (S N) name before acts st) cs')
    (hi : ∀ {m s} k M, Like W S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) (hr : Reads R Γ P as cs') (hu : ∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.alter name before acts) (as.foldr .stmt .done) := by
  refine sim_covered (Q := fun m M => told (Altered (m.meaning M) (W.before m.tables M) name before acts m.tables)) hP (fun {n m _} hm => ?_) (fun {m N r} h => ?_) hW hc hi hr hu
  · have hk : ¬ (m.saved.isSome = true ∨ W.refuses m (.altered name acts)) := fun h => h.elim (fun h => by rw [hm, hs] at h; cases h) (hq m)
    cases n <;> exact fun ho => ho.elim (fun h => absurd h.1 hk) id
  · show Altered (m.meaning N) (S N) name before acts m.tables r
    rw [← hS m.tables]; exact h

end Flowtract.GoogleSql.Tree.Reference
