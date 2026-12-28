import Flowtract.GoogleSql.Tree.Script.Variables
import Flowtract.GoogleSql.Tree.Script.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.VariablesDml — statements that change rows and read variables

`Dml.Reads` relates a statement that reads variables to the one the translation makes of it: the tables of the variables are joined to the
source, and an UPDATE or DELETE without a source becomes a MERGE with the one row of the variables. `Dml.Ev.reads` says that every
outcome of the statement as it was written is one of the statement over the tables, except the errors `Dml.Idle` names.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning} {V : Values} {x y : Ctx}

/-! ## Lists -/

private theorem eachImp {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {m : List β}, (∀ a ∈ l, ∀ b, R a b → S a b) → Each R l m → Each S l m
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | a :: _, b :: _, hi, h => ⟨hi a List.mem_cons_self b h.1, eachImp (fun c hc => hi c (List.mem_cons_of_mem _ hc)) h.2⟩

private theorem eachMap {α β γ : Type} {R : α → β → Prop} {S : γ → β → Prop} {f : α → γ} : ∀ {l : List α} {m : List β},
    (∀ a ∈ l, ∀ b, R a b → S (f a) b) → Each R l m → Each S (l.map f) m
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | a :: _, b :: _, hi, h => ⟨hi a List.mem_cons_self b h.1, eachMap (fun c hc => hi c (List.mem_cons_of_mem _ hc)) h.2⟩

private theorem flatMapSame {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, flatMapSame fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem eachMaps {α β γ : Type} {R : α → β → Prop} {f : γ → α} {g : γ → β} : ∀ {l : List γ}, (∀ c ∈ l, R (f c) (g c)) → Each R (l.map f) (l.map g)
  | [], _ => trivial
  | c :: _, h => ⟨h c List.mem_cons_self, eachMaps fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

private theorem eachZip {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∃ q : List (α × β), l = q.map (·.1) ∧ m = q.map (·.2) ∧ ∀ p ∈ q, R p.1 p.2
  | [], [], _ => ⟨[], rfl, rfl, nofun⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: _, b :: _, h => by
    obtain ⟨q, rfl, rfl, h2⟩ := eachZip h.2
    exact ⟨(a, b) :: q, rfl, rfl, List.forall_mem_cons.2 ⟨h.1, h2⟩⟩

private theorem zipSelf {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zipSelf f l]

/-! ## The relation -/

/-- The new values of an UPDATE. -/
inductive Sets.Reads (V : Values) : List (Option Expr) → List (Option Expr) → Prop
  | nil : Sets.Reads V [] []
  | keep {as bs} : Sets.Reads V as bs → Sets.Reads V (none :: as) (none :: bs)
  | set {a b as bs} : Expr.Reads V [] false a b → Sets.Reads V as bs → Sets.Reads V (some a :: as) (some b :: bs)

/-- What an INSERT adds. -/
inductive Sources.Reads (V : Values) : List (Scan × List Expr) → List (Scan × List Expr) → Prop
  | nil : Sources.Reads V [] []
  | cons {N s b j es fs as bs} : Scan.Reads V s b → Tower V N b j → Exprs.Reads V N false es fs → Sources.Reads V as bs →
      Sources.Reads V ((s, es) :: as) ((j, fs) :: bs)

/-- 意味: 変数を読めない列の並び。ソースの行を持たない句の式では、結合した列は NULL で、変数を読まない。`Core.workName` は、変数の名前でない。 -/
def HeldCols.silent (N : HeldCols) : HeldCols := N.map fun c => (c.1, Core.workName)

/-- 意味: 句の種類に応じた、変数の列。 -/
def HeldCols.at (N : HeldCols) (side : Side) : HeldCols := if side = .target then N.silent else N

/-- One clause of a MERGE. -/
inductive Clause.Reads (V : Values) (N : HeldCols) : Clause → Clause → Prop
  | delete {side a b} : Expr.Reads V (N.at side) false a b → Clause.Reads V N ⟨side, a, none⟩ ⟨side, b, none⟩
  | write {side a b as bs} : Expr.Reads V (N.at side) false a b → Exprs.Reads V (N.at side) false as bs →
      Clause.Reads V N ⟨side, a, some as⟩ ⟨side, b, some bs⟩

/-- 意味: 結合した後のソースの列が、元の列と変数の列であること。 -/
def Widens (N : HeldCols) (s j : Head) : Prop := (∀ i n, N.lookup i = some n → i ∈ j.ids) ∧ ∀ i, N.lookup i = none → (i ∈ j.ids ↔ i ∈ s.ids)

/-- 意味: UPDATE の新しい値の式と、それを MERGE の句が書く行の式にしたもの。変えない列では、その列を読む。 -/
inductive Row.Reads (V : Values) (N : HeldCols) : List (Col × Option Expr) → List Expr → Prop
  | nil : Row.Reads V N [] []
  | keep {c as bs} : N.lookup c.id = none → Row.Reads V N as bs → Row.Reads V N ((c, none) :: as) (.col c false :: bs)
  | set {c a b as bs} : Expr.Reads V N false a b → Row.Reads V N as bs → Row.Reads V N ((c, some a) :: as) (b :: bs)

/-- The condition that is always TRUE. -/
def always : Expr := .lit (.simple "BOOL") (.bool true) false 0

/-- **A statement, and the same written with the tables of the variables.**

意味: 行を変える文と、変数を読む所を変数のテーブルを使って書き直した文。ソースの無い UPDATE と DELETE は、変数の 1 行だけをソースに持つ
MERGE になることがある。 -/
inductive Dml.Reads (V : Values) (t : Target) : Dml → Dml → Prop
  | insert {as bs} : Sources.Reads V as bs → Dml.Reads V t (.insert as) (.insert bs)
  | update {c d ss ts} : Expr.Reads V [] false c d → Sets.Reads V ss ts → Dml.Reads V t (.update c ss) (.update d ts)
  | delete {c d} : Expr.Reads V [] false c d → Dml.Reads V t (.delete c) (.delete d)
  | truncate : Dml.Reads V t .truncate .truncate
  | merge {N s b j on on' cs ds} : Scan.Reads V s b → Tower V N b j → Widens N s.head j.head → (∀ c ∈ t.cols, N.lookup c.id = none) →
      Expr.Reads V N false on on' → Each (Clause.Reads V N) cs ds → Dml.Reads V t (.merge s on cs) (.merge j on' ds)
  | updateJoined {N g j c d ss es} : Tower V N (.singleRow g) j → Widens N ⟨[], false, []⟩ j.head → (∀ c ∈ t.cols, N.lookup c.id = none) →
      Expr.Reads V N false c d → Row.Reads V N (t.cols.zip ss) es → ss.length = t.cols.length → Dml.Reads V t (.update c ss) (.merge j d [⟨.both, always, some es⟩])
  | deleteJoined {N g j c d} : Tower V N (.singleRow g) j → Widens N ⟨[], false, []⟩ j.head → (∀ c ∈ t.cols, N.lookup c.id = none) →
      Expr.Reads V N false c d → Dml.Reads V t (.delete c) (.merge j d [⟨.both, always, none⟩])

/-- **The errors that the theorem leaves out.** The translation puts a query beside the statement that has the first two
(`Target.beside`); that is not part of this theorem.

意味: 書き直した文について述べない、元の文のエラー。使わない値の中のサブクエリか外部の呼び出しが、変数の行を持たない行の上で失敗すること、
条件の値が BOOL でないこと。 -/
inductive Dml.Idle (M : Meaning) (x : Ctx) : Dml → Err → Prop
  | update {c ss a p r e} : some a ∈ ss → Apart M a p → Expr.Ev M x .empty r p (.error e) → Dml.Idle M x (.update c ss) e
  | clause {s on cs c a p r e} : c ∈ cs → c.side ≠ .target → a ∈ c.cond :: c.values → Apart M a p → Expr.Ev M x .empty r p (.error e) →
      Dml.Idle M x (.merge s on cs) e
  | condition {c ss r v} : Expr.Ev M x .empty r c (.ok v) → v.isBoolish = false → Dml.Idle M x (.update c ss) .typeMismatch
  | deleted {c r v} : Expr.Ev M x .empty r c (.ok v) → v.isBoolish = false → Dml.Idle M x (.delete c) .typeMismatch

/-! ## Outcomes -/

theorem Target.scan_reads {t : Target} (h : V t.name = none) : Scan.Reads V t.scan t.scan := .table h

theorem target_only {t : Target} {o l r} (h : Scan.Ev M x o t.scan (.ok l)) (hr : r ∈ l) {i : ColId} (hi : ∀ c ∈ t.cols, c.id ≠ i) : r i = none :=
  h.outIds r hr i fun hm => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact hi c (List.mem_filter.1 hc).1 rfl

theorem Sources.Reads.mem {s es} : ∀ {as bs}, Sources.Reads V as bs → (s, es) ∈ as →
    ∃ N b j fs, (j, fs) ∈ bs ∧ Scan.Reads V s b ∧ Tower V N b j ∧ Exprs.Reads V N false es fs
  | _, _, .cons h1 h2 h3 h, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, _, _, _, List.mem_cons_self, h1, h2, h3⟩
    · obtain ⟨N, b, j, fs, h4, h5⟩ := h.mem hm; exact ⟨N, b, j, fs, List.mem_cons_of_mem _ h4, h5⟩

theorem Added.Ev.reads [M.Whole] {as res} (h : Added.Ev (M.reading V) x as res) (hc : Ctx.Keeps V x y) : ∀ {bs}, Sources.Reads V as bs → Added.Ev M y bs res := by
  induction h with
  | nil => intro bs hr; cases hr; exact .nil
  | cons h1 h2 _ ih => intro bs hr; cases hr with | cons r1 r2 r3 r4 =>
    exact .cons (r2.ev hc (h1.reads hc r1)) (eachMap (fun r _ v hv => hv.reads hc r3 (agree_widened _ _ _)) h2) (ih r4)
  | scanErr hm h1 => intro bs hr; obtain ⟨N, b, j, fs, h4, r1, r2, r3⟩ := hr.mem hm; exact .scanErr h4 (r2.err (h1.reads hc r1))
  | err hm h1 hl h2 => intro bs hr; obtain ⟨N, b, j, fs, h4, r1, r2, r3⟩ := hr.mem hm; exact .err h4 (r2.ev hc (h1.reads hc r1)) (List.mem_map_of_mem hl) (h2.reads hc r3 (agree_widened _ _ _))

/-! ### The rows of a MERGE -/

theorem HeldCols.lookup_silent (N : HeldCols) (i : ColId) : N.silent.lookup i = (N.lookup i).map fun _ => Core.workName := by
  induction N with
  | nil => rfl
  | cons c N ih =>
    obtain ⟨j, n⟩ := c
    simp only [HeldCols.silent, List.map_cons] at ih ⊢
    simp only [List.lookup_cons]
    cases i == j
    · exact ih
    · rfl

section Rows

variable {N : HeldCols} {s h : Head}

theorem widens_only (hw : Widens N s h) (r : Asn) : (widened V N r).only h.ids = widened V N (r.only s.ids) := by
  funext i
  simp only [Asn.only, widened]
  cases hl : N.lookup i with
  | some n => simp only [hw.1 i n hl, ite_true]
  | none => simp only [hw.2 i hl]

/-- 意味: 結合の結果の行に、変数の列を足したもの。ソースの行が無い行では、変数の列は NULL。 -/
def Joined.moved {ι : Type} (V : Values) (N : HeldCols) (h : Head) (j : Joined ι) : Joined ι :=
  { j with row := if j.side = .target then j.row.with (nullRow h) else widened V N j.row }

theorem joined_target {ι : Type} {t s : Head} {ts : List (Asn × ι)} {ss hits} {j : Joined ι} (hj : j ∈ joined t s ts ss hits) (h : j.side = .target) :
    ∃ a, j.row = Asn.with a (nullRow s) := by
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨a, _, hj⟩ := List.mem_flatMap.1 hj
    split at hj
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hj; cases h
    · cases List.mem_singleton.1 hj; exact ⟨_, rfl⟩
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hj; cases h

theorem joined_moved {ι : Type} {t : Head} (hw : Widens N s h) {ts : List (Asn × ι)} (ht : ∀ a ∈ ts, ∀ i n, N.lookup i = some n → a.1 i = none)
    (hn : ∀ i ∈ t.ids, N.lookup i = none) (ss : List Asn) (hits : List (List Bool)) :
    joined t h ts (ss.map (widened V N)) hits = (joined t s ts ss hits).map (Joined.moved V N h) := by
  have hb (a b : Asn) (ha : ∀ i n, N.lookup i = some n → a i = none) : a.with (widened V N b) = widened V N (a.with b) := by
    funext i
    simp only [Asn.with, widened]
    cases hl : N.lookup i with
    | some n => simp only [ha i n hl, Option.or_none]
    | none => rfl
  have hnull (i n) (hl : N.lookup i = some n) : nullRow t i = none := by
    rw [nullRow_at, ite_eq_right fun hm => by rw [hn i hm] at hl; cases hl]
  simp only [joined, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · refine flatMapSame fun a ha => ?_
    split
    · rw [List.zip_map_left, List.filter_map, List.map_map, List.map_map]
      exact List.map_congr_left fun b _ => by simp only [Function.comp, Joined.moved, Prod.map, id, reduceCtorEq, ite_false, hb _ _ (ht _ (List.of_mem_zip ha).1)]
    · simp only [List.map_cons, List.map_nil, Joined.moved, ite_true]
      congr 2
      funext i
      simp only [Asn.with, nullRow_at]
      cases hl : N.lookup i with
      | some n => simp [hw.1 i n hl]
      | none => simp only [hw.2 i hl]; split <;> simp
  · rw [List.zipIdx_map, List.filter_map, List.map_map]
    exact List.map_congr_left fun b _ => by simp only [Function.comp, Joined.moved, Prod.map, reduceCtorEq, ite_false, hb _ _ hnull]

theorem agree_moved {ι : Type} {t : Head} (hV : V Core.workName = none) (hw : Widens N s h) {ts : List (Asn × ι)} {ss hits} {j : Joined ι}
    (hj : j ∈ joined t s ts ss hits) {side : Side} (hs : side = .target ∨ j.side ≠ .target) : RowsAgree V (N.at side) false .empty j.row .empty (j.moved V N h).row := by
  have h1 (hs : j.side ≠ .target) : (j.moved V N h).row = widened V N j.row := by simp only [Joined.moved, hs, ite_false]
  by_cases hc : side = .target
  · subst hc
    simp only [HeldCols.at, ite_true]
    refine ⟨fun _ => ⟨rfl, fun i hi => ?_⟩, fun i n x hi hx => ?_⟩
    · have hl : N.lookup i = none := by rw [HeldCols.lookup_silent] at hi; exact Option.map_eq_none_iff.1 hi
      by_cases hs : j.side = .target
      · obtain ⟨a, ha⟩ := joined_target hj hs
        simp only [Joined.moved, hs, ite_true, Asn.with, nullRow_at, ha, hw.2 i hl]
        split <;> simp
      · rw [h1 hs]; simp only [widened, hl]
    · rw [HeldCols.lookup_silent] at hi
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hi
      rw [hV] at hx; cases hx
  · simp only [HeldCols.at, hc, ite_false]
    rw [h1 (hs.resolve_left hc)]
    exact agree_widened _ _ _

end Rows

/-! ### The clauses -/

section Clauses

variable {N : HeldCols} {cs ds : List Clause}

theorem Clause.Reads.side {c d : Clause} (h : Clause.Reads V N c d) : d.side = c.side := by cases h <;> rfl

theorem Clause.Reads.cond {c d : Clause} (h : Clause.Reads V N c d) : Expr.Reads V (N.at c.side) false c.cond d.cond := by cases h <;> assumption

theorem Clause.Reads.act {c d : Clause} (h : Clause.Reads V N c d) :
    (c.act = none ∧ d.act = none) ∨ ∃ as bs, c.act = some as ∧ d.act = some bs ∧ Exprs.Reads V (N.at c.side) false as bs := by
  cases h with
  | delete => exact .inl ⟨rfl, rfl⟩
  | write _ h => exact .inr ⟨_, _, rfl, rfl, h⟩

theorem Clause.Reads.values {c d : Clause} (h : Clause.Reads V N c d) : Exprs.Reads V (N.at c.side) false (c.cond :: c.values) (d.cond :: d.values) := by
  refine .cons h.cond ?_
  rcases h.act with ⟨h1, h2⟩ | ⟨as, bs, h1, h2, h3⟩
  · simp only [Clause.values, h1, h2]; exact .nil
  · simp only [Clause.values, h1, h2]; exact h3

private theorem eachFind {α β : Type} {R : α → β → Prop} {a : α} : ∀ {l : List α} {m : List β}, Each R l m → a ∈ l → ∃ b ∈ m, R a b
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => h.elim
  | _ :: _, b :: _, h, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨c, hc, h2⟩ := eachFind h.2 hm; exact ⟨c, List.mem_cons_of_mem _ hc, h2⟩

/-- The clauses of one kind, with their numbers, correspond. -/
theorem clauses_each (h : Each (Clause.Reads V N) cs ds) (side : Side) :
    Each (fun a b => a.1 = b.1 ∧ a.2.side = side ∧ Clause.Reads V N a.2 b.2) (clausesFor side cs) (clausesFor side ds) := by
  suffices ∀ (cs ds : List Clause) (k : Nat), Each (Clause.Reads V N) cs ds → Each (fun a b => a.1 = b.1 ∧ a.2.side = side ∧ Clause.Reads V N a.2 b.2)
      (((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).filter (·.2.side = side)) (((ds.zipIdx k).map fun c => (c.2 + 1, c.1)).filter (·.2.side = side)) from this cs ds 0 h
  intro cs
  induction cs with
  | nil => intro ds k h; cases ds with
    | nil => trivial
    | cons => exact h.elim
  | cons c cs ih => intro ds k h; cases ds with
    | nil => exact h.elim
    | cons d ds =>
      have h2 := ih ds (k + 1) h.2
      simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, h.1.side]
      split
      · rename_i hs; exact ⟨⟨rfl, by simpa using hs, h.1⟩, h2⟩
      · exact h2

theorem written_reads (h : Each (Clause.Reads V N) cs ds) (n : Nat) :
    (written cs n = none ∧ written ds n = none) ∨ ∃ c as bs, c ∈ cs ∧ ((numbered cs).lookup n = some c) ∧ written cs n = some as ∧ written ds n = some bs ∧
      Exprs.Reads V (N.at c.side) false as bs := by
  suffices ∀ (cs ds : List Clause) (k : Nat), Each (Clause.Reads V N) cs ds →
      (((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = none ∧ ((ds.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = none) ∨
      ∃ c d, c ∈ cs ∧ ((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = some c ∧ ((ds.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = some d ∧ Clause.Reads V N c d by
    rcases this cs ds 0 h with ⟨h1, h2⟩ | ⟨c, d, hm, h1, h2, h3⟩
    · exact .inl ⟨by simp only [written, numbered, h1, Option.bind_none], by simp only [written, numbered, h2, Option.bind_none]⟩
    · rcases h3.act with ⟨h4, h5⟩ | ⟨as, bs, h4, h5, h6⟩
      · exact .inl ⟨by simp only [written, numbered, h1, Option.bind_some, h4], by simp only [written, numbered, h2, Option.bind_some, h5]⟩
      · exact .inr ⟨c, as, bs, hm, h1, by simp only [written, numbered, h1, Option.bind_some, h4], by simp only [written, numbered, h2, Option.bind_some, h5], h6⟩
  intro cs
  induction cs with
  | nil => intro ds k h; cases ds with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons => exact h.elim
  | cons c cs ih => intro ds k h; cases ds with
    | nil => exact h.elim
    | cons d ds =>
      simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]
      split
      · exact .inr ⟨c, d, List.mem_cons_self, rfl, rfl, h.1⟩
      · rcases ih ds (k + 1) h.2 with h2 | ⟨c', d', hm, h2⟩
        · exact .inl h2
        · exact .inr ⟨c', d', List.mem_cons_of_mem _ hm, h2⟩

theorem numbered_lookup {n : Nat} {c : Clause} (h : (n, c) ∈ numbered cs) : (numbered cs).lookup n = some c := by
  suffices ∀ (cs : List Clause) (k : Nat), (n, c) ∈ (cs.zipIdx k).map (fun c => (c.2 + 1, c.1)) → k < n ∧ ((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = some c from
    (this cs 0 h).2
  intro cs
  induction cs with
  | nil => intro k h; cases h
  | cons d cs ih =>
    intro k h
    simp only [List.zipIdx_cons, List.map_cons, List.mem_cons, List.lookup_cons] at h ⊢
    rcases h with h | h
    · cases h; simp
    · obtain ⟨h1, h2⟩ := ih (k + 1) h
      exact ⟨by omega, by rw [beq_eq_false_iff_ne.2 (by omega)]; exact h2⟩

/-- The clause that was chosen is one for the kind of the row. -/
theorem chosen_lookup {r : Asn} {side : Side} {n : Nat} {c : Clause} (h : Chosen.Ev M x r (clausesFor side cs) (.ok n))
    (hl : (numbered cs).lookup n = some c) : c.side = side := by
  have key : ∀ {l res}, Chosen.Ev M x r l res → res = .ok n → n = 0 ∨ ∃ c, (n, c) ∈ l := by
    intro l res h
    induction h with
    | nil => intro e; cases e; exact .inl rfl
    | hit => intro e; cases e; exact .inr ⟨_, List.mem_cons_self⟩
    | miss _ _ _ ih => intro e; exact (ih e).imp id fun ⟨c, hc⟩ => ⟨c, List.mem_cons_of_mem _ hc⟩
    | err | bad => intro e; cases e
  rcases key h rfl with rfl | ⟨d, hd⟩
  · have : ∀ (cs : List Clause) (k : Nat), ((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup 0 = none := by
      intro cs; induction cs with
      | nil => intro k; rfl
      | cons d cs ih => intro k; simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]; rw [beq_eq_false_iff_ne.2 (by omega)]; exact ih _
    rw [numbered, this] at hl; cases hl
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hd
    rw [numbered_lookup h1] at hl; cases hl; simpa using h2

theorem Chosen.Ev.reads [M.Whole] {r r' : Asn} {side : Side} (hc : Ctx.Keeps V x y) (ha : RowsAgree V (N.at side) false .empty r .empty r') {res} :
    ∀ {l m : List (Nat × Clause)}, Each (fun a b => a.1 = b.1 ∧ a.2.side = side ∧ Clause.Reads V N a.2 b.2) l m → Chosen.Ev (M.reading V) x r l res → Chosen.Ev M y r' m res := by
  intro l m hr h
  induction h generalizing m with
  | nil => cases m with
    | nil => exact .nil
    | cons => exact hr.elim
  | hit h1 =>
    obtain _ | ⟨⟨k, d⟩, m⟩ := m
    · exact hr.elim
    · obtain ⟨⟨rfl, rfl, r1⟩, _⟩ := hr; exact .hit (h1.reads hc r1.cond ha)
  | miss h1 hv _ ih =>
    obtain _ | ⟨⟨k, d⟩, m⟩ := m
    · exact hr.elim
    · obtain ⟨⟨rfl, rfl, r1⟩, r2⟩ := hr; exact .miss (h1.reads hc r1.cond ha) hv (ih r2)
  | err h1 =>
    obtain _ | ⟨⟨k, d⟩, m⟩ := m
    · exact hr.elim
    · obtain ⟨⟨rfl, rfl, r1⟩, _⟩ := hr; exact .err (h1.reads hc r1.cond ha)
  | bad h1 hv =>
    obtain _ | ⟨⟨k, d⟩, m⟩ := m
    · exact hr.elim
    · obtain ⟨⟨rfl, rfl, r1⟩, _⟩ := hr; exact .bad (h1.reads hc r1.cond ha) hv

end Clauses

/-! ### A source of one row -/

section One

open Core

/-- 意味: UPDATE か DELETE の対象の行と、条件の値と、行の値。 -/
private abbrev Line := Asn × Value × List Value

private abbrev yesV : Value := some (.bool true)

private def lineRow (W n : Asn) (q : Line × Nat) : Joined Nat :=
  if q.1.2.1 = yesV then ⟨some q.2, .both, q.1.1.with W⟩ else ⟨some q.2, .target, q.1.1.with n⟩

private def taken (j : Joined Nat) : Nat := if j.side = .both then 1 else 0

private theorem lines_zip (f : Line → List Bool) : ∀ (Q : List Line) (k : Nat), ((Q.map (·.1)).zipIdx k).zip (Q.map f) = (Q.zipIdx k).map fun q => ((q.1.1, q.2), f q.1)
  | [], _ => rfl
  | q :: Q, k => by simp only [List.map_cons, List.zipIdx_cons, List.zip_cons_cons, lines_zip f Q (k + 1)]

private theorem lines_joined (t s : Head) (W : Asn) (Q : List Line) : ∃ S : List (Joined Nat), (∀ j ∈ S, j.target = none ∧ j.side = .source) ∧
    joined t s (Q.map (·.1)).zipIdx [W] (Q.map fun q => [decide (q.2.1 = yesV)]) = Q.zipIdx.map (lineRow W (nullRow s)) ++ S := by
  refine ⟨_, ?_, congrArg (· ++ _) ?_⟩
  · intro j hj; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hj; exact ⟨rfl, rfl⟩
  · rw [lines_zip, List.flatMap_map]
    have : ∀ l : List (Line × Nat), l.map (lineRow W (nullRow s)) = l.flatMap fun q => [lineRow W (nullRow s) q] := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
    rw [this]
    refine flatMapSame fun q _ => ?_
    by_cases h : q.1.2.1 = yesV <;> simp [lineRow, h]

variable {t : Target} {Q : List Line} {W : Asn} {act : Option (List Expr)} {S : List (Joined Nat)} {n : Asn}

private abbrev only (act : Option (List Expr)) : List Clause := [⟨.both, always, act⟩]

private theorem line_mem {q : Line} (hq : q ∈ Q) (h : q.2.1 = yesV) :
    ∃ i, ((⟨some i, .both, q.1.with W⟩ : Joined Nat), 1) ∈ (Q.zipIdx.map (lineRow W n) ++ S).zip ((Q.zipIdx.map (lineRow W n) ++ S).map taken) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
  refine ⟨i, ?_⟩
  rw [zipSelf]
  exact List.mem_map.2 ⟨lineRow W n (q, i), List.mem_append_left _ (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 hi)), by simp [lineRow, h, taken]⟩

private theorem lines_chosen :
    Each (fun j n => Chosen.Ev M y j.row (clausesFor j.side (only act)) (.ok n)) (Q.zipIdx.map (lineRow W n) ++ S) ((Q.zipIdx.map (lineRow W n) ++ S).map taken) := by
  have : ∀ l : List (Joined Nat), Each (fun j n => Chosen.Ev M y j.row (clausesFor j.side (only act)) (.ok n)) (l.map id) (l.map taken) := fun l =>
    eachMaps fun j _ => by
      cases hs : j.side
      · simp only [taken, hs, ite_true, id]; exact .hit (.lit rfl)
      · simp only [taken, hs, id]; exact .nil
      · simp only [taken, hs, id]; exact .nil
  simpa only [List.map_id] using this _

private theorem lines_wrote (hS : ∀ j ∈ S, j.target = none ∧ j.side = .source)
    (hw : ∀ q ∈ Q, q.2.1 = yesV → ∀ es, act = some es → Exprs.Ev M y .empty (q.1.with W) es (.ok q.2.2)) :
    ∃ ws, Each (fun p v => Wrote M y (only act) p.1.row p.2 v) ((Q.zipIdx.map (lineRow W n) ++ S).zip ((Q.zipIdx.map (lineRow W n) ++ S).map taken)) ws ∧
      ws.filterMap id = if act.isSome then (Q.filter fun q => q.2.1 = yesV).map (·.2.2) else [] := by
  have w0 (r : Asn) : Wrote M y (only act) r 0 none := rfl
  have w1 (r : Asn) (h : act = none) : Wrote M y (only act) r 1 none := by subst h; rfl
  have app : ∀ {α β : Type} {R : α → β → Prop} {l l' : List α} {m m' : List β}, Each R l m → Each R l' m' → Each R (l ++ l') (m ++ m') := by
    intro α β R l l' m m' h h'
    induction l generalizing m with
    | nil => cases m with | nil => exact h' | cons => exact h.elim
    | cons a l ih => cases m with | nil => exact h.elim | cons b m => exact ⟨h.1, ih h.2⟩
  refine ⟨(Q.zipIdx.map fun q => if q.1.2.1 = yesV ∧ act.isSome then some q.1.2.2 else none) ++ S.map fun _ => none, ?_, ?_⟩
  · rw [zipSelf, List.map_append, List.map_map]
    refine app (eachMaps fun q hq => ?_) (eachMaps fun j hj => ?_)
    · have hm : q.1 ∈ Q := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq)
      by_cases h : q.1.2.1 = yesV
      · cases ha : act with
        | none => simpa [lineRow, h, taken] using (ha ▸ w1 _ ha : Wrote M y (only none) (q.1.1.with W) 1 none)
        | some es =>
          have e : (if q.1.2.1 = yesV ∧ (some es).isSome = true then some q.1.2.2 else none) = some q.1.2.2 := ite_eq_left ⟨h, rfl⟩
          have e2 : lineRow W n q = ⟨some q.2, .both, q.1.1.with W⟩ := ite_eq_left h
          simp only [Function.comp, e, e2]
          exact ⟨_, rfl, hw _ hm h es ha⟩
      · simpa [lineRow, h, taken] using w0 _
    · simpa [taken, (hS j hj).2] using w0 _
  · rw [List.filterMap_append]
    have e1 : ∀ S : List (Joined Nat), (S.map fun _ => (none : Option (List Value))).filterMap id = [] := by
      intro S
      induction S with
      | nil => rfl
      | cons a S ih => exact ih
    have e2 : ∀ (Q : List Line) (k : Nat), ((Q.zipIdx k).map fun q => if q.1.2.1 = yesV ∧ act.isSome then some q.1.2.2 else none).filterMap id =
        if act.isSome then (Q.filter fun q => q.2.1 = yesV).map (·.2.2) else [] := by
      intro Q
      induction Q with
      | nil => intro k; simp
      | cons q Q ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.filterMap_cons, ih, List.filter_cons]
        by_cases h : q.2.1 = yesV <;> cases act.isSome <;> simp [h]
    rw [e1, e2, List.append_nil]

private theorem lines_at_most (hS : ∀ j ∈ S, j.target = none ∧ j.side = .source) (cs : List Clause) :
    ¬ Clash cs (Q.zipIdx.map (lineRow W n) ++ S) ((Q.zipIdx.map (lineRow W n) ++ S).map taken) := by
  rintro ⟨i, _, h⟩
  have hl (q) : (lineRow W n q).target = some q.2 := by unfold lineRow; split <;> rfl
  have key : ∀ (Q : List Line) (k : Nat), ((Q.zipIdx k).filter fun q => q.2 = i).length ≤ if k ≤ i then 1 else 0 := by
    intro Q
    induction Q with
    | nil => intro k; simp
    | cons q Q ih =>
      intro k
      have := ih (k + 1)
      simp only [List.zipIdx_cons, List.filter_cons]
      by_cases hk : k = i
      · subst hk
        rw [ite_eq_right (by omega)] at this
        simp only [decide_true, ite_true, List.length_cons, Nat.le_refl]
        omega
      · simp only [hk, decide_false, Bool.false_eq_true, ite_false]
        split <;> split at this <;> omega
  rw [zipSelf, List.map_append, List.filter_append, List.length_append] at h
  have h0 : ((S.map fun a => (a, taken a)).filter fun p => decide (p.1.target = some i) && decide (p.2 ≠ 0)) = [] := by
    refine List.filter_eq_nil_iff.2 fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    simp [(hS j hj).1]
  rw [h0, List.map_map, List.filter_map, List.length_map] at h
  have h1 := key Q 0
  have h2 : ((Q.zipIdx.filter ((fun p : Joined Nat × Nat => decide (p.1.target = some i) && decide (p.2 ≠ 0)) ∘ (fun a => (a, taken a)) ∘ lineRow W n))).length ≤
      (Q.zipIdx.filter fun q => q.2 = i).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun q _ hq => ?_
    simp only [Function.comp, hl, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at hq ⊢
    exact hq.1
  simp only [List.length_nil] at h
  simp only [Nat.zero_le, ite_true] at h1
  omega

private theorem lines_untouched (hS : ∀ j ∈ S, j.target = none ∧ j.side = .source) :
    untouched (Q.map (·.1)).zipIdx (Q.zipIdx.map (lineRow W n) ++ S) ((Q.zipIdx.map (lineRow W n) ++ S).map taken) = (Q.filter fun q => q.2.1 ≠ yesV).map (·.1) := by
  have hl (q) : (lineRow W n q).target = some q.2 := by unfold lineRow; split <;> rfl
  have hp (q) : taken (lineRow W n q) = 0 ↔ q.1.2.1 ≠ yesV := by unfold lineRow taken; split <;> simp_all
  have e : (Q.map (·.1)).zipIdx = Q.zipIdx.map fun q => (q.1.1, q.2) := by rw [List.zipIdx_map]; rfl
  have e2 : ∀ (p : Line → Bool) (Q : List Line) (k : Nat), ((Q.zipIdx k).filter fun q => p q.1).map (·.1) = Q.filter p := by
    intro p Q
    induction Q with
    | nil => intro k; rfl
    | cons q Q ih => intro k; simp only [List.zipIdx_cons, List.filter_cons]; split <;> simp [ih]
  rw [untouched, e, List.filter_map, List.map_map, ← e2 _ Q 0, List.map_map]
  refine congrArg _ (List.filter_congr fun q hq => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, List.all_eq_true, decide_eq_true_eq, zipSelf]
  constructor
  · intro h
    exact (hp q).1 (h _ (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem hq), rfl⟩) (hl q))
  · intro h p hm ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hj
      rw [hl] at ht
      have h1 := List.mem_zipIdx_iff_getElem?.1 hq
      have h2 := List.mem_zipIdx_iff_getElem?.1 hq'
      rw [Option.some.inj ht, h1] at h2
      refine (hp q').2 ?_
      rw [← Option.some.inj h2]; exact h
    · rw [(hS j hj).1] at ht; cases ht

end One

/-! ## The theorem -/

section Merge

variable {N : HeldCols}

private theorem eachMem {α β : Type} {R : α → β → Prop} {p : α × β} : ∀ {l : List α} {m : List β}, Each R l m → p ∈ l.zip m → R p.1 p.2
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, h, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact eachMem h.2 hm

theorem target_none {t : Target} (ht : ∀ c ∈ t.cols, N.lookup c.id = none) {o l r} (h : Scan.Ev M x o t.scan (.ok l)) (hr : r ∈ l) :
    ∀ i n, N.lookup i = some n → r i = none := fun i n hn => target_only h hr fun c hc e => by rw [← e, ht c hc] at hn; cases hn

theorem with_widened {a : Asn} (b : Asn) (ha : ∀ i n, N.lookup i = some n → a i = none) : a.with (widened V N b) = widened V N (a.with b) := by
  funext i
  simp only [Asn.with, widened]
  cases hl : N.lookup i with
  | some n => simp only [ha i n hl, Option.or_none]
  | none => rfl

theorem onEach_moved [M.Whole] {on on' : Expr} {a : Asn} {rs : List Asn} {res} (hc : Ctx.Keeps V x y) (hr : Expr.Reads V N false on on')
    (ha : ∀ i n, N.lookup i = some n → a i = none) (h : OnEach.Ev (M.reading V) x .empty (some on) a rs res) :
    OnEach.Ev M y .empty (some on') a (rs.map (widened V N)) res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (by rw [with_widened _ ha]; exact h1.reads hc hr (agree_widened _ _ _)) (onEach_moved hc hr ha h2)
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) (by rw [with_widened _ ha]; exact h1.reads hc hr (agree_widened _ _ _))

theorem source_moved [M.Whole] {s b j : Scan} {ss : List Asn} (hc : Ctx.Keeps V x y) (h1 : Scan.Reads V s b) (h2 : Tower V N b j) (hw : Widens N s.head j.head)
    (h : Source (M.reading V) x s ss) : Source M y j (ss.map (widened V N)) := by
  obtain ⟨l, h, rfl⟩ := h
  refine ⟨_, h2.ev hc (h.reads hc h1), ?_⟩
  simp only [List.map_map]
  exact List.map_congr_left fun r _ => (widens_only hw r).symm

variable {ι : Type} {h : Head} {js : List (Joined ι)} {ns : List Nat}

private theorem zip_moved : (js.map (Joined.moved V N h)).zip ns = (js.zip ns).map fun p => (p.1.moved V N h, p.2) := by
  rw [List.zip_map_left]; rfl

variable [DecidableEq ι]

theorem clash_moved {cs ds : List Clause} (hr : Each (Clause.Reads V N) cs ds) (hc : Clash ds (js.map (Joined.moved V N h)) ns) : Clash cs js ns := by
  obtain ⟨i, ⟨p, hp, h1, h2⟩, h3⟩ := hc
  rw [zip_moved] at hp h3
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  refine ⟨i, ⟨q, hq, h1, ?_⟩, ?_⟩
  · rcases written_reads hr q.2 with ⟨_, h4⟩ | ⟨_, _, _, _, _, h4, _⟩
    · rw [h4] at h2; cases h2
    · rw [h4]; rfl
  · rw [List.filter_map, List.length_map] at h3; exact h3

theorem twice_moved (ht : Twice js ns) : Twice (js.map (Joined.moved V N h)) ns := by
  obtain ⟨i, ⟨p, hp, h1⟩, h2⟩ := ht
  refine ⟨i, ⟨(p.1.moved V N h, p.2), by rw [zip_moved]; exact List.mem_map.2 ⟨p, hp, rfl⟩, h1⟩, ?_⟩
  rw [List.filter_map, List.length_map]; exact h2

theorem untouched_moved (ts : List (Asn × ι)) : untouched ts (js.map (Joined.moved V N h)) ns = untouched ts js ns := by
  simp only [untouched, zip_moved, List.all_map]; rfl

end Merge

/-- **A MERGE that reads variables**: the case of `Dml.Ev.reads` that has a source of its own. -/
theorem Dml.Ev.readsMerge [M.Whole] {t : Target} {N : HeldCols} {s b j : Scan} {on on' : Expr} {cs ds : List Clause} {res}
    (he : Dml.Ev (M.reading V) x t (.merge s on cs) res) (hc : Ctx.Keeps V x y) (htn : V t.name = none) (hV : V Core.workName = none)
    (h1 : Scan.Reads V s b) (h2 : Tower V N b j) (hw : Widens N s.head j.head) (ht : ∀ c ∈ t.cols, N.lookup c.id = none)
    (h3 : Expr.Reads V N false on on') (h4 : Each (Clause.Reads V N) cs ds) :
    Dml.Ev M y t (.merge j on' ds) res ∨ ∃ e, res = .error e ∧ Dml.Idle (M.reading V) x (.merge s on cs) e := by
  have scan {res} (h : Scan.Ev (M.reading V) x .empty t.scan res) : Scan.Ev M y .empty t.scan res := h.reads hc (Target.scan_reads htn)
  have hits {ts ss hits} (hts : Scan.Ev (M.reading V) x .empty t.scan (.ok ts))
      (h : Each (fun r bs => OnEach.Ev (M.reading V) x .empty (some on) r ss (.ok bs)) ts hits) :
      Each (fun r bs => OnEach.Ev M y .empty (some on') r (ss.map (widened V N)) (.ok bs)) ts hits :=
    eachImp (fun r hr _ h => onEach_moved hc h3 (target_none ht hts hr) h) h
  have hids : ∀ i ∈ t.scan.head.ids, N.lookup i = none := fun i hi => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
    exact ht c (List.mem_filter.1 hc).1
  have hj {ts ss hits} (hts : Scan.Ev (M.reading V) x .empty t.scan (.ok ts)) :
      joined t.scan.head j.head ts.zipIdx (ss.map (widened V N)) hits = (joined t.scan.head s.head ts.zipIdx ss hits).map (Joined.moved V N j.head) :=
    joined_moved hw (fun a ha => target_none ht hts (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha))) hids _ _
  have chosen {ts : List (Asn × Nat)} {ss hits} {a : Joined Nat} (ha : a ∈ joined t.scan.head s.head ts ss hits) {res}
      (h : Chosen.Ev (M.reading V) x a.row (clausesFor a.side cs) res) : Chosen.Ev M y (a.moved V N j.head).row (clausesFor (a.moved V N j.head).side ds) res :=
    h.reads hc (agree_moved hV hw ha (by by_cases h : a.side = .target <;> simp [h])) (clauses_each h4 a.side)
  have sided {a : Joined Nat} {side : Side} (h : a.side = side) : side = .target ∨ a.side ≠ .target := by
    subst h; by_cases h : a.side = .target <;> simp [h]
  have wrote {ts : List (Asn × Nat)} {ss hits ns ws} (hn : Each (fun j n => Chosen.Ev (M.reading V) x j.row (clausesFor j.side cs) (.ok n)) (joined t.scan.head s.head ts ss hits) ns)
      (h : Each (fun p v => Wrote (M.reading V) x cs p.1.row p.2 v) ((joined t.scan.head s.head ts ss hits).zip ns) ws) :
      Each (fun p v => Wrote M y ds p.1.row p.2 v) (((joined t.scan.head s.head ts ss hits).map (Joined.moved V N j.head)).zip ns) ws := by
    rw [zip_moved]
    refine eachMap (fun p hp v h => ?_) h
    unfold Wrote at h ⊢
    rcases written_reads h4 p.2 with ⟨e1, e2⟩ | ⟨c, as, bs, _, hl, e1, e2, r1⟩
    · rw [e1] at h; simp only [e2]; exact h
    · rw [e1] at h
      obtain ⟨vs, rfl, h⟩ := h
      simp only [e2]
      exact ⟨vs, rfl, h.reads hc r1 (agree_moved hV hw (List.of_mem_zip hp).1 (sided (chosen_lookup (eachMem hn hp) hl).symm))⟩
  have early {ts : List (Asn × Nat)} {ss hits} {a : Joined Nat} (ha : a ∈ joined t.scan.head s.head ts ss hits) {c q p e} (hm : c ∈ cs) (hq : q ∈ c.cond :: c.values)
      (hp : Apart (M.reading V) q p) (he : Expr.Ev (M.reading V) x .empty a.row p (.error e)) :
      (∃ d ∈ ds, ∃ q', (q = c.cond → q' = d.cond) ∧ (q ∈ c.values → q' ∈ d.values ∨ q' = d.cond) ∧ q' ∈ d.cond :: d.values ∧
        ∃ p', Apart M q' p' ∧ Expr.Ev M y .empty (a.moved V N j.head).row p' (.error e)) ∨ Dml.Idle (M.reading V) x (.merge s on cs) e := by
    by_cases hs : c.side = .target ∨ a.side ≠ .target
    · left
      obtain ⟨d, hd, r1⟩ := eachFind h4 hm
      have fin {q'} (r2 : Expr.Reads V (N.at c.side) false q q') : ∃ p', Apart M q' p' ∧ Expr.Ev M y .empty (a.moved V N j.head).row p' (.error e) := by
        exact hp.withTables (hc.holding (agree_moved hV hw ha hs)) (fun h6 => he.reads hc h6 (agree_moved hV hw ha hs)) (fun _ _ _ _ e => he.readsInside hc rfl e (agree_moved hV hw ha hs)) r2
      by_cases hqc : q = c.cond
      · subst hqc
        exact ⟨d, hd, d.cond, fun _ => rfl, fun _ => .inr rfl, List.mem_cons_self, fin r1.cond⟩
      · have hv := (List.mem_cons.1 hq).resolve_left hqc
        cases r1.values with
        | cons _ r3 =>
          obtain ⟨q', h5, h6⟩ := r3.mem hv
          exact ⟨d, hd, q', fun h => (hqc h).elim, fun _ => .inl h5, List.mem_cons_of_mem _ h5, fin h6⟩
    · exact .inr (.clause hm (fun h => hs (.inl h)) hq hp he)
  cases he with
  | merge a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    subst a5
    refine .inl (.merge (scan a1) a2 (source_moved hc h1 h2 hw a3) (hits a1 a4) (hj a1).symm (eachMap (fun a ha n h => chosen ha h) a6) (wrote a6 a7)
      (fun h => a8 (clash_moved h4 h)) a9 ?_ a11)
    rw [untouched_moved]; exact a10
  | mergeMany a1 a2 => exact .inl (.mergeMany (scan a1) a2)
  | mergeSource a1 a2 => exact .inl (.mergeSource (scan a1) (h2.err (a2.reads hc h1)))
  | mergeOn a1 a2 a3 a4 => exact .inl (.mergeOn (scan a1) (source_moved hc h1 h2 hw a2) a3 (onEach_moved hc h3 (target_none ht a1 a3) a4))
  | mergeCond a1 a2 a3 a4 a5 =>
    exact .inl (.mergeCond (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (by rw [hj a1]; exact List.mem_map_of_mem a4) (chosen a4 a5))
  | mergeCondEarly a1 a2 a3 a4 a5 a6 a7 =>
    rcases early a4 a5 List.mem_cons_self a6 a7 with ⟨d, hd, q', h5, _, _, p', h6, h7⟩ | h
    · cases h5 rfl
      exact .inl (.mergeCondEarly (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (by rw [hj a1]; exact List.mem_map_of_mem a4) hd h6 h7)
    · exact .inr ⟨_, rfl, h⟩
  | mergeErr a1 a2 a3 a4 a5 a6 a7 a8 =>
    subst a4
    rcases written_reads h4 _ with ⟨e1, _⟩ | ⟨c, as, bs, _, hl, e1, e2, r1⟩
    · rw [e1] at a7; cases a7
    · rw [e1] at a7; cases a7
      exact .inl (.mergeErr (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (hj a1).symm (eachMap (fun a ha n h => chosen ha h) a5)
        (by rw [zip_moved]; exact List.mem_map_of_mem a6) e2
        (a8.reads hc r1 (agree_moved hV hw (List.of_mem_zip a6).1 (sided (chosen_lookup (eachMem a5 a6) hl).symm))))
  | mergeEarly a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    subst a4
    rcases early a6 a7 (List.mem_cons_of_mem _ a8) a9 a10 with ⟨d, hd, q', _, h5, _, p', h6, h7⟩ | h
    · rcases h5 a8 with h5 | rfl
      · exact .inl (.mergeEarly (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (hj a1).symm (eachMap (fun a ha n h => chosen ha h) a5)
          (List.mem_map_of_mem a6) hd h5 h6 h7)
      · exact .inl (.mergeCondEarly (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (by rw [hj a1]; exact List.mem_map_of_mem a6) hd h6 h7)
    · exact .inr ⟨_, rfl, h⟩
  | mergeUnfit a1 a2 a3 a4 a5 a6 a7 =>
    subst a4
    exact .inl (.mergeUnfit (scan a1) (source_moved hc h1 h2 hw a2) (hits a1 a3) (hj a1).symm (eachMap (fun a ha n h => chosen ha h) a5) (wrote a5 a6)
      (a7.imp (fun h => ⟨twice_moved h.1, h.2⟩) id))
  | scanErr _ a1 => exact .inl (.scanErr nofun (scan a1))

/-! ### UPDATE and DELETE with the one row of the variables -/

section Alone

variable {N : HeldCols} {t : Target}

private theorem eachMem_left {α β : Type} {R : α → β → Prop} {a : α} : ∀ {l : List α} {m : List β}, Each R l m → a ∈ l → ∃ b, (a, b) ∈ l.zip m ∧ R a b
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => h.elim
  | _ :: _, b :: _, h, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨c, hc, h2⟩ := eachMem_left h.2 hm; exact ⟨c, List.mem_cons_of_mem _ hc, h2⟩

/-- The rows, the values of the condition and the new rows as one list. -/
private theorem lines_of {R : Asn → Value → Prop} {S : Asn × Value → List Value → Prop} {ts vs new} (h1 : Each R ts vs) (h2 : Each S (ts.zip vs) new) :
    ∃ Q : List Line, ts = Q.map (·.1) ∧ vs = Q.map (·.2.1) ∧ new = Q.map (·.2.2) ∧ ∀ q ∈ Q, R q.1 q.2.1 ∧ S (q.1, q.2.1) q.2.2 := by
  induction ts generalizing vs new with
  | nil => cases vs with
    | nil => cases new with | nil => exact ⟨[], rfl, rfl, rfl, nofun⟩ | cons => exact h2.elim
    | cons => exact h1.elim
  | cons a ts ih => cases vs with
    | nil => exact h1.elim
    | cons v vs => cases new with
      | nil => exact h2.elim
      | cons w new =>
        obtain ⟨Q, rfl, rfl, rfl, h3⟩ := ih h1.2 h2.2
        exact ⟨(a, v, w) :: Q, rfl, rfl, rfl, List.forall_mem_cons.2 ⟨⟨h1.1, h2.1⟩, h3⟩⟩

private theorem lines_only {R : Asn → Value → Prop} {ts vs} (h1 : Each R ts vs) :
    ∃ Q : List Line, ts = Q.map (·.1) ∧ vs = Q.map (·.2.1) ∧ ∀ q ∈ Q, R q.1 q.2.1 := by
  obtain ⟨q, rfl, rfl, h⟩ := eachZip h1
  refine ⟨q.map fun p => (p.1, p.2, []), ?_, ?_, ?_⟩
  · simp only [List.map_map]; rfl
  · simp only [List.map_map]; rfl
  · intro p hp; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp; exact h u hu

private theorem split_perm {α : Type} (p : α → Prop) [DecidablePred p] : ∀ l : List α, l.Perm ((l.filter fun a => ¬ p a) ++ l.filter fun a => p a)
  | [] => .nil
  | a :: l => by
    have ih := split_perm p l
    by_cases h : p a
    · simp only [List.filter_cons, h, not_true, decide_false, decide_true, Bool.false_eq_true, ite_true, ite_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, h, not_false_eq_true, decide_false, decide_true, Bool.false_eq_true, ite_true, ite_false, List.cons_append]
      exact ih.cons a

theorem row_ok [M.Whole] {r : Asn} (hc : Ctx.Keeps V x y) : ∀ {cs : List (Col × Option Expr)} {es vs}, Row.Reads V N cs es → Each (NewValue (M.reading V) x r (some (.bool true))) cs vs →
    Exprs.Ev M y .empty (widened V N r) es (.ok vs)
  | [], _, vs, .nil, h => by cases vs with | nil => exact .nil | cons => exact h.elim
  | _ :: _, _, [], _, h => h.elim
  | _ :: _, _, _ :: _, .keep hn hr, h => .cons (.col (by simp only [widened, hn]; exact h.1)) (row_ok hc hr h.2)
  | _ :: _, _, _ :: _, .set h1 hr, h => .cons (Expr.Ev.reads (by simpa only [NewValue, ite_true] using h.1) hc h1 (agree_widened _ _ _)) (row_ok hc hr h.2)

theorem row_mem {a : Expr} : ∀ {cs : List (Col × Option Expr)} {es}, Row.Reads V N cs es → some a ∈ cs.map (·.2) → ∃ b ∈ es, Expr.Reads V N false a b
  | _, _, .keep _ hr, h => by
    obtain ⟨b, hb, h⟩ := row_mem hr ((List.mem_cons.1 h).resolve_left nofun); exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  | _, _, .set h1 hr, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := row_mem hr h; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- A row that is not changed has the values it had. -/
theorem row_kept {r : Asn} {v : Value} (hv : v ≠ some (.bool true)) : ∀ {cs : List Col} {ss : List (Option Expr)} {vs}, ss.length = cs.length →
    Each (NewValue M x r v) (cs.zip ss) vs → r.vals (cs.map (·.id)) = some vs
  | [], _, vs, _, h => by cases vs with | nil => rfl | cons => exact h.elim
  | _ :: _, [], _, hl, _ => by cases hl
  | c :: cs, s :: ss, [], _, h => h.elim
  | c :: cs, s :: ss, w :: vs, hl, h => by
    have h1 : r c.id = some w := by
      have := h.1
      cases s with
      | none => exact this
      | some e => simpa only [NewValue, hv, ite_false] using this
    have h2 := row_kept hv (Nat.succ.inj hl) h.2
    simp only [Asn.vals] at h2 ⊢
    simp only [List.map_cons, List.mapM_cons, h1, h2]; rfl

private theorem alone_with {a : Asn} (ha : ∀ i n, N.lookup i = some n → a i = none) : a.with (widened V N .empty) = widened V N a := by
  rw [with_widened _ ha]; rfl

theorem alone_source {g : Head} {j : Scan} (hc : Ctx.Keeps V x y) (h : Tower V N (.singleRow g) j) (hw : Widens N ⟨[], false, []⟩ j.head) :
    Source M y j [widened V N .empty] := by
  refine ⟨_, h.ev hc .singleRow, ?_⟩
  simp only [List.map_cons, List.map_nil]
  rw [widens_only hw]
  congr 2

variable {g : Head} {j : Scan} {c d : Expr} {act : Option (List Expr)}

/-- What the parts of the MERGE are when the condition has a value for every row. -/
private theorem alone_parts [M.Whole] (hc : Ctx.Keeps V x y) (ht : ∀ c ∈ t.cols, N.lookup c.id = none) (hr : Expr.Reads V N false c d) {Q : List Line}
    (hts : Scan.Ev (M.reading V) x .empty t.scan (.ok (Q.map (·.1)))) (h : ∀ q ∈ Q, Expr.Ev (M.reading V) x .empty q.1 c (.ok q.2.1)) :
    Each (fun r bs => OnEach.Ev M y .empty (some d) r [widened V N .empty] (.ok bs)) (Q.map (·.1)) (Q.map fun q => [decide (q.2.1 = yesV)]) :=
  eachMaps fun q hq => .cons (by
    rw [alone_with (target_none ht hts (List.mem_map_of_mem hq))]
    exact (h q hq).reads hc hr (agree_widened _ _ _)) .nil

theorem alone_cond [M.Whole] (hc : Ctx.Keeps V x y) (htn : V t.name = none) (h1 : Tower V N (.singleRow g) j) (hw : Widens N ⟨[], false, []⟩ j.head)
    (ht : ∀ c ∈ t.cols, N.lookup c.id = none) (hr : Expr.Reads V N false c d) {ts r e ds} (hts : Scan.Ev (M.reading V) x .empty t.scan (.ok ts)) (hm : r ∈ ts)
    (h : Expr.Ev (M.reading V) x .empty r c (.error e)) : Dml.Ev M y t (.merge j d ds) (.error e) :=
  .mergeOn (hts.reads hc (Target.scan_reads htn)) (alone_source hc h1 hw) hm (.err List.mem_cons_self (by
    rw [alone_with (target_none ht hts hm)]
    exact h.reads hc hr (agree_widened _ _ _)))

end Alone

/-- **An UPDATE without a source that reads variables**, written as a MERGE with their one row. -/
theorem Dml.Ev.readsUpdate [M.Whole] {t : Target} {N : HeldCols} {g : Head} {j : Scan} {c d : Expr} {ss : List (Option Expr)} {es : List Expr} {res}
    (he : Dml.Ev (M.reading V) x t (.update c ss) res) (hc : Ctx.Keeps V x y) (htn : V t.name = none)
    (h1 : Tower V N (.singleRow g) j) (hw : Widens N ⟨[], false, []⟩ j.head) (ht : ∀ c ∈ t.cols, N.lookup c.id = none)
    (h2 : Expr.Reads V N false c d) (h3 : Row.Reads V N (t.cols.zip ss) es) (hl : ss.length = t.cols.length) :
    Dml.Ev M y t (.merge j d [⟨.both, always, some es⟩]) res ∨ Dml.Ev M y t (.merge j d [⟨.both, always, some es⟩]) (.error (.size .rowNumber)) ∨
      ∃ e, res = .error e ∧ Dml.Idle (M.reading V) x (.update c ss) e := by
  have scan {res} (h : Scan.Ev (M.reading V) x .empty t.scan res) : Scan.Ev M y .empty t.scan res := h.reads hc (Target.scan_reads htn)
  have wrote {Q : List Line} (hts : Scan.Ev (M.reading V) x .empty t.scan (.ok (Q.map (·.1))))
      (h : ∀ q ∈ Q, Each (NewValue (M.reading V) x q.1 q.2.1) (t.cols.zip ss) q.2.2) (q) (hq : q ∈ Q) (hy : q.2.1 = yesV) (fs) (hf : some es = some fs) :
      Exprs.Ev M y .empty (q.1.with (widened V N .empty)) fs (.ok q.2.2) := by
    cases hf
    rw [alone_with (target_none ht hts (List.mem_map_of_mem hq))]
    have h4 := h q hq
    rw [hy] at h4
    exact row_ok hc h3 h4
  cases he with
  | @update _ _ ts vs new rows a1 a2 a3 a4 a5 =>
    obtain ⟨Q, rfl, rfl, rfl, hQ⟩ := lines_of a2 a3
    by_cases hi : Core.InInt64 (Q.map (·.1)).length
    · obtain ⟨S, hS, hj⟩ := lines_joined t.scan.head j.head (widened V N .empty) Q
      obtain ⟨ws, hw1, hw2⟩ := lines_wrote (M := M) (y := y) (act := some es) (n := nullRow j.head) hS (wrote a1 fun q hq => (hQ q hq).2)
      refine .inl (.merge (scan a1) hi (alone_source hc h1 hw) (alone_parts hc ht h2 a1 fun q hq => (hQ q hq).1) hj.symm (lines_chosen (act := some es)) hw1
        (lines_at_most hS _) ?_ (old := (Q.filter fun q => ¬ q.2.1 = yesV).map (·.2.2)) ?_ ?_)
      · rw [hw2]
        intro r hr
        simp only [Option.isSome_some, ite_true] at hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        obtain ⟨hq, hy⟩ := List.mem_filter.1 hq
        refine a4 (q.2.1, q.2.2) ?_ (by simpa using hy)
        rw [List.zip_map']
        exact List.mem_map.2 ⟨q, hq, rfl⟩
      · rw [lines_untouched hS]
        refine eachMaps fun q hq => ?_
        obtain ⟨hq, hy⟩ := List.mem_filter.1 hq
        exact row_kept (by simpa using hy) hl (hQ q hq).2
      · rw [hw2]
        simp only [Option.isSome_some, ite_true, ← List.map_append]
        exact a5.trans ((split_perm (fun q : Line => q.2.1 = yesV) Q).map _)
    · exact .inr (.inl (.mergeMany (scan a1) hi))
  | updateCond a1 a2 a3 => exact .inl (alone_cond hc htn h1 hw ht h2 a1 a2 a3)
  | updateErr a1 a2 a3 a4 a5 =>
    obtain ⟨Q, rfl, rfl, hQ⟩ := lines_only a2
    obtain ⟨S, hS, hj⟩ := lines_joined t.scan.head j.head (widened V N .empty) Q
    rw [List.zip_map'] at a3
    obtain ⟨q, hq, e⟩ := List.mem_map.1 a3
    obtain ⟨rfl, hy⟩ := Prod.mk.inj e
    obtain ⟨i, hi⟩ := line_mem (W := widened V N .empty) (S := S) (n := nullRow j.head) hq hy
    obtain ⟨b, hb, r1⟩ := row_mem h3 a4
    refine .inl (.mergeErr (scan a1) (alone_source hc h1 hw) (alone_parts hc ht h2 a1 hQ) hj.symm (lines_chosen (act := some es)) hi rfl (.err hb ?_))
    rw [alone_with (target_none ht a1 (List.mem_map_of_mem hq))]
    exact a5.reads hc r1 (agree_widened _ _ _)
  | updateEarly _ _ _ a4 a5 a6 => exact .inr (.inr ⟨_, rfl, .update (by
      obtain ⟨p, hp, e⟩ := List.mem_map.1 a4
      rw [← e]; exact (List.of_mem_zip hp).2) a5 a6⟩)
  | updateBad a1 a2 a3 a4 =>
    obtain ⟨Q, rfl, rfl, hQ⟩ := lines_only a2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 a3
    exact .inr (.inr ⟨_, rfl, .condition (hQ q hq) a4⟩)
  | updateUnfit a1 a2 a3 a4 a5 =>
    obtain ⟨Q, rfl, rfl, rfl, hQ⟩ := lines_of a2 a3
    obtain ⟨S, hS, hj⟩ := lines_joined t.scan.head j.head (widened V N .empty) Q
    obtain ⟨ws, hw1, hw2⟩ := lines_wrote (M := M) (y := y) (act := some es) (n := nullRow j.head) hS (wrote a1 fun q hq => (hQ q hq).2)
    refine .inl (.mergeUnfit (scan a1) (alone_source hc h1 hw) (alone_parts hc ht h2 a1 fun q hq => (hQ q hq).1) hj.symm (lines_chosen (act := some es)) hw1
      (.inr ⟨⟨_, ?_, a5⟩, rfl⟩))
    rw [List.zip_map'] at a4
    obtain ⟨q, hq, e⟩ := List.mem_map.1 a4
    obtain ⟨hy, rfl⟩ := Prod.mk.inj e
    rw [hw2]
    simp only [Option.isSome_some, ite_true]
    exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa using hy⟩, rfl⟩
  | scanErr _ a1 => exact .inl (.scanErr nofun (scan a1))

/-- **A DELETE that reads variables**, written as a MERGE with their one row. -/
theorem Dml.Ev.readsDelete [M.Whole] {t : Target} {N : HeldCols} {g : Head} {j : Scan} {c d : Expr} {res}
    (he : Dml.Ev (M.reading V) x t (.delete c) res) (hc : Ctx.Keeps V x y) (htn : V t.name = none)
    (h1 : Tower V N (.singleRow g) j) (hw : Widens N ⟨[], false, []⟩ j.head) (ht : ∀ c ∈ t.cols, N.lookup c.id = none) (h2 : Expr.Reads V N false c d) :
    Dml.Ev M y t (.merge j d [⟨.both, always, none⟩]) res ∨ Dml.Ev M y t (.merge j d [⟨.both, always, none⟩]) (.error (.size .rowNumber)) ∨
      ∃ e, res = .error e ∧ Dml.Idle (M.reading V) x (.delete c) e := by
  have scan {res} (h : Scan.Ev (M.reading V) x .empty t.scan res) : Scan.Ev M y .empty t.scan res := h.reads hc (Target.scan_reads htn)
  cases he with
  | @delete _ ts vs kept rows a1 a2 a3 a4 =>
    obtain ⟨Q, rfl, rfl, hQ⟩ := lines_only a2
    by_cases hi : Core.InInt64 (Q.map (·.1)).length
    · obtain ⟨S, hS, hj⟩ := lines_joined t.scan.head j.head (widened V N .empty) Q
      obtain ⟨ws, hw1, hw2⟩ := lines_wrote (M := M) (y := y) (Q := Q) (W := widened V N .empty) (act := none) (n := nullRow j.head) hS nofun
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hw2
      refine .inl (.merge (scan a1) hi (alone_source hc h1 hw) (alone_parts hc ht h2 a1 hQ) hj.symm (lines_chosen (act := none)) hw1
        (lines_at_most hS _) (by rw [hw2]; nofun) (old := kept) ?_ (by rw [hw2, List.append_nil]; exact a4))
      rw [lines_untouched hS]
      rw [List.zip_map', List.filter_map, List.map_map] at a3
      exact a3
    · exact .inr (.inl (.mergeMany (scan a1) hi))
  | deleteCond a1 a2 a3 => exact .inl (alone_cond hc htn h1 hw ht h2 a1 a2 a3)
  | deleteBad a1 a2 a3 a4 =>
    obtain ⟨Q, rfl, rfl, hQ⟩ := lines_only a2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 a3
    exact .inr (.inr ⟨_, rfl, .deleted (hQ q hq) a4⟩)
  | scanErr _ a1 => exact .inl (.scanErr nofun (scan a1))

/-! ### Every statement -/

theorem Sets.Reads.values [M.Whole] {r : Asn} {v : Value} (hc : Ctx.Keeps V x y) : ∀ {ss ts} {cs : List Col} {vs}, Sets.Reads V ss ts →
    Each (NewValue (M.reading V) x r v) (cs.zip ss) vs → Each (NewValue M y r v) (cs.zip ts) vs
  | _, _, [], [], _, _ => trivial
  | _, _, [], _ :: _, _, h => h.elim
  | _, _, _ :: _, [], .nil, _ => trivial
  | _, _, _ :: _, _ :: _, .nil, h => h.elim
  | _, _, _ :: _, [], .keep _, h => h.elim
  | _, _, _ :: _, [], .set _ _, h => h.elim
  | _, _, _ :: _, _ :: _, .keep hr, h => ⟨h.1, hr.values hc h.2⟩
  | _, _, _ :: _, _ :: _, .set h1 hr, h => ⟨by
      have h2 := h.1
      simp only [NewValue] at h2 ⊢
      split
      · rename_i hv; rw [ite_eq_left hv] at h2; exact h2.reads hc h1 (.refl _ _)
      · rename_i hv; rw [ite_eq_right hv] at h2; exact h2, hr.values hc h.2⟩

theorem Sets.Reads.mem {a : Expr} : ∀ {ss ts} {cs : List Col}, Sets.Reads V ss ts → some a ∈ (cs.zip ss).map (·.2) →
    ∃ b, some b ∈ (cs.zip ts).map (·.2) ∧ Expr.Reads V [] false a b
  | _, _, [], _, h => by simp at h
  | _, _, _ :: _, .nil, h => by simp at h
  | _, _, _ :: _, .keep hr, h => by
    obtain ⟨b, hb, h⟩ := hr.mem ((List.mem_cons.1 h).resolve_left nofun); exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  | _, _, _ :: _, .set h1 hr, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := hr.mem h; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- **A statement that reads variables, and the statement over their tables.** `Dml.Ev (M.reading V)` is the statement as it is written:
reading a variable gives its value. Every outcome of it is one of the rewritten statement. There are two exceptions: the rewritten
statement may fail because the table has more rows than INT64 can count, and the errors of `Dml.Idle` are not claimed.

題名: 変数を読む、行を変える文に許される結果は、変数のテーブルを読む形に書き直した文にも許される。書き直した文が行の数の上限のエラーを許すときと、使わない式のエラーを除く

変数:
* `M` — 関数の意味
* `V` — 変数の型と値
* `x` — 書かれたままの文が読むテーブル
* `y` — 書き直した文が読むテーブル。変数のテーブルを含む
* `t` — 書き込み先のテーブル
* `d` — 書かれたままの文
* `d'` — 書き直した文
* `res` — 結果 -/
theorem Dml.Ev.reads [M.Whole] {t : Target} {d d' : Dml} {res} (h : Dml.Ev (M.reading V) x t d res) (hc : Ctx.Keeps V x y) (ht : V t.name = none)
    (hw : V Core.workName = none) (hr : Dml.Reads V t d d') :
    Dml.Ev M y t d' res ∨ Dml.Ev M y t d' (.error (.size .rowNumber)) ∨ ∃ e, res = .error e ∧ Dml.Idle (M.reading V) x d e := by
  have scan {res} (h : Scan.Ev (M.reading V) x .empty t.scan res) : Scan.Ev M y .empty t.scan res := h.reads hc (Target.scan_reads ht)
  cases hr with
  | insert r1 =>
    left
    cases h with
    | insert a1 a2 a3 a4 a5 => exact .insert (scan a1) a2 (a3.reads hc r1) a4 a5
    | insertErr a1 => exact .insertErr (a1.reads hc r1)
    | insertUnfit a1 a2 a3 => exact .insertUnfit (a1.reads hc r1) a2 a3
    | scanErr _ a1 => exact .scanErr nofun (scan a1)
  | update r1 r2 =>
    left
    have cond {ts : List Asn} {vs c} (h : Each (fun r v => Expr.Ev (M.reading V) x .empty r c (.ok v)) ts vs) {d} (r1 : Expr.Reads V [] false c d) :
        Each (fun r v => Expr.Ev M y .empty r d (.ok v)) ts vs := eachImp (fun _ _ _ h => h.reads hc r1 (.refl _ _)) h
    cases h with
    | update a1 a2 a3 a4 a5 => exact .update (scan a1) (cond a2 r1) (eachImp (fun _ _ _ h => r2.values hc h) a3) a4 a5
    | updateCond a1 a2 a3 => exact .updateCond (scan a1) a2 (a3.reads hc r1 (.refl _ _))
    | updateErr a1 a2 a3 a4 a5 => obtain ⟨b, hb, r3⟩ := r2.mem a4; exact .updateErr (scan a1) (cond a2 r1) a3 hb (a5.reads hc r3 (.refl _ _))
    | updateEarly a1 a2 a3 a4 a5 a6 =>
      obtain ⟨b, hb, r3⟩ := r2.mem a4
      obtain ⟨q, h5, h6⟩ := a5.withTables (hc.holding (.refl .empty _)) (fun h6 => a6.reads hc h6 (.refl _ _)) (fun _ _ _ _ e => a6.readsInside hc rfl e (.refl _ _)) r3
      exact .updateEarly (scan a1) (cond a2 r1) a3 hb h5 h6
    | updateBad a1 a2 a3 a4 => exact .updateBad (scan a1) (cond a2 r1) a3 a4
    | updateUnfit a1 a2 a3 a4 a5 => exact .updateUnfit (scan a1) (cond a2 r1) (eachImp (fun _ _ _ h => r2.values hc h) a3) a4 a5
    | scanErr _ a1 => exact .scanErr nofun (scan a1)
  | delete r1 =>
    left
    cases h with
    | delete a1 a2 a3 a4 => exact .delete (scan a1) (eachImp (fun _ _ _ h => h.reads hc r1 (.refl _ _)) a2) a3 a4
    | deleteCond a1 a2 a3 => exact .deleteCond (scan a1) a2 (a3.reads hc r1 (.refl _ _))
    | deleteBad a1 a2 a3 a4 => exact .deleteBad (scan a1) (eachImp (fun _ _ _ h => h.reads hc r1 (.refl _ _)) a2) a3 a4
    | scanErr _ a1 => exact .scanErr nofun (scan a1)
  | truncate =>
    left
    cases h with
    | truncate => exact .truncate
    | scanErr h => exact (h rfl).elim
  | merge r1 r2 r3 r4 r5 r6 => exact (h.readsMerge hc ht hw r1 r2 r3 r4 r5 r6).imp id .inr
  | updateJoined r1 r2 r3 r4 r5 r6 => exact h.readsUpdate hc ht r1 r2 r3 r4 r5 r6
  | deleteJoined r1 r2 r3 r4 => exact h.readsDelete hc ht r1 r2 r3 r4

end Flowtract.GoogleSql.Tree
