import Flowtract.GoogleSql.Tree.Script.Translate

/-!
# Flowtract.GoogleSql.Tree.Script.Eval — the outcomes of the forms the translation uses

For every form of scan and expression that `Dml.nodes` writes: exactly which outcomes it has.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

/-! ## Lists -/

section Lists
variable {α β γ : Type}

theorem each_mapM {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m ↔ Each (fun a b => f a = some b) l m
  | [], m => by cases m <;> simp [Each]
  | a :: l, m => by
    rw [List.mapM_cons]
    cases m with
    | nil => simp only [Each, iff_false]; cases f a <;> cases l.mapM f <;> simp
    | cons b m =>
      simp only [Each, ← each_mapM (l := l)]
      cases h : f a <;> cases h' : l.mapM f <;> simp

theorem each_iff {R S : α → β → Prop} (h : ∀ a b, R a b ↔ S a b) : ∀ {l : List α} {m : List β}, Each R l m ↔ Each S l m
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | a :: _, b :: _ => and_congr (h a b) (each_iff h)

theorem each_imp {R S : α → β → Prop} : ∀ {l : List α} {m : List β}, (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → Each R l m → Each S l m
  | [], [], _, _ => trivial
  | a :: _, b :: _, h, h' => ⟨h a (by simp) b (by simp) h'.1,
      each_imp (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) h'.2⟩

theorem each_map_left {R : α → β → Prop} (f : γ → α) : ∀ {l : List γ} {m : List β}, Each R (l.map f) m ↔ Each (fun a b => R (f a) b) l m
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | _ :: _, _ :: _ => and_congr .rfl (each_map_left f)

theorem each_map_right {R : α → β → Prop} (f : γ → β) : ∀ {l : List α} {m : List γ}, Each R l (m.map f) ↔ Each (fun a b => R a (f b)) l m
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | _ :: _, _ :: _ => and_congr .rfl (each_map_right f)

theorem each_eq {f : α → β} : ∀ {l : List α} {m : List β}, Each (fun a b => b = f a) l m ↔ m = l.map f
  | [], [] => by simp [Each]
  | [], _ :: _ | _ :: _, [] => by simp [Each]
  | a :: l, b :: m => by simp [Each, each_eq (l := l)]

/-- A list of witnesses. -/
theorem each_exists {R : α → γ → Prop} {S : α → γ → β → Prop} : ∀ {l : List α} {m : List β},
    Each (fun a b => ∃ c, R a c ∧ S a c b) l m ↔ ∃ cs, Each R l cs ∧ Each (fun p b => S p.1 p.2 b) (l.zip cs) m
  | [], [] => ⟨fun _ => ⟨[], trivial, trivial⟩, fun _ => trivial⟩
  | [], b :: m => ⟨False.elim, fun ⟨cs, h1, h2⟩ => by cases cs <;> first | exact h2 | exact h1⟩
  | a :: l, [] => ⟨False.elim, fun ⟨cs, h1, h2⟩ => by cases cs <;> first | exact h1 | exact h2⟩
  | a :: l, b :: m => by
    constructor
    · rintro ⟨⟨c, h1, h2⟩, h⟩
      obtain ⟨cs, h3, h4⟩ := each_exists.1 h
      exact ⟨c :: cs, ⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨cs, h1, h2⟩
      cases cs with
      | nil => exact h1.elim
      | cons c cs => exact ⟨⟨c, h1.1, h2.1⟩, each_exists.2 ⟨cs, h1.2, h2.2⟩⟩

theorem each_mem {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ a ∈ l, ∃ b ∈ m, (a, b) ∈ l.zip m ∧ R a b
  | a :: l, b :: m, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨b, by simp, by simp, h.1⟩
    · obtain ⟨d, h1, h2, h3⟩ := each_mem h.2 c hc
      exact ⟨d, List.mem_cons_of_mem _ h1, by simp [h2], h3⟩

theorem each_zip {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ p ∈ l.zip m, R p.1 p.2
  | a :: l, b :: m, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact each_zip h.2 p hp

end Lists

/-! ## Rows -/

theorem only_of {is : List ColId} {r : Asn} {i : ColId} (h : i ∈ is) : r.only is i = r i := ite_eq_left h

theorem only_same {is js : List ColId} {r : Asn} (h : ∀ i ∈ js, i ∈ is) : Asn.Same js (r.only is) r := fun _ hi => only_of (h _ hi)

theorem of_absent : ∀ {is : List ColId} {vs : List Value} {i : ColId}, i ∉ is → Asn.of is vs i = none
  | [], _, _, _ => by simp [Asn.of, Asn.empty]
  | _ :: _, [], _, _ => by simp [Asn.of, Asn.empty]
  | c :: cs, v :: vs, i, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [Asn.of, ite_eq_right h.1, of_absent h.2]

theorem with_other {r : Asn} {is : List ColId} {vs : List Value} {i : ColId} (h : i ∉ is) : r.with (.of is vs) i = r i := by
  simp only [Asn.with, of_absent h, Option.none_or]

theorem of_some : ∀ {is : List ColId} {vs : List Value}, is.length = vs.length → ∀ {i}, i ∈ is → ∃ v, Asn.of is vs i = some v
  | c :: cs, v :: vs, hl, i, h => by
    simp only [Asn.of]
    split
    · exact ⟨v, rfl⟩
    · exact of_some (by simpa using hl) ((List.mem_cons.1 h).resolve_left ‹_›)

theorem vals_same {r r' : Asn} {is : List ColId} (h : Asn.Same is r r') : r.vals is = r'.vals is := by
  unfold Asn.vals
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (h.sub fun _ => List.mem_cons_of_mem _)]

theorem vals_of : ∀ {is : List ColId} {vs : List Value}, is.Nodup → is.length = vs.length → (Asn.of is vs).vals is = some vs
  | [], [], _, _ => rfl
  | c :: cs, v :: vs, hn, hl => by
    have h := vals_of (List.nodup_cons.1 hn).2 (by simpa using hl : cs.length = vs.length)
    have hs : Asn.Same cs (Asn.of (c :: cs) (v :: vs)) (Asn.of cs vs) := fun i hi => by
      simp only [Asn.of]; exact ite_eq_right fun e => (List.nodup_cons.1 hn).1 (by rw [← e]; exact hi)
    have h' := (vals_same hs).trans h
    unfold Asn.vals at h' ⊢
    rw [List.mapM_cons, h']
    simp [Asn.of]

theorem vals_with {r : Asn} {is : List ColId} {vs : List Value} (hn : is.Nodup) (hl : is.length = vs.length) :
    (r.with (.of is vs)).vals is = some vs := by
  rw [← vals_of hn hl]
  exact vals_same fun i hi => by obtain ⟨v, hv⟩ := of_some hl hi; simp [Asn.with, hv]

theorem vals_append {r : Asn} {is js : List ColId} : r.vals (is ++ js) = (r.vals is).bind fun a => (r.vals js).map (a ++ ·) := by
  unfold Asn.vals
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.cons_append, List.mapM_cons, List.mapM_cons, ih]
    cases r i <;> simp
    cases is.mapM r <;> simp
    cases js.mapM r <;> simp

theorem vals_length {r : Asn} {is : List ColId} {vs} (h : r.vals is = some vs) : vs.length = is.length := by
  unfold Asn.vals at h
  exact (Core.Each.length (each_mapM.1 h)).symm

variable {M : Meaning} {x : Ctx} {o : Asn}

theorem Exprs.ev_length {r : Asn} {as : List Expr} {vs} (h : Exprs.Ev M x o r as (.ok vs)) : vs.length = as.length := by
  induction as generalizing vs with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons h1 h2 => simp [ih h2]

theorem exprs_ok {r : Asn} : ∀ {as : List Expr} {vs : List Value}, Exprs.Ev M x o r as (.ok vs) ↔ Each (fun a v => Expr.Ev M x o r a (.ok v)) as vs
  | [], [] => ⟨fun _ => trivial, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (by cases h), False.elim⟩
  | _ :: _, [] => ⟨fun h => (by cases h), False.elim⟩
  | a :: as, v :: vs => ⟨fun h => (by cases h with | cons h1 h2 => exact ⟨h1, exprs_ok.1 h2⟩), fun h => .cons h.1 (exprs_ok.2 h.2)⟩

theorem exprs_err {r : Asn} {as : List Expr} {e : Err} : Exprs.Ev M x o r as (.error e) ↔ ∃ a ∈ as, Expr.Ev M x o r a (.error e) :=
  ⟨fun h => (by cases h with | err h1 h2 => exact ⟨_, h1, h2⟩), fun ⟨_, h1, h2⟩ => .err h1 h2⟩

/-! ## Scans -/

theorem delivered_hd {cs : List Col} {l l' : List Asn} : Delivered (hd cs) l l' ↔ l' = l.map (Asn.only (hd cs).ids) := by
  simp [Delivered, hd]

theorem computed_ok {cs : List (Col × Expr)} : ∀ {l k : List Asn}, Computed.Ev M x o cs l (.ok k) ↔
    Each (fun r r' => ∃ vs, Exprs.Ev M x o r (cs.map (·.2)) (.ok vs) ∧ r' = r.with (.of (cs.map (·.1.id)) vs)) l k
  | [], [] => ⟨fun _ => trivial, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (by cases h), False.elim⟩
  | _ :: _, [] => ⟨fun h => (by cases h), False.elim⟩
  | r :: l, r' :: k => ⟨fun h => by cases h with | cons h1 h2 => exact ⟨⟨_, h1, rfl⟩, computed_ok.1 h2⟩,
      fun ⟨⟨vs, h1, h2⟩, h3⟩ => h2 ▸ .cons h1 (computed_ok.2 h3)⟩

theorem computed_err {cs : List (Col × Expr)} {l : List Asn} {e : Err} : Computed.Ev M x o cs l (.error e) ↔
    ∃ r ∈ l, Exprs.Ev M x o r (cs.map (·.2)) (.error e) :=
  ⟨fun h => (by cases h with | err h1 h2 => exact ⟨_, h1, h2⟩), fun ⟨_, h1, h2⟩ => .err h1 h2⟩

/-- 意味: 列を計算する走査の結果。行ごとに、式の値の並びがある。 -/
theorem project_ok {cs : List Col} {ps : List (Col × Expr)} {i : Scan} {l' : List Asn} :
    Scan.Ev M x o (.project (hd cs) ps i) (.ok l') ↔ ∃ l, Scan.Ev M x o i (.ok l) ∧
      Each (fun r r' => ∃ vs, Exprs.Ev M x o r (ps.map (·.2)) (.ok vs) ∧ r' = (r.with (.of (ps.map (·.1.id)) vs)).only (hd cs).ids) l l' := by
  constructor
  · intro h
    cases h with
    | project h1 h2 h3 =>
      rw [delivered_hd] at h3; subst h3
      refine ⟨_, h1, (each_map_right _).2 (each_imp ?_ (computed_ok.1 h2))⟩
      rintro r _ r' _ ⟨vs, h, rfl⟩; exact ⟨vs, h, rfl⟩
  · rintro ⟨l, h1, h2⟩
    obtain ⟨vs, h3, h4⟩ := each_exists.1 h2
    refine .project h1 (k := (l.zip vs).map fun p => p.1.with (.of (ps.map (·.1.id)) p.2)) (computed_ok.2 (each_exists.2 ⟨vs, h3, each_eq.2 rfl⟩)) (delivered_hd.2 ?_)
    rw [each_eq (f := fun p : Asn × List Value => (p.1.with (.of (ps.map (·.1.id)) p.2)).only (hd cs).ids)] at h4
    rw [h4, List.map_map]; rfl

theorem project_err {h : Head} {ps : List (Col × Expr)} {i : Scan} {e : Err} :
    Scan.Ev M x o (.project h ps i) (.error e) ↔ Scan.Ev M x o i (.error e) ∨
      ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ r ∈ l, Exprs.Ev M x o r (ps.map (·.2)) (.error e) := by
  constructor
  · intro h
    cases h with
    | projectErr h1 h2 => exact .inr ⟨_, h1, computed_err.1 h2⟩
    | input h1 h2 => rw [Scan.inputs, List.mem_singleton] at h1; subst h1; exact .inl h2
  · rintro (h | ⟨l, h1, h2⟩)
    · exact .input (by simp [Scan.inputs]) h
    · exact .projectErr h1 (computed_err.2 h2)

/-- 意味: 値 `vs` の条件が TRUE の行。 -/
def held {α : Type} (l : List α) (vs : List Value) : List α := ((l.zip vs).filter (·.2 = some (.bool true))).map (·.1)

theorem keep_ok {p : Expr} : ∀ {l k : List Asn}, Keep.Ev M x o (some p) l (.ok k) ↔
    ∃ vs, Each (fun r v => Expr.Ev M x o r p (.ok v)) l vs ∧ k = held l vs
  | [], k => ⟨fun h => by cases h; exact ⟨[], trivial, rfl⟩, fun ⟨vs, _, h⟩ => by rw [h]; exact .nil⟩
  | r :: l, k => by
    constructor
    · intro h
      cases h with
      | yes h1 h2 => obtain ⟨vs, h3, rfl⟩ := keep_ok.1 h2; exact ⟨_ :: vs, ⟨h1, h3⟩, by simp [held]⟩
      | no h1 hv h2 => obtain ⟨vs, h3, rfl⟩ := keep_ok.1 h2; exact ⟨_ :: vs, ⟨h1, h3⟩, by simp [held, hv]⟩
    · rintro ⟨vs, h1, rfl⟩
      cases vs with
      | nil => exact h1.elim
      | cons v vs =>
        have ih := keep_ok.2 ⟨vs, h1.2, rfl⟩
        by_cases hv : v = some (.bool true)
        · subst hv; simpa [held] using Keep.Ev.yes h1.1 ih
        · simpa [held, hv] using Keep.Ev.no h1.1 hv ih

theorem keep_err {p : Expr} {l : List Asn} {e : Err} : Keep.Ev M x o (some p) l (.error e) ↔ ∃ r ∈ l, Expr.Ev M x o r p (.error e) :=
  ⟨fun h => (by cases h with | err h1 h2 => exact ⟨_, h1, h2⟩), fun ⟨r, h1, h2⟩ => .err (r := r) h1 h2⟩

theorem filter_ok {cs : List Col} {p : Expr} {i : Scan} {l' : List Asn} :
    Scan.Ev M x o (.filter (hd cs) i p) (.ok l') ↔ ∃ l vs, Scan.Ev M x o i (.ok l) ∧ Each (fun r v => Expr.Ev M x o r p (.ok v)) l vs ∧
      l' = (held l vs).map (Asn.only (hd cs).ids) := by
  constructor
  · intro h
    cases h with
    | filter h1 h2 h3 => obtain ⟨vs, h4, rfl⟩ := keep_ok.1 h2; exact ⟨_, vs, h1, h4, delivered_hd.1 h3⟩
  · rintro ⟨l, vs, h1, h2, h3⟩
    exact .filter h1 (keep_ok.2 ⟨vs, h2, rfl⟩) (delivered_hd.2 h3)

theorem filter_err {h : Head} {p : Expr} {i : Scan} {e : Err} :
    Scan.Ev M x o (.filter h i p) (.error e) ↔ Scan.Ev M x o i (.error e) ∨
      ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ r ∈ l, Expr.Ev M x o r p (.error e) := by
  constructor
  · intro h
    cases h with
    | filterErr h1 h2 => exact .inr ⟨_, h1, keep_err.1 h2⟩
    | input h1 h2 => rw [Scan.inputs, List.mem_singleton] at h1; subst h1; exact .inl h2
  · rintro (h | ⟨l, h1, h2⟩)
    · exact .input (by simp [Scan.inputs]) h
    · exact .filterErr h1 (keep_err.2 h2)

/-- 意味: 走査の結果を、列 `cs` の値の並びとして見たもの。 -/
def Gives (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (cs : List Col) (vs : List (List Value)) : Prop :=
  ∃ l, Scan.Ev M x o s (.ok l) ∧ l.mapM (Asn.vals · ((kept cs).map (·.id))) = some vs

theorem inputs_ok : ∀ {is : List (Scan × List Col)} {vs : List (List Value)}, Inputs.Ev M x o is (.ok vs) ↔
    ∃ vss, Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is vss ∧ vs = vss.flatten
  | [], vs => ⟨fun h => by cases h; exact ⟨[], trivial, rfl⟩, fun ⟨vss, h1, h2⟩ => by
      cases vss with
      | nil => subst h2; exact .nil
      | cons => exact h1.elim⟩
  | (s, cs) :: is, vs => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 h3 => obtain ⟨vss, h4, rfl⟩ := inputs_ok.1 h3; exact ⟨_ :: vss, ⟨⟨_, h1, h2⟩, h4⟩, rfl⟩
    · rintro ⟨vss, h1, rfl⟩
      cases vss with
      | nil => exact h1.elim
      | cons v vss => obtain ⟨⟨l, h2, h3⟩, h4⟩ := h1; exact .cons h2 h3 (inputs_ok.2 ⟨vss, h4, rfl⟩)

theorem union_ok {cs : List Col} {is : List (Scan × List Col)} {l : List Asn} : Scan.Ev M x o (unionOf cs is) (.ok l) ↔
    ∃ vss, Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is vss ∧ l.Perm (vss.flatten.map (Asn.of (Head.ids ⟨cs, false, []⟩))) := by
  constructor
  · intro h
    generalize hs : unionOf cs is = s at h
    unfold unionOf at hs
    cases h with
    | unionAll h1 h2 =>
      obtain ⟨rfl, _, rfl⟩ := Scan.setOp.inj hs
      obtain ⟨vss, h3, rfl⟩ := inputs_ok.1 h1; exact ⟨vss, h3, h2⟩
    | unionDistinct => simp at hs
    | setRows _ _ h1 => obtain ⟨_, rfl, _⟩ := Scan.setOp.inj hs; exact h1.2.elim
    | _ => cases hs
  · rintro ⟨vss, h1, h2⟩
    exact .unionAll (inputs_ok.2 ⟨vss, h1, rfl⟩) h2

theorem union_err {cs : List Col} {is : List (Scan × List Col)} {e : Err} : Scan.Ev M x o (unionOf cs is) (.error e) ↔
    ∃ i ∈ is, Scan.Ev M x o i.1 (.error e) := by
  constructor
  · intro h
    generalize hs : unionOf cs is = s at h
    unfold unionOf at hs
    cases h with
    | unionErr h1 => obtain ⟨rfl, _, rfl⟩ := Scan.setOp.inj hs; cases h1 with | err h1 h2 => exact ⟨_, h1, h2⟩
    | input h1 h2 => subst hs; simp [Scan.inputs] at h1
    | _ => cases hs
  · rintro ⟨⟨s, cs⟩, h1, h2⟩
    exact .unionErr (.err h1 h2)

theorem single_ok {h : Head} {res} : Scan.Ev M x o (.singleRow h) res ↔ res = .ok [.empty] :=
  ⟨fun h => by cases h with
    | singleRow => rfl
    | input h1 _ => simp [Scan.inputs] at h1, fun h => h ▸ .singleRow⟩

/-! ## Expressions -/

/-- 意味: 式 `e` の結果が、いつも値 `v` であること。 -/
def Is (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (v : Value) : Prop := ∀ res, Expr.Ev M x o r e res ↔ res = .ok v

/-- 意味: 式の中に、式とは別に計算される部分が無いこと。 -/
def Calm (M : Meaning) (e : Expr) : Prop := ∀ p, ¬ Apart M e p

variable {r : Asn}

theorem is_lit {t : Ty} {l : Lit} {b : Bool} {f : Int} {v : Value} (h : l.value? = some v) : Is M x o r (.lit t l b f) v := by
  intro res
  constructor
  · intro hv; cases hv with | lit h1 => rw [h] at h1; cases h1; rfl
  · rintro rfl; exact .lit h

theorem is_at {c : Col} {v : Value} (h : r c.id = some v) : Is M x o r (at_ c) v := by
  intro res
  constructor
  · intro hv; cases hv with | col h1 => rw [h] at h1; cases h1; rfl
  · rintro rfl; exact .col h

theorem is_out {c : Col} {v : Value} (h : o c.id = some v) : Is M x o r (out c) v := by
  intro res
  constructor
  · intro hv; cases hv with | outer h1 => rw [h] at h1; cases h1; rfl
  · rintro rfl; exact .outer h

theorem is_yes : Is M x o r yes (some (.bool true)) := is_lit rfl
theorem is_no : Is M x o r no (some (.bool false)) := is_lit rfl
theorem is_num (n : Nat) : Is M x o r (num n) (some (.int n)) := is_lit rfl
theorem is_null (c : Col) : Is M x o r (nullOf c) none := is_lit rfl

theorem quiet_lit {t : Ty} {l : Lit} {b : Bool} {f : Int} : Calm M (.lit t l b f) := fun _ h => by cases h
theorem quiet_col {c : Col} {k : Bool} : Calm M (.col c k) := fun _ h => by cases h

theorem Apart.value {a p : Expr} (h : Apart M a p) : (partOf a).isNone = true := by cases h <;> rfl

theorem apart_call {f : Fn} {t : Ty} {as : List Expr} {p : Expr} (hf : M.Plain f) : Apart M (.call f t as) p ↔ ∃ a ∈ as, Apart M a p :=
  ⟨fun h => by cases h with
    | extern h => exact absurd h hf.1
    | inside h => exact absurd h (hf.2 _)
    | call h1 h2 => exact ⟨_, (List.mem_filter.1 h1).1, h2⟩,
   fun ⟨_, h1, h2⟩ => .call (List.mem_filter.2 ⟨h1, h2.value⟩) h2⟩

/-- 意味: 式の並びのどれかの中の、式とは別に計算される部分のエラー。 -/
def EarlyErr (M : Meaning) (x : Ctx) (o r : Asn) (as : List Expr) (res : Except Err Value) : Prop :=
  ∃ a ∈ as, ∃ p e, Apart M a p ∧ Expr.Ev M x o r p (.error e) ∧ res = .error e

/-- 意味: IF に許される結果。 -/
theorem if_iff {t : Ty} {c a b : Expr} {res} : Expr.Ev M x o r (ifE t c a b) res ↔
    (Expr.Ev M x o r c (.ok (some (.bool true))) ∧ Expr.Ev M x o r a res) ∨
    (∃ v, Expr.Ev M x o r c (.ok v) ∧ v ≠ some (.bool true) ∧ Expr.Ev M x o r b res) ∨
    (∃ e, Expr.Ev M x o r c (.error e) ∧ res = .error e) ∨
    (∃ v, Expr.Ev M x o r c (.ok v) ∧ v.isBoolish = false ∧ res = .error .typeMismatch) ∨ EarlyErr M x o r [c, a, b] res := by
  constructor
  · intro h
    unfold ifE at h
    cases h with
    | call hn | callErr hn | callForm hn => exact absurd (by decide) hn
    | conn hf => simp [isAnd, isOr, fn] at hf
    | connBad hf => simp [isAnd, isOr, fn] at hf
    | first hf => rcases hf with hf | hf <;> exact absurd hf (by simp [fn])
    | caseNo hf | caseWith hf | caseErr hf => exact absurd hf (by simp [fn])
    | ifTrue _ h1 h2 => exact .inl ⟨h1, h2⟩
    | ifElse _ h1 h2 h3 => exact .inr (.inl ⟨_, h1, h2, h3⟩)
    | ifErr _ h1 => exact .inr (.inr (.inl ⟨_, h1, rfl⟩))
    | ifBad _ h1 h2 => exact .inr (.inr (.inr (.inl ⟨_, h1, h2, rfl⟩)))
    | early _ h1 h2 h3 => exact .inr (.inr (.inr (.inr ⟨_, (List.mem_filter.1 h1).1, _, _, h2, h3, rfl⟩)))
  · rintro (⟨h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨e, h1, rfl⟩ | ⟨v, h1, h2, rfl⟩ | ⟨a', h1, p, e, h2, h3, rfl⟩)
    · exact .ifTrue rfl h1 h2
    · exact .ifElse rfl h1 h2 h3
    · exact .ifErr rfl h1
    · exact .ifBad rfl h1 h2
    · exact .early (by decide) (List.mem_filter.2 ⟨h1, h2.value⟩) h2 h3

theorem if_ok {t : Ty} {c a b : Expr} {w : Value} : Expr.Ev M x o r (ifE t c a b) (.ok w) ↔
    (Expr.Ev M x o r c (.ok (some (.bool true))) ∧ Expr.Ev M x o r a (.ok w)) ∨
    (∃ v, Expr.Ev M x o r c (.ok v) ∧ v ≠ some (.bool true) ∧ Expr.Ev M x o r b (.ok w)) := by
  rw [if_iff]; simp [EarlyErr]

/-- 意味: 条件の値が決まっている IF。 -/
theorem if_known {t : Ty} {c a b : Expr} {v : Value} {res} (hc : Is M x o r c v) : Expr.Ev M x o r (ifE t c a b) res ↔
    Expr.Ev M x o r (if v = some (.bool true) then a else b) res ∨ (v.isBoolish = false ∧ res = .error .typeMismatch) ∨ EarlyErr M x o r [c, a, b] res := by
  have hc : ∀ res, Expr.Ev M x o r c res ↔ res = .ok v := hc
  rw [if_iff]
  simp only [hc, Except.ok.injEq, reduceCtorEq, false_and, exists_false, false_or, exists_eq_left]
  by_cases h : v = some (.bool true)
  · subst h; simp [Core.Value.isBoolish]
  · simp only [ite_false, eq_comm (b := v), h, false_and, false_or, ne_eq, not_false_eq_true, true_and]

theorem quiet_early {as : List Expr} (h : ∀ a ∈ as, Calm M a) {res} : ¬ EarlyErr M x o r as res :=
  fun ⟨a, h1, p, _, h2, _⟩ => h a h1 p h2

theorem is_if {t : Ty} {c a b : Expr} {v u : Value} (hc : Is M x o r c v) (hv : v.isBoolish = true) (hq : ∀ a' ∈ [c, a, b], Calm M a')
    (h : Is M x o r (if v = some (.bool true) then a else b) u) : Is M x o r (ifE t c a b) u := by
  intro res
  rw [if_known hc, h]
  simp [hv, quiet_early hq]

/-- 意味: CASE が選ぶ枝。`ws` は、比べる値と枝。 -/
def branch (v : Value) : List (Value × Expr) → Expr → Expr
  | [], d => d
  | (k, e) :: ws, d => if sameValue v k then e else branch v ws d

/-- 意味: 整数か NULL であること。 -/
def Whole (v : Value) : Prop := v = none ∨ ∃ i, v = some (.int i)

theorem whole_cmp {v u : Value} (hv : Whole v) (hu : Whole u) (e : Err) : Core.equal [v, u] ≠ .error e := by
  rcases hv with rfl | ⟨i, rfl⟩ <;> rcases hu with rfl | ⟨j, rfl⟩ <;> simp [Core.equal, Core.cmp, Core.strict2, Core.eqD]

theorem case_branch {v : Value} (hv : Whole v) {d : Expr} : ∀ {ws : List (Expr × Value × Expr)}, (∀ w ∈ ws, Is M x o r w.1 w.2.1 ∧ Whole w.2.1) → ∀ {res},
    Case.Ev M x o r v (ws.flatMap (fun w => [w.1, w.2.2]) ++ [d]) res ↔ Expr.Ev M x o r (branch v (ws.map (·.2)) d) res
  | [], _, res => ⟨fun h => by cases h with | «else» h => exact h, fun h => .else h⟩
  | w :: ws, hw, res => by
    have ih := @case_branch v hv d ws (fun w h => hw w (List.mem_cons_of_mem _ h)) res
    obtain ⟨h1, h2⟩ := hw w List.mem_cons_self
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, branch] at ih ⊢
    constructor
    · intro h
      cases h with
      | hit h3 h4 h5 => cases (h1 _).1 h3; rw [ite_eq_left h4]; exact h5
      | miss h3 h4 h5 => cases (h1 _).1 h3; rw [ite_eq_right (by simp [h4])]; exact ih.1 h5
      | err h3 => cases (h1 _).1 h3
      | bad h3 h4 => cases (h1 _).1 h3; exact absurd h4 (whole_cmp hv h2 _)
    · intro h
      split at h
      · exact .hit ((h1 _).2 rfl) ‹_› h
      · exact .miss ((h1 _).2 rfl) (Bool.eq_false_iff.2 ‹_›) (ih.2 h)

theorem case_inv {t : Ty} {a : Expr} {as : List Expr} {res} (h : Expr.Ev M x o r (.call (fn "GoogleSQL:$case_with_value") t (a :: as)) res) :
    (∃ v, Expr.Ev M x o r a (.ok v) ∧ Case.Ev M x o r v as res) ∨ (∃ e, Expr.Ev M x o r a (.error e) ∧ res = .error e) ∨
      EarlyErr M x o r (a :: as) res := by
  cases h with
  | call hn | callErr hn | callForm hn => exact absurd (by decide) hn
  | conn hf => simp [isAnd, isOr, fn] at hf
  | connBad hf => simp [isAnd, isOr, fn] at hf
  | first hf => rcases hf with hf | hf <;> exact absurd hf (by simp [fn])
  | caseNo hf | ifTrue hf | ifElse hf | ifErr hf | ifBad hf => exact absurd hf (by simp [fn])
  | caseWith _ h1 h2 => exact .inl ⟨_, h1, h2⟩
  | caseErr _ h1 => exact .inr (.inl ⟨_, h1, rfl⟩)
  | early _ h1 h2 h3 => exact .inr (.inr ⟨_, (List.mem_filter.1 h1).1, _, _, h2, h3, rfl⟩)

/-- 意味: 比べる値がどれも決まっている CASE に許される結果。 -/
theorem case_iff {t : Ty} {a d : Expr} {v : Value} (hx : Is M x o r a v) (hv : Whole v) (ha : Calm M a) (hd : Calm M d) {ws : List (Expr × Value × Expr)}
    (hw : ∀ w ∈ ws, Is M x o r w.1 w.2.1 ∧ Whole w.2.1 ∧ Calm M w.1) {res} :
    Expr.Ev M x o r (caseE t a (ws.map fun w => (w.1, w.2.2)) d) res ↔ Expr.Ev M x o r (branch v (ws.map (·.2)) d) res ∨ EarlyErr M x o r (ws.map (·.2.2)) res := by
  have hb := fun res => case_branch (d := d) hv (fun w h => ⟨(hw w h).1, (hw w h).2.1⟩) (res := res)
  cases ws with
  | nil => simp [caseE, branch, EarlyErr]
  | cons w ws =>
    generalize hws : w :: ws = l at *
    have hne : l.map (fun w => (w.1, w.2.2)) ≠ [] := by rw [← hws]; simp
    simp only [caseE, ite_eq_right hne, List.flatMap_map]
    constructor
    · intro h
      rcases case_inv h with ⟨u, h1, h2⟩ | ⟨e, h1, _⟩ | ⟨a', h1, p, e, h2, h3, rfl⟩
      · cases (hx _).1 h1; exact .inl ((hb _).1 h2)
      · cases (hx _).1 h1
      · simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | ⟨w, hm, rfl | rfl⟩ | rfl
        · exact absurd h2 (ha _)
        · exact absurd h2 ((hw w hm).2.2 _)
        · exact .inr ⟨_, List.mem_map_of_mem hm, _, _, h2, h3, rfl⟩
        · exact absurd h2 (hd _)
    · rintro (h | ⟨a', h1, p, e, h2, h3, rfl⟩)
      · exact .caseWith rfl ((hx _).2 rfl) ((hb _).2 h)
      · obtain ⟨w, hm, rfl⟩ := List.mem_map.1 h1
        refine .early (by decide) (List.mem_filter.2 ⟨?_, h2.value⟩) h2 h3
        simp only [List.mem_cons, List.mem_append, List.mem_flatMap]
        exact .inr (.inl ⟨w, hm, by simp⟩)

theorem is_case {t : Ty} {a d : Expr} {v u : Value} (hx : Is M x o r a v) (hv : Whole v) (ha : Calm M a) (hd : Calm M d) {ws : List (Expr × Value × Expr)}
    (hw : ∀ w ∈ ws, Is M x o r w.1 w.2.1 ∧ Whole w.2.1 ∧ Calm M w.1) (hq : ∀ w ∈ ws, Calm M w.2.2)
    (h : Is M x o r (branch v (ws.map (·.2)) d) u) : Is M x o r (caseE t a (ws.map fun w => (w.1, w.2.2)) d) u := by
  intro res
  rw [case_iff hx hv ha hd hw, h]
  exact or_iff_left (quiet_early fun a ha => by obtain ⟨w, h1, rfl⟩ := List.mem_map.1 ha; exact hq w h1)

theorem quiet_call {f : Fn} {t : Ty} {as : List Expr} (hf : M.Plain f) (h : ∀ a ∈ as, Calm M a) : Calm M (.call f t as) := by
  intro p hp
  obtain ⟨a, h1, h2⟩ := (apart_call hf).1 hp
  exact h a h1 p h2

end Flowtract.GoogleSql.Tree
