import Flowtract.GoogleSql.Tree.Sim

/-!
# Flowtract.GoogleSql.Tree.Settled — clauses over expressions with exactly one value

Where every expression of a clause has exactly one permitted value on every row it reads, the clause has exactly one
result. These theorems say which, for the clauses that `Tree.Plain` writes in the place of others.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning} {x : Ctx} {o : Asn}

/-- 意味: 式 `e` に、行 `r` で許される結果が、値 `v` だけであること。 -/
def Settled (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (v : Value) : Prop := ∀ res, Expr.Ev M x o r e res ↔ res = .ok v

theorem col_settled {r : Asn} {c : Col} {v : Value} (h : r c.id = some v) : Settled M x o r (.col c false) v := by
  intro res
  constructor
  · intro hv; cases hv with
    | col h' => rw [h] at h'; cases h'; rfl
  · rintro rfl; exact .col h

/-- 意味: IF の条件の値が 1 つに決まるとき、IF に許される結果は、選ばれた側に許される結果と同じである。 -/
theorem if_ev_settled {r : Asn} {f : Fn} {t : Ty} {c a b : Expr} {v : Value} (hf : f.name = "GoogleSQL:if") (ha : ∀ {p}, ¬ Apart M c p) (ha' : ∀ {p}, ¬ Apart M a p)
    (hb' : ∀ {p}, ¬ Apart M b p) (hc : Settled M x o r c v) (hb : v.isBoolish = true) {res : Except Err Value} :
    Expr.Ev M x o r (.call f t [c, a, b]) res ↔ Expr.Ev M x o r (if v = some (.bool true) then a else b) res := by
  constructor
  · intro h
    cases h with
    | call h _ _ | callErr h _ | callForm h _ _ => rw [hf] at h; exact absurd (by decide) h
    | conn h _ _ => rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [hf] at h <;> exact absurd h (by decide)
    | connBad h _ _ _ => rcases h with h | h <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [hf] at h <;> exact absurd h (by decide)
    | ifTrue _ h1 h2 => cases (hc _).1 h1; simpa using h2
    | ifElse _ h1 h2 h3 => cases (hc _).1 h1; rwa [ite_eq_right h2]
    | ifErr _ h1 => cases (hc _).1 h1
    | ifBad _ h1 h2 => cases (hc _).1 h1; rw [hb] at h2; cases h2
    | caseNo h _ | caseWith h _ _ | caseErr h _ => rw [hf] at h; exact absurd h (by decide)
    | first h _ => rcases h with h | h <;> rw [hf] at h <;> exact absurd h (by decide)
    | early _ h1 h2 _ =>
      have := (List.mem_filter.1 h1).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl
      · exact (ha h2).elim
      · exact (ha' h2).elim
      · exact (hb' h2).elim
  · intro h
    split at h
    · rename_i hv; subst hv; exact .ifTrue hf ((hc _).2 rfl) h
    · rename_i hv; exact .ifElse hf ((hc _).2 rfl) hv h

theorem lit_settled {r : Asn} {t : Ty} {l : Lit} {b : Bool} {i : Int} {v : Value} (h : l.value? = some v) : Settled M x o r (.lit t l b i) v := by
  intro res
  constructor
  · intro hv; cases hv with
    | lit h' => rw [h] at h'; cases h'; rfl
  · rintro rfl; exact .lit h

theorem exprs_settled {r : Asn} : ∀ {es : List Expr} {vs : List Value}, Each (Settled M x o r) es vs → ∀ res, Exprs.Ev M x o r es res ↔ res = .ok vs
  | [], [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | e :: es, v :: vs, ⟨h, hs⟩, res => by
    have ih := exprs_settled hs
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 => cases (h _).1 h1; cases (ih _).1 h2; rfl
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · cases (h _).1 h2
        · cases (ih _).1 (.err h1 h2)
    · rintro rfl; exact .cons ((h _).2 rfl) ((ih _).2 rfl)

theorem computed_settled {cs : List (Col × Expr)} {f : Asn → List Value} : ∀ {l : List Asn},
    (∀ r ∈ l, ∀ res, Exprs.Ev M x o r (cs.map (·.2)) res ↔ res = .ok (f r)) → ∀ res,
    Computed.Ev M x o cs l res ↔ res = .ok (l.map fun r => r.with (.of (cs.map (·.1.id)) (f r)))
  | [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | r :: l, h, res => by
    have ih := computed_settled (l := l) fun r hr => h r (List.mem_cons_of_mem _ hr)
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 => cases (h r (List.mem_cons_self ..) _).1 h1; cases (ih _).1 h2; rfl
      | err h1 h2 => cases (h _ h1 _).1 h2
    · rintro rfl; exact .cons ((h r (List.mem_cons_self ..) _).2 rfl) ((ih _).2 rfl)

theorem keep_settled {p : Expr} {f : Asn → Value} : ∀ {l : List Asn}, (∀ r ∈ l, Settled M x o r p (f r)) → ∀ res,
    Keep.Ev M x o (some p) l res ↔ res = .ok (l.filter fun r => f r = some (.bool true))
  | [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | r :: l, h, res => by
    have ih := keep_settled (l := l) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hr := h r (List.mem_cons_self ..)
    constructor
    · intro hv
      cases hv with
      | yes h1 h2 =>
        have h1 := Except.ok.inj ((hr _).1 h1)
        cases (ih _).1 h2; simp [← h1]
      | no h1 h2 h3 =>
        have h1 := Except.ok.inj ((hr _).1 h1)
        cases (ih _).1 h3; simp [← h1, h2]
      | err h1 h2 => cases (h _ h1 _).1 h2
    · rintro rfl
      by_cases e : f r = some (.bool true)
      · simp only [e, decide_true, List.filter_cons_of_pos]
        exact .yes ((hr _).2 (by rw [e])) ((ih _).2 rfl)
      · simp only [e, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
        exact .no ((hr _).2 rfl) e ((ih _).2 rfl)

theorem argRows_settled {es : List Expr} {f : Asn → List Value} : ∀ {l : List Asn}, (∀ r ∈ l, ∀ res, Exprs.Ev M x o r es res ↔ res = .ok (f r)) → ∀ res,
    ArgRows.Ev M x o es l res ↔ res = .ok (l.map f)
  | [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | r :: l, h, res => by
    have ih := argRows_settled (l := l) fun r hr => h r (List.mem_cons_of_mem _ hr)
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 => cases (h r (List.mem_cons_self ..) _).1 h1; cases (ih _).1 h2; rfl
      | err h1 h2 => cases (h _ h1 _).1 h2
    · rintro rfl; exact .cons ((h r (List.mem_cons_self ..) _).2 rfl) ((ih _).2 rfl)

/-! ## Scans -/

/-- The rows of a scan with one input fail as the input does, if its own expressions cannot. -/
theorem project_settled {h : Head} {cs : List (Col × Expr)} {i : Scan} {f : Asn → List Value}
    (hf : ∀ l, Scan.Ev M x o i (.ok l) → ∀ r ∈ l, ∀ res, Exprs.Ev M x o r (cs.map (·.2)) res ↔ res = .ok (f r)) (res : Except Err (List Asn)) :
    Scan.Ev M x o (.project h cs i) res ↔ match res with
      | .ok l' => ∃ l, Scan.Ev M x o i (.ok l) ∧ Delivered h (l.map fun r => r.with (.of (cs.map (·.1.id)) (f r))) l'
      | .error e => Scan.Ev M x o i (.error e) := by
  constructor
  · intro hv
    cases hv with
    | project h1 h2 h3 => cases (computed_settled (hf _ h1) _).1 h2; exact ⟨_, h1, h3⟩
    | projectErr h1 h2 => cases (computed_settled (hf _ h1) _).1 h2
    | input hm h1 => cases List.mem_singleton.1 hm; exact h1
  · intro hv
    cases res with
    | ok l' => obtain ⟨l, h1, h2⟩ := hv; exact .project h1 ((computed_settled (hf _ h1) _).2 rfl) h2
    | error e => exact .input (List.mem_singleton_self _) hv

theorem filter_settled {h : Head} {i : Scan} {p : Expr} {f : Asn → Value} (hf : ∀ l, Scan.Ev M x o i (.ok l) → ∀ r ∈ l, Settled M x o r p (f r))
    (res : Except Err (List Asn)) :
    Scan.Ev M x o (.filter h i p) res ↔ match res with
      | .ok l' => ∃ l, Scan.Ev M x o i (.ok l) ∧ Delivered h (l.filter fun r => f r = some (.bool true)) l'
      | .error e => Scan.Ev M x o i (.error e) := by
  constructor
  · intro hv
    cases hv with
    | filter h1 h2 h3 => cases (keep_settled (hf _ h1) _).1 h2; exact ⟨_, h1, h3⟩
    | filterErr h1 h2 => cases (keep_settled (hf _ h1) _).1 h2
    | input hm h1 => cases List.mem_singleton.1 hm; exact h1
  · intro hv
    cases res with
    | ok l' => obtain ⟨l, h1, h2⟩ := hv; exact .filter h1 ((keep_settled (hf _ h1) _).2 rfl) h2
    | error e => exact .input (List.mem_singleton_self _) hv

end Flowtract.GoogleSql.Tree
