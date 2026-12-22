import GModel.Laws

/-!
# Static safety: what a type check alone proves

`Expr.check ts e = some t` — on every row of the column types `ts` the expression has a value
of type `t` and **cannot fail**. `Rel.check` lifts this to relations: for every choice of the
engine no error is possible and every row has the stated types. Normal execution of a query
that only compares, joins, filters and picks columns is then proved by evaluating `check`;
only expressions that can fail on some value (arithmetic, SUM, scalar subqueries) are left to
the author. This is not complete: `none` says nothing.
-/

namespace GModel

def litTy : Val → Option Ty
  | .bool _ => some .bool
  | .int i => if InInt64 i then some .int64 else none
  | .str _ => some .string
  | .date d => if dateMin ≤ d ∧ d ≤ dateMax then some .date else none
  | _ => none

def Ty.scalarBeq : Ty → Ty → Bool
  | .bool, .bool | .int64, .int64 | .string, .string | .date, .date => true
  | _, _ => false

theorem Ty.scalarBeq_eq {a b : Ty} (h : a.scalarBeq b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Ty.scalarBeq]

def Ty.isBool : Ty → Bool
  | .bool => true
  | _ => false

def Expr.check (ts : List Ty) : Expr → Option Ty
  | .col i => ts[i]?
  | .lit v => litTy v
  | .call .isNull [a] => (a.check ts).map fun _ => .bool
  | .call .not [a] => match a.check ts with
    | some .bool => some .bool
    | _ => none
  | .call .eq [a, b] | .call .lt [a, b] | .call .le [a, b] => match a.check ts, b.check ts with
    | some t, some t' => if t.scalarBeq t' then some .bool else none
    | _, _ => none
  | .and a b | .or a b => match a.check ts, b.check ts with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .ite c a b => match c.check ts, a.check ts, b.check ts with
    | some .bool, some t, some t' => if t.scalarBeq t' then some t else none
    | _, _, _ => none
  | .ifNull a b => match a.check ts, b.check ts with
    | some t, some t' => if t.scalarBeq t' then some t else none
    | _, _ => none
  | _ => none

/-- The result is a value of type `t` and no error is possible. -/
structure EDen.Safe (d : EDen) (t : Ty) : Prop where
  errs : d.errs = []
  ok : d.ok = true
  ty : d.val.hasType t = true

theorem hasTypes_get : ∀ {r : Row} {ts : List Ty} {i : Nat} {t : Ty}, Val.hasTypes r ts = true →
    ts[i]? = some t → ∃ v, r[i]? = some v ∧ v.hasType t = true
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, h, _ => by simp [Val.hasTypes] at h
  | _ :: _, [], _, _, h, _ => by simp [Val.hasTypes] at h
  | v :: r, t' :: ts, i, t, h, hi => by
    simp only [Val.hasTypes, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hi; subst hi; exact ⟨v, by simp, h.1⟩
    | succ i => simp at hi ⊢; exact hasTypes_get h.2 hi

theorem bool_cases {v : Val} (h : v.hasType .bool = true) : v = .null ∨ ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.hasType]

theorem int_cases {v : Val} (h : v.hasType .int64 = true) : v = .null ∨ ∃ i, v = .int i ∧ InInt64 i := by
  cases v <;> simp_all [Val.hasType]

theorem cmp_safe {f : Val → Val → Option Bool} {a b : Val} {t : Ty} (ha : a.hasType t = true)
    (hb : b.hasType t = true) 
    (hf : ∀ x y : Val, x ≠ .null → y ≠ .null → x.hasType t = true → y.hasType t = true → (f x y).isSome = true) :
    ∃ v, cmp f [a, b] = .ok v ∧ v.hasType .bool = true := by
  by_cases h1 : a = .null
  · subst h1; exact ⟨.null, by simp [cmp, strict2], rfl⟩
  · by_cases h2 : b = .null
    · subst h2; exact ⟨.null, by cases a <;> simp [cmp, strict2], rfl⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hf a b h1 h2 ha hb)
      refine ⟨.bool c, ?_, rfl⟩
      cases a <;> cases b <;> simp_all [cmp, strict2]

theorem eqV_some {t : Ty} (ht : t.scalarBeq t = true) (x y : Val) (hx : x ≠ .null) (hy : y ≠ .null)
    (h : x.hasType t = true) (h' : y.hasType t = true) : (eqV x y).isSome = true := by
  cases t <;> simp [Ty.scalarBeq] at ht <;> cases x <;> simp_all [Val.hasType] <;>
    cases y <;> simp_all [Val.hasType, eqV]

theorem ltV_some {t : Ty} (ht : t.scalarBeq t = true) (x y : Val) (hx : x ≠ .null) (hy : y ≠ .null)
    (h : x.hasType t = true) (h' : y.hasType t = true) : (ltV x y).isSome = true := by
  cases t <;> simp [Ty.scalarBeq] at ht <;> cases x <;> simp_all [Val.hasType] <;>
    cases y <;> simp_all [Val.hasType, ltV]

theorem conn_safe {abs : Bool} {a b : EDen} (ha : a.Safe .bool) (hb : b.Safe .bool) :
    (EDen.conn abs a b).Safe .bool := by
  obtain ⟨ea, oa, ta⟩ := ha
  obtain ⟨eb, ob, tb⟩ := hb
  rcases bool_cases ta with h | ⟨x, h⟩ <;> rcases bool_cases tb with h' | ⟨y, h'⟩ <;>
    constructor <;> simp [EDen.conn, h, h', ea, eb, oa, ob, Val.isBoolish, Val.hasType] <;>
    (cases abs <;> (try cases x) <;> (try cases y) <;> simp [Val.hasType])

theorem scalarBeq_self {a b : Ty} (h : a.scalarBeq b = true) : a.scalarBeq a = true := by
  cases a <;> cases b <;> simp_all [Ty.scalarBeq]

theorem call2_safe {w : World} {r : Row} {f : Fn} {a b : Expr} {t : Ty} (ha : (a.den w r).Safe t)
    (hb : (b.den w r).Safe t) {u : Ty}
    (hf : ∀ x y : Val, x.hasType t = true → y.hasType t = true → ∃ v, f.app w [x, y] = .ok v ∧ v.hasType u = true) :
    ((Expr.call f [a, b]).den w r).Safe u := by
  obtain ⟨v, hv, ht⟩ := hf _ _ ha.ty hb.ty
  constructor <;> simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, ha.ok, hb.ok, ha.errs, hb.errs, hv, ht]

/-- **A checked expression cannot fail** and has a value of its type. -/
theorem Expr.check_safe (w : World) {ts : List Ty} {r : Row} (hr : Val.hasTypes r ts = true) (e : Expr) :
    ∀ {t : Ty}, e.check ts = some t → (e.den w r).Safe t := by
  fun_induction Expr.check ts e <;> intro t h
  case case1 i =>
    obtain ⟨v, hv, ht⟩ := hasTypes_get hr h
    constructor <;> simp [Expr.den, hv, EDen.pure, ht]
  case case2 v =>
    refine ⟨rfl, rfl, ?_⟩
    cases v <;> simp only [litTy] at h <;> (try split at h) <;> cases h <;>
      simp_all [Expr.den, EDen.pure, Val.hasType]
  case case3 a ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih hu
    constructor <;>
      simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, this.ok, this.errs, Fn.app, Val.hasType]
  case case4 a ha ih =>
    cases h
    have := ih ha
    rcases bool_cases this.ty with hv | ⟨b, hv⟩ <;> constructor <;>
      simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, this.ok, this.errs, hv, Fn.app, strict1, Val.hasType]
  all_goals first
    | (cases h; done)
    | skip
  case case15 hb ha iha ihb => cases h; exact conn_safe (iha ha) (ihb hb)
  case case17 hb ha iha ihb => cases h; exact conn_safe (iha ha) (ihb hb)
  case case6 | case9 | case12 =>
    rename_i hs iha ihb
    cases h
    cases Ty.scalarBeq_eq hs
    refine call2_safe (iha ‹_›) (ihb ‹_›) fun x y hx hy => ?_
    first
      | exact cmp_safe hx hy fun x y => eqV_some hs x y
      | exact cmp_safe hx hy fun x y => ltV_some hs x y
      | exact cmp_safe hx hy fun x y h1 h2 h3 h4 => by simpa using ltV_some hs y x h2 h1 h4 h3
  case case19 =>
    rename_i hs ihc iha ihb
    cases h
    cases Ty.scalarBeq_eq hs
    have hc := ihc ‹_›; have ha := iha ‹_›; have hb := ihb ‹_›
    obtain ⟨ec, oc, tc⟩ := hc
    obtain ⟨ea, oa, ta⟩ := ha
    obtain ⟨eb, ob, tb⟩ := hb
    rcases bool_cases tc with hv | ⟨_ | _, hv⟩ <;> constructor <;>
      simp [Expr.den, EDen.ite, oc, hv, Val.isBoolish, Val.isTrue, ec, ea, eb, oa, ob, ta, tb]
  case case22 =>
    rename_i hs iha ihb
    cases h
    cases Ty.scalarBeq_eq hs
    have ha := iha ‹_›; have hb := ihb ‹_›
    constructor <;> simp only [Expr.den, EDen.ifNull, ha.ok] <;> simp only [Bool.not_true] <;>
      (repeat' split) <;> simp [ha.ok, ha.errs, ha.ty, hb.ok, hb.errs, hb.ty] <;> contradiction

/-! ## Relations -/

def checkAll (ts : List Ty) : List Expr → Option (List Ty)
  | [] => some []
  | e :: es => match e.check ts, checkAll ts es with
    | some t, some us => some (t :: us)
    | _, _ => none

/-- `sch`: the declared column types of the tables. COUNT and ROW_NUMBER are not here: that
their value lies in INT64 needs a bound on the number of rows, which no schema states. -/
def Rel.check (sch : String → Option (List Ty)) : Rel → Option (List Ty)
  | .table n => sch n
  | .filter p q => match q.check sch with
    | some ts => if ((p.check ts).map Ty.isBool).getD false then some ts else none
    | none => none
  | .project es q => match q.check sch with
    | some ts => checkAll ts es
    | none => none
  | .join _ wl wr on l r => match l.check sch, r.check sch with
    | some ts, some us =>
      if wl = ts.length ∧ wr = us.length ∧ ((on.check (ts ++ us)).map Ty.isBool).getD false then
        some (ts ++ us) else none
    | _, _ => none
  | .distinct q => q.check sch
  | _ => none

def Conforms (sch : String → Option (List Ty)) (db : Database) : Prop :=
  ∀ n ts, sch n = some ts → ∃ t, db n = some t ∧ ∀ r ∈ t, Val.hasTypes r ts = true

theorem checkAll_safe (w : World) {ts : List Ty} {r : Row} (hr : Val.hasTypes r ts = true) :
    ∀ {es : List Expr} {us : List Ty}, checkAll ts es = some us →
      (∀ e ∈ es, (e.den w r).errs = [] ∧ (e.den w r).ok = true) ∧
      Val.hasTypes (es.map fun e => (e.den w r).val) us = true
  | [], us, h => by cases h; simp [Val.hasTypes]
  | e :: es, us, h => by
    simp only [checkAll] at h
    split at h
    · rename_i t us' h1 h2
      cases h
      have he := e.check_safe w hr h1
      have ih := checkAll_safe w hr h2
      simp [he.errs, he.ok, he.ty, Val.hasTypes, ih.2]
      exact ih.1
    · cases h

theorem hasTypes_append : ∀ {a b : Row} {ts us : List Ty}, Val.hasTypes a ts = true →
    Val.hasTypes b us = true → Val.hasTypes (a ++ b) (ts ++ us) = true
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ => by simp [Val.hasTypes] at h
  | _ :: _, _, [], _, h, _ => by simp [Val.hasTypes] at h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [Val.hasTypes, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, hasTypes_append h.2 h'⟩

theorem hasTypes_nulls : ∀ ts : List Ty, Val.hasTypes (Den.nulls ts.length) ts = true
  | [] => rfl
  | t :: ts => by
    simp only [Den.nulls, List.length_cons, List.replicate_succ, Val.hasTypes, Val.hasType, Bool.true_and]
    exact hasTypes_nulls ts

theorem cond_safe {w : World} {p : Expr} {ts : List Ty} {rows : List Row}
    (hp : ((p.check ts).map Ty.isBool).getD false = true) (hr : ∀ r ∈ rows, Val.hasTypes r ts = true) :
    condErrs (fun r => p.den w ([] ++ r)) rows = [] := by
  refine List.flatMap_eq_nil_iff.2 fun r h => ?_
  cases hc : p.check ts with
  | none => simp [hc] at hp
  | some t =>
    cases t <;> simp [hc, Ty.isBool] at hp
    have := p.check_safe w (hr r h) hc
    rcases bool_cases this.ty with hv | ⟨b, hv⟩ <;> simp [this.errs, hv, Val.isBoolish]

/-- **Normal execution by evaluation**: a checked query has no possible error, whatever the
engine chooses, on every database that conforms to the declared schemas. -/
theorem Rel.check_safe (w : World) (ch : Choice) {sch : String → Option (List Ty)} {db : Database}
    (hdb : Conforms sch db) : ∀ (q : Rel) {ts : List Ty} (p : List Nat), q.check sch = some ts →
      (q.den w ch db p []).errs = [] ∧ ∀ r ∈ (q.den w ch db p []).reach, Val.hasTypes r ts = true
  | .table n, ts, p, h => by
    obtain ⟨t, ht, hr⟩ := hdb n ts h
    simp only [Rel.den, ht]
    exact ⟨trivial, by simpa [Den.reach] using hr⟩
  | .filter e q, ts, p, h => by
    simp only [Rel.check] at h
    split at h
    case h_2 => cases h
    rename_i us hq
    split at h
    case isFalse => cases h
    rename_i hp
    cases h
    have ih := q.check_safe w ch hdb (0 :: p) hq
    simp only [Rel.den, Den.filter, ih.1, List.nil_append]
    refine ⟨cond_safe hp ih.2, fun r hr => ih.2 r ?_⟩
    simp only [Den.mem_reach, List.mem_append, List.mem_filter] at hr ⊢
    rcases hr with h | (h | h) | h
    · exact .inl h.1
    · exact .inl h.1
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  | .project es q, ts, p, h => by
    simp only [Rel.check] at h
    split at h
    case h_2 => cases h
    rename_i us hq
    have ih := q.check_safe w ch hdb (0 :: p) hq
    simp only [Rel.den, Den.project, ih.1, List.nil_append]
    constructor
    · refine errsOnAll_nil.2 fun f hf r hr => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
      exact ((checkAll_safe w (ih.2 r hr) h).1 e he).1
    · intro r hr
      obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (q.den w ch db (0 :: p) []).reach,
          valsOf (es.map fun e r => e.den w ([] ++ r)) a = r := by
        simp only [Den.mem_reach, Den.mapOk, List.mem_map, List.mem_filter] at hr ⊢
        rcases hr with ⟨a, h, rfl⟩ | ⟨a, ⟨h, -⟩, rfl⟩ | ⟨a, ⟨h, -⟩, rfl⟩
        · exact ⟨a, .inl h, rfl⟩
        · exact ⟨a, .inr (.inl h), rfl⟩
        · exact ⟨a, .inr (.inr h), rfl⟩
      have := (checkAll_safe w (ih.2 a ha) h).2
      simpa [valsOf, Function.comp_def] using this
  | .join k wl wr on l r, ts, p, h => by
    simp only [Rel.check] at h
    split at h
    case h_2 => cases h
    rename_i us vs hl hr
    split at h
    case isFalse => cases h
    rename_i hc
    cases h
    obtain ⟨rfl, rfl, hon⟩ := hc
    have il := l.check_safe w ch hdb (0 :: p) hl
    have ir := r.check_safe w ch hdb (1 :: p) hr
    simp only [Rel.den, Den.join, il.1, ir.1, List.nil_append]
    have hfl : ∀ a ∈ (l.den w ch db (0 :: p) []).reach, Val.hasTypes (a ++ Den.nulls vs.length) (us ++ vs) = true :=
      fun a ha => hasTypes_append (il.2 a ha) (hasTypes_nulls vs)
    have hfr : ∀ b ∈ (r.den w ch db (1 :: p) []).reach, Val.hasTypes (Den.nulls us.length ++ b) (us ++ vs) = true :=
      fun b hb => hasTypes_append (hasTypes_nulls us) (ir.2 b hb)
    have hpr : ∀ a ∈ (l.den w ch db (0 :: p) []).reach, ∀ b ∈ (r.den w ch db (1 :: p) []).reach,
        Val.hasTypes (a ++ b) (us ++ vs) = true := fun a ha b hb => hasTypes_append (il.2 a ha) (ir.2 b hb)
    have hon' : ∀ x ∈ Den.onRows us.length vs.length (l.den w ch db (0 :: p) []).reach
        (r.den w ch db (1 :: p) []).reach, Val.hasTypes x (us ++ vs) = true := by
      intro x hx
      simp only [Den.onRows, List.mem_append, Den.mem_pairs] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩ | hx | hx
      · exact hpr a ha b hb
      · split at hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hfl a ha
        · cases hx
      · split at hx
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hfr b hb
        · cases hx
    refine ⟨cond_safe hon hon', fun x hx => ?_⟩
    rcases Den.mem_reach.1 hx with hx | hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
        unfold Den.leftRows at hx
        split at hx
        · cases List.mem_singleton.1 hx; exact hfl a (Den.rows_reach ha)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact hpr a (Den.rows_reach ha) b (Den.rows_reach (List.mem_filter.1 hb).1)
      · split at hx
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hfr b (Den.rows_reach (List.mem_filter.1 hb).1)
        · cases hx
    · have hd : ∀ {d : Den} {r : Row}, r ∈ d.drop → r ∈ d.reach := fun h => Den.mem_reach.2 (.inr (.inl h))
      simp only [List.mem_append, List.mem_filter, Den.mem_pairs] at hx
      rcases hx with ⟨⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩, -⟩ | hx | hx
      · exact hpr a (Den.rows_reach ha) b (hd hb)
      · exact hpr a (hd ha) b (hb.elim Den.rows_reach hd)
      · split at hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hfl a (hd ha)
        · cases hx
      · split at hx
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hfr b (hd hb)
        · cases hx
    · exact hon' x hx
  | .distinct q, ts, p, h => by
    have ih := q.check_safe w ch hdb (0 :: p) h
    refine ⟨ih.1, fun r hr => ih.2 r ?_⟩
    simp only [Rel.den, Den.distinct, Den.mem_reach, List.mem_eraseDups] at hr ⊢
    exact hr

end GModel
