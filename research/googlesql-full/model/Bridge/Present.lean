import Flowtract.GoogleSql.Lemmas
import GModel.Laws

/-!
# Bridge: the present model of Flowtract inside the research model

Every query the product supports today — a SELECT list over one table under a WHERE filter,
with the functions of `Registry.core` — is translated into `GModel.Rel`, and

    verified in the present model  ↔  verified in the research model

on every database that conforms to the declared schema (`present_iff`). "Verified" has the
three parts of an established verification: no failing run, a run exists, every permitted
result satisfies the statement. So the change of the base model would lose no verification
the product can establish today and add none.

Not claimed: that both models permit the same results. They need not when a failure is
permitted too: for `NULL AND (FALSE AND <error>)` the present model permits NULL and FALSE,
the research model computes one value. In that case neither model lets a verification be
established.
-/

namespace Bridge

open Flowtract.GoogleSql

abbrev GE := GModel.Expr

def ofV : Value → GModel.Val
  | none => .null
  | some (.bool b) => .bool b
  | some (.int i) => .int i

def ofRow (r : Row) : GModel.Row := r.map ofV
def ofTable (t : Table) : GModel.Table := t.map ofRow
def ofDb (db : Database) : GModel.Database := fun n => (db n).map ofTable

/-- `Emb s e e' t`: over a table with schema `s` the expression `e` of the present model has
the type `t` and is written `e'` in the research model. One line per signature of the
registry. -/
inductive Emb (s : Schema) : Expr → GE → SqlType → Prop
  | col {i t} : s[i]? = some t → Emb s (.col i) (.col i) t
  | lit {t v} : v.HasType t → Emb s (.lit t v) (.lit (ofV v)) t
  | add {a b a' b'} : Emb s a a' .int64 → Emb s b b' .int64 →
      Emb s (.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [a, b]) (.call .add [a', b']) .int64
  | lessInt {a b a' b'} : Emb s a a' .int64 → Emb s b b' .int64 →
      Emb s (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [a, b]) (.call .lt [a', b']) .bool
  | lessBool {a b a' b'} : Emb s a a' .bool → Emb s b b' .bool →
      Emb s (.call ⟨"$less", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]) (.call .lt [a', b']) .bool
  | equalInt {a b a' b'} : Emb s a a' .int64 → Emb s b b' .int64 →
      Emb s (.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [a, b]) (.call .eq [a', b']) .bool
  | equalBool {a b a' b'} : Emb s a a' .bool → Emb s b b' .bool →
      Emb s (.call ⟨"$equal", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]) (.call .eq [a', b']) .bool
  | not {a a'} : Emb s a a' .bool →
      Emb s (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [a]) (.call .not [a']) .bool
  | isNull {a a' t} : Emb s a a' t →
      Emb s (.call ⟨"$is_null", false⟩ ⟨[t], .bool⟩ [a]) (.call .isNull [a']) .bool
  | abs {a a'} : Emb s a a' .int64 →
      Emb s (.call ⟨"ABS", false⟩ ⟨[.int64], .int64⟩ [a]) (.call .abs [a']) .int64
  | safeAbs {a a'} : Emb s a a' .int64 →
      Emb s (.call ⟨"ABS", true⟩ ⟨[.int64], .int64⟩ [a]) (.safe .abs [a']) .int64
  | and {a b a' b'} : Emb s a a' .bool → Emb s b b' .bool →
      Emb s (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]) (.and a' b') .bool
  | or {a b a' b'} : Emb s a a' .bool → Emb s b b' .bool →
      Emb s (.call ⟨"$or", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]) (.or a' b') .bool

/-- The permitted results `S` and the computed meaning `d` say the same about success and
failure. -/
structure Agrees (S : Res → Prop) (d : GModel.EDen) (t : SqlType) : Prop where
  /-- Without a possible error there is exactly one result, the computed value. -/
  sure : d.errs = [] → ∃ v, v.HasType t ∧ d.val = ofV v ∧ ∀ res, S res ↔ res = .ok v
  error : d.errs ≠ [] → ∃ e, S (.error e)
  errs : ∀ e, S (.error e) → d.errs ≠ []
  typed : ∀ v, S (.ok v) → v.HasType t

theorem Agrees.some {S : Res → Prop} {d : GModel.EDen} {t : SqlType} (h : Agrees S d t) : ∃ res, S res := by
  by_cases he : d.errs = []
  · obtain ⟨v, -, -, hv⟩ := h.sure he; exact ⟨_, (hv _).2 rfl⟩
  · obtain ⟨e, he⟩ := h.error he; exact ⟨_, he⟩

/-- One result of the present model and one of the research model say the same. -/
def Same (t : SqlType) (old : Res) (new : Except GModel.Err GModel.Val) : Prop :=
  (∃ v, v.HasType t ∧ old = .ok v ∧ new = .ok (ofV v)) ∨ (∃ e e', old = .error e ∧ new = .error e')

theorem agrees_one {S Sa : Res → Prop} {a : GModel.EDen} {t u : SqlType} {f : Value → Res}
    {g : List GModel.Val → Except GModel.Err GModel.Val} (ha : Agrees Sa a t) (hg : a.Good)
    (hS : ∀ res, S res ↔ ∃ ra, Sa ra ∧ ((∃ v, ra = .ok v ∧ res = f v) ∨ (∃ e, ra = .error e ∧ res = .error e)))
    (hf : ∀ v, v.HasType t → Same u (f v) (g [ofV v])) : Agrees S (.call g [a]) u := by
  by_cases he : a.errs = []
  · obtain ⟨v, hv, hval, hu⟩ := ha.sure he
    have hS' : ∀ res, S res ↔ res = f v := by
      intro res; rw [hS]
      constructor
      · rintro ⟨ra, hra, ⟨w, rfl, rfl⟩ | ⟨e, rfl, -⟩⟩
        · cases (hu _).1 hra; rfl
        · cases (hu _).1 hra
      · rintro rfl; exact ⟨_, (hu _).2 rfl, .inl ⟨v, rfl, rfl⟩⟩
    have hc : GModel.EDen.call g [a] = .ofRes [] true (g [ofV v]) := by
      simp [GModel.EDen.call, he, hg he, hval]
    rw [hc]
    rcases hf v hv with ⟨w, hw, h1, h2⟩ | ⟨e, e', h1, h2⟩
    · rw [h2]
      exact ⟨fun _ => ⟨w, hw, rfl, fun res => by rw [hS', h1]⟩, fun h => absurd rfl h,
        fun e h => (by rw [hS', h1] at h; cases h), fun x h => (by rw [hS', h1] at h; cases h; exact hw)⟩
    · rw [h2]
      exact ⟨fun h => (by simp [GModel.EDen.ofRes] at h), fun _ => ⟨e, (hS' _).2 h1.symm⟩,
        fun _ _ => (by simp [GModel.EDen.ofRes]), fun x h => (by rw [hS', h1] at h; cases h)⟩
  · have hne : (GModel.EDen.call g [a]).errs ≠ [] := by
      unfold GModel.EDen.call GModel.EDen.ofRes
      split
      · split <;> simp [he]
      · simp [he]
    refine ⟨fun h => absurd h hne, fun _ => ?_, fun _ _ => hne, fun x h => ?_⟩
    · obtain ⟨e, h⟩ := ha.error he
      exact ⟨e, (hS _).2 ⟨_, h, .inr ⟨e, rfl, rfl⟩⟩⟩
    · obtain ⟨ra, hra, ⟨v, rfl, h⟩ | ⟨e, -, h⟩⟩ := (hS _).1 h
      · rcases hf v (ha.typed v hra) with ⟨w, hw, h1, -⟩ | ⟨e, e', h1, -⟩
        · rw [h1] at h; cases h; exact hw
        · rw [h1] at h; cases h
      · cases h

theorem agrees_two {S Sa Sb : Res → Prop} {a b : GModel.EDen} {t t' u : SqlType} {f : Value → Value → Res}
    {g : List GModel.Val → Except GModel.Err GModel.Val} (ha : Agrees Sa a t) (hb : Agrees Sb b t')
    (hga : a.Good) (hgb : b.Good)
    (hS : ∀ res, S res ↔ ∃ ra rb, Sa ra ∧ Sb rb ∧ ((∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = f x y) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e)))
    (hf : ∀ x y, x.HasType t → y.HasType t' → Same u (f x y) (g [ofV x, ofV y])) : Agrees S (.call g [a, b]) u := by
  have typed : ∀ x, S (.ok x) → x.HasType u := by
    intro x h
    obtain ⟨ra, rb, hra, hrb, ⟨v, w, rfl, rfl, h⟩ | ⟨e, -, h⟩⟩ := (hS _).1 h
    · rcases hf v w (ha.typed v hra) (hb.typed w hrb) with ⟨w, hw, h1, -⟩ | ⟨e, e', h1, -⟩
      · rw [h1] at h; cases h; exact hw
      · rw [h1] at h; cases h
    · cases h
  by_cases he : a.errs = [] ∧ b.errs = []
  · obtain ⟨v, hv, hval, hu⟩ := ha.sure he.1
    obtain ⟨w, hw, hwal, hu'⟩ := hb.sure he.2
    have hS' : ∀ res, S res ↔ res = f v w := by
      intro res; rw [hS]
      constructor
      · rintro ⟨ra, rb, hra, hrb, ⟨x, y, rfl, rfl, rfl⟩ | ⟨e, rfl | rfl, -⟩⟩
        · cases (hu _).1 hra; cases (hu' _).1 hrb; rfl
        · cases (hu _).1 hra
        · cases (hu' _).1 hrb
      · rintro rfl; exact ⟨_, _, (hu _).2 rfl, (hu' _).2 rfl, .inl ⟨v, w, rfl, rfl, rfl⟩⟩
    have hc : GModel.EDen.call g [a, b] = .ofRes [] true (g [ofV v, ofV w]) := by
      simp [GModel.EDen.call, he, hga he.1, hgb he.2, hval, hwal]
    rw [hc]
    rcases hf v w hv hw with ⟨z, hz, h1, h2⟩ | ⟨e, e', h1, h2⟩
    · rw [h2]
      exact ⟨fun _ => ⟨z, hz, rfl, fun res => by rw [hS', h1]⟩, fun h => absurd rfl h,
        fun e h => (by rw [hS', h1] at h; cases h), typed⟩
    · rw [h2]
      exact ⟨fun h => (by simp [GModel.EDen.ofRes] at h), fun _ => ⟨e, (hS' _).2 h1.symm⟩,
        fun _ _ => (by simp [GModel.EDen.ofRes]), typed⟩
  · have hne : (GModel.EDen.call g [a, b]).errs ≠ [] := by
      have : [a, b].flatMap (·.errs) ≠ [] := by simpa using he
      unfold GModel.EDen.call GModel.EDen.ofRes
      split
      · split
        · exact this
        · simp
      · exact this
    refine ⟨fun h => absurd h hne, fun _ => ?_, fun _ _ => hne, typed⟩
    by_cases h1 : a.errs = []
    · obtain ⟨e, h⟩ := hb.error fun h2 => he ⟨h1, h2⟩
      obtain ⟨ra, hra⟩ := ha.some
      exact ⟨e, (hS _).2 ⟨_, _, hra, h, .inr ⟨e, .inr rfl, rfl⟩⟩⟩
    · obtain ⟨e, h⟩ := ha.error h1
      obtain ⟨rb, hrb⟩ := hb.some
      exact ⟨e, (hS _).2 ⟨_, _, h, hrb, .inr ⟨e, .inl rfl, rfl⟩⟩⟩

theorem boolish {v : Value} (h : v.HasType .bool) : v = none ∨ ∃ b, v = some (.bool b) := by
  rcases v with _ | ⟨b⟩ | i
  · exact .inl rfl
  · exact .inr ⟨b, rfl⟩
  · exact (h _ rfl).elim

theorem intish {v : Value} (h : v.HasType .int64) : v = none ∨ ∃ i, v = some (.int i) := by
  rcases v with _ | b | i
  · exact .inl rfl
  · exact (h _ rfl).elim
  · exact .inr ⟨i, rfl⟩

theorem agrees_conn (c : Conn) {S Sa Sb : Res → Prop} {a b : GModel.EDen} (ha : Agrees Sa a .bool)
    (hb : Agrees Sb b .bool) (hga : a.Good) (hgb : b.Good)
    (hS : ∀ res, S res ↔ ∃ ra rb, Sa ra ∧ Sb rb ∧ c.Out ra rb res) :
    Agrees S (.conn c.absorbing a b) .bool := by
  have typed : ∀ x, S (.ok x) → x.HasType .bool := by
    intro x h
    obtain ⟨ra, rb, -, -, ⟨e, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨v, w, -, -, h⟩⟩ := (hS _).1 h
    · cases h
    · cases h; intro d hd; cases hd; trivial
    · cases h; intro d hd; cases hd
    · exact Conn.strict_typed h.symm
  by_cases he : a.errs = [] ∧ b.errs = []
  · obtain ⟨v, hv, hval, hu⟩ := ha.sure he.1
    obtain ⟨w, hw, hwal, hu'⟩ := hb.sure he.2
    obtain ⟨p, q, hp, hq, hs⟩ := c.strict_ok hv hw
    have hS' : ∀ res, S res ↔ res = c.strict v w := by
      intro res; rw [hS]
      constructor
      · rintro ⟨ra, rb, hra, hrb, h⟩
        cases (hu _).1 hra; cases (hu' _).1 hrb
        rcases h with ⟨e, h | h, -⟩ | ⟨h, rfl⟩ | ⟨⟨e, ⟨h, -⟩ | ⟨-, h⟩⟩, -⟩ | ⟨x, y, hx, hy, rfl⟩
        · cases h
        · cases h
        · refine (Conn.strict_absorb c v w p q hp hq ?_).symm
          exact h.imp Except.ok.inj Except.ok.inj
        · cases h
        · cases h
        · cases hx; cases hy; rfl
      · rintro rfl
        exact ⟨_, _, (hu _).2 rfl, (hu' _).2 rfl, .inr (.inr (.inr ⟨v, w, rfl, rfl, rfl⟩))⟩
    have hden : GModel.EDen.conn c.absorbing a b = ⟨ofV (Value.ofBool (c.op p q)), true, []⟩ := by
      simp only [GModel.EDen.conn, he.1, he.2, hga he.1, hgb he.2, hval, hwal]
      rcases boolish hv with rfl | ⟨x, rfl⟩ <;> rcases boolish hw with rfl | ⟨y, rfl⟩ <;>
        cases hp <;> cases hq <;> cases c <;> (try cases x) <;> (try cases y) <;> decide
    rw [hden]
    exact ⟨fun _ => ⟨_, Value.ofBool_hasType _, rfl, fun res => by rw [hS', hs]⟩, fun h => absurd rfl h,
      fun e h => (by rw [hS', hs] at h; cases h), typed⟩
  · have hne : (GModel.EDen.conn c.absorbing a b).errs ≠ [] := by
      simp only [GModel.EDen.conn, ne_eq, List.append_eq_nil_iff]
      exact fun h => he h.1
    refine ⟨fun h => absurd h hne, fun _ => ?_, fun _ _ => hne, typed⟩
    by_cases h1 : a.errs = []
    · obtain ⟨e, h⟩ := hb.error fun h2 => he ⟨h1, h2⟩
      obtain ⟨ra, hra⟩ := ha.some
      exact ⟨e, (hS _).2 ⟨_, _, hra, h, .inl ⟨e, .inr rfl, rfl⟩⟩⟩
    · obtain ⟨e, h⟩ := ha.error h1
      obtain ⟨rb, hrb⟩ := hb.some
      exact ⟨e, (hS _).2 ⟨_, _, h, hrb, .inl ⟨e, .inl rfl, rfl⟩⟩⟩

theorem same_ok {t : SqlType} {v : Value} {new : Except GModel.Err GModel.Val} (h : v.HasType t)
    (hn : new = .ok (ofV v)) : Same t (.ok v) new := .inl ⟨v, h, rfl, hn⟩

theorem null_typed (t : SqlType) : Value.HasType none t := fun _ h => nomatch h
theorem bool_typed (b : Bool) : Value.HasType (Value.bool b) .bool := fun _ h => by cases h; trivial

theorem natAbs_eq (i : Int) : GModel.InInt64 (i.natAbs : Int) ↔ InInt64 (i.natAbs : Int) := Iff.rfl

/-- **Expressions agree**, on every row of the schema. -/
theorem emb_agrees (c : Ctx) (w : GModel.World) {s : Schema} {r : Row} (hr : r.HasSchema s) {e : Expr} {e' : GE}
    {t : SqlType} (h : Emb s e e' t) :
    Agrees (e.Sem ⟨Registry.core, c⟩ r) (e'.den w (ofRow r)) t := by
  have good : ∀ x : GE, (x.den w (ofRow r)).Good := fun x => x.den_good w _
  induction h with
  | @col i t hi =>
    obtain ⟨v, hv, ht⟩ := hr i t hi
    have hd : (GModel.Expr.col i).den w (ofRow r) = .pure (ofV v) := by
      simp [GModel.Expr.den, ofRow, List.getElem?_map, hv]
    rw [hd]
    have hS : ∀ res, (Expr.col i).Sem ⟨Registry.core, c⟩ r res ↔ res = .ok v := fun res => by simp [Expr.Sem, hv]
    exact ⟨fun _ => ⟨v, ht, rfl, hS⟩, fun h => absurd rfl h, fun e h => (by cases (hS _).1 h),
      fun x h => by cases (hS _).1 h; exact ht⟩
  | @lit t v hv =>
    have hS : ∀ res, (Expr.lit t v).Sem ⟨Registry.core, c⟩ r res ↔ res = .ok v := fun res => by simp [Expr.Sem]
    exact ⟨fun _ => ⟨v, hv, rfl, hS⟩, fun h => absurd rfl h, fun e h => (by cases (hS _).1 h),
      fun x h => by cases (hS _).1 h; exact hv⟩
  | add _ _ iha ihb =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 addD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_add]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩
    · exact same_ok (null_typed _) rfl
    · exact same_ok (null_typed _) rfl
    · exact same_ok (null_typed _) rfl
    · by_cases hij : InInt64 (i + j)
      · refine .inl ⟨Value.int (i + j), fun d hd => by cases hd; exact hij, by simp [strict2, addD, hij], ?_⟩
        have : GModel.InInt64 (i + j) := hij
        simp [ofV, GModel.Fn.app, GModel.arith, GModel.strict2, GModel.int64?, this, Value.int]
      · refine .inr ⟨.overflow, .overflow, by simp [strict2, addD, hij], ?_⟩
        have : ¬ GModel.InInt64 (i + j) := hij
        simp [ofV, GModel.Fn.app, GModel.arith, GModel.strict2, GModel.int64?, this]
  | lessInt _ _ iha ihb =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 lessD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_less_int]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  | lessBool _ _ iha ihb =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 lessD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_less_bool]) fun x y hx hy => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩ <;> rcases boolish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  | equalInt _ _ iha ihb =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 equalD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_equal_int]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  | equalBool _ _ iha ihb =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 equalD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_equal_bool]) fun x y hx hy => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩ <;> rcases boolish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  | not _ iha =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_one iha (good _) (f := fun x => strict1 notD [x])
      (fun res => by rw [Expr.sem_call1]; simp only [core_not]) fun x hx => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · exact same_ok (bool_typed _) rfl
  | isNull _ iha =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_one iha (good _) (f := fun x => .ok (Value.bool x.isNone))
      (fun res => by rw [Expr.sem_call1]; simp only [core_is_null]) fun x hx => ?_
    rcases x with _ | b | i <;> exact same_ok (bool_typed _) (by simp [ofV, GModel.Fn.app, Value.bool])
  | abs _ iha =>
    simp only [GModel.Expr.den, GModel.Expr.denList]
    refine agrees_one iha (good _) (f := fun x => strict1 absD [x])
      (fun res => by rw [Expr.sem_call1]; simp only [core_abs]) fun x hx => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · by_cases hi : InInt64 (i.natAbs : Int)
      · refine .inl ⟨Value.int i.natAbs, fun d hd => by cases hd; exact hi, by simp [strict1, absD, hi], ?_⟩
        have : GModel.InInt64 (i.natAbs : Int) := hi
        simp only [ofV, GModel.Fn.app, GModel.strict1, GModel.int64?, ite_eq_left this, Value.int]
      · refine .inr ⟨.overflow, .overflow, by simp [strict1, absD, hi], ?_⟩
        have : ¬ GModel.InInt64 (i.natAbs : Int) := hi
        simp only [ofV, GModel.Fn.app, GModel.strict1, GModel.int64?, ite_eq_right this]
  | safeAbs _ iha =>
    simp only [GModel.Expr.den, GModel.Expr.denList, GModel.EDen.safeCall]
    refine agrees_one iha (good _) (f := fun x => SafeSpec.apply ⟨[.overflow]⟩ (strict1 absD [x]))
      (fun res => by rw [Expr.sem_call1]; simp only [core_safe_abs]) fun x hx => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · by_cases hi : InInt64 (i.natAbs : Int)
      · refine .inl ⟨Value.int i.natAbs, fun d hd => by cases hd; exact hi, by simp [strict1, absD, hi, SafeSpec.apply], ?_⟩
        have : GModel.InInt64 (i.natAbs : Int) := hi
        simp only [ofV, GModel.Fn.app, GModel.strict1, GModel.int64?, ite_eq_left this, Value.int]; rfl
      · refine .inl ⟨none, null_typed _, by simp [strict1, absD, hi, SafeSpec.apply], ?_⟩
        have : ¬ GModel.InInt64 (i.natAbs : Int) := hi
        simp only [ofV, GModel.Fn.app, GModel.strict1, GModel.int64?, ite_eq_right this]; rfl
  | and _ _ iha ihb =>
    simp only [GModel.Expr.den]
    exact agrees_conn .and iha ihb (good _) (good _) fun res => by rw [Expr.sem_call2]; simp only [core_and]
  | or _ _ iha ihb =>
    simp only [GModel.Expr.den]
    exact agrees_conn .or iha ihb (good _) (good _) fun res => by rw [Expr.sem_call2]; simp only [core_or]

/-! ## Queries -/

/-- The SELECT list, expression by expression. -/
inductive EmbAll (s : Schema) : List Expr → List GE → Prop
  | nil : EmbAll s [] []
  | cons {e e' t es es'} : Emb s e e' t → EmbAll s es es' → EmbAll s (e :: es) (e' :: es')

/-- `SELECT es FROM src WHERE f` in the research model. -/
def rel (src : String) (f' : GE) (es' : List GE) : GModel.Rel := .project es' (.filter f' (.table src))

/-- What an established verification says about one input, in the present model. -/
def PresentVerified (env : Env) (q : Query) (db : Database) (post : Table → Prop) : Prop :=
  (∃ t, srcSem env q db (.success t)) ∧ ¬ srcSem env q db .failure ∧ ∀ t, srcSem env q db (.success t) → post t

section
variable {c : Ctx} {w : GModel.World} {s : Schema} {r : Row}

theorem select_error (hr : r.HasSchema s) {es : List Expr} {es' : List GE} (h : EmbAll s es es') :
    (∃ rs, Expr.SemAll ⟨Registry.core, c⟩ r es rs) ∧
    ((∃ rs e, Expr.SemAll ⟨Registry.core, c⟩ r es rs ∧ .error e ∈ rs) ↔
      ∃ e' ∈ es', (e'.den w (ofRow r)).errs ≠ []) := by
  induction h with
  | nil => simp [Expr.SemAll]
  | @cons e e' t es es' he _ ih =>
    have ha := emb_agrees c w hr he
    obtain ⟨⟨rs, hrs⟩, ih⟩ := ih
    obtain ⟨x, hx⟩ := ha.some
    refine ⟨⟨_, x, rs, hx, hrs, rfl⟩, ?_⟩
    constructor
    · rintro ⟨_, er, ⟨y, rest, hy, hrest, rfl⟩, hm⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨e', List.mem_cons_self, ha.errs _ hy⟩
      · obtain ⟨x', hx', h⟩ := ih.1 ⟨rest, er, hrest, hm⟩
        exact ⟨x', List.mem_cons_of_mem _ hx', h⟩
    · rintro ⟨x', hx', h⟩
      rcases List.mem_cons.1 hx' with rfl | hx'
      · obtain ⟨er, her⟩ := ha.error h
        exact ⟨_, er, ⟨_, _, her, hrs, rfl⟩, List.mem_cons_self⟩
      · obtain ⟨rs', er, h1, h2⟩ := ih.2 ⟨x', hx', h⟩
        exact ⟨_, er, ⟨x, rs', hx, h1, rfl⟩, List.mem_cons_of_mem _ h2⟩

theorem select_value (hr : r.HasSchema s) {es : List Expr} {es' : List GE} (h : EmbAll s es es')
    (he : ∀ e' ∈ es', (e'.den w (ofRow r)).errs = []) :
    ∃ out, ofRow out = es'.map (fun e' => (e'.den w (ofRow r)).val) ∧
      ∀ rs, Expr.SemAll ⟨Registry.core, c⟩ r es rs ↔ rs = okAll out := by
  induction h with
  | nil => exact ⟨[], rfl, fun rs => by simp [Expr.SemAll, okAll]⟩
  | @cons e e' t es es' hx _ ih =>
    obtain ⟨v, -, hv, hu⟩ := (emb_agrees c w hr hx).sure (he e' List.mem_cons_self)
    obtain ⟨out, ho, hrs⟩ := ih fun x hx => he x (List.mem_cons_of_mem _ hx)
    refine ⟨v :: out, by rw [List.map_cons, hv, ← ho]; rfl, fun rs => ?_⟩
    simp only [Expr.SemAll]
    constructor
    · rintro ⟨x, rest, h1, h2, rfl⟩
      rw [(hu _).1 h1, (hrs _).1 h2]; rfl
    · rintro rfl; exact ⟨_, _, (hu _).2 rfl, (hrs _).2 rfl, rfl⟩

/-- No error is possible on the row, in the filter or in the SELECT list. -/
def RowFine (w : GModel.World) (f' : GE) (es' : List GE) (r : Row) : Prop :=
  (f'.den w (ofRow r)).errs = [] ∧ ∀ e' ∈ es', (e'.den w (ofRow r)).errs = []

theorem rowErr_iff (hr : r.HasSchema s) {src : String} {f : Expr} {f' : GE} {es : List Expr} {es' : List GE}
    (hf : Emb s f f' .bool) (hes : EmbAll s es es') :
    (∃ e, Query.RowErr ⟨Registry.core, c⟩ { source := src, select := es, filter := f } r e) ↔ ¬ RowFine w f' es' r := by
  have ha := emb_agrees c w hr hf
  have hb := (select_error (c := c) (w := w) hr hes).2
  unfold Query.RowErr RowFine
  constructor
  · rintro ⟨e, h | ⟨v, hv, h⟩ | ⟨rs, h1, h2⟩⟩ ⟨h3, h4⟩
    · exact ha.errs e h h3
    · obtain ⟨b, hb, -⟩ := Value.asBool_of_hasType (ha.typed v hv)
      rw [hb] at h; cases h
    · obtain ⟨x, hx, hn⟩ := hb.1 ⟨rs, e, h1, h2⟩
      exact hn (h4 x hx)
  · intro h
    by_cases h1 : (f'.den w (ofRow r)).errs = []
    · have : ∃ e' ∈ es', (e'.den w (ofRow r)).errs ≠ [] :=
        Classical.byContradiction fun hn => h ⟨h1, fun x hx => Classical.byContradiction fun h2 => hn ⟨x, hx, h2⟩⟩
      obtain ⟨rs, e, h2, h3⟩ := hb.2 this
      exact ⟨e, .inr (.inr ⟨rs, h2, h3⟩)⟩
    · obtain ⟨e, he⟩ := ha.error h1; exact ⟨e, .inl he⟩

/-- On a row without a possible error the present model keeps the row that the research
model computes, or drops it as the research model does. -/
theorem rowSem_iff (hr : r.HasSchema s) {src : String} {f : Expr} {f' : GE} {es : List Expr} {es' : List GE}
    (hf : Emb s f f' .bool) (hes : EmbAll s es es') (hfine : RowFine w f' es' r) :
    ∃ x : Option Row, (∀ y, Query.RowSem ⟨Registry.core, c⟩ { source := src, select := es, filter := f } r y ↔ y = x) ∧
      x.map ofRow = if (f'.den w (ofRow r)).val.isTrue then
        some (es'.map fun e' => (e'.den w (ofRow r)).val) else none := by
  obtain ⟨v, hv, hval, hu⟩ := (emb_agrees c w hr hf).sure hfine.1
  obtain ⟨out, ho, hrs⟩ := select_value (c := c) hr hes hfine.2
  have hbad : ∀ {b}, v.asBool = .ok b → b ≠ some true →
      ∃ x : Option Row, (∀ y, Query.RowSem ⟨Registry.core, c⟩ { source := src, select := es, filter := f } r y ↔ y = x) ∧
        x.map ofRow = none := by
    intro b hb hne
    refine ⟨none, fun y => ⟨?_, ?_⟩, rfl⟩
    · rintro ⟨v', hv', ⟨h, -⟩ | ⟨-, -, -, rfl⟩⟩
      · cases (hu _).1 hv'; rw [hb] at h; exact absurd (Except.ok.inj h) hne
      · rfl
    · rintro rfl; exact ⟨v, (hu _).2 rfl, .inr ⟨b, hb, hne, rfl⟩⟩
  rcases boolish hv with rfl | ⟨_ | _, rfl⟩
  · simpa [hval, ofV, GModel.Val.isTrue] using hbad (b := none) rfl (by simp)
  · simpa [hval, ofV, GModel.Val.isTrue] using hbad (b := some false) rfl (by simp)
  · refine ⟨some out, fun y => ⟨?_, ?_⟩, by simp [hval, ofV, GModel.Val.isTrue, ho]⟩
    · rintro ⟨v', hv', ⟨-, out', h, rfl⟩ | ⟨b, h, hne, -⟩⟩
      · rw [okAll_inj ((hrs _).1 h)]
      · cases (hu _).1 hv'; cases h; exact absurd rfl hne
    · rintro rfl; exact ⟨_, (hu _).2 rfl, .inl ⟨rfl, out, (hrs _).2 rfl, rfl⟩⟩

end

theorem pointwise_unique {R : Row → Option Row → Prop} {g : Row → Option Row} : ∀ {rows : List Row}
    {xs : List (Option Row)}, (∀ r ∈ rows, ∀ y, R r y ↔ y = g r) → (Pointwise R rows xs ↔ xs = rows.map g)
  | [], xs, _ => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil⟩
  | r :: rows, xs, h => by
    constructor
    · intro hp
      cases hp with
      | cons h1 h2 =>
        rw [(h r List.mem_cons_self _).1 h1,
          (pointwise_unique fun r hr => h r (List.mem_cons_of_mem _ hr)).1 h2]; rfl
    · rintro rfl
      exact .cons ((h r List.mem_cons_self _).2 rfl)
        ((pointwise_unique fun r hr => h r (List.mem_cons_of_mem _ hr)).2 rfl)

/-- **An established verification means the same in both models**, for every query of the
range the product supports, every statement about the output (as rows of the research model,
independent of the order of rows) and every database whose source table conforms to the
schema. -/
theorem present_iff (c : Ctx) (w : GModel.World) {s : Schema} {src : String} {f : Expr} {f' : GE} {es : List Expr}
    {es' : List GE} (hf : Emb s f f' .bool) (hes : EmbAll s es es') {db : Database}
    (hdb : ∀ t, db src = some t → ∀ r ∈ t, r.HasSchema s) {post : GModel.Table → Prop}
    (hbag : ∀ s t : GModel.Table, s.Perm t → post s → post t) :
    PresentVerified ⟨Registry.core, c⟩ { source := src, select := es, filter := f } db (fun t => post (ofTable t)) ↔
      GModel.Verified w (rel src f' es') (ofDb db) post := by
  rw [GModel.Rel.verified_iff hbag]
  let q : Query := { source := src, select := es, filter := f }
  have hof : q.OrderFree := ⟨rfl, rfl⟩
  show PresentVerified ⟨Registry.core, c⟩ q db _ ↔ _
  cases ht : db src with
  | none =>
    refine iff_of_false (fun h => h.2.1 ((srcSem_failure hof db).2 ⟨_, .inl ⟨ht, rfl⟩⟩)) fun h => ?_
    have := (h .id).1
    simp [GModel.Rel.run, rel, GModel.Rel.den, ofDb, ht, GModel.Den.project, GModel.Den.filter] at this
  | some rows =>
    have hrows := hdb rows ht
    -- the errors of the research model are those of the present model
    have herr : ∀ ch, ((rel src f' es').run w ch (ofDb db)).errs = [] ↔ ∀ r ∈ rows, RowFine w f' es' r := by
      intro ch
      simp only [GModel.Rel.run, rel, GModel.Rel.den, ofDb, ht, Option.map_some, GModel.Den.project,
        List.append_eq_nil_iff, GModel.errsOnAll_nil, GModel.Den.mem_filter_reach, GModel.Den.reach_leaf]
      simp only [GModel.Den.filter, List.nil_append, GModel.Den.reach_leaf, GModel.condErrs, List.append_eq_nil_iff,
        List.flatMap_eq_nil_iff, ofTable, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rintro ⟨h1, h2⟩ r hr
        exact ⟨(h1 r hr).1, fun e' he' => h2 e' he' r hr⟩
      · intro h
        refine ⟨fun r hr => ⟨(h r hr).1, ?_⟩, fun e' he' r hr => (h r hr).2 e' he'⟩
        obtain ⟨v, hv, hval, -⟩ := (emb_agrees c w (hrows r hr) hf).sure (h r hr).1
        rcases boolish hv with rfl | ⟨b, rfl⟩ <;> simp [hval, ofV, GModel.Val.isBoolish]
    have hfail : srcSem ⟨Registry.core, c⟩ q db .failure ↔ ¬ ∀ r ∈ rows, RowFine w f' es' r := by
      rw [srcSem_failure hof]
      constructor
      · rintro ⟨e, ⟨h, -⟩ | ⟨rows', h, r, hr, he⟩⟩ hall
        · rw [show db q.source = some rows from ht] at h; cases h
        · rw [show db q.source = some rows from ht] at h; cases h
          exact (rowErr_iff (hrows r hr) hf hes).1 ⟨e, he⟩ (hall r hr)
      · intro h
        obtain ⟨r, hr⟩ := Classical.not_forall.1 h
        obtain ⟨hr, hn⟩ := Classical.not_imp.1 hr
        obtain ⟨e, he⟩ := (rowErr_iff (c := c) (src := src) (hrows r hr) hf hes).2 hn
        exact ⟨e, .inr ⟨rows, ht, r, hr, he⟩⟩
    by_cases hall : ∀ r ∈ rows, RowFine w f' es' r
    · -- the one result of both models
      classical
      have hex : ∃ g : Row → Option Row, ∀ r ∈ rows, (∀ y, q.RowSem ⟨Registry.core, c⟩ r y ↔ y = g r) ∧
          (g r).map ofRow = if (f'.den w (ofRow r)).val.isTrue then
            some (es'.map fun e' => (e'.den w (ofRow r)).val) else none := by
        refine ⟨fun r => if h : ∃ x, r ∈ rows ∧ q.RowSem ⟨Registry.core, c⟩ r x then h.choose else none, fun r hr => ?_⟩
        obtain ⟨x, hx, hm⟩ := rowSem_iff (c := c) (src := src) (hrows r hr) hf hes (hall r hr)
        have h : ∃ x, r ∈ rows ∧ q.RowSem ⟨Registry.core, c⟩ r x := ⟨x, hr, (hx x).2 rfl⟩
        have : h.choose = x := (hx _).1 h.choose_spec.2
        simp only [h, ↓reduceDIte, this]
        exact ⟨hx, hm⟩
      obtain ⟨g, hg⟩ := hex
      have hsucc : ∀ t, srcSem ⟨Registry.core, c⟩ q db (.success t) ↔ (rows.filterMap g).Perm t := by
        intro t
        rw [srcSem_success hof]
        constructor
        · rintro ⟨rows', xs, h, hp, hperm⟩
          rw [show db q.source = some rows from ht] at h; cases h
          rw [(pointwise_unique fun r hr => (hg r hr).1).1 hp] at hperm
          simpa [List.filterMap_map] using hperm
        · intro h
          exact ⟨rows, _, ht, (pointwise_unique fun r hr => (hg r hr).1).2 rfl, by simpa [List.filterMap_map] using h⟩
      have hnew : ∀ ch, ((rel src f' es').run w ch (ofDb db)).rows = ofTable (rows.filterMap g) := by
        intro ch
        simp only [GModel.Rel.run, rel, GModel.Rel.den, ofDb, ht, Option.map_some, GModel.Den.project,
          GModel.Den.filter, List.nil_append, ofTable]
        rw [List.map_filterMap]
        have : ∀ l : List Row, (∀ r ∈ l, r ∈ rows) →
            ((l.map ofRow).filter fun r => (f'.den w r).val.isTrue).map
              (GModel.valsOf (es'.map fun e r => e.den w r)) = l.filterMap fun r => (g r).map ofRow := by
          intro l hl
          induction l with
          | nil => rfl
          | cons r l ih =>
            have ih := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
            rw [List.filterMap_cons, (hg r (hl r List.mem_cons_self)).2, ← ih]
            cases h : (f'.den w (ofRow r)).val.isTrue <;> simp [h, GModel.valsOf, Function.comp_def]
        exact this rows fun _ h => h
      constructor
      · rintro ⟨-, -, h⟩ ch
        exact ⟨(herr ch).2 hall, by rw [hnew ch]; exact h _ ((hsucc _).2 (.refl _))⟩
      · intro h
        refine ⟨⟨_, (hsucc _).2 (.refl _)⟩, fun hf => hfail.1 hf hall, fun t ht => ?_⟩
        exact hbag _ _ (((hsucc t).1 ht).map ofRow) (by have := (h .id).2; rwa [hnew .id] at this)
    · exact iff_of_false (fun h => h.2.1 (hfail.2 hall)) fun h => hall ((herr .id).1 (h .id).1)

end Bridge
