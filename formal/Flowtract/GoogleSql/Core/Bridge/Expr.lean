import Flowtract.GoogleSql.Core.Laws
import Flowtract.GoogleSql.Lemmas
import Flowtract.GoogleSql.Typing

/-!
# Flowtract.GoogleSql.Core.Bridge.Expr — the expressions of the one-table model in the core

`toExpr` writes an expression over `Registry.core` as an expression of the core. For every
expression the type checker accepts the two say the same (`toExpr_agrees`): the core reports a
possible error exactly where the one-table model permits a failure, and otherwise the core
computes the one permitted value.
-/

namespace Flowtract.GoogleSql.Bridge

/-! ## Values -/

def toType : SqlType → Core.SqlType
  | .bool => .bool
  | .int64 => .int64

def toValue : Value → Core.Value
  | none => none
  | some (.bool b) => some (.bool b)
  | some (.int i) => some (.int i)

def toRow (r : Row) : Core.Row := r.map toValue
def toTable (t : Table) : Core.Table := t.map toRow
def toDb (db : Database) : Core.Database := fun n => (db n).map toTable

mutual
/-- 意味: 1 表モデルの式を、新しい中核の式で書いたもの。型の付かない式には意味を与えない（NULL にする）。

例: `NOT is_cancelled` は `NOT is_cancelled`、2 項の AND は、2 つの条件を並べた AND になる。 -/
def toExpr : Expr → Core.Expr
  | .col i => .col i
  | .lit t v => .lit (toType t) (toValue v)
  | .call f _ args =>
    let as := toExprs args
    match f.id, f.safe with
    | "$add", false => .call .add as
    | "$less", false => .call .lt as
    | "$equal", false => .call .eq as
    | "$not", false => .call .not as
    | "$is_null", false => .call .isNull as
    | "ABS", false => .call .abs as
    | "ABS", true => .safe .abs as
    | "$and", false => .conn false as
    | "$or", false => .conn true as
    | _, _ => .lit .bool none
def toExprs : List Expr → List Core.Expr
  | [] => []
  | e :: es => toExpr e :: toExprs es
end

/-- The usable calls of the registry, one line per signature. -/
inductive Call : FnRef → Signature → Prop
  | add : Call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩
  | lessInt : Call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩
  | lessBool : Call ⟨"$less", false⟩ ⟨[.bool, .bool], .bool⟩
  | equalInt : Call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩
  | equalBool : Call ⟨"$equal", false⟩ ⟨[.bool, .bool], .bool⟩
  | not : Call ⟨"$not", false⟩ ⟨[.bool], .bool⟩
  | isNull (t : SqlType) : Call ⟨"$is_null", false⟩ ⟨[t], .bool⟩
  | abs : Call ⟨"ABS", false⟩ ⟨[.int64], .int64⟩
  | safeAbs : Call ⟨"ABS", true⟩ ⟨[.int64], .int64⟩
  | and : Call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩
  | or : Call ⟨"$or", false⟩ ⟨[.bool, .bool], .bool⟩

theorem call_of_entry {f : FnRef} {o : Signature} {sp : SigSpec} (h : Registry.core.entry f o = some sp) : Call f o := by
  obtain ⟨id, safe⟩ := f
  unfold Registry.entry at h
  split at h
  · cases h
  · rename_i sp hf
    split at h
    · cases h
    · rename_i s hr
      split at h
      · rename_i hu
        obtain ⟨hm, hid⟩ := only?_some hf
        obtain ⟨hs, ho⟩ := only?_some hr
        simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hm
        simp only [beq_iff_eq] at hid
        subst hid
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [addSpec, equalSpec, lessSpec, notSpec, isNullSpec, absSpec, andSpec, orSpec, List.mem_cons,
            List.not_mem_nil, or_false] at hs
        case inr.inr.inr.inr.inl =>
          subst hs
          cases safe
          · obtain ⟨ps, ret⟩ := o
            simp only [isNullAny, Bool.and_eq_true, beq_iff_eq] at ho
            obtain ⟨hl, rfl⟩ := ho
            obtain _ | ⟨t, _ | _⟩ := ps <;> simp at hl
            exact .isNull t
          · exact absurd hu (by decide)
        case inr.inl | inr.inr.inl =>
          rcases hs with rfl | rfl <;> obtain rfl := beq_iff_eq.1 ho <;> cases safe <;>
            first | constructor | exact absurd hu (by decide)
        all_goals
          subst hs
          obtain rfl := beq_iff_eq.1 ho
          cases safe <;> first | constructor | exact absurd hu (by decide)
      · cases h

/-- The permitted results `S` and the computed meaning `d` say the same about success and
failure. -/
structure Agrees (S : Res → Prop) (d : Core.EDen) (t : SqlType) : Prop where
  /-- Without a possible error there is exactly one result, the computed value. -/
  sure : d.errs = [] → ∃ v, v.HasType t ∧ d.val = toValue v ∧ ∀ res, S res ↔ res = .ok v
  error : d.errs ≠ [] → ∃ e, S (.error e)
  errs : ∀ e, S (.error e) → d.errs ≠ []
  typed : ∀ v, S (.ok v) → v.HasType t

theorem Agrees.some {S : Res → Prop} {d : Core.EDen} {t : SqlType} (h : Agrees S d t) : ∃ res, S res := by
  by_cases he : d.errs = []
  · obtain ⟨v, -, -, hv⟩ := h.sure he; exact ⟨_, (hv _).2 rfl⟩
  · obtain ⟨e, he⟩ := h.error he; exact ⟨_, he⟩

/-- One result of the present model and one of the research model say the same. -/
def Same (t : SqlType) (old : Res) (new : Except Core.Err Core.Value) : Prop :=
  (∃ v, v.HasType t ∧ old = .ok v ∧ new = .ok (toValue v)) ∨ (∃ e e', old = .error e ∧ new = .error e')

theorem agrees_one {S Sa : Res → Prop} {a : Core.EDen} {t u : SqlType} {f : Value → Res}
    {g : List Core.Value → Except Core.Err Core.Value} (ha : Agrees Sa a t) (hg : a.Good)
    (hS : ∀ res, S res ↔ ∃ ra, Sa ra ∧ ((∃ v, ra = .ok v ∧ res = f v) ∨ (∃ e, ra = .error e ∧ res = .error e)))
    (hf : ∀ v, v.HasType t → Same u (f v) (g [toValue v])) : Agrees S (.call g [a]) u := by
  by_cases he : a.errs = []
  · obtain ⟨v, hv, hval, hu⟩ := ha.sure he
    have hS' : ∀ res, S res ↔ res = f v := by
      intro res; rw [hS]
      constructor
      · rintro ⟨ra, hra, ⟨w, rfl, rfl⟩ | ⟨e, rfl, -⟩⟩
        · cases (hu _).1 hra; rfl
        · cases (hu _).1 hra
      · rintro rfl; exact ⟨_, (hu _).2 rfl, .inl ⟨v, rfl, rfl⟩⟩
    have hc : Core.EDen.call g [a] = .ofRes [] true (g [toValue v]) := by
      simp [Core.EDen.call, he, hg he, hval]
    rw [hc]
    rcases hf v hv with ⟨w, hw, h1, h2⟩ | ⟨e, e', h1, h2⟩
    · rw [h2]
      exact ⟨fun _ => ⟨w, hw, rfl, fun res => by rw [hS', h1]⟩, fun h => absurd rfl h,
        fun e h => (by rw [hS', h1] at h; cases h), fun x h => (by rw [hS', h1] at h; cases h; exact hw)⟩
    · rw [h2]
      exact ⟨fun h => (by simp [Core.EDen.ofRes] at h), fun _ => ⟨e, (hS' _).2 h1.symm⟩,
        fun _ _ => (by simp [Core.EDen.ofRes]), fun x h => (by rw [hS', h1] at h; cases h)⟩
  · have hne : (Core.EDen.call g [a]).errs ≠ [] := by
      unfold Core.EDen.call Core.EDen.ofRes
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

theorem agrees_two {S Sa Sb : Res → Prop} {a b : Core.EDen} {t t' u : SqlType} {f : Value → Value → Res}
    {g : List Core.Value → Except Core.Err Core.Value} (ha : Agrees Sa a t) (hb : Agrees Sb b t')
    (hga : a.Good) (hgb : b.Good)
    (hS : ∀ res, S res ↔ ∃ ra rb, Sa ra ∧ Sb rb ∧ ((∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = f x y) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e)))
    (hf : ∀ x y, x.HasType t → y.HasType t' → Same u (f x y) (g [toValue x, toValue y])) : Agrees S (.call g [a, b]) u := by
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
    have hc : Core.EDen.call g [a, b] = .ofRes [] true (g [toValue v, toValue w]) := by
      simp [Core.EDen.call, he, hga he.1, hgb he.2, hval, hwal]
    rw [hc]
    rcases hf v w hv hw with ⟨z, hz, h1, h2⟩ | ⟨e, e', h1, h2⟩
    · rw [h2]
      exact ⟨fun _ => ⟨z, hz, rfl, fun res => by rw [hS', h1]⟩, fun h => absurd rfl h,
        fun e h => (by rw [hS', h1] at h; cases h), typed⟩
    · rw [h2]
      exact ⟨fun h => (by simp [Core.EDen.ofRes] at h), fun _ => ⟨e, (hS' _).2 h1.symm⟩,
        fun _ _ => (by simp [Core.EDen.ofRes]), typed⟩
  · have hne : (Core.EDen.call g [a, b]).errs ≠ [] := by
      have : [a, b].flatMap (·.errs) ≠ [] := by simpa using he
      unfold Core.EDen.call Core.EDen.ofRes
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

theorem agrees_conn (c : Conn) {S Sa Sb : Res → Prop} {a b : Core.EDen} (ha : Agrees Sa a .bool)
    (hb : Agrees Sb b .bool) (hga : a.Good) (hgb : b.Good)
    (hS : ∀ res, S res ↔ ∃ ra rb, Sa ra ∧ Sb rb ∧ c.Out ra rb res) :
    Agrees S (.conn c.absorbing [a, b]) .bool := by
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
    have hden : Core.EDen.conn c.absorbing [a, b] = ⟨toValue (Value.ofBool (c.op p q)), true, []⟩ := by
      obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := hga rfl
      obtain rfl := hgb rfl
      obtain rfl := hval
      obtain rfl := hwal
      rcases boolish hv with rfl | ⟨x, rfl⟩ <;> rcases boolish hw with rfl | ⟨y, rfl⟩ <;>
        cases hp <;> cases hq <;> cases c <;> (try cases x) <;> (try cases y) <;> decide
    rw [hden]
    exact ⟨fun _ => ⟨_, Value.ofBool_hasType _, rfl, fun res => by rw [hS', hs]⟩, fun h => absurd rfl h,
      fun e h => (by rw [hS', hs] at h; cases h), typed⟩
  · have hne : (Core.EDen.conn c.absorbing [a, b]).errs ≠ [] := by
      rw [ne_eq, Core.EDen.conn_errs_nil]
      exact fun h => he ⟨(h a (by simp)).1, (h b (by simp)).1⟩
    refine ⟨fun h => absurd h hne, fun _ => ?_, fun _ _ => hne, typed⟩
    by_cases h1 : a.errs = []
    · obtain ⟨e, h⟩ := hb.error fun h2 => he ⟨h1, h2⟩
      obtain ⟨ra, hra⟩ := ha.some
      exact ⟨e, (hS _).2 ⟨_, _, hra, h, .inl ⟨e, .inr rfl, rfl⟩⟩⟩
    · obtain ⟨e, h⟩ := ha.error h1
      obtain ⟨rb, hrb⟩ := hb.some
      exact ⟨e, (hS _).2 ⟨_, _, h, hrb, .inl ⟨e, .inl rfl, rfl⟩⟩⟩

theorem same_ok {t : SqlType} {v : Value} {new : Except Core.Err Core.Value} (h : v.HasType t)
    (hn : new = .ok (toValue v)) : Same t (.ok v) new := .inl ⟨v, h, rfl, hn⟩

theorem null_typed (t : SqlType) : Value.HasType none t := fun _ h => nomatch h
theorem bool_typed (b : Bool) : Value.HasType (Value.bool b) .bool := fun _ h => by cases h; trivial

theorem natAbs_eq (i : Int) : Core.InInt64 (i.natAbs : Int) ↔ InInt64 (i.natAbs : Int) := Iff.rfl

/-- The expressions of a list agree one by one. -/
inductive AllAgree (c : Ctx) (env : Core.Env) (r : Row) : List Expr → List SqlType → Prop
  | nil : AllAgree c env r [] []
  | cons {e t es ts} : Agrees (e.Sem ⟨Registry.core, c⟩ r) ((toExpr e).eval env [] (toRow r).full) t →
      AllAgree c env r es ts → AllAgree c env r (e :: es) (t :: ts)

theorem one_typed {e : Expr} {f : FnRef} {o : Signature} {args : List Expr} {s : Schema} {t : SqlType} (he : e = .call f o args)
    (h : e.typeOf Registry.core s = some t) :
    Call f o ∧ Expr.typesOf Registry.core s args = some o.params ∧ t = o.ret := by
  subst he
  simp only [Expr.typeOf] at h
  split at h
  · rename_i sp ts h1 h2
    split at h
    · rename_i h3; cases h; exact ⟨call_of_entry h1, h3 ▸ h2, rfl⟩
    · cases h
  · cases h

/-- **Two calls with the same operands agree.** -/
theorem call_agrees (c : Ctx) (env : Core.Env) {r : Row} {f : FnRef} {o : Signature} {args : List Expr} (h : Call f o)
    (ha : AllAgree c env r args o.params) :
    Agrees ((Expr.call f o args).Sem ⟨Registry.core, c⟩ r) ((toExpr (.call f o args)).eval env [] (toRow r).full) o.ret := by
  have good : ∀ x : Core.Expr, (x.eval env [] (toRow r).full).Good := fun x => x.eval_good env [] _
  cases h
  case add =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 addD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_add]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩
    · exact same_ok (null_typed _) rfl
    · exact same_ok (null_typed _) rfl
    · exact same_ok (null_typed _) rfl
    · by_cases hij : InInt64 (i + j)
      · refine .inl ⟨Value.int (i + j), fun d hd => by cases hd; exact hij, by simp [strict2, addD, hij], ?_⟩
        have : Core.InInt64 (i + j) := hij
        simp [toValue, Core.Fn.app, Core.arith, Core.strict2, Core.int64?, this, Value.int]
      · refine .inr ⟨.overflow, .overflow, by simp [strict2, addD, hij], ?_⟩
        have : ¬ Core.InInt64 (i + j) := hij
        simp [toValue, Core.Fn.app, Core.arith, Core.strict2, Core.int64?, this]
  case lessInt =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 lessD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_less_int]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  case lessBool =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 lessD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_less_bool]) fun x y hx hy => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩ <;> rcases boolish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  case equalInt =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 equalD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_equal_int]) fun x y hx hy => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩ <;> rcases intish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  case equalBool =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_two iha ihb (good _) (good _) (f := fun x y => strict2 equalD [x, y])
      (fun res => by rw [Expr.sem_call2]; simp only [core_equal_bool]) fun x y hx hy => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩ <;> rcases boolish hy with rfl | ⟨j, rfl⟩ <;>
      first | exact same_ok (null_typed _) rfl | exact same_ok (bool_typed _) rfl
  case not =>
    obtain _ | ⟨iha, _ | _⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_one iha (good _) (f := fun x => strict1 notD [x])
      (fun res => by rw [Expr.sem_call1]; simp only [core_not]) fun x hx => ?_
    rcases boolish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · exact same_ok (bool_typed _) rfl
  case isNull t =>
    obtain _ | ⟨iha, _ | _⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_one iha (good _) (f := fun x => .ok (Value.bool x.isNone))
      (fun res => by rw [Expr.sem_call1]; simp only [core_is_null]) fun x hx => ?_
    rcases x with _ | b | i <;> exact same_ok (bool_typed _) (by simp [toValue, Core.Fn.app, Value.bool])
  case abs =>
    obtain _ | ⟨iha, _ | _⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    refine agrees_one iha (good _) (f := fun x => strict1 absD [x])
      (fun res => by rw [Expr.sem_call1]; simp only [core_abs]) fun x hx => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · by_cases hi : InInt64 (i.natAbs : Int)
      · refine .inl ⟨Value.int i.natAbs, fun d hd => by cases hd; exact hi, by simp [strict1, absD, hi], ?_⟩
        have : Core.InInt64 (i.natAbs : Int) := hi
        simp only [toValue, Core.Fn.app, Core.strict1, Core.int64?, ite_eq_left this, Value.int]
      · refine .inr ⟨.overflow, .overflow, by simp [strict1, absD, hi], ?_⟩
        have : ¬ Core.InInt64 (i.natAbs : Int) := hi
        simp only [toValue, Core.Fn.app, Core.strict1, Core.int64?, ite_eq_right this]
  case safeAbs =>
    obtain _ | ⟨iha, _ | _⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList, Core.EDen.safeCall]
    refine agrees_one iha (good _) (f := fun x => SafeSpec.apply ⟨[.overflow]⟩ (strict1 absD [x]))
      (fun res => by rw [Expr.sem_call1]; simp only [core_safe_abs]) fun x hx => ?_
    rcases intish hx with rfl | ⟨i, rfl⟩
    · exact same_ok (null_typed _) rfl
    · by_cases hi : InInt64 (i.natAbs : Int)
      · refine .inl ⟨Value.int i.natAbs, fun d hd => by cases hd; exact hi, by simp [strict1, absD, hi, SafeSpec.apply], ?_⟩
        have : Core.InInt64 (i.natAbs : Int) := hi
        simp only [toValue, Core.Fn.app, Core.strict1, Core.int64?, ite_eq_left this, Value.int]; rfl
      · refine .inl ⟨none, null_typed _, by simp [strict1, absD, hi, SafeSpec.apply], ?_⟩
        have : ¬ Core.InInt64 (i.natAbs : Int) := hi
        simp only [toValue, Core.Fn.app, Core.strict1, Core.int64?, ite_eq_right this]; rfl
  case and =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    exact agrees_conn .and iha ihb (good _) (good _) fun res => by rw [Expr.sem_call2]; simp only [core_and]
  case or =>
    obtain _ | ⟨iha, _ | ⟨ihb, _ | _⟩⟩ := ha
    simp only [toExpr, toExprs, Core.Expr.eval, Core.Expr.evalList]
    exact agrees_conn .or iha ihb (good _) (good _) fun res => by rw [Expr.sem_call2]; simp only [core_or]


mutual
/-- **Expressions agree**, on every row of the schema: an expression the type checker accepts
means the same in both models.

**型検査を通る式は、宣言された列をもつどの行の上でも、2 つのモデルで同じことを言う。** 起こりうるエラーが中核にあることと、
1 表モデルが失敗を許すことは同じであり、エラーが無ければ、許されるただ 1 つの値が中核の計算する値である。 -/
theorem toExpr_agrees (c : Ctx) (env : Core.Env) {s : Schema} {r : Row} (hr : r.HasSchema s) : ∀ (e : Expr) {t : SqlType},
    e.typeOf Registry.core s = some t →
    Agrees (e.Sem ⟨Registry.core, c⟩ r) ((toExpr e).eval env [] (toRow r).full) t
  | .col i, t, hi => by
    obtain ⟨v, hv, ht⟩ := hr i t hi
    have hd : (toExpr (.col i)).eval env [] (toRow r).full = .pure (toValue v) := by
      simp only [toExpr, Core.Expr.eval]
      exact Core.cellAt_full (by simp [toRow, List.getElem?_map, hv])
    rw [hd]
    have hS : ∀ res, (Expr.col i).Sem ⟨Registry.core, c⟩ r res ↔ res = .ok v := fun res => by simp [Expr.Sem, hv]
    exact ⟨fun _ => ⟨v, ht, rfl, hS⟩, fun h => absurd rfl h, fun e h => (by cases (hS _).1 h),
      fun x h => by cases (hS _).1 h; exact ht⟩
  | .lit u v, t, hi => by
    simp only [Expr.typeOf] at hi
    split at hi
    · rename_i hv
      obtain rfl := Option.some.inj hi
      have hS : ∀ res, (Expr.lit u v).Sem ⟨Registry.core, c⟩ r res ↔ res = .ok v := fun res => by simp [Expr.Sem]
      exact ⟨fun _ => ⟨v, hv, rfl, hS⟩, fun h => absurd rfl h, fun e h => (by cases (hS _).1 h),
        fun x h => by cases (hS _).1 h; exact hv⟩
    · cases hi
  | .call f o args, t, hi => by
    obtain ⟨h1, h2, rfl⟩ := one_typed rfl hi
    exact call_agrees c env h1 (toExprs_agrees c env hr args h2)
theorem toExprs_agrees (c : Ctx) (env : Core.Env) {s : Schema} {r : Row} (hr : r.HasSchema s) : ∀ (es : List Expr)
    {ts : List SqlType}, Expr.typesOf Registry.core s es = some ts → AllAgree c env r es ts
  | [], _, h => by cases h; exact .nil
  | e :: es, ts, h => by
    simp only [Expr.typesOf] at h
    split at h
    · rename_i t us h1 h2
      cases h
      exact .cons (toExpr_agrees c env hr e h1) (toExprs_agrees c env hr es h2)
    · cases h
end

end Flowtract.GoogleSql.Bridge
