import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.PlainWords
import Flowtract.Proto.Faithful

/-!
# Flowtract.GoogleSql.Tree.Support — which signatures of which functions are converted

The table of the supported functions with the types of their arguments. It is **computed by running
the conversion** on columns of the types (`Signature.typing` uses `lazyExpr`, `opOf`, `aggCall`,
`winCall` and the type check of the core), so no second list is kept by hand. The theorems tie an
entry to the conversion of a call of the analyzer's tree in both directions.
-/

namespace Flowtract.GoogleSql.Tree

open Core (plainTypes plainTypes_complete SqlType AggFn)

/-- 意味: 契約の宣言を 1 つも持たない環境。 -/
def noDecls : Decls := ⟨fun _ => none, [], [], [], false⟩

/-- The function of a name alone. -/
def namedFn (name : String) (safe : Bool := false) : Fn := ⟨name, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, safe⟩

/-- 意味: 契約を使わない行ごとの関数の呼び出しを、中核の式で書く。`parts` は日付の部分の番号、`t` は結果の型、`es` は引数の式。
意味が定まっていない呼び方では「なし」。 -/
def callExpr (name : String) (parts : List Int) (safe : Bool) (t : SqlType) (es : List Core.Expr) : Option Core.Expr :=
  if name ∈ lazyNames then if parts ≠ [] then none else lazyExpr name es
  else (calledOp name parts safe (some t) es.length).bind (·.expr t es)

mutual
/-- The type of the analyzer's tree for a type of the model of values. -/
def plainTy : SqlType → Ty
  | .bool => .simple "BOOL" | .int64 => .simple "INT64" | .float64 => .simple "DOUBLE" | .string => .simple "STRING"
  | .date => .simple "DATE" | .timestamp => .simple "TIMESTAMP" | .json => .simple "JSON" | .numeric => .simple "NUMERIC"
  | .bignumeric => .simple "BIGNUMERIC" | .bytes => .simple "BYTES" | .time => .simple "TIME" | .datetime => .simple "DATETIME"
  | .interval => .simple "INTERVAL" | .geography => .simple "GEOGRAPHY"
  | .range .date => .range (.simple "DATE") | .range .datetime => .range (.simple "DATETIME") | .range .timestamp => .range (.simple "TIMESTAMP")
  | .array t => .array (plainTy t)
  | .struct fs => .struct (plainTys fs)
def plainTys : List (String × SqlType) → List (String × Ty)
  | [] => []
  | (n, t) :: rest => (n, plainTy t) :: plainTys rest
end

mutual
theorem plainTy_sql : ∀ t : SqlType, (plainTy t).sql? = some t
  | .bool | .int64 | .float64 | .string | .date | .timestamp | .json | .numeric | .bignumeric | .bytes | .time | .datetime | .interval | .geography
  | .range .date | .range .datetime | .range .timestamp => rfl
  | .array t => by simp only [plainTy, Ty.sql?, plainTy_sql t, Option.map_some]
  | .struct fs => by simp only [plainTy, Ty.sql?, plainTys_sql fs, Option.map_some]
theorem plainTys_sql : ∀ fs : List (String × SqlType), Ty.sql?.fields (plainTys fs) = some fs
  | [] => rfl
  | (n, t) :: rest => by simp only [plainTys, Ty.sql?.fields, plainTy_sql t, plainTys_sql rest, bind, Option.bind_some]
end

/-- 意味: 区画の全体を、窓の範囲として書いたもの。 -/
def wholeBounds : String × Bound × Bound := ("ROWS", .mk "UNBOUNDED_PRECEDING" none, .mk "UNBOUNDED_FOLLOWING" none)

/-- 意味: 関数の使い方。行ごと（日付の部分と、`SAFE.` の有無）、集約（DISTINCT の有無）、窓（範囲を取るかどうかと、DISTINCT の有無）。どの範囲を
書けるかは、関数によらない。`fresh` は、呼び出すたびに新しい値を返す関数の、行ごとの呼び出し。 -/
inductive Use where
  | row (parts : List Int) (safe : Bool)
  | aggregate (distinct : Bool)
  | window (framed : Bool) (distinct : Bool)
  | fresh
  deriving DecidableEq, Repr

/-- 意味: 関数の使い方 1 つと、引数の型の並び、結果の型。

例: `ABS` を、INT64 の引数 1 つで行ごとに使い、INT64 を得る。 -/
structure Signature where
  name : String
  use : Use
  args : List SqlType
  result : SqlType
  deriving DecidableEq, Repr

/-- The columns 0, 1, …, n-1. -/
def firstCols (n : Nat) : List Core.Expr := (List.range n).map .col

/-- 意味: 関数を、`n` 個の列を引数にしてこの使い方で変換し、列の型から結果の型を決める規則を取り出す。変換が断るなら「なし」。 -/
def typing (name : String) (use : Use) (n : Nat) (result : SqlType) : Option (List SqlType → Option SqlType) :=
  match use with
  | .row parts safe => (callExpr name parts safe result (firstCols n)).map fun e ts => e.type? [] ts
  | .aggregate d => match aggCall noDecls (namedFn name) (plainTy result) d none (firstCols n) with
    | .ok c => some fun ts => (Core.Expr.types? [] ts c.args).bind (c.fn.type? noDecls.core)
    | .error _ => none
  | .window fr d => match winCall noDecls (namedFn name) (plainTy result) d "" [] (if fr then some wholeBounds else none) (firstCols n) [] with
    | .ok c => some fun ts => (Core.Expr.types? [] ts c.2).bind (c.1.type? noDecls.core)
    | .error _ => none
  | .fresh => if n = 0 ∧ name ∉ lazyNames then (freshOf name).map fun g _ => some g.type else none

/-- 意味: このシグネチャの呼び出しを、変換が中核の式に書き、その型が結果の型になること。 -/
def Signature.Converted (s : Signature) : Prop :=
  (typing s.name s.use s.args.length s.result).bind (· s.args) = some s.result

instance (s : Signature) : Decidable s.Converted := inferInstanceAs (Decidable (_ = _))

/-! ## The entry and the conversion of a call -/

/-- Two expressions have the same type, each in its own row. -/
abbrev SameType (os us os' us' : List SqlType) (e e' : Core.Expr) : Prop := e.type? os us = e'.type? os' us'

section
variable {os us os' us' : List SqlType}

theorem sameTypes : ∀ {es es' : List Core.Expr}, Proto.Aligned (SameType os us os' us') es es' →
    Core.Expr.types? os us es = Core.Expr.types? os' us' es'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Core.Expr.types?, sameTypes hs]; rw [show _ = _ from h]

theorem forall_sameType : ∀ {es es' : List Core.Expr} {ts : List SqlType}, Core.Expr.types? os us es = some ts →
    Core.Expr.types? os' us' es' = some ts → Proto.Aligned (SameType os us os' us') es es'
  | [], [], _, _, _ => .nil
  | [], e' :: es', ts, h, h' => by
    cases h; simp only [Core.Expr.types?] at h'; split at h' <;> cases h'
  | e :: es, [], ts, h, h' => by
    cases h'; simp only [Core.Expr.types?] at h; split at h <;> cases h
  | e :: es, e' :: es', ts, h, h' => by
    simp only [Core.Expr.types?] at h h'
    split at h <;> cases h
    rename_i t vs h1 h2
    split at h' <;> cases h'
    rename_i h3 h4
    exact .cons (h1.trans h3.symm) (forall_sameType h2 h4)

/-- Both forms are refused, or both are written and have the same type. -/
inductive SameForm (os us os' us' : List SqlType) : Option Core.Expr → Option Core.Expr → Prop where
  | none : SameForm os us os' us' none none
  | some {e e' : Core.Expr} : SameType os us os' us' e e' → SameForm os us os' us' (some e) (some e')

theorem SameForm.bind {o o' : Option Core.Expr} {f f' : Core.Expr → Core.Expr} (h : SameForm os us os' us' o o')
    (hf : ∀ e e', SameType os us os' us' e e' → SameType os us os' us' (f e) (f' e')) :
    SameForm os us os' us' (do Option.some (f (← o))) (do Option.some (f' (← o'))) := by
  cases h with
  | none => exact .none
  | some h => exact .some (hf _ _ h)

theorem SameForm.type_eq {o o' : Option Core.Expr} (h : SameForm os us os' us' o o') :
    o.bind (·.type? os us) = o'.bind (·.type? os' us') := by
  cases h with
  | none => rfl
  | some h => exact h

theorem caseExpr_type {test test' : Core.Expr → Core.Expr}
    (ht : ∀ e e', SameType os us os' us' e e' → SameType os us os' us' (test e) (test' e')) :
    ∀ {es es' : List Core.Expr}, Proto.Aligned (SameType os us os' us') es es' →
      SameForm os us os' us' (caseExpr test es) (caseExpr test' es')
  | _, _, .nil => .none
  | _, _, .cons h .nil => .some h
  | _, _, .cons h (.cons h1 hs) => (caseExpr_type ht hs).bind fun e e' he => by
    simp only [SameType, Core.Expr.type?] at he h1 ⊢
    rw [show _ = _ from ht _ _ h, he, h1]

theorem firstExpr_type : ∀ {es es' : List Core.Expr}, Proto.Aligned (SameType os us os' us') es es' →
    SameForm os us os' us' (firstExpr es) (firstExpr es')
  | _, _, .nil => .none
  | _, _, .cons h .nil => .some h
  | _, _, .cons h (.cons h1 hs) => (firstExpr_type (.cons h1 hs)).bind fun e e' he => by
    simp only [SameType, Core.Expr.type?] at he h ⊢
    rw [he, h]

theorem lazyExpr_type (name : String) {es es' : List Core.Expr} (h : Proto.Aligned (SameType os us os' us') es es') :
    SameForm os us os' us' (lazyExpr name es) (lazyExpr name es') := by
  have conn : ∀ b, SameType os us os' us' (.conn b es) (.conn b es') := fun b => by
    simp only [SameType, Core.Expr.type?, sameTypes h]
  unfold lazyExpr
  split
  · exact .some (conn _)
  · split
    · exact .some (conn _)
    · split
      · rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨_, _⟩⟩⟩⟩
        any_goals exact .none
        exact .some (by simp only [SameType, Core.Expr.type?] at h1 h2 h3 ⊢; rw [h1, h2, h3])
      · split
        · exact firstExpr_type h
        · split
          · exact caseExpr_type (fun _ _ h => h) h
          · split
            · rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
              any_goals exact .none
              exact caseExpr_type (fun e e' he => by
                simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 he ⊢; rw [h1, he]) (.cons h2 (.cons h3 h4))
            · exact .none

theorem aligned_length : ∀ {es es' : List Core.Expr}, Proto.Aligned (SameType os us os' us') es es' → es.length = es'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (aligned_length h)

theorem opExpr_type (t : SqlType) (o : Op) {es es' : List Core.Expr} (h : Proto.Aligned (SameType os us os' us') es es') :
    SameForm os us os' us' (o.expr t es) (o.expr t es') := by
  cases o with
  | fn f => exact .some (by simp only [SameType, Core.Expr.type?, sameTypes h])
  | safe f => exact .some (by simp only [SameType, Core.Expr.type?, sameTypes h])
  | byForm => exact .none
  | atNow b f => cases b <;> exact .some (by simp only [SameType, Core.Expr.type?, Core.Expr.types?, sameTypes h])
  | inList =>
    rcases h with _ | @⟨x, x', _, _, h1, _ | ⟨h2, h3⟩⟩
    any_goals exact .none
    refine .some ?_
    have key : ∀ {l l'}, Proto.Aligned (SameType os us os' us') l l' →
        Proto.Aligned (SameType os us os' us') (l.map fun b => .call .eq [x, b]) (l'.map fun b => .call .eq [x', b]) := by
      intro l l' hl
      induction hl with
      | nil => exact .nil
      | cons he _ ih => exact .cons (by simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 he ⊢; rw [h1, he]) ih
    simp only [SameType, Core.Expr.type?, sameTypes (key (.cons h2 h3))]
  | concat =>
    rcases h with _ | @⟨x, x', l, l', h1, h2⟩
    · exact .none
    refine .some ?_
    induction h2 generalizing x x' with
    | nil => exact h1
    | cons he _ ih => exact ih (by simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 he ⊢; rw [h1, he])
  | greater b =>
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> cases b
    any_goals exact .none
    all_goals exact .some (by simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 h2 ⊢; rw [h1, h2])
  | notEqual | nullIf | dateSub =>
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    any_goals exact .none
    exact .some (by simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 h2 ⊢; rw [h1, h2])
  | between =>
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    any_goals exact .none
    exact .some (by simp only [SameType, Core.Expr.type?, Core.Expr.types?] at h1 h2 h3 ⊢; rw [h1, h2, h3])

theorem callExpr_type (name : String) (parts : List Int) (safe : Bool) (t : SqlType) {es es' : List Core.Expr}
    (h : Proto.Aligned (SameType os us os' us') es es') :
    SameForm os us os' us' (callExpr name parts safe t es) (callExpr name parts safe t es') := by
  unfold callExpr
  split
  · split
    · exact .none
    · exact lazyExpr_type name h
  · rw [aligned_length h]
    cases calledOp name parts safe (some t) es'.length with
    | none => exact .none
    | some o => exact opExpr_type t o h

end

/-- The first columns of a row have the types of the row. -/
theorem firstCols_types (ts : List SqlType) : Core.Expr.types? [] ts (firstCols ts.length) = some ts := by
  have key : ∀ (rest pre : List SqlType), Core.Expr.types? [] (pre ++ rest)
      ((List.range' pre.length rest.length).map .col) = some rest := by
    intro rest
    induction rest with
    | nil => intro pre; rfl
    | cons t rest ih =>
      intro pre
      have := ih (pre ++ [t])
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
      simp [List.range'_succ, Core.Expr.types?, Core.Expr.type?, this]
  simpa [firstCols, List.range_eq_range'] using key ts []

/-- 題名: 契約が無く、意味が引数の型で変わらない、行ごとの関数の呼び出しを、変換が解析器の答えた型の式に書くのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**A call of the analyzer's tree is converted to an expression of the analyzer's type exactly if its signature is.**

変数:
* `D` — 宣言。`W`、`o`、`cur` — WITH の問い合わせ、外側から見える列、読んでいる行の列
* `f`、`t`、`as` — 解析木の呼び出しの関数、解析器の答えた型、引数。例: `ABS`、INT64、列 `amount`
* `es`、`hs` — 変換した引数と、前に出した副問い合わせ
* `s` — `t` に当たる値のモデルの型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem call_converted_iff {D : Decls} {W : Withs} {o : Outer} {cur : Slots} {f : Fn} {t : Ty} {as : List Expr}
    {es : List Core.Expr} {hs : List Hoist} {s : SqlType} {os us ts : List SqlType}
    (hargs : Exprs.conv D W o cur as = .ok (es, hs)) (ht : sqlType t = .ok s)
    (hD : f.name ∈ lazyNames ∨ scalarCallee D f = none ∧ freshOf f.name = none ∧ typedOf f = none) (hes : Core.Expr.types? os us es = some ts) :
    (∃ e hs', Expr.conv D W o cur (.call f t as) = .ok (e, hs') ∧ e.type? os us = some s) ↔
      (Signature.mk f.name (.row (as.filterMap partOf) f.safe) ts s).Converted := by
  have hp : (as.any fun a => (partOf a).isSome) = true ↔ as.filterMap partOf ≠ [] := by
    simp [List.filterMap_eq_nil_iff, Option.isSome_iff_ne_none]
  have hconv : ∀ e hs', Expr.conv D W o cur (.call f t as) = .ok (e, hs') ↔
      callExpr f.name (as.filterMap partOf) f.safe s es = some e ∧ hs' = hs := by
    intro e hs'
    simp only [Expr.conv, hargs, ht, callExpr, bind, Except.bind]
    by_cases hl : f.name ∈ lazyNames
    · simp only [hl, ↓reduceIte]
      by_cases hb : (as.any fun a => (partOf a).isSome) = true
      · have hb' := hb; rw [hp] at hb'
        rw [ite_eq_left hb, ite_eq_left hb']
        simp [refuse]
      · have hb' := hb; rw [hp] at hb'
        simp only [hb, hb', ↓reduceIte]
        cases lazyExpr f.name es <;> simp [orRefuse, refuse, eq_comm]
    · simp only [hl, ↓reduceIte, (hD.resolve_left hl).1, (hD.resolve_left hl).2.1, calledFor, (hD.resolve_left hl).2.2]
      cases (calledOp f.name (as.filterMap partOf) f.safe (some s) es.length).bind (·.expr s es) <;>
        simp [orRefuse, refuse, eq_comm]
  have same := (callExpr_type f.name (as.filterMap partOf) f.safe s (forall_sameType hes (firstCols_types ts))).type_eq
  simp only [Signature.Converted, typing, Option.bind_map, Function.comp_def]
  rw [← same]
  simp only [hconv, Option.bind_eq_some_iff]
  exact ⟨fun ⟨e, _, ⟨h, _⟩, h'⟩ => ⟨e, h, h'⟩, fun ⟨e, h, h'⟩ => ⟨e, hs, ⟨h, rfl⟩, h'⟩⟩

/-- 題名: 呼び出すたびに新しい値を返す関数の呼び出しを変換が受け付けるのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**A call of a function with a new value at every call is converted exactly if its signature is.** These functions do not fail, so `SAFE.` changes nothing.

変数:
* `D`、`W`、`o`、`cur` — 宣言、WITH の問い合わせ、外側から見える列、読んでいる行の列
* `f`、`t`、`as` — 呼び出しの関数、解析器の答えた型、引数。例: `RAND`、FLOAT64、引数なし
* `es`、`hs` — 変換した引数と、前に出した演算
* `g`、`s` — 関数と、`t` に当たる値のモデルの型
* `ts` — 引数の型 -/
theorem fresh_converted_iff {D : Decls} {W : Withs} {o : Outer} {cur : Slots} {f : Fn} {t : Ty} {as : List Expr}
    {es : List Core.Expr} {hs : List Hoist} {s : SqlType} {ts : List SqlType} {g : Core.FreshFn}
    (hargs : Exprs.conv D W o cur as = .ok (es, hs)) (ht : sqlType t = .ok s) (hl : f.name ∉ lazyNames)
    (hD : scalarCallee D f = none) (hg : freshOf f.name = some g) (hts : ts.length = as.length) :
    (∃ e hs', Expr.conv D W o cur (.call f t as) = .ok (e, hs')) ↔ (Signature.mk f.name .fresh ts s).Converted := by
  simp only [Expr.conv, hargs, ht, bind, Except.bind, hl, ↓reduceIte, hD, hg, Signature.Converted, typing, hts]
  by_cases h1 : as.length = 0 <;> by_cases h2 : g.type = s <;> simp [h1, h2, refuse]

/-! ### Aggregate and window functions -/

theorem type_known {D D' : Core.Decls} {ts : List SqlType} : ∀ {a : AggFn}, a.external = false → a.type? D ts = a.type? D' ts
  | .ext .., h => nomatch h
  | .of m a, h => by simp only [Core.AggFn.type?, type_known (D := D) (D' := D') (a := a) h]
  | .countStar, _ | .count, _ | .countDistinct, _ | .sum, _ | .min, _ | .max, _ | .anyValue, _ | .arrayAgg, _ | .arrayAggBy .., _
  | .stringAgg .., _ | .lib _, _ => rfl

theorem exprTypes_length {os us : List SqlType} : ∀ {es : List Core.Expr} {ts : List SqlType}, Core.Expr.types? os us es = some ts → es.length = ts.length
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    simp only [Core.Expr.types?] at h
    split at h <;> cases h
    simp [exprTypes_length ‹_›]

/-- The result type of a function of the table for arguments of these types. -/
def aggType (a : AggFn) (d : Bool) (ts : List SqlType) : Option SqlType :=
  (if d then AggFn.of { args := ts.length, distinct := true } a else a).type? noDecls.core ts

theorem count_distinct_type {D : Core.Decls} (t : SqlType) : AggFn.countDistinct.type? D [t] = aggType .count true [t] := by
  cases h : t.comparable <;> simp [aggType, Core.AggFn.type?, Core.AggMods.Accepts, Core.AggMods.keysAt, Core.AggFn.external, h]

/-- A call of an aggregate function of the table, without modifiers other than DISTINCT: what is written, and its type. -/
theorem aggCall_type {D : Decls} {f : Fn} {t : Ty} {d : Bool} {es : List Core.Expr} {os us ts : List SqlType} {a : AggFn}
    (hD : D.extern? f.name f.sig = none) (hs : f.safe = false) (ha : t.sql?.bind (aggOf f.name) = some a) (hes : Core.Expr.types? os us es = some ts) :
    ∃ c, aggCall D f t d none es = .ok c ∧ c.fn.external = false ∧ (c.fn = .sum → d = false ∧ a = .sum ∧ c.args = es) ∧
      ((∃ us', Core.Expr.types? os us c.args = some us' ∧ c.fn.type? D.core us' = aggType a d ts) ∨ (Core.Expr.types? os us c.args = none ∧ aggType a d ts = none)) := by
  have hx := aggOf_known ha
  have hl := exprTypes_length hes
  have wide : ∀ m, a.external = false → (AggFn.of m a).external = false := fun _ h => h
  simp only [aggCall, hs, hD, ha, Bool.false_eq_true, ↓reduceIte]
  cases d with
  | true =>
    simp only
    split
    · rename_i e
      obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := by
        match ts, hl with
        | [t'], _ => exact ⟨t', rfl⟩
      exact ⟨_, rfl, rfl, nofun, .inl ⟨_, hes, count_distinct_type t'⟩⟩
    · exact ⟨_, rfl, hx, nofun, .inl ⟨ts, hes, by rw [aggType, ite_eq_left rfl, hl]; exact type_known (a := .of _ a) hx⟩⟩
  | false =>
    simp only
    split
    · rename_i e
      refine ⟨_, rfl, rfl, nofun, ?_⟩
      obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := by
        match ts, hl with
        | [t'], _ => exact ⟨t', rfl⟩
      have he : e.type? os us = some t' := by
        simp only [Core.Expr.types?] at hes
        split at hes <;> cases hes
        assumption
      by_cases hb : t' = .bool
      · subst hb
        exact .inl ⟨[.int64], by simp only [Core.Expr.types?, Core.Expr.type?, he]; rfl, rfl⟩
      · refine .inr ⟨?_, ?_⟩
        · simp only [Core.Expr.types?, Core.Expr.type?, he]
          cases t' <;> first | exact (hb rfl).elim | rfl
        · simp [aggType, Core.AggFn.type?, Core.AggLib.entry, Core.countIfEntry, hb]
    · exact ⟨_, rfl, hx, fun h => ⟨trivial, h, rfl⟩, .inl ⟨ts, hes, type_known hx⟩⟩

theorem aggregate_type {D : Decls} {f : Fn} {t : Ty} {d : Bool} {es : List Core.Expr} {s : SqlType} {os us ts : List SqlType}
    (hD : D.extern? f.name f.sig = none) (ht : t.sql? = some s) (hes : Core.Expr.types? os us es = some ts) :
    (∃ c, aggCall D f t d none es = .ok c ∧ (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) = some s) ↔
      f.safe = false ∧ (aggOf f.name s).bind (aggType · d ts) = some s := by
  rcases hs : f.safe with _ | _
  case true => simp [aggCall, hs, refuse]
  cases ha : aggOf f.name s with
  | none => simp [aggCall, hs, hD, ht, ha, refuse]
  | some a =>
    obtain ⟨c, h1, _, _, h2⟩ := aggCall_type (t := t) (d := d) hD hs (by rw [ht]; exact ha) hes
    simp only [h1, Except.ok.injEq, exists_eq_left', true_and, Option.bind_some]
    rcases h2 with ⟨_, h2, h3⟩ | ⟨h2, h3⟩ <;> simp [h2, h3]

/-- 題名: 契約の無い集約関数の呼び出しを変換が受け付け、その型が決まるのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**The same for an aggregate function**, without modifiers other than DISTINCT.

変数:
* `D`、`f`、`t`、`d`、`es` — 宣言、集約関数、解析器の答えた型、DISTINCT の有無、変換した引数。例: `SUM`、INT64、無し、列 `amount`
* `s` — `t` に当たる値のモデルの型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem aggregate_converted_iff {D : Decls} {f : Fn} {t : Ty} {d : Bool} {es : List Core.Expr} {s : SqlType} {os us ts : List SqlType}
    (hD : D.extern? f.name f.sig = none) (ht : t.sql? = some s) (hes : Core.Expr.types? os us es = some ts) :
    (∃ c, aggCall D f t d none es = .ok c ∧ (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) = some s) ↔
      f.safe = false ∧ (Signature.mk f.name (.aggregate d) ts s).Converted := by
  rw [aggregate_type hD ht hes]
  have key := aggregate_type (D := noDecls) (f := namedFn f.name) (d := d) (s := s) rfl (plainTy_sql s) (firstCols_types ts)
  rw [show (Signature.mk f.name (.aggregate d) ts s).Converted ↔ (aggOf f.name s).bind (aggType · d ts) = some s from ?_]
  refine Iff.trans ?_ (key.trans (by simp [namedFn]))
  simp only [Signature.Converted, typing]
  cases aggCall noDecls (namedFn f.name) (plainTy s) d none (firstCols ts.length) <;> simp

/-- The type of a window function of the table for arguments of these types. -/
def winType (name : String) (s : SqlType) (framed d : Bool) (ts : List SqlType) : Option SqlType :=
  match posOf name s "" with
  | some p => if d = false ∧ framed = p.framed then p.type? ts else none
  | none => if framed then (aggOf name s).bind (aggType · d ts) else none

theorem posOf_default {name n : String} {s : SqlType} (hn : defaultNulls n = true) : posOf name s n = posOf name s "" := by
  have h0 : defaultNulls "" = true := rfl
  unfold posOf
  cases h : posNames.lookup name with
  | none => rfl
  | some f =>
    simp only [Option.bind_some]
    have := lookup_pair h
    simp only [posNames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨_, rfl⟩ := h <;>
      simp only [posNames.plain, posNames.ignores, hn, h0, ↓reduceIte]

theorem ignoreOf_default {f : Fn} {n : String} (hn : defaultNulls n = true) {k : Nat} {d : Bool} : aggMods f k d n none [] none = .ok none := by
  have : ignoreOf f n = .ok false := by unfold ignoreOf; rw [ite_eq_left (.inl hn)]
  simp [aggMods, this, havingOf, limitOf, nullsRead, (show n ≠ "IGNORE_NULLS" from fun e => by subst e; revert hn; decide), bind, Except.bind, pure, Except.pure]

theorem window_type {D : Decls} {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {g : Option Core.Frame}
    {es : List Core.Expr} {order : List (Core.Expr × Core.Dir)} {s : SqlType} {os us ts ks : List SqlType}
    (hD : D.extern? f.name f.sig = none) (ht : t.sql? = some s) (hn : defaultNulls n = true) (hg : frameConv is fr = .ok g)
    (hf : g.all (·.fits ks) = true) (hes : Core.Expr.types? os us es = some ts) (hks : Core.Expr.types? os us (order.map (·.1)) = some ks) :
    (∃ c, winCall D f t d n is fr es order = .ok c ∧ (Core.Expr.types? os us c.2).bind (c.1.type? D.core) = some s) ↔
      f.safe = false ∧ winType f.name s fr.isSome d ts = some s := by
  rcases hs : f.safe with _ | _
  case true => simp [winCall, hs, refuse]
  have hl := exprTypes_length hes
  have hk : (order.map (·.2)).length = ks.length := by rw [← exprTypes_length hks]; simp
  have hall := Core.Expr.types?_append hes hks
  have hgs : g.isSome = fr.isSome := by
    cases fr with
    | none => cases hg; rfl
    | some fr => simp only [frameConv] at hg; split at hg <;> simp [refuse] at hg; rw [← hg]; rfl
  simp only [winCall, hs, hD, ht, Bool.false_eq_true, ↓reduceIte, Option.bind_some, posOf_default hn, winType, true_and]
  cases hp : posOf f.name s "" with
  | some p =>
    simp only [hg, bind, Except.bind, hgs]
    by_cases hc : d = false ∧ fr.isSome = p.framed
    · simp only [hc, and_self, ↓reduceIte, Except.ok.injEq, exists_eq_left']
      have general : (Core.WinFn.pos p es.length g (order.map (·.2))).type? D.core (ts ++ ks) = p.type? ts := by
        simp only [Core.WinFn.type?, List.length_append, hk, hl, List.drop_left, hf, hgs, hc.2, and_self, ↓reduceIte, List.take_left]
      unfold posCall
      split
      · cases hes; simp [Core.Expr.types?, Core.WinFn.type?, Core.PosFn.type?]
      · obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := by
          match ts, hl with
          | [t'], _ => exact ⟨t', rfl⟩
        simp [hes, Core.WinFn.type?, Core.PosFn.type?]
      · obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := by
          match ts, hl with
          | [t'], _ => exact ⟨t', rfl⟩
        simp [hes, Core.WinFn.type?, Core.PosFn.type?]
      · simp only [hall, Option.bind_some, general]
    · simp [hc, refuse]
  | none =>
    cases fr with
    | none => simp [refuse]
    | some fr =>
      obtain ⟨g, rfl⟩ : ∃ g', g = some g' := Option.isSome_iff_exists.1 (by rw [hgs]; rfl)
      simp only [hg, bind, Except.bind, ignoreOf_default hn, Option.isSome_some, ↓reduceIte]
      cases ha : aggOf f.name s with
      | none => simp [aggCall, hs, hD, ht, ha, refuse]
      | some a =>
        obtain ⟨c, h1, h2, h3, h4⟩ := aggCall_type (t := t) (d := d) hD hs (by rw [ht]; exact ha) hes
        simp only [h1, Except.ok.injEq, exists_eq_left', Option.bind_some]
        suffices (Core.Expr.types? os us (frameCall c order g).2).bind ((frameCall c order g).1.type? D.core) = (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) by
          rw [this]; rcases h4 with ⟨_, h4, h5⟩ | ⟨h4, h5⟩ <;> simp [h4, h5]
        unfold frameCall
        split
        · rfl
        · split
          · rename_i h; obtain ⟨_, _, h⟩ := h3 h.1
            rw [‹c.fn = .sum ∧ _›.1]; rfl
          · rcases h4 with ⟨us', h4, _⟩ | ⟨h4, _⟩
            · rw [Core.Expr.types?_append h4 hks, h4]
              simp only [Option.bind_some, Core.WinFn.type?, List.length_append, hk, exprTypes_length h4, List.drop_left, List.take_left,
                show g.fits ks = true from hf, h2, and_self, ↓reduceIte]
            · have : ∀ {a b : List Core.Expr}, Core.Expr.types? os us a = none → Core.Expr.types? os us (a ++ b) = none := by
                intro a b
                induction a with
                | nil => exact nofun
                | cons e a ih =>
                  intro h
                  simp only [Core.Expr.types?, List.cons_append] at h ⊢
                  split at h
                  · cases h
                  · rename_i h'
                    split
                    · rename_i u vs h1 h2
                      cases h3 : Core.Expr.types? os us a with
                      | none => rw [ih h3] at h2; cases h2
                      | some x => exact (h' u x h1 h3).elim
                    · rfl
              rw [h4, this h4]; rfl

/-- 題名: 契約の無い窓関数の呼び出しを変換が受け付け、その型が決まるのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**The same for a window function**, whatever the frame: `frameConv` says which frames can be written, and a frame counted from the
key of the order needs one key of a type that is counted.

変数:
* `D`、`f`、`t`、`d`、`n` — 宣言、窓関数、解析器の答えた型、DISTINCT の有無、NULL の扱いの指定（既定のもの）
* `is`、`order`、`ks` — 窓の `ORDER BY`、それを変換したもの、キーの型。`fr`、`g` — 範囲と、それを変換したもの。例: `ROWS 2 PRECEDING`
* `es` — 変換した引数。`s` — `t` に当たる値のモデルの型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem window_converted_iff {D : Decls} {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)} {g : Option Core.Frame}
    {es : List Core.Expr} {order : List (Core.Expr × Core.Dir)} {s : SqlType} {os us ts ks : List SqlType}
    (hD : D.extern? f.name f.sig = none) (ht : t.sql? = some s) (hn : defaultNulls n = true) (hg : frameConv is fr = .ok g)
    (hf : g.all (·.fits ks) = true) (hes : Core.Expr.types? os us es = some ts) (hks : Core.Expr.types? os us (order.map (·.1)) = some ks) :
    (∃ c, winCall D f t d n is fr es order = .ok c ∧ (Core.Expr.types? os us c.2).bind (c.1.type? D.core) = some s) ↔
      f.safe = false ∧ (Signature.mk f.name (.window fr.isSome d) ts s).Converted := by
  rw [window_type hD ht hn hg hf hes hks]
  have key : ∀ b : Bool, (∃ c, winCall noDecls (namedFn f.name) (plainTy s) d "" [] (if b then some wholeBounds else none) (firstCols ts.length) [] = .ok c ∧
      (Core.Expr.types? [] ts c.2).bind (c.1.type? noDecls.core) = some s) ↔ winType f.name s b d ts = some s := fun b => by
    cases b
    · exact (window_type (D := noDecls) (f := namedFn f.name) (fr := none) (g := none) (ks := []) rfl (plainTy_sql s) rfl rfl rfl (firstCols_types ts) rfl).trans (by simp [namedFn])
    · exact (window_type (D := noDecls) (f := namedFn f.name) (fr := some wholeBounds) (g := some ⟨false, .free, .free⟩) (ks := []) rfl (plainTy_sql s) rfl rfl rfl
        (firstCols_types ts) rfl).trans (by simp [namedFn])
  rw [← key]
  simp only [Signature.Converted, typing]
  cases winCall noDecls (namedFn f.name) (plainTy s) d "" [] (if fr.isSome then some wholeBounds else none) (firstCols ts.length) [] <;> simp

/-! ## The table -/

/-- 意味: 引数が 3 つか 4 つの呼び出しを総当たりで調べるときに使う型。すべての型の組み合わせは多すぎるので、よく使うものに限る。 -/
def basicTypes : List SqlType := [.bool, .int64, .numeric, .float64, .string, .date, .timestamp]

/-- The argument types the table goes through for a call with `n` arguments, for a function whose file does not list its
types itself: all plain types and their arrays up to two arguments, `basicTypes` up to four. -/
def shownTypes (n : Nat) : List SqlType :=
  if n ≤ 2 then Core.listedTypes else if n ≤ 4 then basicTypes else []

/-- All lists of `n` of the types. -/
def typeLists (types : List SqlType) : Nat → List (List SqlType)
  | 0 => [[]]
  | n + 1 => types.flatMap fun t => (typeLists types n).map (t :: ·)

theorem mem_typeLists {types : List SqlType} : ∀ {n : Nat} {ts : List SqlType},
    ts ∈ typeLists types n ↔ ts.length = n ∧ ∀ t ∈ ts, t ∈ types
  | 0, ts => by cases ts <;> simp [typeLists]
  | n + 1, [] => by simp [typeLists]
  | n + 1, t :: ts => by simp [typeLists, mem_typeLists, and_left_comm]

/-- The ways a function of this name can be used at all. -/
def usesOf (name : String) : List Use :=
  (if name ∈ lazyNames then [.row [] false, .row [] true]
   else (partsOf name).flatMap fun p => [.row p false, .row p true]) ++
  (if isAgg name then [.aggregate false, .aggregate true, .window true false, .window true true] else []) ++
  (if isPos name then [.window false false, .window true false] else []) ++
  (if (freshOf name).isSome then [.fresh] else [])

/-- 意味: 文書で `DISTINCT` も `OVER` も取らない集約関数の名前であること。 -/
def groupOnly (name : String) : Bool :=
  ["GoogleSQL:approx_count_distinct", "GoogleSQL:approx_top_", "GoogleSQL:hll_count.", "GoogleSQL:kll_quantiles.", "GoogleSQL:array_concat_agg"].any
    (·.toList.isPrefixOf name.toList)

/-- 意味: このシグネチャの呼び出しを、GoogleSQL の文に書けること。変換は、解析器が決して答えない呼び出し（項の無い `AND`、引数が 3 つの
`IFNULL` など）にも意味を与えるので、それを表から除く。除くのは、数の合わない `AND`・`OR`・`IFNULL`・`CASE`、BOOL でない値の
`LOGICAL_AND`・`LOGICAL_OR`、STRING でも BYTES でもない引数 1 つの `CONCAT`、引数が 2 つでない `||`、単位と間隔の一方だけを書いた `GENERATE_DATE_ARRAY`、`SAFE.` を付けた演算子、`DISTINCT` を取らない
集約関数の `DISTINCT`、`OVER` を取らない集約関数の窓、配列の `APPROX_COUNT_DISTINCT` である。この条件は表の行を減らすだけで、増やすことは無い。
解析器の動きとの一致は、有限個の文で確かめたもので、証明ではない。

例: `IFNULL` を引数 2 つで使うシグネチャは書けるが、3 つでは書けない。 -/
def Signature.inSql (s : Signature) : Bool :=
  !readerNames.contains s.name && (if s.name = "GoogleSQL:$and" ∨ s.name = "GoogleSQL:$or" ∨ s.name = "GoogleSQL:$case_no_value" then 2 ≤ s.args.length
   else if s.name = "GoogleSQL:ifnull" then s.args.length = 2
   else if s.name = "GoogleSQL:logical_and" ∨ s.name = "GoogleSQL:logical_or" then s.args.all (· == .bool)
   else if s.name = "GoogleSQL:concat" then s.args.length ≠ 1 ∨ s.args = [.string] ∨ s.args = [.bytes]
   else if s.name = "GoogleSQL:$concat_op" then s.args.length = 2
   else if s.name = "GoogleSQL:approx_count_distinct" then s.args.all fun t => !t.isArray && t != .interval
   -- the interval is written with its unit
   else if s.name = "GoogleSQL:generate_date_array" then s.args.length = if s.use = .row [] false ∨ s.use = .row [] true then 2 else 3
   else true) &&
  match s.use with
  | .row _ true => !"GoogleSQL:$".toList.isPrefixOf s.name.toList
  | .aggregate true => !groupOnly s.name && s.name != "GoogleSQL:$count_star" && !["GoogleSQL:corr", "GoogleSQL:covar_pop", "GoogleSQL:covar_samp"].contains s.name
  | .window _ d => !groupOnly s.name && s.name != "GoogleSQL:approx_quantiles" && !(d && ["GoogleSQL:$count_star", "GoogleSQL:corr", "GoogleSQL:covar_pop", "GoogleSQL:covar_samp"].contains s.name)
  | _ => true

/-- 意味: 関数の仲間のファイルが挙げる、引数の型の並び。それの無い関数では「なし」。 -/
def fnForms? : Core.Fn → Option (List (List SqlType))
  | .lib f => some (Core.Family.forms f)
  | .builtin f => some f.entry.forms
  | .currentDate => some [[]]
  | _ => none

/-- 意味: 1 つ目のほかの引数に使う数の型。 -/
def numberTypes : List SqlType := [.int64, .numeric, .bignumeric, .float64]

/-- 意味: 集約関数と窓関数の、引数の型の並びとして調べるもの。引数の無いもの、引数 1 つ、値と数、文字列と区切り、値と数と個数、値と行数と既定の値。 -/
def callForms : List (List SqlType) :=
  [] :: Core.listedTypes.map ([·]) ++ Core.listedTypes.flatMap (fun t => numberTypes.map fun w => [t, w]) ++ [[.string, .string], [.bytes, .bytes]] ++
    Core.listedTypes.flatMap (fun t => numberTypes.map fun w => [t, w, .int64]) ++ (Core.listedTypes.filter (· ≠ .int64)).map fun t => [t, .int64, t]

section
variable {ts : List SqlType} {t : SqlType} (hm : ∀ t ∈ ts, t ∈ Core.listedTypes)
include hm

omit hm in
theorem forms_none (h : ts = []) : ts ∈ callForms := h ▸ .head _
theorem forms_one (h : ts = [t]) : ts ∈ callForms := by
  subst h; simp only [callForms, List.mem_append, List.mem_cons, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inr ⟨t, hm t (.head _), rfl⟩))))
theorem forms_two {w : SqlType} (h : ts = [t, w]) (hw : w ∈ numberTypes) : ts ∈ callForms := by
  subst h; simp only [callForms, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inl (.inl (.inr ⟨t, hm t (.head _), w, hw, rfl⟩)))
theorem forms_three {w : SqlType} (h : ts = [t, w, .int64]) (hw : w ∈ numberTypes) : ts ∈ callForms := by
  subst h; simp only [callForms, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inr ⟨t, hm t (.head _), w, hw, rfl⟩)
theorem forms_shift (h : ts = [t, .int64, t]) : ts ∈ callForms := by
  by_cases e : t = .int64
  · exact forms_three hm (t := t) (w := .int64) (by rw [h, e]) (by decide)
  · subst h; simp only [callForms, List.mem_append, List.mem_map]
    exact .inr ⟨t, List.mem_filter.2 ⟨hm t (.head _), by simpa using e⟩, rfl⟩

theorem agg_forms {D : Core.Decls} {a : AggFn} (ha : plainAgg a = true) {r : SqlType} (h : a.type? D ts = some r) : ts ∈ callForms := by
  cases a with
  | ext | of | arrayAggBy | stringAgg => cases ha
  | countStar => simp only [Core.AggFn.type?] at h; split at h <;> cases h; exact forms_none ‹_›
  | sum => simp only [Core.AggFn.type?] at h; split at h <;> cases h; exact forms_one hm ‹_›
  | count | countDistinct | min | max | anyValue | arrayAgg =>
    simp only [Core.AggFn.type?] at h
    split at h
    · exact forms_one hm rfl
    · cases h
  | lib f =>
    simp only [Core.AggFn.type?] at h
    cases f with
    | bits =>
      dsimp only [Core.AggLib.entry, Core.bitEntry] at h
      split at h
      · exact forms_one hm ‹_›
      · split at h
        · exact forms_one hm ‹_›
        · cases h
    | countIf | exactSum | exactAvg | extreme | openSum | openAvgInterval =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.countIfEntry, Core.sumEntry, Core.avgEntry, Core.extremeEntry, Core.sumFloat,
        Core.avgInterval] at h
      split at h
      · rename_i q; first | exact forms_one hm q | exact forms_one hm q.1
      · cases h
    | openAvg =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.avgFloat] at h
      split at h
      · rename_i q; rcases q with q | q <;> exact forms_one hm q
      · cases h
    | stat =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.statAgg] at h
      split at h
      · rename_i q; rcases q with q | q | q | q <;> exact forms_one hm q
      · cases h
    | approxCount | concat =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.approxCount, Core.concatEntry] at h
      split at h
      · exact forms_one hm rfl
      · cases h
    | join b =>
      have q : ts = [if b then .bytes else .string] ∨ ts = [if b then .bytes else .string, if b then .bytes else .string] := by
        by_cases q : ts = [if b then .bytes else .string] ∨ ts = [if b then .bytes else .string, if b then .bytes else .string]
        · exact q
        · simp only [Core.AggLib.entry, Core.joinEntry, ite_eq_right q, reduceCtorEq] at h
      rcases q with q | q
      · exact forms_one hm q
      · rw [q]; cases b <;> decide
    | pairStat =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.pairAgg] at h
      split at h
      · split at h
        · rename_i q; obtain ⟨rfl, q⟩ := q
          exact forms_two hm rfl (by rcases q with rfl | rfl | rfl | rfl <;> decide)
        · cases h
      · cases h
    | approxQuantiles | approxTopCount =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.approxQuantiles, Core.approxTopCount] at h
      split at h
      · rename_i q; exact forms_two hm q.1 (by decide)
      · cases h
    | approxTopSum =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.approxTopSum] at h
      split at h
      · rename_i q; exact forms_three hm q.1 (by rcases q.2.2 with rfl | rfl | rfl | rfl <;> decide)
      · cases h
    | sketch s =>
      dsimp only [Core.AggLib.entry, Core.OpenAgg.entry, Core.Sketch.agg] at h
      split at h
      · rename_i q
        cases s <;> simp only [Core.Sketch.takes, decide_eq_true_eq] at q <;> (repeat' rcases q with q | q) <;>
          first | exact forms_one hm rfl | exact forms_two hm rfl (by decide) | exact forms_three hm rfl (by decide)
      · cases h

theorem pos_forms {p : Core.PosFn} {r : SqlType} (h : p.type? ts = some r) : ts ∈ callForms := by
  cases p with
  | rowNumber | rank | denseRank | percentRank | cumeDist => simp only [Core.PosFn.type?] at h; split at h <;> cases h; exact forms_none ‹_›
  | ntile => simp only [Core.PosFn.type?] at h; split at h <;> cases h; exact forms_one hm ‹_›
  | percentileCont t =>
    simp only [Core.PosFn.type?] at h; split at h <;> cases h
    rename_i h; exact forms_two hm h.1 (by rcases h.2 with rfl | rfl | rfl <;> decide)
  | shift =>
    simp only [Core.PosFn.type?] at h; split at h
    · split at h <;> cases h
      rename_i h; rcases h with rfl | rfl | rfl
      · exact forms_one hm rfl
      · exact forms_two hm rfl (by decide)
      · exact forms_shift hm rfl
    · cases h
  | first | last =>
    simp only [Core.PosFn.type?] at h; split at h
    · split at h <;> cases h
      rename_i h; subst h; exact forms_one hm rfl
    · cases h
  | nth =>
    simp only [Core.PosFn.type?] at h; split at h
    · split at h <;> cases h
      rename_i h; subst h; exact forms_two hm rfl (by decide)
    · cases h
  | fresh => simp only [Core.PosFn.type?] at h; split at h <;> cases h; exact forms_none ‹_›
  | percentileDisc =>
    simp only [Core.PosFn.type?] at h; split at h
    · split at h <;> cases h
      rename_i h; rcases h.1 with rfl | rfl | rfl <;> exact forms_two hm rfl (by decide)
    · cases h
end

/-- 意味: 名前の表す関数の 1 つに書く、引数の型の並び。今の時刻を受け取る関数では、それを除いた並び。 -/
def CallForm.forms? (x : CallForm) : Option (List (List SqlType)) :=
  if x.now then if x.count ≤ 3 then (fnForms? x.fn).map fun l => l.filterMap fun
      | .timestamp :: ts => some ts
      | _ => none
    else none
  else fnForms? x.fn

/-- 意味: 関数の意味から見た、引数の型の並び。`byForm` では、どれかの形のもののすべて。挙げていなければ「なし」。 -/
def Op.forms? : Op → Option (List (List SqlType))
  | .fn f | .safe f => fnForms? f
  | .byForm _ l => (l.mapM CallForm.forms?).map fun ls => ls.flatten.eraseDups
  | _ => none

theorem fnForms_all {f : Core.Fn} {l : List (List SqlType)} {ts : List SqlType} {u : SqlType} (hl : fnForms? f = some l) (hn : ts.length ≤ 4)
    (hs : f.sig ts = some u) (ht : ∀ t ∈ ts, t ∈ Core.listedTypes) : ts ∈ l := by
  unfold fnForms? at hl
  split at hl <;> cases hl
  · exact Core.Family.forms_all (_few := hn) hs ht
  · exact (Core.BuiltinFn.ok _).forms (_few := hn) hs ht
  all_goals
    unfold Core.Fn.sig at hs
    split at hs <;> first | contradiction | (cases hs; done) | simp

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → ∀ {x : α}, x ∈ l → ∃ y, f x = some y ∧ y ∈ m
  | a :: l, m, h, x, hx => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, h1, .head _⟩
    · obtain ⟨z, h3, h4⟩ := mapM_mem h2 hx
      exact ⟨z, h3, .tail _ h4⟩

theorem formForms_all {x : CallForm} {l : List (List SqlType)} {b : Bool} {ts : List SqlType} {u r : SqlType} (hl : x.forms? = some l) (hn : ts.length ≤ 4) (hx : x.count = ts.length)
    (hs : ((x.op b).expr r (firstCols ts.length)).bind (·.type? [] ts) = some u) (ht : ∀ t ∈ ts, t ∈ Core.listedTypes) : ts ∈ l := by
  have hT := firstCols_types ts
  unfold CallForm.forms? at hl
  unfold CallForm.op at hs
  split at hl
  · rename_i h
    simp only [h, ↓reduceIte] at hs
    split at hl
    case isFalse => cases hl
    rename_i h3
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 hl
    refine List.mem_filterMap.2 ⟨.timestamp :: ts, fnForms_all h1 (by simp only [List.length_cons]; omega) (u := u) ?_ ?_, rfl⟩
    · cases b <;> simpa only [Op.expr, Option.bind_some, Core.Expr.type?, Core.Expr.types?, hT, Core.Fn.sig] using hs
    · exact fun t h => (List.mem_cons.1 h).elim (fun e => e ▸ by decide) (ht t)
  · rename_i h
    simp only [h] at hs
    refine fnForms_all hl hn (u := u) ?_ ht
    cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, Op.expr, Option.bind_some, Core.Expr.type?, hT] using hs

/-- 意味: この使い方の関数について、仲間のファイルが挙げる引数の型の並び。集約と窓では `callForms`。それの無い関数では「なし」。 -/
def formsOf (name : String) : Use → Option (List (List SqlType))
  | .row parts safe => if name ∈ lazyNames then none else ((opOf name parts).bind (·.withSafe safe)).bind Op.forms?
  | _ => some callForms

/-- 意味: 表が、この使い方の、引数が `n` 個の呼び出しについて調べる引数の型。仲間のファイルが並びを挙げていれば、部分を持たないすべての型とその
配列。そうでなければ `shownTypes`。 -/
def rangeOf (name : String) (use : Use) (n : Nat) : List SqlType :=
  if (formsOf name use).isSome then Core.listedTypes else shownTypes n

/-- 意味: 表が調べる、`n` 個の引数の型の並び。関数の仲間のファイルが挙げていればそれを、なければ、すべての組み合わせを調べる。 -/
def candidates (name : String) (use : Use) (n : Nat) : List (List SqlType) :=
  match formsOf name use with
  | some l => l.filter fun ts => ts.length = n ∧ ∀ t ∈ ts, t ∈ Core.listedTypes
  | none => typeLists (shownTypes n) n

theorem mem_candidates_range {name : String} {use : Use} {n : Nat} {ts : List SqlType} (h : ts ∈ candidates name use n) :
    ts.length = n ∧ ∀ t ∈ ts, t ∈ rangeOf name use n := by
  unfold candidates at h
  unfold rangeOf
  cases hf : formsOf name use with
  | some l => rw [hf] at h; simpa using (List.mem_filter.1 h).2
  | none => rw [hf] at h; simpa using mem_typeLists.1 h

theorem aggType_forms {a : AggFn} {d : Bool} {ts : List SqlType} {r : SqlType} (hm : ∀ t ∈ ts, t ∈ Core.listedTypes) (ha : plainAgg a = true)
    (h : aggType a d ts = some r) : ts ∈ callForms := by
  cases d with
  | false => exact agg_forms hm ha h
  | true =>
    simp only [aggType, ↓reduceIte, Core.AggFn.type?, List.take_length] at h
    split at h
    · exact agg_forms hm ha h
    · cases h

theorem winType_of {name : String} {b d : Bool} {ts : List SqlType} {s : SqlType} (h : (Signature.mk name (.window b d) ts s).Converted) :
    winType name s b d ts = some s := by
  cases b
  · exact ((window_type (D := noDecls) (f := namedFn name) (fr := none) (is := []) (order := []) (n := "") rfl (plainTy_sql s) rfl rfl (ks := []) rfl (firstCols_types ts) rfl).1
      ((window_converted_iff rfl (plainTy_sql s) rfl rfl (ks := []) rfl (firstCols_types ts) rfl).2 ⟨rfl, h⟩)).2
  · exact ((window_type (D := noDecls) (f := namedFn name) (fr := some wholeBounds) (g := some ⟨false, .free, .free⟩) (is := []) (order := []) (n := "") rfl (plainTy_sql s) rfl rfl (ks := []) rfl (firstCols_types ts) rfl).1
      ((window_converted_iff rfl (plainTy_sql s) rfl rfl (ks := []) rfl (firstCols_types ts) rfl).2 ⟨rfl, h⟩)).2

/-- **Nothing the conversion accepts is missed** by going through the lists of the families. -/
theorem mem_candidates {s : Signature} (hc : s.Converted) (hn : s.args.length ≤ 4) (ht : ∀ t ∈ s.args, t ∈ rangeOf s.name s.use s.args.length) :
    s.args ∈ candidates s.name s.use s.args.length := by
  unfold rangeOf at ht
  unfold candidates
  cases hl : formsOf s.name s.use with
  | none => rw [hl] at ht; exact mem_typeLists.2 ⟨rfl, by simpa using ht⟩
  | some l =>
    rw [hl] at ht
    simp only [Option.isSome_some, ↓reduceIte] at ht
    refine List.mem_filter.2 ⟨?_, by simpa using ht⟩
    obtain ⟨name, use, args, res⟩ := s
    cases use with
    | row parts safe =>
      simp only [formsOf] at hl
      split at hl
      · cases hl
      · rename_i hz
        obtain ⟨op, hop, hf⟩ := Option.bind_eq_some_iff.1 hl
        simp only [Signature.Converted, typing, callExpr, hz, ↓reduceIte, calledOp, hop, Option.bind_some, firstCols, List.length_map,
          List.length_range, Option.bind_map, Function.comp_def] at hc
        have hT := firstCols_types args
        unfold firstCols at hT
        unfold Op.forms? at hf
        split at hf
        · refine fnForms_all hf hn (u := res) ?_ ht
          simpa only [Op.at, Op.expr, Option.bind_some, Core.Expr.type?, hT] using hc
        · refine fnForms_all hf hn (u := res) ?_ ht
          simpa only [Op.at, Op.expr, Option.bind_some, Core.Expr.type?, hT] using hc
        · rename_i b fs
          obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 hf
          simp only [Op.at] at hc
          cases hx : fs.find? fun x => (x.type.isNone || x.type == some res) && x.count == args.length with
          | none => rw [hx] at hc; cases hc
          | some x =>
            rw [hx] at hc
            obtain ⟨m, h2, h3⟩ := mapM_mem h1 (List.mem_of_find?_eq_some hx)
            exact List.mem_eraseDups.2 <| List.mem_flatten.2 ⟨m, h3, formForms_all h2 hn (eq_of_beq (Bool.and_eq_true _ _ ▸ List.find?_some hx).2) hc ht⟩
        · cases hf
    | aggregate d =>
      cases hl
      have h := ((aggregate_converted_iff (D := noDecls) (f := namedFn name) (d := d) rfl (plainTy_sql res) (firstCols_types args)).2 ⟨rfl, hc⟩)
      rw [aggregate_type rfl (plainTy_sql res) (firstCols_types args)] at h
      obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h.2
      exact aggType_forms ht (aggOf_plain h1) h2
    | window b d =>
      cases hl
      have h := winType_of hc
      unfold winType at h
      split at h
      · split at h
        · exact pos_forms ht h
        · cases h
      · split at h
        · obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          exact aggType_forms ht (aggOf_plain h1) h2
        · cases h
    | fresh =>
      cases hl
      simp only [Signature.Converted, typing] at hc
      split at hc
      · rename_i h; exact forms_none (List.length_eq_zero_iff.1 h.1)
      · cases hc

/-- 意味: 結果の型として調べるもの。値と個数、値と重みの合計を並べて返す 2 つの関数では、その STRUCT の配列を加える。 -/
def resultsOf (name : String) : List SqlType :=
  shownTypes 0 ++
    if name = "GoogleSQL:approx_top_count" then plainTypes.map fun t => .array (.struct [("value", t), ("count", .int64)])
    else if name = "GoogleSQL:approx_top_sum" then plainTypes.flatMap fun t => numberTypes.map fun w => .array (.struct [("value", t), ("sum", w)])
    else []

/-- 意味: 1 つの関数について、変換が受け付けるシグネチャのうち、引数が 4 つまでで、引数の型が `rangeOf` の
ものであるもの。型の並びのそれぞれについて、変換を実行して決める。 -/
def convertedOf (name : String) : List Signature :=
  (usesOf name).flatMap fun use => (List.range 5).flatMap fun n =>
    let forms := candidates name use n
    (resultsOf name).flatMap fun r => match typing name use n r with
      | none => []
      | some rule => (forms.filter fun ts => rule ts = some r).map fun ts => ⟨name, use, ts, r⟩

theorem use_mem {s : Signature} (h : s.Converted) : s.use ∈ usesOf s.name := by
  obtain ⟨name, use, args, res⟩ := s
  simp only [Signature.Converted, Option.bind_eq_some_iff] at h
  obtain ⟨rule, h, h'⟩ := h
  have h0 : ∀ g : Sig, noDecls.extern? name g = none := fun _ => rfl
  cases use with
  | row parts safe =>
    simp only [typing, Option.map_eq_some_iff] at h
    obtain ⟨e, h, -⟩ := h
    simp only [usesOf, List.mem_append]
    refine .inl (.inl (.inl ?_))
    unfold callExpr at h
    split at h
    · rename_i hl
      split at h
      · cases h
      · rename_i hp
        simp only [ne_eq, Decidable.not_not] at hp
        cases safe <;> simp [hl, hp]
    · rename_i hl
      simp only [calledOp, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨_, ⟨op, hop, -⟩, -⟩, -⟩ := h
      simp only [hl, ↓reduceIte, List.mem_flatMap]
      exact ⟨parts, mem_partsOf.2 (by rw [hop]; rfl), by cases safe <;> simp⟩
  | aggregate d =>
    have : isAgg name = true := by
      cases ha : aggNames.lookup name with
      | none => simp [typing, aggCall, namedFn, h0, plainTy_sql, aggOf, ha, refuse] at h
      | some _ => simp [isAgg, ha]
    cases d <;> simp [usesOf, this]
  | window b d =>
    have h := winType_of (ts := args) (s := res) (d := d) (b := b) (name := name) (show _ = _ by simp only [h, Option.bind_some]; exact h')
    unfold winType at h
    split at h
    · rename_i p hp
      have : isPos name = true := by
        cases ha : posNames.lookup name with
        | none => simp [posOf, ha] at hp
        | some _ => simp [isPos, ha]
      split at h
      · rename_i hd; cases b <;> simp [usesOf, this, hd.1]
      · cases h
    · split at h
      · rename_i hb
        have : isAgg name = true := by
          cases ha : aggNames.lookup name with
          | none => simp [aggOf, ha] at h
          | some _ => simp [isAgg, ha]
        cases d <;> simp [usesOf, this, hb]
      · cases h
  | fresh =>
    have : (freshOf name).isSome = true := by
      simp only [typing] at h; split at h
      · obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h; simp [h]
      · cases h
    simp [usesOf, this]

/-- **All signatures of a function that are converted**, within the arguments the table goes through. -/
theorem mem_convertedOf (s : Signature) (name : String) :
    s ∈ convertedOf name ↔ s.name = name ∧ s.Converted ∧
      s.args.length ≤ 4 ∧ (∀ t ∈ s.args, t ∈ rangeOf s.name s.use s.args.length) ∧ s.result ∈ resultsOf s.name := by
  constructor
  · intro h
    simp only [convertedOf, List.mem_flatMap, List.mem_range] at h
    obtain ⟨use, -, n, hn, r, hr, h⟩ := h
    split at h
    · cases h
    · rename_i rule hrule
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨ts, ⟨hx, hrun⟩, rfl⟩ := h
      obtain ⟨rfl, hts⟩ := mem_candidates_range hx
      exact ⟨rfl, by simp [Signature.Converted, hrule, hrun], by simp only; omega, hts, hr⟩
  · rintro ⟨rfl, hc, hn, hts, hr⟩
    have hu := use_mem hc
    have hx := mem_candidates hc hn hts
    simp only [Signature.Converted, Option.bind_eq_some_iff] at hc
    obtain ⟨rule, hrule, hrun⟩ := hc
    simp only [convertedOf, List.mem_flatMap, List.mem_range]
    refine ⟨s.use, hu, s.args.length, by omega, s.result, hr, ?_⟩
    simp only [hrule, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨s.args, ⟨hx, hrun⟩, rfl⟩

/-- 意味: 1 つの関数について表に載せるシグネチャ。変換が受け付けるもののうち、GoogleSQL の文に書けるもの。 -/
def signaturesOf (name : String) : List Signature := (convertedOf name).filter (·.inSql)

/-- 意味: 1 つの関数の、SQL での書き方と、変換が受け付けるシグネチャ。 -/
structure SupportedFunction where
  name : String
  /-- The name as SQL writes it; for CASE the form, which says what each argument is. -/
  word : String
  signatures : List Signature

/-- 意味: 表での関数の書き方。`CASE` には 2 つの形があるので、形と、引数の並ぶ順を書く。ほかは `functionWord` のとおり。 -/
def formWord (name : String) : String :=
  if name = "GoogleSQL:$case_no_value" then
    "CASE WHEN condition THEN result [WHEN condition THEN result] … ELSE result END (the arguments are in this order; without ELSE the last one is NULL)"
  else if name = "GoogleSQL:$case_with_value" then
    "CASE value WHEN value THEN result [WHEN value THEN result] … ELSE result END (the arguments are in this order; without ELSE the last one is NULL)"
  else functionWord name

-- No two entries of the table look alike.
#guard ((lazyNames ++ sqlNames).map formWord).eraseDups.length = (lazyNames ++ sqlNames).length

/-- 意味: 対応している関数とシグネチャの表。変換が意味を引く表の、SQL の文に現れうる名前のそれぞれについて、変換を実行して作る。 -/
def supportTable (_ : Unit) : List SupportedFunction :=
  (lazyNames ++ sqlNames).map fun n => ⟨n, formWord n, signaturesOf n⟩

/-- 意味: 名前 `name` の関数の、番号で書かれた部分の、SQL での書き方。NORMALIZE では正規化の形、ROUND では丸め方、ほかでは日付や時刻の部分。 -/
def partWord (name : String) (p : Int) : String :=
  if name = "GoogleSQL:normalize" ∨ name = "GoogleSQL:normalize_and_casefold" then ([(0, "NFC"), (1, "NFKC"), (2, "NFD"), (3, "NFKD")].lookup p).getD (toString p)
  else if name = "GoogleSQL:round" then (if p = roundHalfEven then "ROUND_HALF_EVEN" else if p = roundHalfAway then "ROUND_HALF_AWAY_FROM_ZERO" else toString p)
  else match Core.TimePart.all.find? fun q => (q.num : Int) == p with
    | some q => q.text
    | none => toString p

/-- 意味: SQL に書く引数の型。評価のたびに違う値になりうる関数（`drawnNames`）では、読み取りが付け加える最後の引数を除く。 -/
def Signature.written (s : Signature) : List SqlType := if s.name ∈ drawnNames then s.args.dropLast else s.args

/-- The signature as people read it: `(INT64, INT64) -> INT64`, `SAFE. (INT64) -> INT64`, `DISTINCT (STRING) -> INT64`. -/
def Signature.text (s : Signature) : String :=
  let form := match s.use with
    | .row ps safe => (if safe then "SAFE. " else "") ++ String.join (ps.map fun p => partWord s.name p ++ " ")
    | .aggregate d => if d then "DISTINCT " else ""
    | .window w d => (if d then "DISTINCT " else "") ++ if w then "OVER a frame " else "OVER "
    | .fresh => ""
  form ++ "(" ++ ", ".intercalate (s.written.map SqlType.text) ++ ") -> " ++ s.result.text

/-- 意味: 変換が受け付けるが、`supportTable` には無い関数の、SQL での書き方。引数の型から意味が決まるもの（`typedAll`）と、`ANY_VALUE` に書き直して読む
`MAX_BY`・`MIN_BY`（`byKind`）のうち、表に無いもの。一覧は、変換の表から取り出す。 -/
def untabledWords : List String :=
  ((typedAll ++ [maxByName, minByName]).filter fun n => !(lazyNames ++ sqlNames ++ readerNames).contains n).map functionWord

/-- 意味: 関数の別の名前と、括弧の中に元の名前。例: `CEILING (CEIL)`。 -/
def aliasWords : List String := aliases.map fun x => x.1 ++ " (" ++ functionWord ("GoogleSQL:" ++ x.2) ++ ")"

/-- **Every function with a meaning is named.** `GROUPING` is no call in the answer of the analyzer but a part of the aggregate scan, so it is outside this statement; the texts name it.

題名: 変換が意味を与える関数は、読み取りだけが書き加えるものを除いて、どれも、シグネチャの表か、表に無い関数の一覧に、SQL での書き方で挙がっている

変数:
* `n` — 解析器が答える関数の名前。例: `GoogleSQL:max_by` -/
theorem meant_named {n : String} (h : hasMeaning n = true) (hr : n ∉ readerNames) :
    functionWord n ∈ (lazyNames ++ sqlNames).map functionWord ++ untabledWords := by
  by_cases ht : n ∈ lazyNames ++ sqlNames
  · exact List.mem_append_left _ (List.mem_map_of_mem ht)
  refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨?_, ?_⟩))
  · simp only [List.mem_append, not_or] at ht
    have hs : n ∉ tableNames := fun h => ht.2 (mem_tableNames h hr)
    simp only [tableNames, List.mem_eraseDups, List.mem_append, not_or] at hs
    simp only [hasMeaning, Bool.or_eq_true, List.contains_iff_mem, isAgg, isPos, freshOf, lookup_mem] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · exact absurd h ht.1
    · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
      exact absurd (List.mem_map.2 ⟨x, hx, by simpa using e⟩) hs.1.1.1
    · exact List.mem_append_left _ h
    · exact absurd h hs.2
    · exact absurd h hs.1.1.2
    · exact absurd h hs.1.2
    · unfold byKind at h
      split at h
      · rename_i e; simp [e]
      · split at h
        · rename_i e; simp [e]
        · cases h
  · simp only [List.mem_append, not_or] at ht
    simp [ht.1, ht.2, hr]

/-- The bounds of the table, said with it. -/
def supportTableText : String :=
  "The signatures the conversion accepts without a contract and SQL can write, per function: the types of the arguments and of the result. The types are those after the implicit conversions of GoogleSQL, which the analyzer has made before: an INT64 beside a FLOAT64 counts as FLOAT64, so i / f and i = f are accepted where only (FLOAT64, FLOAT64) is listed. Listed are calls with up to four arguments of the types " ++ ", ".intercalate (plainTypes.map SqlType.text) ++ " and arrays of these; of the operators and functions that take many combinations (comparisons, IN, CONCAT, the conditional expressions and the older ones of the table) the calls with three or four arguments are listed only for " ++ ", ".intercalate (basicTypes.map SqlType.text) ++ "; AND, OR, COALESCE, CASE, IN, CONCAT, LIKE ANY, LIKE ALL and FORMAT take more in the same pattern, and MAKE_INTERVAL and DATETIME take six INT64. An aggregate function also takes the modifiers HAVING MAX, HAVING MIN, IGNORE NULLS, ORDER BY and LIMIT where GoogleSQL allows them, and where a window function stands with a frame, every ROWS and RANGE frame can be written; they do not change the types and are not listed. A type or a length that is not listed is not thereby unsupported: accepted without being listed are, for example, IS NULL and COUNT of a STRUCT, IF with STRUCT results, and IF with ARRAY<INT64> results. Accepted and in no row of the table are the functions " ++ ", ".intercalate untabledWords ++ ", GROUPING beside GROUP BY, and the other names of functions of the table " ++ ", ".intercalate aliasWords ++ ". For such a call flowtract translate decides."

/-- The same, for people (the reference of the catalog). -/
def supportTableTextJa : String :=
  "契約を書かずに使える関数と、その引数と結果の型の組。型は、解析器が暗黙の型変換をした後のものである（FLOAT64 と並ぶ INT64 は FLOAT64 に数えるので、(FLOAT64, FLOAT64) だけが載る割り算や比較でも、整数と小数を混ぜて書ける）。載せるのは、引数が 4 つまでで型が " ++ "、".intercalate (plainTypes.map SqlType.text) ++ " か、その配列の呼び出しである。ただし、比較、IN、CONCAT、条件式など、組み合わせの多いものについては、引数が 3 つか 4 つの呼び出しを、型が " ++ "、".intercalate (basicTypes.map SqlType.text) ++ " の場合だけ載せる。集約関数には、GoogleSQL で書ける所で、HAVING MAX、HAVING MIN、IGNORE NULLS、ORDER BY、LIMIT も付けられ、「範囲の指定あり」のウィンドウ関数には、ROWS と RANGE のどの範囲も書ける。これらは型を変えないので、一覧には載せない。この範囲を超える型や長さは、載っていなくても、対応していないとは限らない。 例えば、STRUCT の IS NULL と COUNT、結果が STRUCT の IF、結果が ARRAY<INT64> の IF、項が 5 つ以上の AND、OR、COALESCE、CASE、IN、CONCAT、LIKE ANY、LIKE ALL、FORMAT、INT64 を 6 つ取る MAKE_INTERVAL と DATETIME は、載っていないが使える。関数 " ++ "、".intercalate untabledWords ++ " と、GROUP BY と一緒に書く GROUPING も、表に行が無いが使える。表の関数の別の名前 " ++ "、".intercalate aliasWords ++ " も使える（括弧の中が、表にある名前）。載っていない呼び出しが使えるかどうかは、flowtract translate で確かめる。"

-- What the two texts say of calls beyond the table.
#guard ([⟨"GoogleSQL:$is_null", .row [] false, [.struct [("a", .int64)]], .bool⟩,
    ⟨"GoogleSQL:count", .aggregate false, [.struct [("a", .int64)]], .int64⟩,
    ⟨"GoogleSQL:if", .row [] false, [.bool, .struct [("a", .int64)], .struct [("a", .int64)]], .struct [("a", .int64)]⟩,
    ⟨"GoogleSQL:if", .row [] false, [.bool, .array .int64, .array .int64], .array .int64⟩,
    ⟨"GoogleSQL:make_interval", .row [] false, List.replicate 6 .int64, .interval⟩,
    ⟨"GoogleSQL:datetime", .row [] false, List.replicate 6 .int64, .datetime⟩] : List Signature).all
  fun s => decide s.Converted && !((supportTable ()).any (·.signatures.contains s))

/-- 意味: 関数の使い方を、人が読む言葉で書いたもの。ふつうの行ごとの呼び出しは空。 -/
def Use.words (name : String) : Use → String
  | .row ps safe => "、".intercalate (ps.map (fun p => partWord name p ++ if "GoogleSQL:normalize".toList.isPrefixOf name.toList then " の形" else " の単位") ++ if safe then ["SAFE. を付けた呼び出し"] else [])
  | .aggregate d => if d then "DISTINCT を付けた集計" else "集計"
  | .window w d => "ウィンドウ関数（" ++ (if d then "DISTINCT、" else "") ++ (if w then "範囲の指定あり" else "範囲の指定なし") ++ "）"
  | .fresh => "行ごとに新しい値"

/-- The same in the words of `Signature.text`; empty for a plain call. -/
def Use.text (name : String) : Use → String
  | .row ps safe => " ".intercalate ((if safe then ["SAFE."] else []) ++ ps.map (partWord name))
  | .aggregate d => if d then "aggregate, DISTINCT" else "aggregate"
  | .window w d => (if d then "DISTINCT " else "") ++ if w then "OVER a frame" else "OVER"
  | .fresh => "a new value on every row"

/-- A use of a function belongs to a name of the tables. -/
theorem usesOf_name {name : String} {u : Use} (h : u ∈ usesOf name) : name ∈ lazyNames ++ tableNames := by
  simp only [tableNames, List.mem_append, List.mem_eraseDups]
  simp only [usesOf, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · exact .inl ‹_›
    · simp only [List.mem_flatMap] at h
      obtain ⟨p, hp, -⟩ := h
      rw [mem_partsOf, opOf, lookup_mem] at hp
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hp
      exact .inr (.inl (.inl (.inl (List.mem_map.2 ⟨x, hx, by rw [e]⟩))))
  · split at h
    · exact .inr (.inl (.inl (.inr (lookup_mem.1 ‹_›))))
    · cases h
  · split at h
    · exact .inr (.inl (.inr (lookup_mem.1 ‹_›)))
    · cases h
  · split at h
    · exact .inr (.inr (lookup_mem.1 ‹_›))
    · cases h

/-- 題名: 対応表に載るシグネチャは、変換が受け付け、SQL に書けるシグネチャと、過不足なく同じである（引数は 4 つまで、型は `rangeOf` のもの）

**The table shown has exactly the signatures that are converted and can be written**, within the arguments it goes through.

変数:
* `s` — 関数の使い方と、引数と結果の型。例: `ABS` を INT64 の引数 1 つで使い、INT64 を得る -/
theorem supportTable_iff (s : Signature) :
    (∃ f ∈ supportTable (), s ∈ f.signatures) ↔
      s.Converted ∧ s.inSql = true ∧ s.args.length ≤ 4 ∧ (∀ t ∈ s.args, t ∈ rangeOf s.name s.use s.args.length) ∧
        s.result ∈ resultsOf s.name := by
  simp only [supportTable, List.mem_map]
  constructor
  · rintro ⟨_, ⟨n, -, rfl⟩, h⟩
    obtain ⟨h, hw⟩ := List.mem_filter.1 h
    obtain ⟨-, hc, h⟩ := (mem_convertedOf s n).1 h
    exact ⟨hc, hw, h⟩
  · rintro ⟨hc, hw, h⟩
    have hk : s.name ∉ readerNames := fun e => by simp [Signature.inSql, e] at hw
    have hn := (List.mem_append.1 (usesOf_name (use_mem hc))).elim (List.mem_append_left _) fun h => List.mem_append_right _ (mem_tableNames h hk)
    exact ⟨_, ⟨s.name, hn, rfl⟩, List.mem_filter.2 ⟨(mem_convertedOf s s.name).2 ⟨rfl, hc, h⟩, hw⟩⟩

end Flowtract.GoogleSql.Tree
