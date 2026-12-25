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

open Core (plainTypes plainTypes_complete SqlType)

/-- 意味: 契約の宣言を 1 つも持たない環境。 -/
def noDecls : Decls := ⟨fun _ => none, [], [], []⟩

/-- The function of a name alone. -/
def namedFn (name : String) (safe : Bool := false) : Fn := ⟨name, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, safe⟩

/-- 意味: 契約を使わない行ごとの関数の呼び出しを、中核の式で書く。`parts` は日付の部分の番号、`t` は結果の型、`es` は引数の式。
意味が定まっていない呼び方では「なし」。 -/
def callExpr (name : String) (parts : List Int) (safe : Bool) (t : SqlType) (es : List Core.Expr) : Option Core.Expr :=
  if name ∈ lazyNames then if safe ∨ parts ≠ [] then none else lazyExpr name es
  else (calledOp name parts safe (some t) es.length).bind (·.expr t es)

/-- 意味: 窓関数の範囲の書き方のうち、変換が受け付けるもの。範囲を取らないもの、区画の全体、先頭の行から現在の行まで（ROWS）。 -/
inductive Frame where
  | without | whole | running
  deriving DecidableEq, Repr

def Frame.bounds : Frame → Option (String × Bound × Bound)
  | .without => none
  | .whole => some ("ROWS", .mk "UNBOUNDED_PRECEDING" none, .mk "UNBOUNDED_FOLLOWING" none)
  | .running => some ("ROWS", .mk "UNBOUNDED_PRECEDING" none, .mk "CURRENT_ROW" none)

/-- 意味: 関数の使い方。行ごと（日付の部分と、`SAFE.` の有無）、集約（DISTINCT の有無）、窓（範囲と、DISTINCT の有無）。 -/
inductive Use where
  | row (parts : List Int) (safe : Bool)
  | aggregate (distinct : Bool)
  | window (frame : Frame) (distinct : Bool)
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
  | .aggregate d => match aggCall noDecls (namedFn name) d (firstCols n) with
    | .ok c => some fun ts => (Core.Expr.types? [] ts c.args).bind (c.fn.type? noDecls.core)
    | .error _ => none
  | .window fr d => match winCall noDecls (namedFn name) d fr.bounds (firstCols n) with
    | .ok c => some fun ts => (Core.Expr.types? [] ts c.2).bind (c.1.type? noDecls.core)
    | .error _ => none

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

/-- 題名: 契約の無い行ごとの関数の呼び出しを、変換が解析器の答えた型の式に書くのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**A call of the analyzer's tree is converted to an expression of the analyzer's type exactly if its signature is.**

変数:
* `D` — 宣言。`W`、`o`、`cur` — WITH の問い合わせ、外側から見える列、読んでいる行の列
* `f`、`t`、`as` — 解析木の呼び出しの関数、解析器の答えた型、引数。例: `ABS`、INT64、列 `amount`
* `es`、`hs` — 変換した引数と、前に出した副問い合わせ
* `s` — `t` に当たる値のモデルの型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem call_converted_iff {D : Decls} {W : Withs} {o : Outer} {cur : Slots} {f : Fn} {t : Ty} {as : List Expr}
    {es : List Core.Expr} {hs : List Hoist} {s : SqlType} {os us ts : List SqlType}
    (hargs : Exprs.conv D W o cur as = .ok (es, hs)) (ht : sqlType t = .ok s)
    (hD : f.name ∈ lazyNames ∨ scalarCallee D f = none) (hes : Core.Expr.types? os us es = some ts) :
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
      by_cases hb : f.safe = true ∨ (as.any fun a => (partOf a).isSome) = true
      · have hb' := hb; rw [hp] at hb'
        rw [ite_eq_left hb, ite_eq_left hb']
        simp [refuse]
      · have hb' := hb; rw [hp] at hb'
        simp only [hb, hb', ↓reduceIte]
        cases lazyExpr f.name es <;> simp [orRefuse, refuse, eq_comm]
    · simp only [hl, ↓reduceIte, hD.resolve_left hl]
      cases (calledOp f.name (as.filterMap partOf) f.safe (some s) es.length).bind (·.expr s es) <;>
        simp [orRefuse, refuse, eq_comm]
  have same := (callExpr_type f.name (as.filterMap partOf) f.safe s (forall_sameType hes (firstCols_types ts))).type_eq
  simp only [Signature.Converted, typing, Option.bind_map, Function.comp_def]
  rw [← same]
  simp only [hconv, Option.bind_eq_some_iff]
  exact ⟨fun ⟨e, _, ⟨h, _⟩, h'⟩ => ⟨e, h, h'⟩, fun ⟨e, h, h'⟩ => ⟨e, hs, ⟨h, rfl⟩, h'⟩⟩

/-- A call of an aggregate without a contract is written alike for arguments of the same types. -/
theorem aggCall_type {D : Decls} {f : Fn} {d : Bool} {es es' : List Core.Expr} {s : SqlType} (whole : Bool)
    {os us os' us' ts : List SqlType} (hD : D.extern? f.name f.sig.context = none) (hs : f.safe = false)
    (hal : Proto.Aligned (SameType os us os' us') es es') (hes : Core.Expr.types? os us es = some ts) :
    (∃ c, aggCall D f d es = .ok c ∧ (whole = true → c.fn.fixedValue = true) ∧
        (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) = some s) ↔
      ∃ c, aggCall noDecls (namedFn f.name) d es' = .ok c ∧ (whole = true → c.fn.fixedValue = true) ∧
        (Core.Expr.types? os' us' c.args).bind (c.fn.type? noDecls.core) = some s := by
  have h0 : noDecls.extern? f.name 0 = none := rfl
  have hes' := (sameTypes hal).symm.trans hes
  simp only [aggCall, hs, hD, namedFn, h0, Bool.false_eq_true, ↓reduceIte]
  rcases hal with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
  · cases aggOf f.name with
    | none => cases d <;> simp [refuse]
    | some op => cases op <;> cases d <;> simp [refuse, hes, hes', Core.AggFn.type?]
  · cases aggOf f.name with
    | none => cases d <;> simp [refuse]
    | some op =>
      cases op
      case countIf =>
        cases d <;> simp only [refuse, reduceCtorEq, false_and, exists_false, Except.ok.injEq, exists_eq_left']
        simp only [SameType] at h1
        simp only [Core.Expr.types?, Core.Expr.type?, h1, Core.AggFn.type?]
      all_goals cases d <;> simp [refuse, hes, hes', Core.AggFn.type?]
  · cases aggOf f.name with
    | none => cases d <;> simp [refuse]
    | some op => cases op <;> cases d <;> simp [refuse]

/-- 題名: 契約の無い集約関数の呼び出しを変換が受け付け、その型が決まるのは、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**The same for an aggregate function.**

変数:
* `D`、`f`、`d`、`es` — 宣言、集約関数、DISTINCT の有無、変換した引数。例: `SUM`、無し、列 `amount`
* `s` — 結果の型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem aggregate_converted_iff {D : Decls} {f : Fn} {d : Bool} {es : List Core.Expr} {s : SqlType} {os us ts : List SqlType}
    (hD : D.extern? f.name f.sig.context = none) (hes : Core.Expr.types? os us es = some ts) :
    (∃ c, aggCall D f d es = .ok c ∧ (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) = some s) ↔
      f.safe = false ∧ (Signature.mk f.name (.aggregate d) ts s).Converted := by
  rcases hs : f.safe with _ | _
  case true => simp [aggCall, hs, refuse]
  have key := aggCall_type (d := d) (s := s) false hD hs (forall_sameType hes (firstCols_types ts)) hes
  simp only [Bool.false_eq_true, false_implies, true_and] at key
  rw [key]
  simp only [Signature.Converted, typing, true_and]
  cases aggCall noDecls (namedFn f.name) d (firstCols ts.length) <;> simp

/-- 意味: 範囲の書き方が、変換が受け付けるもののどれか。無ければ「なし」。 -/
def Frame.of? : Option (String × Bound × Bound) → Option Frame
  | none => some .without
  | some (u, .mk s none, .mk e none) =>
    if s = "UNBOUNDED_PRECEDING" ∧ e = "UNBOUNDED_FOLLOWING" then some .whole
    else if u = "ROWS" ∧ s = "UNBOUNDED_PRECEDING" ∧ e = "CURRENT_ROW" then some .running
    else none
  | some _ => none

/-- 題名: 契約の無い窓関数の呼び出しを変換が受け付け、その型が決まるのは、範囲の書き方が対応する 3 つのどれかで、そのシグネチャを変換が受け付けるとき、かつそのときに限る

**The same for a window function**, whose frame has to be one of the three.

変数:
* `D`、`f`、`d`、`fr`、`es` — 宣言、窓関数、DISTINCT の有無、範囲、変換した引数。例: `ROW_NUMBER`、無し、範囲なし、引数なし
* `s` — 結果の型。`os`、`us`、`ts` — 外側の列、行の列、引数の型 -/
theorem window_converted_iff {D : Decls} {f : Fn} {d : Bool} {fr : Option (String × Bound × Bound)} {es : List Core.Expr}
    {s : SqlType} {os us ts : List SqlType}
    (hD : D.extern? f.name f.sig.context = none) (hes : Core.Expr.types? os us es = some ts) :
    (∃ c, winCall D f d fr es = .ok c ∧ (Core.Expr.types? os us c.2).bind (c.1.type? D.core) = some s) ↔
      f.safe = false ∧ ∃ w, Frame.of? fr = some w ∧ (Signature.mk f.name (.window w d) ts s).Converted := by
  have hal := forall_sameType hes (firstCols_types ts)
  have h0 : noDecls.extern? f.name 0 = none := rfl
  rcases hs : f.safe with _ | _
  case true =>
    simp only [Bool.true_eq_false, false_and, iff_false]
    rintro ⟨c, h, -⟩
    unfold winCall at h
    split at h
    · simp [hs, refuse] at h
    · simp only [aggCall, hs, refuse] at h
      split at h <;> simp_all [bind, Except.bind]
    · cases h
  simp only [Signature.Converted, typing, true_and]
  generalize firstCols ts.length = es' at hal
  have hes' := (sameTypes hal).symm.trans hes
  rcases fr with _ | ⟨u, ⟨a, _ | a'⟩, ⟨b, _ | b'⟩⟩
  · simp only [Frame.of?, Option.some.injEq, exists_eq_left', Frame.bounds, winCall, hs, namedFn, hD, h0]
    cases d
    case true => simp [refuse]
    rcases hal with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> cases winOf f.name with
    | none => simp [refuse]
    | some op => cases op <;> simp_all [refuse, Core.WinFn.type?, Core.Expr.types?]
  · by_cases h1 : a = "UNBOUNDED_PRECEDING" ∧ b = "UNBOUNDED_FOLLOWING"
    · obtain ⟨rfl, rfl⟩ := h1
      have key := aggCall_type (d := d) (s := s) true hD hs hal hes
      simp only [Frame.of?, and_self, ↓reduceIte, Option.some.injEq, exists_eq_left', Frame.bounds, winCall]
      have lift : ∀ (D : Decls) (f : Fn) (es : List Core.Expr) (os us : List SqlType),
          (∃ c, (do let a ← aggCall D f d es
                    if a.fn.fixedValue then .ok (Core.WinFn.whole a.fn, a.args)
                    else refuse (.value "ResolvedAnalyticFunctionCall" "function" f.name "COUNT, COUNTIF, SUM, MIN, MAX, LOGICAL_AND and LOGICAL_OR over a whole partition")) = .ok c ∧
              (Core.Expr.types? os us c.2).bind (c.1.type? D.core) = some s) ↔
            ∃ c, aggCall D f d es = .ok c ∧ (true = true → c.fn.fixedValue = true) ∧
              (Core.Expr.types? os us c.args).bind (c.fn.type? D.core) = some s := by
        intro D f es os us
        cases aggCall D f d es with
        | error e => simp [bind, Except.bind]
        | ok a => cases hf : a.fn.fixedValue <;> simp [bind, Except.bind, hf, refuse, Core.WinFn.type?]
      refine (lift D f es os us).trans (key.trans ((lift noDecls (namedFn f.name) es' [] ts).symm.trans ?_))
      generalize (do let a ← aggCall noDecls (namedFn f.name) d es'
                     if a.fn.fixedValue then Except.ok (Core.WinFn.whole a.fn, a.args) else _ : V _) = x
      cases x <;> simp
    · by_cases h2 : u = "ROWS" ∧ a = "UNBOUNDED_PRECEDING" ∧ b = "CURRENT_ROW"
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        by_cases h3 : aggOf f.name = some .sum ∧ d = false
        · obtain ⟨h3, rfl⟩ := h3
          simp [Frame.of?, Frame.bounds, winCall, hs, namedFn, hD, h0, h3, Core.WinFn.type?, hes, hes']
        · have h3' : ¬ (aggOf f.name = some .sum ∧ (!d) = true) := by simpa using h3
          have h3'' : ¬ (aggOf f.name = some .sum ∧ d = false) := h3
          simp [Frame.of?, Frame.bounds, winCall, hs, namedFn, h0, hD, refuse, h3]
      · have h2' : ∀ x, ¬ (u = "ROWS" ∧ a = "UNBOUNDED_PRECEDING" ∧ b = "CURRENT_ROW" ∧ x) := fun x h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [Frame.of?, winCall, h1, h2, h2', ↓reduceIte, refuse]
        simp
  all_goals simp [Frame.of?, winCall, refuse]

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
  (if name ∈ lazyNames then [.row [] false]
   else (partsOf name).flatMap fun p => [.row p false, .row p true]) ++
  (if (aggOf name).isSome then
    [.aggregate false, .aggregate true, .window .whole false, .window .whole true, .window .running false, .window .running true] else []) ++
  (if (winOf name).isSome then [.window .without false] else [])

/-- 意味: このシグネチャの呼び出しを、GoogleSQL の文に書けること。変換は、解析器が決して答えない呼び出し（項の無い `AND`、引数が 3 つの
`IFNULL` など）にも意味を与えるので、それを表から除く。除くのは、数の合わない `AND`・`OR`・`IFNULL`・`CASE`、BOOL でない値の
`LOGICAL_AND`・`LOGICAL_OR`、STRING でも BYTES でもない引数 1 つの `CONCAT`、引数が 2 つでない `||`、単位と間隔の一方だけを書いた `GENERATE_DATE_ARRAY`、`SAFE.` を付けた演算子である。この条件は表の行を減らすだけで、増やすことは無い。
解析器の動きとの一致は、有限個の文で確かめたもので、証明ではない。

例: `IFNULL` を引数 2 つで使うシグネチャは書けるが、3 つでは書けない。 -/
def Signature.inSql (s : Signature) : Bool :=
  (if s.name = "GoogleSQL:$and" ∨ s.name = "GoogleSQL:$or" ∨ s.name = "GoogleSQL:$case_no_value" then 2 ≤ s.args.length
   else if s.name = "GoogleSQL:ifnull" then s.args.length = 2
   else if s.name = "GoogleSQL:logical_and" ∨ s.name = "GoogleSQL:logical_or" then s.args.all (· == .bool)
   else if s.name = "GoogleSQL:concat" then s.args.length ≠ 1 ∨ s.args = [.string] ∨ s.args = [.bytes]
   else if s.name = "GoogleSQL:$concat_op" then s.args.length = 2
   -- the interval is written with its unit
   else if s.name = "GoogleSQL:generate_date_array" then s.args.length = if s.use = .row [] false ∨ s.use = .row [] true then 2 else 3
   else true) &&
  match s.use with
  | .row _ true => !"GoogleSQL:$".toList.isPrefixOf s.name.toList
  | _ => true

/-- 意味: 関数の仲間のファイルが挙げる、引数の型の並び。それの無い関数では「なし」。 -/
def fnForms? : Core.Fn → Option (List (List SqlType))
  | .lib f => some (Core.Family.forms f)
  | .builtin f => some f.entry.forms
  | .currentDate => some [[]]
  | _ => none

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

/-- 意味: この使い方の関数について、仲間のファイルが挙げる引数の型の並び。それの無い関数では「なし」。 -/
def formsOf (name : String) : Use → Option (List (List SqlType))
  | .row parts safe => if name ∈ lazyNames then none else ((opOf name parts).bind (·.withSafe safe)).bind Op.forms?
  | _ => none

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
    | _ => cases hl

/-- 意味: 1 つの関数について、変換が受け付けるシグネチャのうち、引数が 4 つまでで、引数の型が `rangeOf` の
ものであるもの。型の並びのそれぞれについて、変換を実行して決める。 -/
def convertedOf (name : String) : List Signature :=
  (usesOf name).flatMap fun use => (List.range 5).flatMap fun n => (shownTypes 0).flatMap fun r =>
    match typing name use n r with
    | none => []
    | some rule => ((candidates name use n).filter fun ts => rule ts = some r).map fun ts => ⟨name, use, ts, r⟩

theorem use_mem {s : Signature} (h : s.Converted) : s.use ∈ usesOf s.name := by
  obtain ⟨name, use, args, res⟩ := s
  simp only [Signature.Converted, Option.bind_eq_some_iff] at h
  obtain ⟨rule, h, -⟩ := h
  have h0 : noDecls.extern? name 0 = none := rfl
  cases use with
  | row parts safe =>
    simp only [typing, Option.map_eq_some_iff] at h
    obtain ⟨e, h, -⟩ := h
    simp only [usesOf, List.mem_append]
    refine .inl (.inl ?_)
    unfold callExpr at h
    split at h
    · rename_i hl
      split at h
      · cases h
      · rename_i hp
        simp only [not_or, Bool.not_eq_true, ne_eq, Decidable.not_not] at hp
        simp [hl, hp]
    · rename_i hl
      simp only [calledOp, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨_, ⟨op, hop, -⟩, -⟩, -⟩ := h
      simp only [hl, ↓reduceIte, List.mem_flatMap]
      exact ⟨parts, mem_partsOf.2 (by rw [hop]; rfl), by cases safe <;> simp⟩
  | aggregate d =>
    have : (aggOf name).isSome := by
      cases ha : aggOf name with
      | none => cases d <;> simp [typing, aggCall, namedFn, h0, ha, refuse] at h
      | some _ => rfl
    cases d <;> simp [usesOf, this]
  | window w d =>
    cases w with
    | without =>
      have : (winOf name).isSome ∧ d = false := by
        cases ha : winOf name <;> cases d <;> simp [typing, winCall, Frame.bounds, namedFn, h0, ha, refuse] at h ⊢
      simp [usesOf, this]
    | whole =>
      have : (aggOf name).isSome := by
        cases ha : aggOf name with
        | none => cases d <;> simp [typing, winCall, aggCall, Frame.bounds, namedFn, h0, ha, refuse, bind, Except.bind] at h
        | some _ => rfl
      cases d <;> simp [usesOf, this]
    | running =>
      have : (aggOf name).isSome := by
        cases ha : aggOf name with
        | none => simp [typing, winCall, Frame.bounds, namedFn, ha, refuse] at h
        | some _ => rfl
      cases d <;> simp [usesOf, this]

/-- **All signatures of a function that are converted**, within the arguments the table goes through. -/
theorem mem_convertedOf (s : Signature) (name : String) :
    s ∈ convertedOf name ↔ s.name = name ∧ s.Converted ∧
      s.args.length ≤ 4 ∧ (∀ t ∈ s.args, t ∈ rangeOf s.name s.use s.args.length) ∧ s.result ∈ shownTypes 0 := by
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
#guard ((lazyNames ++ tableNames).map formWord).eraseDups.length = (lazyNames ++ tableNames).length

/-- 意味: 対応している関数とシグネチャの表。変換が意味を引く表の名前のそれぞれについて、変換を実行して作る。 -/
def supportTable (_ : Unit) : List SupportedFunction :=
  (lazyNames ++ tableNames).map fun n => ⟨n, formWord n, signaturesOf n⟩

/-- 意味: 名前 `name` の関数の、番号で書かれた部分の、SQL での書き方。NORMALIZE では正規化の形、ROUND では丸め方、ほかでは日付や時刻の部分。 -/
def partWord (name : String) (p : Int) : String :=
  if name = "GoogleSQL:normalize" ∨ name = "GoogleSQL:normalize_and_casefold" then ([(0, "NFC"), (1, "NFKC"), (2, "NFD"), (3, "NFKD")].lookup p).getD (toString p)
  else if name = "GoogleSQL:round" then (if p = roundHalfEven then "ROUND_HALF_EVEN" else if p = roundHalfAway then "ROUND_HALF_AWAY_FROM_ZERO" else toString p)
  else match Core.TimePart.all.find? fun q => (q.num : Int) == p with
    | some q => q.text
    | none => toString p

/-- The signature as people read it: `(INT64, INT64) -> INT64`, `SAFE. (INT64) -> INT64`, `DISTINCT (STRING) -> INT64`. -/
def Signature.text (s : Signature) : String :=
  let form := match s.use with
    | .row ps safe => (if safe then "SAFE. " else "") ++ String.join (ps.map fun p => partWord s.name p ++ " ")
    | .aggregate d => if d then "DISTINCT " else ""
    | .window w d => (if d then "DISTINCT " else "") ++ match w with
      | .without => "OVER "
      | .whole => "OVER the whole partition "
      | .running => "OVER the rows from the first to the current one "
  form ++ "(" ++ ", ".intercalate (s.args.map SqlType.text) ++ ") -> " ++ s.result.text

/-- The bounds of the table, said with it. -/
def supportTableText : String :=
  "The signatures the conversion accepts without a contract and SQL can write, per function: the types of the arguments and of the result. The types are those after the implicit conversions of GoogleSQL, which the analyzer has made before: an INT64 beside a FLOAT64 counts as FLOAT64, so i / f and i = f are accepted where only (FLOAT64, FLOAT64) is listed. Listed are calls with up to four arguments of the types " ++ ", ".intercalate (plainTypes.map SqlType.text) ++ " and arrays of these; of the operators and functions that take many combinations (comparisons, IN, CONCAT, the conditional expressions and the older ones of the table) the calls with three or four arguments are listed only for " ++ ", ".intercalate (basicTypes.map SqlType.text) ++ "; AND, OR, COALESCE, CASE, IN, CONCAT, LIKE ANY, LIKE ALL and FORMAT take more in the same pattern, and MAKE_INTERVAL and DATETIME take six INT64. A type or a length that is not listed is not thereby unsupported: accepted without being listed are, for example, IS NULL and COUNT of a STRUCT, IF with STRUCT results, and IF with ARRAY<INT64> results. For such a call flowtract translate decides."

/-- The same, for people (the reference of the catalog). -/
def supportTableTextJa : String :=
  "契約を書かずに使える関数と、その引数と結果の型の組。型は、解析器が暗黙の型変換をした後のものである（FLOAT64 と並ぶ INT64 は FLOAT64 に数えるので、(FLOAT64, FLOAT64) だけが載る割り算や比較でも、整数と小数を混ぜて書ける）。載せるのは、引数が 4 つまでで型が " ++ "、".intercalate (plainTypes.map SqlType.text) ++ " か、その配列の呼び出しである。ただし、比較、IN、CONCAT、条件式など、組み合わせの多いものについては、引数が 3 つか 4 つの呼び出しを、型が " ++ "、".intercalate (basicTypes.map SqlType.text) ++ " の場合だけ載せる。この範囲を超える型や長さは、載っていなくても、対応していないとは限らない。 例えば、STRUCT の IS NULL と COUNT、結果が STRUCT の IF、結果が ARRAY<INT64> の IF、項が 5 つ以上の AND、OR、COALESCE、CASE、IN、CONCAT、LIKE ANY、LIKE ALL、FORMAT、INT64 を 6 つ取る MAKE_INTERVAL と DATETIME は、載っていないが使える。載っていない呼び出しが使えるかどうかは、flowtract translate で確かめる。"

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
  | .window w d => "ウィンドウ関数（" ++ (if d then "DISTINCT、" else "") ++ (match w with
      | .without => "範囲の指定なし"
      | .whole => "区画の全体"
      | .running => "区画の先頭から現在の行まで") ++ "）"

/-- The same in the words of `Signature.text`; empty for a plain call. -/
def Use.text (name : String) : Use → String
  | .row ps safe => " ".intercalate ((if safe then ["SAFE."] else []) ++ ps.map (partWord name))
  | .aggregate d => if d then "aggregate, DISTINCT" else "aggregate"
  | .window w d => (if d then "DISTINCT " else "") ++ match w with
      | .without => "OVER"
      | .whole => "OVER the whole partition"
      | .running => "OVER the rows from the first to the current one"

/-- A use of a function belongs to a name of the tables. -/
theorem usesOf_name {name : String} {u : Use} (h : u ∈ usesOf name) : name ∈ lazyNames ++ tableNames := by
  simp only [tableNames, List.mem_append, List.mem_eraseDups]
  simp only [usesOf, List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · exact .inl ‹_›
    · simp only [List.mem_flatMap] at h
      obtain ⟨p, hp, -⟩ := h
      rw [mem_partsOf, opOf, lookup_mem] at hp
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hp
      exact .inr (.inl (.inl (List.mem_map.2 ⟨x, hx, by rw [e]⟩)))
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
        s.result ∈ shownTypes 0 := by
  simp only [supportTable, List.mem_map]
  constructor
  · rintro ⟨_, ⟨n, -, rfl⟩, h⟩
    obtain ⟨h, hw⟩ := List.mem_filter.1 h
    obtain ⟨-, hc, h⟩ := (mem_convertedOf s n).1 h
    exact ⟨hc, hw, h⟩
  · rintro ⟨hc, hw, h⟩
    exact ⟨_, ⟨s.name, usesOf_name (use_mem hc), rfl⟩, List.mem_filter.2 ⟨(mem_convertedOf s s.name).2 ⟨rfl, hc, h⟩, hw⟩⟩

end Flowtract.GoogleSql.Tree
