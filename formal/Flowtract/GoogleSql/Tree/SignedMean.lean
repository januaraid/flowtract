import Flowtract.GoogleSql.Tree.Signed
import Flowtract.GoogleSql.Tree.PlainCall
import Flowtract.GoogleSql.Core.Lib.Signed

/-!
# Flowtract.GoogleSql.Tree.SignedMean — what the argument the reader writes for TO_JSON_STRING means

`Tree.Signed` writes `$signed(x, $zero())`. Here: it permits the values of `x` and these values without the signs of their zeros, and nothing else, and where nothing is
written the two are the same.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World Datum Res)

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn}

theorem zero_ev (h : scalarCallee D (addedFn zeroName) = none) {t : Ty} {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (.call (addedFn zeroName) t []) res ↔ res = .ok (some (.float (.ofInt 0))) ∨ res = .ok (some (.float Core.minusZero)) := by
  have hf : freshOf (addedFn zeroName).name = some .zero := by decide +kernel
  have key : ∀ res : Except Err Value, (∃ v, Core.FreshFn.zero.Allows v = true ∧ res = .ok v) ↔
      res = .ok (some (.float (.ofInt 0))) ∨ res = .ok (some (.float Core.minusZero)) := fun res =>
    ⟨fun ⟨v, h1, h2⟩ => (Core.FreshFn.zero_allows.1 h1).imp (fun e => h2.trans (congrArg _ e)) (fun e => h2.trans (congrArg _ e)),
      fun h => h.elim (fun e => ⟨_, Core.FreshFn.zero_allows.2 (.inl rfl), e⟩) (fun e => ⟨_, Core.FreshFn.zero_allows.2 (.inr rfl), e⟩)⟩
  rw [← key]
  constructor
  · intro hv
    cases hv with
    | call _ h1 h2 => simp only [meaning, h, hf] at h2; exact h2
    | callErr _ h1 => cases h1 with | err hm _ => cases hm
    | callForm _ _ h2 => obtain ⟨-, h3, -⟩ := h2; rw [hf] at h3; cases h3
    | conn h _ _ => rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> (first | unfold isAnd at h | unfold isOr at h) <;> exact absurd h (by decide)
    | connBad h _ _ _ => rcases h with h | h <;> (first | unfold isAnd at h | unfold isOr at h) <;> exact absurd h (by decide)
    | first h _ => rcases h with h | h <;> exact absurd h (by decide)
    | early h _ _ _ => exact absurd h (by decide)
    | caseNo h _ => exact absurd h (by decide)
  · rintro ⟨v, h1, rfl⟩
    refine .call (by decide) .nil ?_
    simp only [meaning, h, hf]
    exact ⟨v, h1, rfl⟩

set_option maxRecDepth 8000 in
private theorem signed_leaf (h : scalarCallee D (addedFn signedName) = none) : Leaf D (addedFn signedName) (.lib (.other .signed)) :=
  ⟨h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

private theorem signed_app (env : Core.Env) (v z : Value) :
    Core.Fn.app env (.lib (.other .signed)) [v, z] = .ok (if z = some (.float (.ofInt 0)) then v.unsigned else v) := rfl

/-- `signed_ev`, whatever type the call was given. -/
theorem signedCall_ev (h1 : scalarCallee D (addedFn signedName) = none) (h2 : scalarCallee D (addedFn zeroName) = none) {e : Expr} {t : Ty} (hp : partOf e = none)
    {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (.call (addedFn signedName) t [e, .call (addedFn zeroName) (.simple "DOUBLE") []]) res ↔ ∃ a, Expr.Ev (meaning D w node) x o r e a ∧ (res = a ∨ res = a.map Value.unsigned) := by
  have hq : partOf (.call (addedFn zeroName) (.simple "DOUBLE") []) = none := rfl
  have ha : valueArgs [e, .call (addedFn zeroName) (.simple "DOUBLE") []] = [e, .call (addedFn zeroName) (.simple "DOUBLE") []] := by
    simp [valueArgs, hp, hq]
  have hz : ¬ (some (Datum.float Core.minusZero) = some (Datum.float (.ofInt 0))) := by decide +kernel
  constructor
  · intro hv
    obtain ⟨vs, g1, rfl⟩ | ⟨er, rfl, g1⟩ := leaf_ev (signed_leaf h1) hv
    · rw [ha] at g1
      cases g1 with
      | cons a b => cases b with | cons b c =>
        cases c
        refine ⟨_, a, ?_⟩
        rcases (zero_ev h2).1 b with b | b <;> cases b
        · exact .inr rfl
        · exact .inl ((signed_app _ _ _).trans (congrArg Except.ok (ite_eq_right hz)))
    · rw [ha] at g1
      cases g1 with
      | err hm he =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, he, .inl rfl⟩
        · cases List.mem_singleton.1 hm
          rcases (zero_ev h2).1 he with b | b <;> cases b
  · rintro ⟨a, h3, h4⟩
    cases a with
    | error er =>
      have : res = .error er := by rcases h4 with h | h <;> exact h
      subst this
      exact .callErr (signed_leaf h1).eager (by rw [ha]; exact .err (.head _) h3)
    | ok v =>
      have go : ∀ z : Value, z = some (.float (.ofInt 0)) ∨ z = some (.float Core.minusZero) →
          Expr.Ev (meaning D w node) x o r (.call (addedFn signedName) t [e, .call (addedFn zeroName) (.simple "DOUBLE") []]) (Core.Fn.app w.env (.lib (.other .signed)) [v, z]) := fun z hz' =>
        leaf_ok (signed_leaf h1) (by simp [hp, hq]) (by
          rw [ha]; exact .cons h3 (.cons ((zero_ev h2).2 (hz'.imp (congrArg _) (congrArg _))) .nil))
      rcases h4 with rfl | rfl
      · have := go _ (.inr rfl); rwa [signed_app, ite_eq_right hz] at this
      · exact go _ (.inl rfl)

/-- 題名: 読み取りが TO_JSON_STRING の引数に書き加えた式の値は、元の式の値か、その中の -0 をどれも 0 にした値であり、どちらもありうる

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えるテーブル
* `o` — 外側の行
* `r` — 行
* `e` — SQL に書かれた引数の式
* `res` — 結果の値かエラー -/
theorem signed_ev (h1 : scalarCallee D (addedFn signedName) = none) (h2 : scalarCallee D (addedFn zeroName) = none) {e : Expr} (hp : partOf e = none)
    {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (signed e) res ↔ ∃ a, Expr.Ev (meaning D w node) x o r e a ∧ (res = a ∨ res = a.map Value.unsigned) :=
  signedCall_ev h1 h2 hp

private theorem float_self {y : Float.Model} (h : y ≠ Core.minusZero) : Value.unsigned (some (.float y)) = some (.float y) :=
  congrArg (fun z => some (Datum.float z)) (Core.plusZero_self h)

private theorem made_ok {res : Except Err Value} {v : Value} (h : made res = .ok v) : v = none ∨ res = .ok v := by
  cases res with
  | ok _ => exact .inr h
  | error e => cases e <;> cases h <;> exact .inl rfl

private theorem safe_ok {safe : Bool} {f : Core.Fn} {env : Core.Env} {vs : List Value} {v : Value} (h : (castOp safe f).value env vs = .ok v) :
    v = none ∨ f.app env vs = .ok v := by
  cases safe with
  | false => exact .inr h
  | true => exact made_ok h

private theorem cast_signless {a t : Ty} {safe : Bool} {v0 v : Value} (ht : t.sql? = some .float64) (ha : (match a.sql? with
    | some .int64 | some .numeric | some .bignumeric => true
    | _ => false) = true) (h : (meaning D w node).cast a t safe v0 (.ok v)) : v.unsigned = v := by
  simp only [meaning] at h
  split at h
  · rename_i e; rw [e, ht] at ha; cases ha
  obtain ⟨f, h1, h2⟩ := h
  have h2 := safe_ok h2.symm
  rcases h2 with rfl | h2
  · rfl
  simp only [castOf, ht, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨s, hs, _, ht', h1⟩ := h1
  cases ht'
  rw [hs] at ha
  split at ha
  · rename_i e; cases e
    cases (show castFn .int64 .float64 safe = some .toFloat from rfl).symm.trans h1
    cases v0 with
    | none => cases h2; rfl
    | some d => cases d <;> cases h2; exact float_self (Core.int_ne_minus _)
  · rename_i e; cases e
    cases (show castFn .numeric .float64 safe = some (.lib (.cast .numericToFloat)) from rfl).symm.trans h1
    cases v0 with
    | none => cases h2; rfl
    | some d => cases d <;> cases h2; exact float_self (Core.numeric_ne_minus _)
  · rename_i e; cases e
    cases (show castFn .bignumeric .float64 safe = some (.lib (.cast .bignumericToFloat)) from rfl).symm.trans h1
    cases v0 with
    | none => cases h2; rfl
    | some d => cases d <;> cases h2; exact float_self (Core.bignumeric_ne_minus _)
  · cases ha

/-- A call of a function of one name and no parts. -/
private theorem number_call {f : Fn} {g : Op} (hc : scalarCallee D f = none) (hl : f.name ∉ lazyNames) (hf : freshOf f.name = none) (hu : f.name ∉ typedAll)
    (hp : partsOf f.name = [[]]) (hg : opOf f.name [] = some g) (he : ∀ rs (res : Res), ¬ g.Early w.env rs res) {t : Ty} {as : List Expr} {v : Value}
    (h : Expr.Ev (meaning D w node) x o r (.call f t as) (.ok v)) :
    ∃ vs op, Exprs.Ev (meaning D w node) x o r (valueArgs as) (.ok vs) ∧ as.filterMap partOf = [] ∧
      (g.withSafe f.safe).bind (·.at t.sql? vs.length) = some op ∧ op.value w.env vs = .ok v := by
  have nl : ∀ {n}, n ∈ lazyNames → f.name ≠ n := fun hn e => hl (e ▸ hn)
  have ht : typedOf f = none := by
    cases e : typedOf f with
    | none => rfl
    | some _ => exact absurd (typedOf_name e) hu
  have parts : ∀ {op}, (opOf f.name (as.filterMap partOf)).bind (·.withSafe f.safe) = some op → as.filterMap partOf = [] := fun h => by
    obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
    have := mem_partsOf.2 (show (opOf f.name (as.filterMap partOf)).isSome = true by rw [h]; rfl)
    rwa [hp, List.mem_singleton] at this
  cases h with
  | call _ h1 h2 =>
    simp only [meaning, hc, hf] at h2
    obtain ⟨op, h3, h4⟩ := h2
    simp only [calledFor, ht, calledOp] at h3
    obtain ⟨_, h5, -⟩ := Option.bind_eq_some_iff.1 h3
    have hp := parts h5
    rw [hp, hg, Option.bind_some] at h3
    exact ⟨_, op, h1, hp, h3, h4.symm⟩
  | callForm _ _ h2 =>
    obtain ⟨-, -, -, op, h3, h4⟩ := h2
    rw [parts h3, hg, Option.bind_some] at h3
    exfalso
    cases hs : f.safe <;> rw [hs] at h3
    · cases h3; exact he _ _ h4
    · cases g <;> cases h3 <;> first | exact he _ _ h4 | exact h4.elim
  | conn h _ _ => rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (nl (by decide))
  | ifTrue h _ _ | ifElse h _ _ _ | caseNo h _ | caseWith h _ _ => exact absurd h (nl (by decide))
  | first h _ => rcases h with h | h <;> exact absurd h (nl (by decide))

private theorem abs_signless {env : Core.Env} {vs : List Value} {v : Value} (h : Core.Fn.app env (.lib (.number .abs)) vs = .ok v) : v.unsigned = v := by
  have h : Core.strictN (Core.NumberFn.on .abs) vs = .ok v := h
  unfold Core.strictN at h
  split at h
  · simp only [Core.NumberFn.on] at h
    split at h
    · unfold Core.int64? at h; split at h <;> cases h; rfl
    · cases h; exact float_self (Core.abs_ne_minus _)
    · unfold Core.numeric? at h; split at h <;> cases h; rfl
    · unfold Core.bignumeric? at h; split at h <;> cases h; rfl
    · cases h
  · cases h; rfl

private theorem plus_signless {env : Core.Env} {a v : Value} (h : Core.Fn.app env (.lib (.number .add)) [a, some (.float (.ofBits 0))] = .ok v) : v.unsigned = v := by
  cases a with
  | none => cases h; rfl
  | some d =>
    cases d with
    | float y =>
      have h : Core.float? y (.ofBits 0) (y + .ofBits 0) = .ok v := h
      rw [show Float.Model.ofBits 0 = .ofInt 0 by decide +kernel] at h
      unfold Core.float? at h
      split at h <;> cases h
      exact float_self (Core.add_ne_minus y)
    | _ => cases h

private theorem plus_signless' {env : Core.Env} {a v : Value} (h : Core.Fn.app env (.lib (.number .add)) [some (.float (.ofBits 0)), a] = .ok v) : v.unsigned = v := by
  cases a with
  | none => cases h; rfl
  | some d =>
    cases d with
    | float y =>
      have h : Core.float? (.ofBits 0) y (.ofBits 0 + y) = .ok v := h
      rw [show Float.Model.ofBits 0 = .ofInt 0 by decide +kernel] at h
      unfold Core.float? at h
      split at h <;> cases h
      exact float_self (Core.zero_add_ne_minus y)
    | _ => cases h

/-- 題名: 読み取りが何も書き加えない形の式の値には、-0 が無い

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えるテーブル
* `o` — 外側の行
* `r` — 行
* `e` — 式。例: ABS(a)
* `v` — 式の値 -/
theorem signless_ev (hD : ∀ f : Fn, f.name = absName ∨ f.name = plusName → scalarCallee D f = none) {e : Expr} (hs : e.signless = true) {v : Value}
    (h : Expr.Ev (meaning D w node) x o r e (.ok v)) : v.unsigned = v := by
  unfold Expr.signless at hs
  split at hs
  · cases h with | lit h => rw [h] at hs; exact of_decide_eq_true hs
  · rename_i t a safe
    obtain ⟨ht, ha⟩ := Bool.and_eq_true_iff.1 hs
    cases h with
    | cast h1 h2 => exact cast_signless (of_decide_eq_true ht) ha h2
  · rename_i f t a
    obtain ⟨hn, -⟩ := Bool.and_eq_true_iff.1 hs
    have hn := of_decide_eq_true hn
    obtain ⟨vs, op, -, -, h2, h3⟩ := number_call (hD f (.inl hn)) (g := .fn (.lib (.number .abs))) (by rw [hn]; decide) (by rw [hn]; decide +kernel)
      (by rw [hn]; decide) (by rw [hn]; decide +kernel) (by rw [hn]; decide +kernel) nofun h
    have hop : op = castOp f.safe (.lib (.number .abs)) := by
      cases hf : f.safe <;> rw [hf] at h2 <;> cases h2 <;> rfl
    rw [hop] at h3
    rcases safe_ok h3 with rfl | h3
    · rfl
    · exact abs_signless h3
  · rename_i f t a t' b i
    obtain ⟨hn, ht⟩ := Bool.and_eq_true_iff.1 hs
    have hn := of_decide_eq_true hn
    obtain ⟨vs, op, h1, hp, h2, h3⟩ := number_call (hD f (.inr hn)) (g := timeOr 2 .plus .add) (by rw [hn]; decide) (by rw [hn]; decide +kernel)
      (by rw [hn]; decide) (by rw [hn]; decide +kernel) (by rw [hn]; decide +kernel) nofun h
    rw [of_decide_eq_true ht] at h2
    have hp : partOf a = none := by
      cases e : partOf a with
      | none => rfl
      | some n => rw [List.filterMap_cons_some e] at hp; cases hp
    rw [show valueArgs [a, .lit t' (.double 0) b i] = [a, .lit t' (.double 0) b i] by simp [valueArgs, hp, show partOf (.lit t' (.double 0) b i) = none from rfl]] at h1
    cases h1 with | cons _ h1 => cases h1 with | cons h1 h4 =>
      cases h4
      cases h1 with | lit h1 =>
        cases h1
        have hop : op = castOp f.safe (.lib (.number .add)) := by
          cases hf : f.safe <;> rw [hf] at h2 <;> cases h2 <;> rfl
        rw [hop] at h3
        rcases safe_ok h3 with rfl | h3
        · rfl
        · exact plus_signless h3
  · rename_i f t t' b i a _
    obtain ⟨hn, ht⟩ := Bool.and_eq_true_iff.1 hs
    have hn := of_decide_eq_true hn
    obtain ⟨vs, op, h1, hp, h2, h3⟩ := number_call (hD f (.inr hn)) (g := timeOr 2 .plus .add) (by rw [hn]; decide) (by rw [hn]; decide +kernel)
      (by rw [hn]; decide) (by rw [hn]; decide +kernel) (by rw [hn]; decide +kernel) nofun h
    rw [of_decide_eq_true ht] at h2
    have hp : partOf a = none := by
      cases e : partOf a with
      | none => rfl
      | some n =>
        rw [List.filterMap_cons_none (show partOf (.lit t' (.double 0) b i) = none from rfl), List.filterMap_cons_some e] at hp; cases hp
    rw [show valueArgs [.lit t' (.double 0) b i, a] = [.lit t' (.double 0) b i, a] by simp [valueArgs, hp, show partOf (.lit t' (.double 0) b i) = none from rfl]] at h1
    cases h1 with | cons h1 h5 => cases h5 with | cons _ h4 =>
      cases h4
      cases h1 with | lit h1 =>
        cases h1
        have hop : op = castOp f.safe (.lib (.number .add)) := by
          cases hf : f.safe <;> rw [hf] at h2 <;> cases h2 <;> rfl
        rw [hop] at h3
        rcases safe_ok h3 with rfl | h3
        · rfl
        · exact plus_signless' h3
  · cases hs

/-- 題名: 読み取りが TO_JSON_STRING の引数を書き換えた後の式の値は、元の式の値か、その中の -0 をどれも 0 にした値であり、どちらもありうる

It also holds where nothing is written: then the two are the same value.

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えるテーブル
* `o` — 外側の行
* `r` — 行
* `e` — SQL に書かれた引数の式
* `res` — 結果の値かエラー -/
theorem jsonArgument_ev (h1 : scalarCallee D (addedFn signedName) = none) (h2 : scalarCallee D (addedFn zeroName) = none)
    (hD : ∀ f : Fn, f.name = absName ∨ f.name = plusName → scalarCallee D f = none) {e : Expr} (hp : partOf e = none)
    (ht : ∀ v, Expr.Ev (meaning D w node) x o r e (.ok v) → ∃ t, e.type.sql? = some t ∧ v.HasType t) {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (jsonArgument e) res ↔ ∃ a, Expr.Ev (meaning D w node) x o r e a ∧ (res = a ∨ res = a.map Value.unsigned) := by
  unfold jsonArgument
  split
  · exact signed_ev h1 h2 hp
  · rename_i hn
    refine ⟨fun h => ⟨_, h, .inl rfl⟩, fun ⟨a, h, hr⟩ => ?_⟩
    rcases hr with rfl | rfl
    · exact h
    cases a with
    | error _ => exact h
    | ok v =>
      have : v.unsigned = v := by
        cases hs : e.signless with
        | true => exact signless_ev hD hs h
        | false =>
          obtain ⟨t, h3, h4⟩ := ht v h
          have hf : t.holdsFloat = false := by
            cases hf : t.holdsFloat with
            | false => rfl
            | true => exact absurd (.inr ⟨by rw [h3]; exact hf, hs⟩) hn
          cases v with
          | none => rfl
          | some d => exact congrArg some (Datum.unsigned_none d t (Core.hasType_some.1 h4) hf)
      show Expr.Ev _ _ _ _ _ (.ok v.unsigned)
      rwa [this]

end Flowtract.GoogleSql.Tree
