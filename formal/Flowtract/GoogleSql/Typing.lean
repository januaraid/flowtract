import Flowtract.GoogleSql.Source

/-!
# Flowtract.GoogleSql.Typing — type checking of expressions and its soundness

`Expr.typeOf g s e` is the type of `e` over a table with schema `s`, if `e` is well typed:
column references are in the schema, literals have their declared type, and every call
has a usable registry entry for its resolved signature, with arguments of exactly the
parameter types of that signature. The type of a call is the result type of its
signature: the checker does not search for a signature, it **checks** the resolved one.

General theorems, for **every** consistent registry (so for every entry added later):
* `Expr.type_sound` — a successful result of a well-typed expression on a row of the
  schema has the type computed by the checker;
* `Expr.type_progress` — a well-typed expression has a permitted result.
-/

namespace Flowtract.GoogleSql

mutual
/-- 意味: SQL の式に対する型検査。スキーマと関数レジストリのもとで式の型を計算し、型が合わない場合や使用可能な関数の定義が無い場合は「型なし」とする。

例: 1列目が INT64 のスキーマで、式 `amount + 1`（`amount` は1列目）の型は INT64。 -/
def Expr.typeOf (g : Registry) (s : Schema) : Expr → Option SqlType
  | .col i => s[i]?
  | .lit t v => if Value.HasType v t then some t else none
  | .call f sig args =>
    match g.entry f sig, Expr.typesOf g s args with
    | some _, some ts => if ts = sig.params then some sig.ret else none
    | _, _ => none
def Expr.typesOf (g : Registry) (s : Schema) : List Expr → Option (List SqlType)
  | [] => some []
  | a :: as =>
    match a.typeOf g s, Expr.typesOf g s as with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

mutual
/-- A well-typed expression calls only functions the registry defines. -/
theorem Expr.typeOf_supported (g : Registry) (s : Schema) : ∀ (e : Expr) (t : SqlType),
    e.typeOf g s = some t → e.supported g = true
  | .col _, _, _ => rfl
  | .lit _ _, _, _ => rfl
  | .call f sig args, t, h => by
    simp only [Expr.typeOf] at h
    split at h
    · rename_i sp ts hf ha
      simp [Expr.supported, hf, Expr.typesOf_supported g s args ts ha]
    · cases h
theorem Expr.typesOf_supported (g : Registry) (s : Schema) : ∀ (es : List Expr)
    (ts : List SqlType), Expr.typesOf g s es = some ts → Expr.supportedList g es = true
  | [], _, _ => rfl
  | a :: as, ts, h => by
    simp only [Expr.typesOf] at h
    split at h
    · rename_i t ts' ha has
      simp [Expr.supportedList, Expr.typeOf_supported g s a t ha,
        Expr.typesOf_supported g s as ts' has]
    · cases h
end

/-- What the checker establishes for a well-typed call. -/
theorem Expr.typeOf_call {g : Registry} {s : Schema} {f : FnRef} {sig : Signature}
    {args : List Expr} {t : SqlType} (h : (Expr.call f sig args).typeOf g s = some t) :
    ∃ sp, g.entry f sig = some sp ∧ Expr.typesOf g s args = some sig.params ∧ sig.ret = t := by
  simp only [Expr.typeOf] at h
  cases hf : g.entry f sig with
  | none => simp [hf] at h
  | some sp =>
    cases hts : Expr.typesOf g s args with
    | none => simp [hf, hts] at h
    | some ts =>
      simp only [hf, hts] at h
      by_cases heq : ts = sig.params
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        exact ⟨sp, rfl, by rw [heq], h⟩
      · simp [heq] at h

theorem Expr.typesOf_cons {g : Registry} {s : Schema} {a : Expr} {as : List Expr}
    {ts : List SqlType} (h : Expr.typesOf g s (a :: as) = some ts) :
    ∃ t rest, a.typeOf g s = some t ∧ Expr.typesOf g s as = some rest ∧ ts = t :: rest := by
  simp only [Expr.typesOf] at h
  split at h
  · rename_i ha has
    exact ⟨_, _, ha, has, (Option.some.inj h).symm⟩
  · cases h

section
variable {env : Env} {s : Schema} {r : Row}

mutual
/-- 題名: 登録簿が整合し行がスキーマに合うとき、型検査に通った式が成功して返す値は検査が計算した型を持つ

**型の健全性。** 型検査に通った式が成功して返す値は、型検査が計算した型を持つ。

変数:
* `env` — 実行環境（関数レジストリと実行時の文脈）。例: 中核の関数だけを登録したレジストリと、ある現在時刻
* `s` — 入力テーブルのスキーマ。例: （INT64、BOOL）
* `r` — 式を評価する行（スキーマに合っているもの）。例: （`120`、TRUE）
* `e` — 型検査に通った SQL の式。例: `amount + 1`
* `t` — 型検査が計算した型。例: INT64
* `v` — 式が成功して返した値。例: `121` -/
theorem Expr.type_sound (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (e : Expr) (t : SqlType), e.typeOf env.reg s = some t →
      ∀ v, e.Sem env r (.ok v) → Value.HasType v t
  | .col i, t, ht, v, h => by
    obtain ⟨w, hw, hwt⟩ := hr i t ht
    simp only [Expr.Sem, hw, Except.ok.injEq] at h
    subst h
    exact hwt
  | .lit t' w, t, ht, v, h => by
    simp only [Expr.typeOf] at ht
    split at ht
    · rename_i hw
      cases ht
      simp only [Expr.Sem, Except.ok.injEq] at h
      subst h
      exact hw
    · cases ht
  | .call f sig args, t, ht, v, h => by
    obtain ⟨sp, hf, hts, rfl⟩ := Expr.typeOf_call ht
    simp only [Expr.Sem] at h
    obtain ⟨rs, hrs, hap⟩ := h
    exact Registry.apply_typed hg hf (Expr.types_sound hg hr args _ hts rs hrs) hap
theorem Expr.types_sound (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      ∀ rs, Expr.SemAll env r es rs → ResTyped rs ts
  | [], ts, ht, rs, h => by
    simp only [Expr.typesOf, Option.some.injEq] at ht
    simp only [Expr.SemAll] at h
    subst ht; subst h
    trivial
  | a :: as, ts, ht, rs, h => by
    obtain ⟨t, rest, hta, htas, rfl⟩ := Expr.typesOf_cons ht
    simp only [Expr.SemAll] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := h
    exact ⟨fun v hv => Expr.type_sound hg hr a t hta v (hv ▸ hx),
      Expr.types_sound hg hr as rest htas xs hxs⟩
end

mutual
/-- 題名: 登録簿が整合し行がスキーマに合うとき、型検査に通った式には許される結果が少なくとも1つある

Progress: a well-typed expression has a permitted result. -/
theorem Expr.type_progress (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (e : Expr) (t : SqlType), e.typeOf env.reg s = some t → ∃ res, e.Sem env r res
  | .col i, t, ht => by
    obtain ⟨w, hw, -⟩ := hr i t ht
    exact ⟨.ok w, by simp only [Expr.Sem, hw]⟩
  | .lit _ w, _, _ => ⟨.ok w, by simp only [Expr.Sem]⟩
  | .call f sig args, t, ht => by
    obtain ⟨sp, hf, hts, -⟩ := Expr.typeOf_call ht
    obtain ⟨rs, hrs⟩ := Expr.types_progress hg hr args _ hts
    obtain ⟨res, hres⟩ := Registry.apply_total hg hf env.ctx
      (Expr.types_sound hg hr args _ hts rs hrs)
    exact ⟨res, by simp only [Expr.Sem]; exact ⟨rs, hrs, hres⟩⟩
theorem Expr.types_progress (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      ∃ rs, Expr.SemAll env r es rs
  | [], _, _ => ⟨[], by simp only [Expr.SemAll]⟩
  | a :: as, ts, ht => by
    obtain ⟨t, rest, hta, htas, rfl⟩ := Expr.typesOf_cons ht
    obtain ⟨x, hx⟩ := Expr.type_progress hg hr a t hta
    obtain ⟨xs, hxs⟩ := Expr.types_progress hg hr as rest htas
    exact ⟨x :: xs, by simp only [Expr.SemAll]; exact ⟨x, xs, hx, hxs, rfl⟩⟩
end

end

end Flowtract.GoogleSql
