import Flowtract.GoogleSql.Typing
import Flowtract.GoogleSql.IR

/-!
# Flowtract.GoogleSql.Lowering — translation obligation and its proof

`LoweringSound` is the generic translation obligation: whenever lowering
succeeds, the *independently defined* source and target semantics permit exactly the
same outcomes for every input. `lowerQ_sound` proves it for the whole expression language,
for every registry and execution context — so also for every entry added to the registry
later, without a new proof. Beyond outcomes, lowering preserves

* the **error kinds** with which a query may fail (`lowerQ_fails`), and
* the **types**: the IR type checker computes the same type (`lowerE_typeOf`).

Lowering is partial: `none` means "unsupported" and must yield verdict UNSUPPORTED,
never an approximation. It rejects order-dependent queries and every call
without a usable registry entry for its resolved signature (unknown function, signature
not covered, semantics not `full`, aggregate in a scalar position, `SAFE.` call of an
entry without a `SAFE.` variant) — `lowerE_supported`.
-/

namespace Flowtract

/-- Generic translation obligation: source and target semantics agree on all inputs and
all outcomes whenever lowering succeeds.

意味: 変換の正しさの条件。変換に成功したものについては、どの入力に対しても、変換前の意味と変換後の意味で許される結果がちょうど同じであること。

例: SQL クエリを中間表現に変換したとき、どの入力データベースでも、SQL の意味で許される出力と中間表現の意味で許される出力が一致する。 -/
def LoweringSound {A B I S : Type} (lower : A → Option B)
    (source : A → Semantics I S) (target : B → Semantics I S) : Prop :=
  ∀ a b, lower a = some b → ∀ i o, source a i o ↔ target b i o

end Flowtract

namespace Flowtract.GoogleSql

open Flowtract.GoogleSql.IR

mutual
/-- 意味: SQL の式を中間表現の式に変換する。使用可能な定義がレジストリに無い関数呼び出しを含む式は変換せず、「変換できない」とする。

例: `amount + 1` は中間表現の式に変換される。未登録の関数を呼ぶ式は変換されない。 -/
def lowerE (g : Registry) : Expr → Option IExpr
  | .col i => some (.ref i)
  | .lit t v => some (.const t v)
  | .call f sig args =>
    match g.entry f sig, lowerL g args with
    | some _, some ies => some (.app f.id f.safe sig ies)
    | _, _ => none
def lowerL (g : Registry) : List Expr → Option (List IExpr)
  | [] => some []
  | e :: es =>
    match lowerE g e, lowerL g es with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

def lowerCore (g : Registry) (q : Query) : Option Plan :=
  match lowerE g q.filter, lowerL g q.select with
  | some p, some es => some ⟨q.source, p, es⟩
  | _, _ => none

/-- Fail-closed lowering: order-dependent queries (I-04) are unsupported.

意味: SQL クエリを中間表現の実行計画に変換する。順序に依存するクエリ（ORDER BY、LIMIT）と、変換できない式を含むクエリは変換せず、「変換できない」とする。

例: `SELECT amount + 1 FROM orders WHERE amount > 0` は実行計画に変換される。`LIMIT 10` を付けたものは変換されない。 -/
def lowerQ (g : Registry) (q : Query) : Option Plan :=
  if q.OrderFree then lowerCore g q else none

theorem lowerE_call {g : Registry} {f : FnRef} {sig : Signature} {args : List Expr} {ie : IExpr}
    (h : lowerE g (.call f sig args) = some ie) :
    ∃ sp ies, g.entry f sig = some sp ∧ lowerL g args = some ies ∧
      ie = .app f.id f.safe sig ies := by
  simp only [lowerE] at h
  split at h
  · rename_i hf hl
    exact ⟨_, _, hf, hl, (Option.some.inj h).symm⟩
  · cases h

theorem lowerL_cons {g : Registry} {e : Expr} {es : List Expr} {ies : List IExpr}
    (h : lowerL g (e :: es) = some ies) :
    ∃ x xs, lowerE g e = some x ∧ lowerL g es = some xs ∧ ies = x :: xs := by
  simp only [lowerL] at h
  split at h
  · rename_i he hes
    exact ⟨_, _, he, hes, (Option.some.inj h).symm⟩
  · cases h

theorem lowerCore_some {g : Registry} {q : Query} {p : Plan} (h : lowerCore g q = some p) :
    ∃ pred es, lowerE g q.filter = some pred ∧ lowerL g q.select = some es ∧
      p = ⟨q.source, pred, es⟩ := by
  simp only [lowerCore] at h
  split at h
  · rename_i hf hl
    exact ⟨_, _, hf, hl, (Option.some.inj h).symm⟩
  · cases h

section
variable {g : Registry} {env : Env} {r : Row}

mutual
/-- 題名: 実行計画の式に変換できた SQL の式は、どの行の上でも変換の前後で同じ結果を許す

An expression and its lowering have the same permitted results. -/
theorem lowerE_iff : ∀ (e : Expr) (ie : IExpr), lowerE g e = some ie →
    ∀ res, e.Sem env r res ↔ IEval env r ie res
  | .col i, ie, h, res => by
    cases h
    simp only [Expr.Sem]
    cases hv : r[i]? with
    | none =>
      constructor
      · rintro rfl; exact .refMissing hv
      · intro h; cases h with
        | ref h' => rw [hv] at h'; cases h'
        | refMissing _ => rfl
    | some v =>
      constructor
      · rintro rfl; exact .ref hv
      · intro h; cases h with
        | ref h' => rw [hv] at h'; cases h'; rfl
        | refMissing h' => rw [hv] at h'; cases h'
  | .lit _ v, ie, h, res => by
    cases h
    simp only [Expr.Sem]
    constructor
    · rintro rfl; exact .const
    · intro h; cases h; rfl
  | .call f sig args, ie, h, res => by
    obtain ⟨sp, ies, -, hl, rfl⟩ := lowerE_call h
    simp only [Expr.Sem]
    constructor
    · rintro ⟨rs, hrs, hap⟩
      exact .app ((lowerL_iff args ies hl rs).1 hrs) hap
    · intro h
      cases h with
      | app ha hap => exact ⟨_, (lowerL_iff args ies hl _).2 ha, hap⟩
theorem lowerL_iff : ∀ (es : List Expr) (ies : List IExpr), lowerL g es = some ies →
    ∀ rs, Expr.SemAll env r es rs ↔ IEvalAll env r ies rs
  | [], ies, h, rs => by
    cases h
    simp only [Expr.SemAll]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | e :: es, ies, h, rs => by
    obtain ⟨x, xs, he, hes, rfl⟩ := lowerL_cons h
    simp only [Expr.SemAll]
    constructor
    · rintro ⟨v, rest, hv, hrest, rfl⟩
      exact .cons ((lowerE_iff e x he _).1 hv) ((lowerL_iff es xs hes _).1 hrest)
    · intro h
      cases h with
      | cons hv hrest =>
        exact ⟨_, _, (lowerE_iff e x he _).2 hv, (lowerL_iff es xs hes _).2 hrest, rfl⟩
end

end

/-- Rows are treated alike. -/
theorem lowerCore_row {env : Env} {g : Registry} {q : Query} {p : Plan}
    (h : lowerCore g q = some p) (r : Row) :
    (∀ x, q.RowSem env r x ↔ RowOut env p r x) ∧ ∀ e, q.RowErr env r e ↔ RowFail env p r e := by
  obtain ⟨pred, es, hf, hl, rfl⟩ := lowerCore_some h
  have hE : ∀ res, q.filter.Sem env r res ↔ IEval env r pred res := lowerE_iff q.filter pred hf
  have hV : ∀ rs, Expr.SemAll env r q.select rs ↔ IEvalAll env r es rs := lowerL_iff q.select es hl
  constructor
  · intro x
    constructor
    · rintro ⟨v, hv, ⟨ht, out, hout, rfl⟩ | ⟨b, hb, hne, rfl⟩⟩
      · rcases v with _ | (b | i) <;> simp [Value.asBool] at ht
        subst ht
        exact .keep ((hE _).1 hv) ((hV _).1 hout)
      · rcases v with _ | (b' | i) <;> simp [Value.asBool] at hb
        · exact .dropNull ((hE _).1 hv)
        · subst hb
          cases b' with
          | true => exact absurd rfl hne
          | false => exact .dropFalse ((hE _).1 hv)
    · intro h
      cases h with
      | keep hp hout => exact ⟨_, (hE _).2 hp, Or.inl ⟨rfl, _, (hV _).2 hout, rfl⟩⟩
      | dropFalse hp => exact ⟨_, (hE _).2 hp, Or.inr ⟨some false, rfl, by simp, rfl⟩⟩
      | dropNull hp => exact ⟨_, (hE _).2 hp, Or.inr ⟨none, rfl, by simp, rfl⟩⟩
  · intro e
    constructor
    · rintro (he | ⟨v, hv, he⟩ | ⟨rs, hrs, he⟩)
      · exact .pred ((hE _).1 he)
      · exact .predNotBool ((hE _).1 hv) he
      · exact .proj ((hV _).1 hrs) he
    · intro h
      cases h with
      | pred he => exact Or.inl ((hE _).2 he)
      | predNotBool hv he => exact Or.inr (Or.inl ⟨_, (hE _).2 hv, he⟩)
      | proj hrs he => exact Or.inr (Or.inr ⟨_, (hV _).2 hrs, he⟩)

/-- 題名: 並び順の検査を除いた実行計画への変換に成功したクエリは、変換の前後で同じ種類のエラーで失敗し得る

Lowering preserves the error kinds with which a query may fail. -/
theorem lowerCore_fails (env : Env) {g : Registry} {q : Query} {p : Plan}
    (h : lowerCore g q = some p) (db : Database) (e : SqlError) :
    q.Fails env db e ↔ p.Fails env db e := by
  have hrow := fun r => (lowerCore_row (env := env) h r).2
  obtain ⟨pred, es, -, -, rfl⟩ := lowerCore_some h
  constructor
  · rintro (⟨hn, rfl⟩ | ⟨rows, hrows, r, hr, he⟩)
    · exact .noTable hn
    · exact .row hrows hr ((hrow r e).1 he)
  · intro hf
    cases hf with
    | noTable hn => exact Or.inl ⟨hn, rfl⟩
    | row hrows hr he => exact Or.inr ⟨_, hrows, _, hr, (hrow _ e).2 he⟩

theorem lowerCore_sound (env : Env) (g : Registry) :
    LoweringSound (lowerCore g) (srcCore env) (irSem env) := by
  intro q p h db o
  have hrow := fun r => (lowerCore_row (env := env) h r).1
  have hfail := lowerCore_fails env h db
  obtain ⟨pred, es, -, -, rfl⟩ := lowerCore_some h
  simp only [srcCore, irSem]
  constructor
  · rintro (⟨rows, xs, t, hrows, hp, ho, hperm⟩ | ⟨ho, e, he⟩)
    · exact Or.inl ⟨rows, xs, t, hrows, hp.imp (fun a b => (hrow a b).1), ho, hperm⟩
    · exact Or.inr ⟨ho, e, (hfail e).1 he⟩
  · rintro (⟨rows, xs, t, hrows, hp, ho, hperm⟩ | ⟨ho, e, he⟩)
    · exact Or.inl ⟨rows, xs, t, hrows, hp.imp (fun a b => (hrow a b).2), ho, hperm⟩
    · exact Or.inr ⟨ho, e, (hfail e).2 he⟩

/-- 題名: SQL のクエリを実行計画に変換できたなら、どの入力でも変換の前後で許される結果は同じ

**SQL から中間表現への変換は、意味を保存する。** どの関数レジストリと実行環境に
ついても、変換に成功したクエリは、どの入力に対しても、変換前（SQL の意味論）と変換後
（中間表現の意味論）で、許される結果がちょうど同じである（`LoweringSound`）。これは
仮定ではなく、証明している。

変数:
* `env` — 実行環境（意味を決めるときの関数レジストリと実行時の文脈）。例: 中核の関数を登録したレジストリと、ある現在時刻
* `g` — 変換のときに参照する関数レジストリ。例: 中核の関数だけを登録したレジストリ -/
theorem lowerQ_sound (env : Env) (g : Registry) :
    LoweringSound (lowerQ g) (srcSem env) (irSem env) := by
  intro q p h db o
  by_cases hq : q.OrderFree
  · simp only [lowerQ, hq, ↓reduceIte] at h
    simp only [srcSem, hq, ↓reduceIte]
    exact lowerCore_sound env g q p h db o
  · simp [lowerQ, hq] at h

/-- 題名: 実行計画に変換できたクエリが失敗し得るエラーの種類は、その実行計画が失敗し得るエラーの種類と同じ

The error kinds of a lowered query are those of its plan. -/
theorem lowerQ_fails (env : Env) {g : Registry} {q : Query} {p : Plan}
    (h : lowerQ g q = some p) (db : Database) (e : SqlError) :
    q.Fails env db e ↔ p.Fails env db e := by
  by_cases hq : q.OrderFree
  · simp only [lowerQ, hq, ↓reduceIte] at h
    exact lowerCore_fails env h db e
  · simp [lowerQ, hq] at h

/-- A query that lowers is order free. -/
theorem lowerQ_orderFree {g : Registry} {q : Query} {p : Plan} (h : lowerQ g q = some p) :
    q.OrderFree := by
  by_cases hq : q.OrderFree
  · exact hq
  · simp [lowerQ, hq] at h

mutual
/-- 題名: 実行計画に変換できた式の関数呼び出しは、どれも登録簿に使える定義を持つ

**対応していない呼び出しは変換されない。** 変換に成功した式に現れる関数呼び出しは、
すべて、レジストリに使用可能な定義を持つ。対応していないものを近似で置き換えること
はない。

変数:
* `g` — 関数レジストリ。例: 中核の関数だけを登録したレジストリ
* `e` — 変換前の SQL の式。例: `amount + 1`
* `ie` — 変換して得られた中間表現の式。例: 列の参照と定数 `1` への `+` の適用 -/
theorem lowerE_supported {g : Registry} : ∀ (e : Expr) (ie : IExpr), lowerE g e = some ie →
    e.supported g = true
  | .col _, _, _ => rfl
  | .lit _ _, _, _ => rfl
  | .call f sig args, ie, h => by
    obtain ⟨sp, ies, hf, hl, -⟩ := lowerE_call h
    simp only [Expr.supported, hf, Option.isSome_some, Bool.true_and]
    exact lowerL_supported args ies hl
theorem lowerL_supported {g : Registry} : ∀ (es : List Expr) (ies : List IExpr),
    lowerL g es = some ies → Expr.supportedList g es = true
  | [], _, _ => rfl
  | e :: es, ies, h => by
    obtain ⟨x, xs, he, hes, -⟩ := lowerL_cons h
    simp only [Expr.supportedList, Bool.and_eq_true]
    exact ⟨lowerE_supported e x he, lowerL_supported es xs hes⟩
end

mutual
/-- 題名: 対応範囲内と判定された式は、変換できる

Total on the supported fragment: an expression whose calls all have a usable entry
lowers. -/
theorem lowerE_of_supported {g : Registry} : ∀ e : Expr, e.supported g = true →
    (lowerE g e).isSome = true
  | .col _, _ => rfl
  | .lit _ _, _ => rfl
  | .call f sig args, h => by
    simp only [Expr.supported, Bool.and_eq_true] at h
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.1 h.1
    obtain ⟨ies, hies⟩ := Option.isSome_iff_exists.1 (lowerL_of_supported args h.2)
    simp [lowerE, hsp, hies]
theorem lowerL_of_supported {g : Registry} : ∀ es : List Expr,
    Expr.supportedList g es = true → (lowerL g es).isSome = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.supportedList, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (lowerE_of_supported e h.1)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (lowerL_of_supported es h.2)
    simp [lowerL, hx, hxs]
end

/-- 題名: クエリを変換できるのは、順序に依存する句が無く、すべての関数呼び出しに登録簿の定義があるとき、かつそのときに限る

**A query lowers exactly when it is in the supported fragment**: it has no
order-dependent clause and every call in it has a usable registry entry. The
classification is total: every query either lowers or fails one of the two conditions.

変数:
* `g` — 関数レジストリ。例: 中核の関数だけを登録したレジストリ
* `q` — SQL クエリ。例: `SELECT amount + 1 FROM orders WHERE amount > 0`
* `x` — クエリに現れる関数呼び出しの1つ（関数とシグネチャの組）。例: INT64 どうしの `+` -/
theorem lowerQ_isSome_iff (g : Registry) (q : Query) :
    (lowerQ g q).isSome = true ↔
      q.OrderFree ∧ ∀ x ∈ q.calls, (g.entry x.1 x.2).isSome = true := by
  have hsup : (∀ x ∈ q.calls, (g.entry x.1 x.2).isSome = true) ↔
      q.filter.supported g = true ∧ Expr.supportedList g q.select = true := by
    rw [Expr.supported_iff, Expr.supportedList_iff]
    simp only [Query.calls, List.mem_append]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  rw [hsup]
  unfold lowerQ
  by_cases hof : q.OrderFree
  · simp only [hof, ↓reduceIte, true_and]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
      unfold lowerCore at hp
      cases hf : lowerE g q.filter with
      | none => simp [hf] at hp
      | some pf =>
        cases hs : lowerL g q.select with
        | none => simp [hf, hs] at hp
        | some es => exact ⟨lowerE_supported _ _ hf, lowerL_supported _ _ hs⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨pf, hf⟩ := Option.isSome_iff_exists.1 (lowerE_of_supported _ h1)
      obtain ⟨es, hs⟩ := Option.isSome_iff_exists.1 (lowerL_of_supported _ h2)
      simp [lowerCore, hf, hs]
  · simp [hof]

mutual
/-- 題名: 実行計画に変換した式の型検査は、変換前の式と同じ型を計算する

**変換は型を保つ。** 変換後の式に対する型検査は、変換前の式と同じ型を計算する。

変数:
* `g` — 関数レジストリ。例: 中核の関数だけを登録したレジストリ
* `s` — 入力テーブルのスキーマ。例: （INT64、BOOL）
* `e` — 変換前の SQL の式。例: `amount + 1`
* `ie` — 変換して得られた中間表現の式。例: 列の参照と定数 `1` への `+` の適用 -/
theorem lowerE_typeOf {g : Registry} (s : Schema) : ∀ (e : Expr) (ie : IExpr),
    lowerE g e = some ie → ie.typeOf g s = e.typeOf g s
  | .col _, _, h => by cases h; rfl
  | .lit _ _, _, h => by cases h; rfl
  | .call f sig args, ie, h => by
    obtain ⟨sp, ies, -, hl, rfl⟩ := lowerE_call h
    simp only [IExpr.typeOf, Expr.typeOf, lowerL_typesOf s args ies hl]
    cases g.entry f sig <;> cases Expr.typesOf g s args <;> rfl
theorem lowerL_typesOf {g : Registry} (s : Schema) : ∀ (es : List Expr) (ies : List IExpr),
    lowerL g es = some ies → IExpr.typesOf g s ies = Expr.typesOf g s es
  | [], _, h => by cases h; rfl
  | e :: es, ies, h => by
    obtain ⟨x, xs, he, hes, rfl⟩ := lowerL_cons h
    simp only [IExpr.typesOf, Expr.typesOf, lowerE_typeOf s e x he, lowerL_typesOf s es xs hes]
    cases Expr.typeOf g s e <;> cases Expr.typesOf g s es <;> rfl
end

end Flowtract.GoogleSql
