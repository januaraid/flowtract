import Flowtract.GoogleSql.Tree.Script.Said.Checks
import Flowtract.GoogleSql.Tree.Script.Said.Fields
import Flowtract.GoogleSql.Tree.Script.LivesAt

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Answering — an assigned value has an outcome, a value or an error

* `Expr.answersB` — the test: an expression without a query inside and without a column, each of whose calls has a meaning for its number of arguments.
* `answersB_outcome` — such an expression has an outcome, whatever the variables hold.
* `ready_answers`, `tried_answers` — the debt `Owed.ready` of an assignment, and the check of a default value.

**What the test does not take**: an expression with a query inside, WITH in an expression, and a call of a function of the script.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)

/-- 意味: 文の中で `f` を、値でない引数 `parts` と、`n` 個の値で呼ぶと、必ず結果かエラーがあることの検査。`τ` は変数の型と、見える関数。計算できる。 -/
def callB (D : Decls) (τ : VarTypes) (f : Fn) (t : Ty) (parts : List Int) (n : Nat) : Bool :=
  match f.variable? with
  | some x => !"Flowtract:$variable:$inside:".toList.isPrefixOf f.name.toList && decide (τ x = some t) && n == 0
  | none => (definition τ.defs f).isNone && ((scalarCallee D f).isSome || (freshOf f.name).isSome || (calledFor f parts t.sql? n).isSome)

/-- 意味: IF と CASE の引数の数が合うことの検査。計算できる。 -/
def lazyB (f : Fn) (n : Nat) : Bool := (f.name != "GoogleSQL:if" || n == 3) && (f.name != "GoogleSQL:$case_no_value" || n % 2 == 1) && (f.name != "GoogleSQL:$case_with_value" || (n % 2 == 0 && 0 < n))

theorem lazyB_ok {f : Fn} {n : Nat} (h : lazyB f n = true) : lazyShape f n := by
  simp only [lazyB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨fun e => h.1.1.resolve_left (· e), fun e => h.1.2.resolve_left (· e), fun e => h.2.resolve_left (· e)⟩

mutual
/-- 意味: 式に、変数の値が何であっても結果かエラーがあることの検査。副問い合わせ、列、式の中の WITH、スクリプトの関数の呼び出しを含む式は、通さない。計算できる。 -/
def _root_.Flowtract.GoogleSql.Tree.Expr.answersB (D : Decls) (τ : VarTypes) : Expr → Bool
  | .lit _ l _ _ => l.value?.isSome
  | .call f t as => (if lazyNames.contains f.name then f.variable?.isNone && lazyB f as.length else callB D τ f t (as.filterMap partOf) (valueArgs as).length) && Exprs.answersB D τ (lazyNames.contains f.name) as
  | .makeStruct _ as => Exprs.answersB D τ true as
  | .cast t a s => (decide (a.type = t) || (castOf a.type t s).isSome) && a.answersB D τ
  | .getField _ a _ => a.answersB D τ
  | _ => false
/-- 意味: 式の並びのどれも、検査を通ること。`strict` が偽なら、日付の部分のように値でない定数は、問わない。 -/
def _root_.Flowtract.GoogleSql.Tree.Exprs.answersB (D : Decls) (τ : VarTypes) (strict : Bool) : List Expr → Bool
  | [] => true
  | a :: as => (!strict && (partOf a).isSome || a.answersB D τ) && Exprs.answersB D τ strict as
end

variable {D : Decls} {w : Core.World} {n : String} {u : Nat} {τ : VarTypes} {V : Values} {T : Tables} {Q : InSight} {O C : List ColId}

theorem callB_ok (hV : ∀ x t, τ x = some t → ∃ v, V x = some (t, v)) (hd : V.defs = τ.defs) {f : Fn} {t : Ty} {parts : List Int} {k : Nat} (h : callB D τ f t parts k = true) :
    (∀ g : Fn, f ≠ g.inside) ∧ ∀ vs : List Value, vs.length = k → ∃ r, (((meaning D w n).on u).reading V).scalar f parts t vs r := by
  unfold callB at h
  split at h
  · rename_i x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun g e => ?_, fun vs hl => ?_⟩
    · rw [e] at h1
      simp only [Fn.inside, String.toList_append] at h1
      exact absurd ((List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)).symm.trans h1) (by decide)
    · obtain ⟨v, hv⟩ := hV x t h2
      refine ⟨.ok v, ?_⟩
      simp only [Meaning.reading, Meaning.on, hx]
      exact .inl ⟨List.length_eq_zero_iff.1 (hl.trans h3), v, hv, rfl⟩
  · rename_i hx
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨plain_inside' hx, fun vs hl => ?_⟩
    simp only [Meaning.reading, Meaning.on, hx, hd, Option.isNone_iff_eq_none.1 h1, meaning]
    cases h3 : scalarCallee D f with
    | some c => exact ⟨_, Core.Site.top n, rfl, rfl⟩
    | none =>
      cases h4 : freshOf f.name with
      | some g => exact ⟨_, _, Core.FreshFn.value_allowed g none, rfl⟩
      | none =>
        simp only [h3, h4, Option.isSome_none, Bool.false_or] at h2
        obtain ⟨op, h5⟩ := Option.isSome_iff_exists.1 h2
        exact ⟨_, op, by rw [hl]; exact h5, rfl⟩
where
  plain_inside' {f : Fn} (h : f.variable? = none) (g : Fn) : f ≠ g.inside := fun e => by
    obtain ⟨_, h1⟩ := Fn.inside_variable g
    rw [← e, h] at h1; cases h1

mutual
theorem answersB_ok (hV : ∀ x t, τ x = some t → ∃ v, V x = some (t, v)) (hd : V.defs = τ.defs) : ∀ {a : Expr}, a.answersB D τ = true →
    a.Meets (.answered (((meaning D w n).on u).reading V) T) ∧ a.Fits (((meaning D w n).on u).reading V) Q O C
  | .lit .., h => ⟨trivial, h⟩
  | .call f t as, h => by
    simp only [Expr.answersB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hl : f.name ∈ lazyNames
    · rw [List.contains_iff_mem.2 hl] at h1 h2
      simp only [ite_true, Bool.and_eq_true] at h1
      obtain ⟨h3, h4⟩ := exprs_answersB hV hd (p := f.name ∈ lazyNames) (fun _ => rfl) h2
      exact ⟨⟨.inl hl, h3⟩, callB_ok.plain_inside' (Option.isNone_iff_eq_none.1 h1.1), fun _ => lazyB_ok h1.2, h4⟩
    · have e : lazyNames.contains f.name = false := by simpa using hl
      rw [e] at h1 h2
      obtain ⟨h5, h6⟩ := callB_ok (w := w) (n := n) (u := u) hV hd h1
      obtain ⟨h3, h4⟩ := exprs_answersB hV hd (p := f.name ∈ lazyNames) (fun h => absurd h hl) h2
      exact ⟨⟨.inr (.inr h6), h3⟩, h5, fun h => absurd h hl, h4⟩
  | .makeStruct _ as, h => exprs_answersB hV hd (strict := true) (fun _ => rfl) h
  | .cast t a s, h => by
    simp only [Expr.answersB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := answersB_ok hV hd (a := a) h.2
    refine ⟨⟨fun v => ?_, h1⟩, h2⟩
    show ∃ r, (meaning D w n).cast a.type t s v r
    simp only [meaning]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.1.resolve_left hn)
      exact ⟨_, f, hf, rfl⟩
  | .getField _ a _, h => answersB_ok hV hd (a := a) h
theorem exprs_answersB (hV : ∀ x t, τ x = some t → ∃ v, V x = some (t, v)) (hd : V.defs = τ.defs) {p : Prop} {strict : Bool} (hp : p → strict = true) : ∀ {as : List Expr}, Exprs.answersB D τ strict as = true →
    Exprs.Meets (.answered (((meaning D w n).on u).reading V) T) as ∧ Exprs.Fits (((meaning D w n).on u).reading V) p Q O C as
  | [], _ => ⟨trivial, trivial⟩
  | a :: as, h => by
    simp only [Exprs.answersB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h3, h4⟩ := exprs_answersB hV hd hp (as := as) h.2
    rcases h.1 with ⟨h1, h2⟩ | h1
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h2
      refine ⟨⟨?_, h3⟩, fun h5 => ?_, h4⟩
      · cases a <;> first | trivial | cases hi
      · rcases h5 with h5 | h5
        · exact absurd ((hp h5).symm.trans h1) (by decide)
        · rw [hi] at h5; cases h5
    · obtain ⟨h5, h6⟩ := answersB_ok hV hd (a := a) h1
      exact ⟨⟨h5, h3⟩, fun _ => h6, h4⟩
end

/-- 題名: 検査を通った式には、変数の値と、テーブルの内容が何であっても、結果かエラーがある

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前
* `u` — 時点
* `τ` — 変数の型と、見える関数
* `V` — 変数の値
* `T` — テーブルの内容
* `a` — 式 -/
theorem answersB_outcome (hV : ∀ x t, τ x = some t → ∃ v, V x = some (t, v)) (hd : V.defs = τ.defs) {a : Expr} (h : a.answersB D τ = true) : ∃ r, Expr.Ev (((meaning D w n).on u).reading V) (.mk T []) .empty .empty a r := by
  obtain ⟨h1, h2⟩ := answersB_ok (w := w) (n := n) (u := u) (T := T) (Q := .of T) (O := []) (C := []) hV hd h
  exact Expr.outcome (InSight.of_at T) (fun _ h => absurd h List.not_mem_nil) a h1 h2 _ fun _ h => absurd h List.not_mem_nil

/-! ## The debts -/

variable {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop}

/-- **The debt of an assignment is met.** The conclusion is what `Owed.Met` asks for `Owed.ready`, for the scenes `At` of the place.

題名: 変数に入れるどの式も検査を通るなら、その文の始まるどの状態でも、式には結果かエラーがある

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `wr` — 書く名前
* `Any` — 時刻ごとの、選べる意味。どれも、宣言 `D` の下での意味であること
* `At` — 場所で見えうるもの
* `τ` — 変数の型と、見える関数
* `ls` — 変数に入れる式 -/
theorem ready_answers {Any : Nat → Meaning → Prop} {At : Scene → Prop} {ls : List Lay} (hM : ∀ k M, Any k M → ∃ w n u, M = (meaning D w n).on u) (hτ : ∀ Γ, At Γ → ∀ x t, τ x = some t → ∃ l, (x, t, l) ∈ Γ.vars)
    (h : (ls.all fun y => y.whole.answersB D τ) = true) : ∀ Γ, At Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → Ready M (st.values τ) (st.tables (S M)) ls := fun Γ hg m st k M hl ha y hy => by
  obtain ⟨w, n, u, rfl⟩ := hM k M ha
  refine answersB_outcome (fun x t hx => ?_) rfl (List.all_eq_true.1 h y hy)
  obtain ⟨l, h1⟩ := hτ Γ hg x t hx
  rw [← hl.scope] at h1
  obtain ⟨v, h2, e⟩ := List.mem_map.1 h1
  cases e
  exact ⟨_, held_values hx (hl.vars v h2).2⟩

/-- 題名: 検査を通った既定の値の確かめには、いつも結果がある

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前
* `u` — 時点
* `V` — 変数の値と、見える関数。既定の値の式は、変数を読まない
* `T` — テーブルの内容
* `name` — 列の名前
* `e` — 既定の値の式 -/
theorem tried_answers {name : String} {e : Expr} (hq : e.type.sql?.isSome = true) (h : e.answersB D ⟨fun _ => none, V.defs⟩ = true) : Weighs (((meaning D w n).on u).reading V) T (tried name e) :=
  tried_weighs hq (answersB_ok (τ := ⟨fun _ => none, V.defs⟩) nofun rfl h)

end Flowtract.GoogleSql.Tree.Reference
