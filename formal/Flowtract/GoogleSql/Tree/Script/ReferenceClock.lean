import Flowtract.GoogleSql.Tree.Script.ReferenceTime

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceClock — no function that asks for the time is missing in the table

`AsksTime` rests on `nowKind?`, and that on `Op.asksNow`, whose last case says "no" to everything it does not name. This file shows that nothing is missed there: a function to which `nowKind?` gives nothing has the same
results at every time (`nowKind_complete`), so two worlds that differ in the clock only agree on every function but those of `AsksTime` (`meaning_agrees`).

**What this does not show.** The functions of which only some facts are known (`Core.Env.fns`) and the answers of contracts (`Core.World.ext`) are the same in both worlds here. That a function of BigQuery behind them does not depend
on the time is a fact about BigQuery, which `World.Agrees` takes as a premise.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType)

/-- 題名: 時刻を使うと表に書かれていない関数の値は、時刻によらない

変数:
* `op` — 関数
* `env` — 関数の値を決める環境
* `env'` — 時刻だけが違う、別の環境 -/
theorem Op.value_clock {env env' : Core.Env} (h : env.fns = env'.fns) {op : Op} (ho : op.asksNow = false) : op.value env = op.value env' := by
  funext vs
  cases op with
  | fn f => exact congrFun (Core.Fn.app_env (.inl ho) (.inr h)) vs
  | safe f => exact congrArg made (congrFun (Core.Fn.app_env (.inl ho) (.inr h)) vs)
  | atNow => cases ho
  | _ => unfold Op.value; split <;> first | rfl | (rename_i e; cases e)

theorem Op.asksNow_safe {s : Bool} {o op : Op} (h : o.withSafe s = some op) (ho : o.asksNow = false) : op.asksNow = false := by
  cases s <;> cases o <;> simp only [Op.withSafe, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ho

theorem Op.asksNow_at {t : Option SqlType} {n : Nat} {o op : Op} (h : o.at t n = some op) (ho : o.asksNow = false) : op.asksNow = false := by
  cases o with
  | byForm s l =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.any_eq_false.1 ho x (List.mem_of_find?_eq_some hx)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
    unfold CallForm.op
    rw [h1.1]
    cases s <;> exact h1.2
  | _ => cases h; exact ho

theorem opOf_asksNow {n : String} (hn : nowKind? n = none) {parts : List Int} {o : Op} (h : opOf n parts = some o) : o.asksNow = false := by
  unfold nowKind? at hn
  split at hn
  · cases hn
  · rename_i h0
    obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.1 h
    have h1 := List.any_eq_false.1 (Bool.eq_false_iff.2 h0) ((n, parts), o) (hl ▸ List.mem_append_right _ (List.mem_cons_self ..))
    simpa using h1

theorem typedOf_clock {f : Fn} {g : Core.Fn} (h : typedOf f = some g) : g.readsClock = false := by
  simp only [typedOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl) | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)

/-- 題名: 名前から、時刻を使うとされない関数の値は、時刻によらない

変数:
* `f` — 関数
* `parts` — 日付や時刻の部分の番号
* `t` — 結果の型
* `n` — 引数の数
* `op` — 関数の意味
* `env` — 関数の値を決める環境
* `env'` — 時刻だけが違う、別の環境 -/
theorem nowKind_complete {f : Fn} (hn : nowKind? f.name = none) {parts : List Int} {t : Option SqlType} {n : Nat} {op : Op} (h : calledFor f parts t n = some op) {env env' : Core.Env} (he : env.fns = env'.fns) :
    op.value env = op.value env' := by
  refine Op.value_clock he ?_
  unfold calledFor at h
  split at h
  · rename_i g hg
    cases h
    have := typedOf_clock hg
    unfold castOp
    split <;> exact this
  · obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o', h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    exact Op.asksNow_at h2 (Op.asksNow_safe h4 (opOf_asksNow hn h3))

theorem castOf_clock {a t : Ty} {s : Bool} {f : Core.Fn} (h : castOf a t s = some f) : f.readsClock = false := by
  have key : ∀ x ∈ casts, x.2.readsClock = false := List.all_eq_true.1 (by decide +kernel : (casts.all fun x => x.2.readsClock == false) = true) |> fun h x hx => beq_iff_eq.1 (h x hx)
  simp only [castOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, _, v, _, h⟩ := h
  unfold castFn at h
  rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
  · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
    · obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.1 h
      exact key _ (hl ▸ List.mem_append_right _ (List.mem_cons_self ..))
    · unfold nestedCast at h
      (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl) | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h

/-- No function of the table that asks for the time has the name of a variable. -/
theorem nowKind_variable {f : Fn} (h : (nowKind? f.name).isSome = true) : f.variable? = none := by
  have key : (ops.all fun x => !x.2.asksNow || !variablePrefix.toList.isPrefixOf x.1.1.toList) = true := by decide +kernel
  unfold nowKind? at h
  split at h
  · rename_i h0
    obtain ⟨x, hx, h1⟩ := List.any_eq_true.1 h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := List.all_eq_true.1 key x hx
    rw [h1.2, h1.1] at h2
    unfold Fn.variable?
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h2
    rw [h2]; rfl
  · cases h

theorem Op.Early.clock {env env' : Core.Env} {op : Op} : op.Early env = op.Early env' := by
  funext rs res
  cases op <;> first | rfl | (unfold Op.Early; split <;> first | rfl | (rename_i e _; cases e) | (rename_i e; cases e))

/-- **Two worlds that differ in the clock only agree on every function that does not ask for the time.**

題名: 時刻だけが違う 2 つの世界で、関数の意味が違うのは、時刻を使う関数だけである

変数:
* `D` — 宣言
* `w` — 世界
* `env` — 時刻だけが違う、別の環境
* `node` — ノード
* `ds` — スクリプトが定義した関数 -/
theorem meaning_agrees (D : Decls) (w : Core.World) {env : Core.Env} (h : w.env.fns = env.fns) (node : String) (ds : List (String × FunDef)) :
    (meaning D w node).Agrees (AsksTime ds) (meaning D { w with env := env } node) where
  own := asksTime_own ds
  scalar f ps t vs r hf hr := by
    simp only [meaning] at hr ⊢
    split at hr
    · exact hr
    · split at hr
      · exact hr
      · obtain ⟨op, h1, rfl⟩ := hr
        refine ⟨op, h1, congrFun (nowKind_complete (f := f) ?_ h1 h) vs⟩
        cases hk : nowKind? f.name with
        | none => rfl
        | some k => exact absurd (.self (.base ⟨nowKind_variable (by rw [hk]; rfl), .inl (by rw [hk]; rfl)⟩)) hf
  form := by simp only [meaning, Op.Early.clock (env := env) (env' := w.env)]
  cast := by
    funext a t s v res
    simp only [meaning]
    split
    · rfl
    · refine propext ⟨fun ⟨f, h1, h2⟩ => ⟨f, h1, h2.trans (congrFun (Op.value_clock h.symm ?_) _)⟩, fun ⟨f, h1, h2⟩ => ⟨f, h1, h2.trans (congrFun (Op.value_clock h ?_) _)⟩⟩ <;>
        (have := castOf_clock h1; unfold castOp; split <;> exact this)
  agg := by
    funext f t rows res
    have run : ∀ s sh (a : Core.AggFn), a.run { w with env := env } s sh rows = a.run w s sh rows := fun _ _ _ => Core.AggFn.run_same (w := w) (w' := { w with env := env }) rfl
    simp only [meaning, run]
  win := by
    funext f t rows res
    refine propext (exists_congr fun s => exists_congr fun sh => exists_congr fun fn => and_congr_right fun _ => and_congr_right ?_)
    rintro ⟨c, _, rfl⟩
    exact Iff.rfl
  pos := rfl
  tvf := rfl
  apart := rfl
  inside := rfl

end Flowtract.GoogleSql.Tree
