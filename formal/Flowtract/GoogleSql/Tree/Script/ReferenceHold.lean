import Flowtract.GoogleSql.Tree.Script.ReferenceAssign

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceHold — CASE with a value, and a default time zone that is written as a constant

* `Sim.hold` — `CASE x WHEN …`: the value is computed once, and the reader keeps it in a variable of its own. It is the same as a block that declares the variable (`hold_declares`), so the leaf of DECLARE covers it.
* `Sim.zone` — `SET @@time_zone = '…'`: nothing is read for it; what follows is read under the new zone (`Scene.zone`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

theorem coercion_self (t : Ty) : coercion t t = .same := by simp [coercion]

theorem literalCoercion_self (a : String) : literalCoercion a a = none := by
  have h : ∀ x ∈ literalCoercions, x.1 ≠ x.2 := by decide +kernel
  have h1 : (a, a) ∉ literalCoercions := fun h2 => h _ h2 rfl
  have h2 : (a, a) ≠ ("FLOAT64", "BIGNUMERIC") := fun e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact absurd (e1.symm.trans e2) (by decide +kernel)
  simp only [literalCoercion, h1, h2, ↓reduceIte]

/-- 題名: 式の値を、その式の型の変数に入れるときは、変換しない

変数:
* `e` — 式 -/
theorem coercion_own (e : Expr) : e.coercion e.type = .same := by
  unfold Expr.coercion
  split
  · rfl
  · rename_i a b h1 h2
    rw [h1] at h2; cases h2
    rw [literalCoercion_self]; rw [h1]; exact coercion_self _
  · rename_i a b h1 h2
    rw [h1] at h2; cases h2
    simp only [literalCoercion_self, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [h1]; exact coercion_self _
  · exact coercion_self _

variable {W : World} {α σ : Type} {L L' : Memory → σ → Prop} {X : Walk α σ}

/-- 題名: CASE の値を持つ変数がほかの変数の名前でなければ、CASE の値を計算してから中を行うことは、その変数を宣言してから中を行うブロックでもできる

変数:
* `W` — スクリプトの周り
* `n` — 値を持つ変数
* `e` — CASE の値
* `p` — 中の文
* `k` — 追う深さ
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem hold_declares {n : String} {e : Expr} {p : Code} {k : Nat} {m : Memory} {o : Outcome} (hn : m.var? n = none) (h : (Code.hold n e p).Run W k m o) :
    (Code.block (.seq (.declare [n] none .keep (some e)) p)).Run W k m o := by
  obtain ⟨below, hr⟩ := run_step W k
  rw [hr] at h ⊢
  -- the declaration
  have decl : ∀ x, (Code.declare [n] none .keep (some e)).Step W below m x ↔ ∃ ms j, ms.length = 1 ∧ W.Passing m ms j ∧ answered (W.Declared [n] ms none .keep (some e)) (fun r o => match r with
        | .ok vs => o = .on (j.declare e.type .keep ([n].zip vs))
        | .error _ => o = .failed j) x := fun x => by
    simp only [Code.Step, IsLimit, Bool.true_eq_false, ↓reduceIte, List.any_cons, hn, Option.isSome_none, List.any_nil, Bool.or_false, Bool.false_eq_true, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, not_true_eq_false, or_self]
    exact Iff.rfl
  have given : ∀ {j M r}, W.At j M → W.Given M j e.type .keep e r → W.Declared [n] [j] none .keep (some e) (r.map (·.map fun v => [v])) := fun {j M r} hM h1 => by
    refine ⟨[r], ⟨⟨M, hM, h1⟩, trivial⟩, ?_⟩
    match r with
    | none => exact .inr (.inr ⟨List.mem_cons_self, rfl⟩)
    | some (.ok v) => exact .inl ⟨[v], rfl, rfl⟩
    | some (.error x) => exact .inr (.inl ⟨x, List.mem_cons_self, rfl⟩)
  -- a value is computed, and kept as it is or as a table would keep it
  have kept : ∀ {j M v y}, told (W.Eval M j e) (some (.ok v)) → Stored e.type v y → W.Given M j e.type .keep e (some y) := fun {j M v y} h1 h2 =>
    ⟨some (.ok v), h1, some (.ok v), by rw [coercion_own]; rfl, y, by simp only [Kept, fitted, Core.strict1]; cases v <;> exact h2, rfl⟩
  obtain ⟨j, M, hj, hM, ⟨r, h1, h2⟩ | ⟨h1, rfl⟩⟩ := h
  all_goals have len : j.vars = m.vars := by obtain ⟨_, _, _, _, _, rfl⟩ := hj; rfl
  · match r, h1, h2 with
    | .ok v, h1, .inl ⟨w, h5, x, h3, h4⟩ =>
      subst h4
      exact ⟨x, .inl ⟨_, (decl _).2 ⟨[j], j, rfl, ⟨hj, rfl⟩, .inl ⟨_, given hM (kept h1 h5), rfl⟩⟩, h3⟩, by rw [len]⟩
    | .ok v, h1, .inr ⟨x, h5, h3⟩ =>
      subst h3
      exact ⟨.failed j, .inr ⟨(decl _).2 ⟨[j], j, rfl, ⟨hj, rfl⟩, .inl ⟨_, given hM (kept h1 h5), rfl⟩⟩, trivial⟩, by show Outcome.failed j = .failed { j with vars := j.vars.drop _ }; simp [← len]⟩
    | .error x, h1, h2 =>
      subst h2
      exact ⟨.failed j, .inr ⟨(decl _).2 ⟨[j], j, rfl, ⟨hj, rfl⟩, .inl ⟨_, given hM (r := some (.error x)) ⟨_, h1, rfl⟩, rfl⟩⟩, trivial⟩, by show Outcome.failed j = .failed { j with vars := j.vars.drop _ }; simp [← len]⟩
  · exact ⟨.unknown, .inr ⟨(decl _).2 ⟨[j], j, rfl, ⟨hj, rfl⟩, .inr ⟨given hM (r := none) ⟨_, h1, rfl⟩, rfl⟩⟩, trivial⟩, rfl⟩

/-- 題名: CASE の値を持つ変数を宣言してから中を行うブロックのすることを許すものは、CASE のすることを許す

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `n` — 値を持つ変数
* `e` — CASE の値
* `p` — 中の文
* `f` — 読んだもの -/
theorem Sim.hold {n : String} {e : Expr} {p : Code} {f : Flow α} (hn : ∀ m s, L m s → m.var? n = none) (h : Sim W L L' X (.block (.seq (.declare [n] none .keep (some e)) p)) f) :
    Sim W L L' X (.hold n e p) f := fun k m s hm =>
  ⟨fun t ht => (h k m s hm).1 t (hold_declares (hn m s hm) ht), fun o ho => (h k m s hm).2 o (hold_declares (hn m s hm) ho)⟩

/-- 題名: 値がいつも同じ時間帯の名前である `SET @@time_zone` では、何も読まず、後の文を新しい時間帯の下で読めばよい

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた式
* `z` — 時間帯 -/
theorem Sim.zone {e : Expr} {z : Value} (he : ∀ N m r, W.Eval N m e r → r = .ok z) (hz : W.isZone z) (hl : ∀ m s, L m s → L' { m with zone := z } s) (ha : ∀ m m' s, L m s → W.Ages m m' → L m' s) :
    Sim W L L' X (.zone e) .done := by
  intro n m s hm
  have key : ∀ o, (Code.zone e).Run W n m o → o = .unknown ∨ ∃ k, W.Ages m k ∧ o = .on { k with zone := z } := fun o ho => by
    obtain ⟨below, hr⟩ := run_step W n
    rw [hr] at ho
    obtain ⟨k, M, hk, _, ⟨r, h1, h2⟩ | ⟨_, h2⟩⟩ := ho
    · cases he _ _ _ h1
      exact .inr ⟨k, hk, (h2.resolve_right fun h => h.1 hz).2⟩
    · exact .inl h2
  refine ⟨fun t ht => ?_, fun o ho h => ?_⟩
  · rcases key _ ht with e | ⟨k, hk, e⟩ <;> cases e
    exact .inl ⟨s, rfl, hl _ s (ha m k s hm hk)⟩
  · rcases key _ ho with rfl | ⟨k, _, rfl⟩ <;> exact h.elim

end Flowtract.GoogleSql.Tree.Reference
