import Flowtract.GoogleSql.Tree.Script.ReferenceParts
import Flowtract.GoogleSql.Tree.Script.ReferenceWhole
import Flowtract.GoogleSql.Tree.Script.ReferenceSaid

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Settled — expressions that have a value or an error

What is read for a CALL or an EXECUTE IMMEDIATE computes one value after the other, where the written statement computes them all at once. So the forms ask of each of these expressions that it has a value or an
error in every state (`Hand`, `TextOf`, `Used`). `settledB` computes this for expressions without a query, from the functions they call: `ok` and `okc` say which calls and casts have an outcome for all arguments
(`Meaning.Settles`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: `M` で、`ok` に当たる関数の呼び出しと、`okc` に当たる CAST に、どの引数でも、値かエラーがあること。 -/
structure Meaning.Settles (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (M : Meaning) : Prop where
  call : ∀ f ps t (vs : List Value), ok f ps t vs.length = true → ∃ r, M.scalar f ps t vs r
  cast : ∀ a t s v, okc a t s = true → ∃ r, M.cast a t s v r

namespace Reference

variable {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool}

/-- 意味: 式が、値のある定数、変数 `vars` を読む式と、`ok` と `okc` に当たる関数と CAST だけからなること。スクリプトの関数の呼び出しは、当たらない。 -/
def settledB (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (vars : List (String × Ty)) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .lit _ l _ _ => l.value?.isSome
  | n + 1, .cast t a s => okc a.type t s && settledB ok okc vars n a
  | n + 1, .call f t as => match f.variable? with
    | some x => as.isEmpty && decide ((x, t) ∈ vars)
    | none => decide (f.name ∉ lazyNames) && !calledPrefix.toList.isPrefixOf f.name.toList && ok f (as.filterMap partOf) t (valueArgs as).length && (valueArgs as).all (settledB ok okc vars n)
  | _ + 1, _ => false

theorem like_reads (h : Like W S P wr Γ m s) {x : String} {t : Ty} (hx : (x, t) ∈ Γ.vars.map fun y => (y.1, y.2.1)) : ∃ y, m.var? x = some y ∧ y.type = t := by
  obtain ⟨⟨n, u, l⟩, hy, e⟩ := List.mem_map.1 hx
  cases e
  rw [← h.scope] at hy
  obtain ⟨y, hy', e⟩ := List.mem_map.1 hy
  cases e
  refine ⟨y, ?_, rfl⟩
  have hn : (m.vars.map (·.name)).Nodup := by
    have := h.names; rw [← h.scope, List.map_map] at this; exact this
  unfold Memory.var?
  cases hf : m.vars.find? (·.name = y.name) with
  | none => exact absurd (List.find?_eq_none.1 hf y hy') (by simp)
  | some z =>
    have h1 := List.find?_some hf
    exact congrArg some (nodup_inj (f := fun v : Var => v.name) hn (List.mem_of_find?_eq_some hf) hy' (by simpa using h1))

/-- 題名: `settledB` を通る式には、変数が対応するどの状態でも、値かエラーがある

変数:
* `ok`、`okc` — どの引数でも結果のある、関数と CAST
* `n` — 式の深さの上限
* `e` — 式
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態
* `M` — 関数の意味 -/
theorem settledB_ok {M : Meaning} (hM : M.Settles ok okc) (h : Like W S P wr Γ m s) : ∀ {n : Nat} {e : Expr}, settledB ok okc (Γ.vars.map fun y => (y.1, y.2.1)) n e = true → ∃ r, W.Eval M m e r
  | n + 1, .lit t l q i, he => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show l.value?.isSome = true from he)
    exact ⟨_, .lit hv⟩
  | n + 1, .cast t a q, he => by
    simp only [settledB, Bool.and_eq_true] at he
    obtain ⟨r, h1⟩ := settledB_ok hM h he.2
    cases r with
    | error e => exact ⟨_, .castErr h1⟩
    | ok v =>
      obtain ⟨r, h2⟩ := hM.cast a.type t q v he.1
      refine ⟨r, .cast h1 ?_⟩
      show (M.define m.funs).cast a.type t q v r
      rw [define_rest.1]
      exact h2
  | n + 1, .call f t as, he => by
    unfold settledB at he
    split at he
    · rename_i x hx
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨y, h1, rfl⟩ := like_reads h he
      refine ⟨.ok y.value, .call (fun hn => ?_) .nil ?_⟩
      · have key : ∀ n ∈ lazyNames, variablePrefix.toList.isPrefixOf n.toList = false := by decide +kernel
        unfold Fn.variable? at hx
        rw [key _ hn] at hx
        cases hx
      · simp only [Memory.meaning, Meaning.reading, hx]
        exact .inl ⟨trivial, y.value, by simp [Memory.values, h1], rfl⟩
    · rename_i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at he
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      refine call_shape h1 (fun vs hl => ?_) fun a ha => settledB_ok hM h (h4 a ha)
      obtain ⟨r, h5⟩ := hM.call f (as.filterMap partOf) t vs (hl ▸ h3)
      have hd : ∀ ds, definition ds f = none := fun ds => ite_eq_right fun h => by rw [h2] at h; exact absurd h.2.2 nofun
      refine ⟨r, ?_⟩
      simp only [Memory.meaning, Meaning.reading, hx, hd]
      exact (define_scalar ⟨hx, hd _⟩).2 h5

end Reference

end Flowtract.GoogleSql.Tree
