import Flowtract.GoogleSql.Tree.Script.Aim

/-!
# Flowtract.GoogleSql.Tree.Script.Settle — the value a variable holds can be written to it again

A SET that is not run on a path of an IF is written so that it puts the value the variable has into the variable. That this changes nothing
needs `SettledValue`: writing the value again gives the same value and no error. It holds because every value of a variable was written before
(`Original.Step.settled`), and what was written stays as it is (`Core.Row.write_again`). So `guarded_shut` needs no premise about the value
(`guarded_stays`) in a state that the statements before it left. `Script.Joined` uses it for a whole script.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Datum)

/-- 意味: どの変数も値を持ち、その値は、変数のテーブルにもう一度書き込んでも変わらないこと。 -/
def State.Settled (τ : VarTypes) (st : State) : Prop := ∀ n t, τ n = some t → ∃ v, st.lookup n = some (some [[heldAs t v]]) ∧ SettledValue t v

theorem State.Settled.held {τ : VarTypes} {st : State} (h : st.Settled τ) : st.Held τ := fun n t hn => (h n t hn).imp fun _ h => h.1

theorem State.Settled.within {τ σ : VarTypes} {st : State} (h : st.Settled σ) (hs : τ.Within σ) : st.Settled τ := fun n t hn => h n t (hs n t hn)

/-- Before the first DECLARE there is no variable. -/
theorem State.Settled.empty {τ : VarTypes} {st : State} (h : ∀ n, τ n = none) : st.Settled τ := fun n t hn => by rw [h n] at hn; cases hn

/-- A row is written field by field. -/
theorem writeFields_cons {x : Value} {xs ys : List Value} {t : SqlType} {ts : List SqlType} (h : Datum.writeFields (x :: xs) (t :: ts) = some ys) :
    ∃ y zs, ys = y :: zs ∧ Datum.writeFields [x] [t] = some [y] ∧ Datum.writeFields xs ts = some zs := by
  cases x with
  | none =>
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, zs, rfl, by simp [Datum.writeFields], hz⟩
  | some d =>
    unfold Datum.writeFields at h
    split at h
    · rename_i d' zs h1 h2
      cases h
      exact ⟨_, zs, rfl, by simp [Datum.writeFields, h1], h2⟩
    · cases h

/-- Values that were written together can each be written again. -/
theorem written_settled : ∀ {ts : List Ty} {us : List Value}, us.length = ts.length → (∀ t ∈ ts, t.sql?.isSome = true) →
    Core.Row.write (List.zipWith heldAs ts us) (ts.filterMap fun t => (heldIn t).sql?) = some (List.zipWith heldAs ts us) →
    ∀ p ∈ ts.zip us, SettledValue p.1 p.2
  | [], _, _, _, _ => by simp
  | _ :: _, [], hl, _, _ => by simp at hl
  | t :: ts, v :: us, hl, ht, h => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql (ht t List.mem_cons_self))
    unfold Core.Row.write at h
    rw [List.zipWith_cons_cons, List.filterMap_cons_some (f := fun t => (heldIn t).sql?) hu] at h
    obtain ⟨y, zs, h1, h2, h3⟩ := writeFields_cons h
    cases h1
    intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro u' hu'
      rw [hu] at hu'; cases hu'
      exact h2
    · exact written_settled (by simpa using hl) (fun t h => ht t (List.mem_cons_of_mem _ h)) h3 p hp

/-- As `lookup_set`, with the place of the value. -/
theorem lookup_put : ∀ {ns : List String} {ts : List Ty} {us : List Value} {n : String} {t : Ty}, us.length = ts.length → (ns.zip ts).lookup n = some t →
    ∃ v, (t, v) ∈ ts.zip us ∧ (ns.zip ((List.zipWith heldAs ts us).map fun v => some [[v]])).lookup n = some (some [[heldAs t v]])
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | m :: ns, t' :: ts, u :: us, n, t, hl, h => by
    simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨u, List.mem_cons_self, rfl⟩
    · obtain ⟨v, h1, h2⟩ := lookup_put (by simpa using hl) h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩

/-- 意味: 値を入れる文なら、どの変数の型も、値の意味を定めた型であること。読めた文では、確かめてある（`Original.Reads.holds`）。 -/
def Original.Holds : Original → Prop
  | .set a => ∀ c ∈ a.cols, c.type.sql?.isSome = true
  | .other _ => True

theorem Original.Reads.holds {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) : w.Holds := by
  cases h with
  | set _ e hf => exact fun c hc => hf.types c (e ▸ hc)
  | _ => trivial

variable {M : Meaning} {τ τ' : VarTypes}

/-- 題名: 文が成功した後も、変数の値は、もう一度書き込んでも変わらない値である

変数に入る値は、どれも書き込んだ結果で、書き込んだ結果は、もう一度書き込んでも変わらない。ほかの文は変数の値を変えない。

変数:
* `M` — 関数の意味
* `τ` — 文が読める変数の型
* `τ'` — 文の後に見える変数の型
* `σ` — 文の前に値を持つ変数
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `st'` — 文の後の状態
* `w` — 文 -/
theorem Original.Step.settled {st st' : State} {σ : VarTypes} {E T w} (h : st.Settled σ) (hr : w.Holds)
    (he : Original.Step M τ E T st w (.ok st')) (hk : w.Leaves σ τ') : st'.Settled τ' := by
  intro n t ht
  have hk := hk n t ht
  cases he with
  | @set a vs ws h1 h2 =>
    have hlen : vs.length = (a.cols.map (·.type)).length := by
      cases h1 with
      | rows h3 h4 h5 =>
        obtain ⟨r, _, h7⟩ := Tree.Each.of_mem (each_mapM.1 h4) _ (h5.mem_iff.1 List.mem_cons_self)
        rw [vals_length h7]; simp [Assign.query]
    have hty : ∀ t ∈ a.cols.map (·.type), t.sql?.isSome = true := by
      intro u hu
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
      exact hr c hc
    obtain ⟨ss, hs⟩ : ∃ ss, (a.cols.map (·.type)).mapM Ty.sql? = some ss := by
      cases h : (a.cols.map (·.type)).mapM Ty.sql? with
      | some ss => exact ⟨ss, rfl⟩
      | none => obtain ⟨u, hu, h⟩ := mapM_none.1 h; have := hty u hu; rw [h] at this; cases this
    have ht : a.held.types = (a.cols.map (·.type)).filterMap fun t => (heldIn t).sql? := by
      unfold Assign.held Stmt.types; simp [List.filterMap_map, Function.comp_def, heldCol]
    rw [ht] at h2
    obtain ⟨us, h3, rfl⟩ := written_held hlen hs h2
    rw [lookup_app]
    rcases hk with hk | ⟨hk, h4⟩
    · obtain ⟨v, hm, hv⟩ := lookup_put h3 hk
      exact ⟨v, by rw [hv]; rfl, written_settled h3 hty (Core.Row.write_again h2) _ hm⟩
    · rw [lookup_miss hk]; exact h n t h4
  | @other c res he =>
    obtain ⟨h1, h2, h3⟩ := hk
    obtain ⟨v, hv, hs⟩ := h n t h3
    refine ⟨v, ?_, hs⟩
    cases he with
    | run _ _ => rw [lookup_app, lookup_miss h1]; exact hv
    | keep => exact hv
    | drop => simp only [Command.dropped, List.mem_singleton] at h2; rw [List.lookup_cons, beq_eq_false_iff_ne.2 h2]; exact hv

/-- 題名: 条件の変数が偽のとき、条件を付けて書いた SET は、どの変数の値も変えずに成功することを許す。前の値についての前提は要らない

変数:
* `M` — 関数の意味
* `τ` — 見える変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `g` — 条件の変数
* `n` — 値を入れる変数
* `w` — 条件を付けた文
* `w'` — 条件の無い文
* `t` — 変数の型 -/
theorem guarded_stays {E : String → Option Bool} {T : Tables} {st : State} {g n : String} {t : Ty} {w w' : Original} (h : w.unguarded g (some (n, t)) = some w')
    (hg : st.values τ g = some (boolTy, some (.bool false))) (hn : τ n = some t) (ht : t.sql?.isSome = true) (hs : st.Settled τ) :
    ∃ st', Original.Step M τ E T st w (.ok st') ∧ ∀ m, st'.lookup m = st.lookup m := by
  obtain ⟨v, h1, h2⟩ := hs n t hn
  refine ⟨_, guarded_shut h hg (held_values hn h1) ht h2, fun m => ?_⟩
  rw [List.lookup_cons]
  split
  · rename_i e; rw [beq_iff_eq.1 e, h1]
  · rfl

end Flowtract.GoogleSql.Tree
