import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Recur — rules for proofs about WITH RECURSIVE

An author never unfolds the iterations. A requirement about a recursive query is proved with

* `Rel.recur_all` — a property of the rows of the base that one iteration keeps holds for every row of the result;
* `Rel.recur_mem` — how a row got into the result: it is a row of the base, or one iteration computed it from rows of the result;
* `Rel.recur_base`, `Rel.recur_step` — nothing is missing: the rows of the base, and what an iteration computes, are in the result;
* `Rel.recur_ends` — the recursion ends in time and without error, by a measure that grows with every iteration.

They speak about `(Rel.recur d b st).den`; for `Holds` use them through `goodRun_iff` like the lemmas of the other operators.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {d : Bool} {b st : Rel} {ch : Choice} {s : Site} {out : Cells}

theorem Rel.den_recur : (Rel.recur d b st).den w db ch s out = Den.recur d (b.den w db (ch.kid 0) (s.at 0) out) (st.roundOf w db ch s out) := by
  rw [Rel.den]

/-- 題名: 再帰の結果のどの行にも、基底の行が持ち、1 回の繰り返しで保たれる性質がある

**Induction over a recursion**, for one property of single rows.

**基底の問い合わせのどの行も性質 `P` を持ち、`P` を持つ行だけの作業テーブルから計算した行もまた `P` を持つなら、再帰の結果の
どの行も `P` を持つ。** 繰り返しの回数にはよらない。 -/
theorem Rel.recur_all {P : Row → Prop} (hb : ∀ r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows, P r)
    (hs : ∀ (i : Nat) (t : Table), (∀ r ∈ t, P r) →
      ∀ r ∈ (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).rows, P r) :
    ∀ r ∈ ((Rel.recur d b st).den w db ch s out).rows, P r := by
  unfold Rel.den
  exact Den.recur_rows_inv hb fun i t ht _ => hs i t ht

/-- A property of the state as a whole: of the iteration, the rows found so far and the new ones. -/
theorem Rel.Turns.inv {P : Nat → List Row → List Row → Prop} {j : Nat} {seen new : List Row} (h : Rel.Turns w db d b st ch s out j seen new)
    (h0 : P 0 (Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) out).rows) (Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) out).rows))
    (hs : ∀ i seen new, P i seen new → new ≠ [] → (st.roundOf w db ch s out i new).ok = true →
      P (i + 1) (seen ++ Den.fresh d seen (st.roundOf w db ch s out i new).rows) (Den.fresh d seen (st.roundOf w db ch s out i new).rows)) :
    P j seen new := Den.Turns.inv h (fun _ => h0) hs

/-- 題名: 再帰の結果のどの行も、基底の行であるか、結果の行だけを読む 1 回の繰り返しが計算した行である

**How a row got into the result.** -/
theorem Rel.recur_mem (ho : ((Rel.recur d b st).den w db ch s out).ok = true) : ∀ r ∈ ((Rel.recur d b st).den w db ch s out).rows,
    r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows ∨ ∃ (i : Nat) (t : Table), (∀ r' ∈ t, r' ∈ ((Rel.recur d b st).den w db ch s out).rows) ∧
      r ∈ (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).rows := by
  rw [Rel.den_recur] at ho ⊢
  -- every new table consists of rows of the result
  have sub : ∀ {i seen new}, Den.Turns d (b.den w db (ch.kid 0) (s.at 0) out) (st.roundOf w db ch s out) i seen new →
      ∀ r' ∈ new, r' ∈ (Den.recur d (b.den w db (ch.kid 0) (s.at 0) out) (st.roundOf w db ch s out)).rows := by
    intro i seen new h
    -- by the last iteration before it: `Den.recur_rows_base`, `Den.recur_rows_step`
    exact Den.recur_sub ho h
  obtain ⟨j, hj⟩ := Den.recur_rows ho
  exact Den.Turns.origin hj (fun h => sub h)

/-- 題名: 基底の問い合わせのどの行も、再帰の結果にある -/
theorem Rel.recur_base (ho : ((Rel.recur d b st).den w db ch s out).ok = true) :
    ∀ r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows, r ∈ ((Rel.recur d b st).den w db ch s out).rows := by
  rw [Rel.den_recur] at ho ⊢
  exact Den.recur_rows_base ho

/-- 題名: 繰り返しが到達した新しい行から計算したどの行も、再帰の結果にある -/
theorem Rel.recur_step (ho : ((Rel.recur d b st).den w db ch s out).ok = true) {i : Nat} {seen new : List Row}
    (h : Rel.Turns w db d b st ch s out i seen new) (hn : new ≠ []) :
    ∀ r ∈ (st.den w (db.set workName new) (ch.kid (i + 1)) ((s.at 1).at i) out).rows, r ∈ ((Rel.recur d b st).den w db ch s out).rows := by
  rw [Rel.den_recur] at ho ⊢
  exact Den.recur_rows_step ho h hn

/-- 題名: どの行の段数も繰り返しの回数に等しく、段数に上限があるなら、再帰は繰り返しの上限に達しない

**A recursion that ends in time.** `L i r`: the row `r` may be new when iteration `i` starts. If the level of a row can be `n` at most,
no iteration after `n` starts with a new row.

**基底の行の段数が 0、`i` 段の行から計算した行の段数が `i + 1` で、段数が `n` を超えないなら、`n` 回目より後の繰り返しは、新しい行で
始まらない。** 例: 階層の深さが高々 `n` である木をたどる問い合わせ。 -/
theorem Rel.recur_level {L : Nat → Row → Prop} {n : Nat} (hb : ∀ r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows, L 0 r)
    (hs : ∀ (i : Nat) (t : Table), i ≤ n → (∀ r ∈ t, L i r) →
      ∀ r ∈ (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).rows, L (i + 1) r)
    (hend : ∀ i r, L i r → i ≤ n) {i : Nat} {seen new : List Row} (h : Rel.Turns w db d b st ch s out i seen new) (hn : new ≠ []) :
    i ≤ n ∧ ∀ r ∈ new, L i r := by
  have key : ∀ r ∈ new, L i r := by
    refine Rel.Turns.inv (P := fun i _ new => ∀ r ∈ new, L i r) h (fun r hr => hb r (Den.mem_fresh hr)) ?_
    intro i seen new hl hne _ r hr
    obtain ⟨r0, h0⟩ := List.exists_mem_of_ne_nil new hne
    exact hs i new (hend i r0 (hl r0 h0)) hl r (Den.mem_fresh hr)
  obtain ⟨r0, h0⟩ := List.exists_mem_of_ne_nil new hn
  exact ⟨hend i r0 (key r0 h0), key⟩

/-- 題名: 段数に上限があり、基底にもどの回の繰り返しにもエラーが無ければ、再帰にはエラーが起こりえない

**No possible error**, for a level that stays at least three iterations below the limit. -/
theorem Rel.recur_ends {L : Nat → Row → Prop} {n : Nat} (hlim : n + 2 < iterationLimit)
    (he : (b.den w db (ch.kid 0) (s.at 0) out).errs = []) (hb : ∀ r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows, L 0 r)
    (hs : ∀ (i : Nat) (t : Table), i ≤ n → (∀ r ∈ t, L i r) →
      (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).errs = [] ∧
        ∀ r ∈ (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).rows, L (i + 1) r)
    (hend : ∀ i r, L i r → i ≤ n) : ((Rel.recur d b st).den w db ch s out).errs = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e h => ?_
  unfold Rel.den at h
  rcases Den.recur_errs h with h | ⟨i, seen, new, ht, hn, h⟩
  · rw [he] at h; cases h
  · obtain ⟨hi, hl⟩ := Rel.recur_level hb (fun i t hi ht => (hs i t hi ht).2) hend ht hn
    rcases h with ⟨-, h⟩ | ⟨-, -, h⟩
    · rw [(hs i new hi hl).1] at h; cases h
    · omega

/-- 題名: 再帰に残る危険は、基底の危険と、到達するどの回の繰り返しの危険、および繰り返しの上限だけである

The risks of a recursion from a level: what an author proves for normal execution. -/
theorem Rel.recur_risks {D : Decls} {L : Nat → Row → Prop} {n : Nat} (hlim : n + 2 < iterationLimit)
    (hr : b.Risks D w db (ch.kid 0) (s.at 0) out) (hb : ∀ r ∈ (b.den w db (ch.kid 0) (s.at 0) out).rows, L 0 r)
    (hs : ∀ (i : Nat) (t : Table), i ≤ n → (∀ r ∈ t, L i r) →
      st.Risks D w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out ∧
        ∀ r ∈ (st.den w (db.set workName t) (ch.kid (i + 1)) ((s.at 1).at i) out).rows, L (i + 1) r)
    (hend : ∀ i r, L i r → i ≤ n) : (Rel.recur d b st).Risks D w db ch s out := by
  refine ⟨hr, fun i seen new ht hn => ?_⟩
  obtain ⟨hi, hl⟩ := Rel.recur_level hb (fun i t hi ht => (hs i t hi ht).2) hend ht hn
  exact ⟨by omega, (hs i new hi hl).1⟩

end Flowtract.GoogleSql.Core
