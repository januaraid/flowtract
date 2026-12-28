import Flowtract.GoogleSql.Tree.KeysMean
import Flowtract.GoogleSql.Tree.SimAgg

/-!
# Flowtract.GoogleSql.Tree.KeyedMean — GROUP BY of values that are equal without being the same

"Groupable data types" (data-types): of FLOAT64 "NULL values are grouped together", "-0 and 0 are the same value", NaN values are grouped together; INTERVAL values are compared by their length. So one group may hold
different values. `KeyGroups.Ev` says GROUP BY with this equality and without the text the reader writes: rows belong together exactly if their keys are equal in the sense of the documentation, and
what is shown of a key is its value in some row of the group. `keyedAggregate_all`: the scan the reader writes loses no result of it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Datum Each)

/-- 意味: キーの値の並び `a` と `b` が、同じ組に入ること。型の値の等しさが、同じ値であることと違う列（FLOAT64、INTERVAL と、それらを含む型）では、公式の文書の等しさ（`Datum.sameGroupOpt`）、
ほかの列では、同じ値であること。NULL どうしは同じ組に入る。 -/
def sameKey : List (Col × Expr) → List Value → List Value → Bool
  | [], [], [] => true
  | k :: ks, a :: as, b :: bs => (if k.1.inexact then Datum.sameGroupOpt a b else decide (a = b)) && sameKey ks as bs
  | _, _, _ => false

/-- 意味: 組 `rows` の行のキーの値から、列ごとに 1 つずつ取った値の並び。列が違えば、違う行の値でもよい。 -/
def ShownOf (shown : List Value) (rows : List (Asn × List Value)) : Prop := ∀ (j : Nat) v, shown[j]? = some v → ∃ r ∈ rows, r.2[j]? = some v

/-- 意味: キーの値が `k` と同じ組に入る行。 -/
def groupOf (keys : List (Col × Expr)) (rows : List (Asn × List Value)) (k : List Value) : List (Asn × List Value) := rows.filter fun r => sameKey keys r.2 k

/-- 意味: 行 `l` を、1 つ以上のキー `keys` の値の等しさでまとめた結果。組ごとに 1 行で、キーの列には、その組のどれかの行の値が、集約の列には、組の行についての値が入る。
キーの式か、どれかの組の集約が失敗すれば、全体が失敗しうる。 -/
inductive KeyGroups.Ev (M : Meaning) (x : Ctx) (o : Asn) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (l : List Asn) : Except Err (List Asn) → Prop where
  | rows {kv ks g} : ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) → (∀ k ∈ ks, k ∈ kv) → ks.Pairwise (fun a b => sameKey keys a b = false) →
      (∀ k ∈ kv, ∃ k' ∈ ks, sameKey keys k k' = true) →
      Each (fun k r => ∃ shown vs, shown.length = keys.length ∧ ShownOf shown (groupOf keys (l.zip kv) k) ∧ Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.ok vs) ∧
        r = (Asn.of (keys.map (·.1.id)) shown).with (.of (aggs.map (·.1.id)) vs)) ks g → KeyGroups.Ev M x o keys aggs l (.ok g)
  | keyErr {e} : ArgRows.Ev M x o (keys.map (·.2)) l (.error e) → KeyGroups.Ev M x o keys aggs l (.error e)
  | aggErr {kv k e} : ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) → k ∈ kv → Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.error e) →
      KeyGroups.Ev M x o keys aggs l (.error e)

/-! ## The text of a group and its equality -/

/-- The keys the reader groups by: the text for a column with equal values that differ, else the value. -/
def keyTexts : List (Col × Expr) → List Value → List Value
  | k :: ks, a :: as => (if k.1.inexact then a.groupText else a) :: keyTexts ks as
  | _, _ => []

theorem sameKey_iff : ∀ {ks : List (Col × Expr)} {a b : List Value}, a.length = ks.length → b.length = ks.length → (sameKey ks a b = true ↔ keyTexts ks a = keyTexts ks b)
  | [], [], [], _, _ => by simp [sameKey, keyTexts]
  | k :: ks, a :: as, b :: bs, h, h' => by
    rw [sameKey, keyTexts, keyTexts, Bool.and_eq_true, sameKey_iff (Nat.succ.inj h) (Nat.succ.inj h'), List.cons.injEq]
    refine and_congr_left fun _ => ?_
    split
    · exact Core.groupText_sameGroup.symm
    · exact decide_eq_true_iff

/-! ## The parts of the scan the reader writes -/

/-- The keys as written, from the number `n` on. -/
def writtenKeys (first : Nat) (n : Nat) (keys : List (Col × Expr)) : List (Col × Expr) :=
  (keys.zipIdx n).map fun k => if k.1.1.inexact then (keyCol (first + k.2) k.1.1, groupKey k.1.2) else k.1

/-- The columns with a value of the group. -/
def shownAggs (keys : List (Col × Expr)) : List (Col × Agg) :=
  (keys.filter (·.1.inexact)).map fun k => (k.1, .mk (addedFn "GoogleSQL:any_value") k.1.type [k.2] false "" none [] none)

/-- The shown values of these columns. -/
def shownIn (keys : List (Col × Expr)) (shown : List Value) : List Value := ((keys.zip shown).filter (·.1.1.inexact)).map (·.2)

theorem writtenKeys_cons {first n : Nat} {k : Col × Expr} {ks : List (Col × Expr)} :
    writtenKeys first n (k :: ks) = (if k.1.inexact then (keyCol (first + n) k.1, groupKey k.2) else k) :: writtenKeys first (n + 1) ks := by
  simp [writtenKeys, List.zipIdx_cons]

/-- 意味: 組にできない列のキーが、どれも列そのものであること。 -/
def PlainKeys (keys : List (Col × Expr)) : Prop := ∀ k ∈ keys, k.1.inexact = true → k.2.isCol = true

theorem writtenKeys_exact {first : Nat} : ∀ {keys : List (Col × Expr)} {n : Nat}, keys.filter (·.1.inexact) = [] → writtenKeys first n keys = keys
  | [], _, _ => rfl
  | k :: ks, n, h => by
    have hk : k.1.inexact = false := by simpa using List.filter_eq_nil_iff.1 h k (.head _)
    rw [writtenKeys_cons, writtenKeys_exact (List.filter_eq_nil_iff.2 fun a ha => List.filter_eq_nil_iff.1 h a (.tail _ ha)), hk]; rfl

theorem keyedAggregate_plain {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hc : PlainKeys keys) :
    ∃ first, (∀ c ∈ h.all, c.id < first) ∧ keyedAggregate h i keys aggs = .aggregate h i (writtenKeys first 0 keys) (shownAggs keys ++ aggs) := by
  have hm : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ n ∈ l, n ≤ l.foldl max a := fun l => by
    induction l with
    | nil => exact fun a => ⟨Nat.le_refl _, nofun⟩
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      refine ⟨by simp only [List.foldl_cons]; omega, fun n hn => ?_⟩
      rcases List.mem_cons.1 hn with rfl | hn
      · simp only [List.foldl_cons]; omega
      · exact h2 n hn
  refine ⟨maxId (h.all ++ i.head.all ++ keys.map (·.1) ++ aggs.map (·.1)) + 1, fun c hc => ?_, ?_⟩
  · refine Nat.lt_succ_of_le ((hm _ 0).2 _ (List.mem_map_of_mem ?_))
    simp [hc]
  unfold keyedAggregate
  dsimp only
  split
  · rename_i he
    have he := List.isEmpty_iff.1 he
    rw [writtenKeys_exact he]; unfold shownAggs; rw [he]; rfl
  · have ho : (keys.filter (·.1.inexact)).filter (fun k => !k.2.isCol) = [] := List.filter_eq_nil_iff.2 fun k hk => by
      simp [hc k (List.mem_filter.1 hk).1 (List.mem_filter.1 hk).2]
    rw [ho]
    simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1
    · unfold writtenKeys
      refine List.map_congr_left fun k hk => ?_
      split
      · rename_i hi
        rw [ite_eq_left (hc k.1 (by obtain ⟨a, b⟩ := k; exact (List.mem_zipIdx' hk).2 ▸ List.getElem_mem _) hi)]
      · rfl
    · unfold shownAggs
      congr 1
      refine List.map_congr_left fun k hk => ?_
      rw [ite_eq_left (hc k (List.mem_filter.1 hk).1 (List.mem_filter.1 hk).2)]

/-! ## Evaluation -/

variable {D : Decls} {w : Core.World} {node : String} {x : Ctx} {o : Asn}

/-- 意味: 読み取りの足す 2 つの関数が、外部の処理として宣言されていないこと。 -/
def Decls.KeysOwn (D : Decls) : Prop := ∀ n ∈ [groupKeyName, "GoogleSQL:any_value"], D.extern? n (addedFn n).sig = none

theorem groupKey_ev (hD : D.KeysOwn) {r : Asn} {e : Expr} {v : Value} (h : Expr.Ev (meaning D w node) x o r e (.ok v)) (he : e.isCol = true) :
    Expr.Ev (meaning D w node) x o r (groupKey e) (.ok v.groupText) := by
  have hp : valueArgs [e] = [e] := by unfold Expr.isCol at he; split at he <;> first | rfl | cases he
  have hq : [e].filterMap partOf = [] := by unfold Expr.isCol at he; split at he <;> first | rfl | cases he
  refine .call (vs := [v]) (by show groupKeyName ∉ lazyNames; decide +kernel) (by rw [hp]; exact .cons h .nil) ?_
  rw [hq]
  have hc : scalarCallee D (addedFn groupKeyName) = none := by
    unfold scalarCallee; rw [show D.extern? (addedFn groupKeyName).name (addedFn groupKeyName).sig = none from hD _ (.head _)]; rfl
  have hf : freshOf groupKeyName = none := by decide +kernel
  have ho : calledOp groupKeyName [] false (Ty.simple "STRING").sql? 1 = some (.fn (.lib (.other .groupKey))) := by decide +kernel
  simp only [meaning, hc, show freshOf (addedFn groupKeyName).name = none from hf]
  exact ⟨_, ho, rfl⟩

theorem writtenKeys_ok (hD : D.KeysOwn) {first : Nat} {r : Asn} : ∀ {keys : List (Col × Expr)} {n : Nat} {k : List Value}, PlainKeys keys →
    Exprs.Ev (meaning D w node) x o r (keys.map (·.2)) (.ok k) → Exprs.Ev (meaning D w node) x o r ((writtenKeys first n keys).map (·.2)) (.ok (keyTexts keys k))
  | [], _, _, _, .nil => .nil
  | k :: ks, n, _, hc, .cons h1 h2 => by
    rw [writtenKeys_cons]
    refine .cons ?_ (writtenKeys_ok hD (fun a ha => hc a (.tail _ ha)) h2)
    cases hi : k.1.inexact with
    | true => exact groupKey_ev hD h1 (hc k (.head _) hi)
    | false => exact h1

/-- A column has no error of its own. -/
theorem col_noErr {M : Meaning} {r : Asn} {e : Expr} {er : Err} (he : e.isCol = true) : ¬ Expr.Ev M x o r e (.error er) := fun h => by
  unfold Expr.isCol at he
  split at he
  · cases h
  · cases he

theorem writtenKeys_mem {first : Nat} : ∀ {keys : List (Col × Expr)} {n : Nat} {k : Col × Expr}, k ∈ keys → k.1.inexact = false → k ∈ writtenKeys first n keys
  | a :: ks, n, k, hk, hi => by
    rw [writtenKeys_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [hi]; exact .head _
    · exact .tail _ (writtenKeys_mem hk hi)

theorem argRows_map {M : Meaning} {as bs : List Expr} {f : List Value → List Value} (h : ∀ r k, Exprs.Ev M x o r as (.ok k) → Exprs.Ev M x o r bs (.ok (f k))) :
    ∀ {l : List Asn} {kv}, ArgRows.Ev M x o as l (.ok kv) → ArgRows.Ev M x o bs l (.ok (kv.map f))
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h _ _ h1) (argRows_map h h2)

theorem writtenKeys_err {M : Meaning} {first : Nat} {keys : List (Col × Expr)} (hc : PlainKeys keys) {l : List Asn} {e : Err} (h : ArgRows.Ev M x o (keys.map (·.2)) l (.error e)) :
    ArgRows.Ev M x o ((writtenKeys first 0 keys).map (·.2)) l (.error e) := by
  cases h with
  | err h1 h2 =>
    generalize ha : keys.map (·.2) = as at h2
    cases h2 with
    | err h3 h4 =>
      subst ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h3
      cases hi : k.1.inexact with
      | true => exact absurd h4 (col_noErr (hc k hk hi))
      | false => exact .err h1 (.err (List.mem_map.2 ⟨k, writtenKeys_mem hk hi, rfl⟩) h4)

theorem aggs_append {M : Meaning} {rows : List Asn} : ∀ {as bs : List (Col × Agg)} {u v : List Value}, Aggs.Ev M x o as rows (.ok u) → Aggs.Ev M x o bs rows (.ok v) →
    Aggs.Ev M x o (as ++ bs) rows (.ok (u ++ v))
  | [], _, _, _, .nil, h => h
  | _ :: _, _, _, _, .cons h1 h2, h => .cons h1 (aggs_append h2 h)

/-- The values shown for the columns with equal values that differ. -/
theorem shownAggs_ok (hD : D.KeysOwn) : ∀ {keys : List (Col × Expr)} {shown : List Value} {R : List (Asn × List Value)}, shown.length = keys.length →
    (∀ r ∈ R, Exprs.Ev (meaning D w node) x o r.1 (keys.map (·.2)) (.ok r.2)) → (∀ a ∈ R, ∀ b ∈ R, sameKey keys a.2 b.2 = true) → ShownOf shown R →
    Aggs.Ev (meaning D w node) x o (shownAggs keys) (R.map (·.1)) (.ok (shownIn keys shown))
  | [], [], _, _, _, _, _ => .nil
  | k :: ks, v :: vs, R, hl, hr, hs, hv => by
    let T : List (Asn × List Value) := R.map fun r => (r.1, r.2.tail)
    have split : ∀ r ∈ R, ∃ u us, r.2 = u :: us ∧ Expr.Ev (meaning D w node) x o r.1 k.2 (.ok u) ∧ Exprs.Ev (meaning D w node) x o r.1 (ks.map (·.2)) (.ok us) := fun r hm => by
      have := hr r hm
      generalize r.2 = q at this
      cases this with
      | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    have hT : (T.map (·.1)) = R.map (·.1) := by simp [T, List.map_map, Function.comp_def]
    have ih := shownAggs_ok hD (keys := ks) (shown := vs) (R := T) (Nat.succ.inj hl)
      (fun r hm => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm; obtain ⟨u, us, e, -, h⟩ := split q hq; dsimp only; rw [e]; exact h)
      (fun a ha b hb => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        obtain ⟨u, us, e, -, -⟩ := split p hp
        obtain ⟨u', us', e', -, -⟩ := split q hq
        have := hs p hp q hq
        rw [e, e', sameKey, Bool.and_eq_true] at this
        dsimp only
        rw [e, e']; exact this.2)
      (fun j z hz => by
        obtain ⟨r, hm, h⟩ := hv (j + 1) z (by simpa using hz)
        obtain ⟨u, us, e, -, -⟩ := split r hm
        exact ⟨_, List.mem_map.2 ⟨r, hm, rfl⟩, by rw [e] at h ⊢; simpa using h⟩)
    rw [hT] at ih
    cases hi : k.1.inexact with
    | false => 
      have e1 : shownAggs (k :: ks) = shownAggs ks := by simp [shownAggs, hi]
      have e2 : shownIn (k :: ks) (v :: vs) = shownIn ks vs := by simp [shownIn, hi]
      rw [e1, e2]; exact ih
    | true =>
      have e1 : shownAggs (k :: ks) = (k.1, .mk (addedFn "GoogleSQL:any_value") k.1.type [k.2] false "" none [] none) :: shownAggs ks := by simp [shownAggs, hi]
      have e2 : shownIn (k :: ks) (v :: vs) = v :: shownIn ks vs := by simp [shownIn, hi]
      rw [e1, e2]
      refine .cons ?_ ih
      have ht : k.1.type.sql?.isSome = true := by unfold Col.inexact at hi; split at hi <;> first | (rename_i e; rw [e]; rfl) | exact absurd hi (by simp)
      let us := R.map fun r => r.2.headD none
      have hu : ∃ q ∈ R, q.2.headD none = v := by
        obtain ⟨q, hq, h⟩ := hv 0 v rfl
        obtain ⟨u, us, e, -, -⟩ := split q hq
        rw [e] at h; exact ⟨q, hq, by rw [e]; simpa using h⟩
      obtain ⟨q, hq, eq⟩ := hu
      obtain ⟨used, h1, h2⟩ := (shown_of_group (w := w) (node := node) (hD "GoogleSQL:any_value" (.tail _ (.head _))) ht (us := us) (List.ne_nil_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩))
        (fun a ha b hb => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
          obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb
          obtain ⟨u, us, e, -, -⟩ := split p hp
          obtain ⟨u', us', e', -, -⟩ := split p' hp'
          have := hs p hp p' hp'
          rw [e, e', sameKey, Bool.and_eq_true, hi] at this
          rw [e, e']; exact this.1) (.ok v)).2 ⟨v, List.mem_map.2 ⟨q, hq, eq⟩, rfl⟩
      refine .mk (vs := us.map fun v => [v]) ?_ (.inl ⟨used, h1, h2⟩)
      clear h1 h2 hq hv ih hT hs
      have args : ∀ Q : List (Asn × List Value), (∀ r ∈ Q, r ∈ R) → ArgRows.Ev (meaning D w node) x o [k.2] (Q.map (·.1)) (.ok ((Q.map fun r => r.2.headD none).map fun v => [v])) := fun Q => by
        induction Q with
        | nil => exact fun _ => .nil
        | cons r Q ih =>
          intro hQ
          obtain ⟨u, us, e, h, -⟩ := split r (hQ r (.head _))
          refine .cons (.cons ?_ .nil) (ih fun a ha => hQ a (.tail _ ha))
          show Expr.Ev _ _ _ r.1 k.2 (.ok (r.2.headD none))
          rw [e]; exact h
      exact args R fun _ h => h

/-! ## The rows agree on the columns that are passed on -/

theorem keyed_out {i : ColId} : ∀ {ids : List ColId} {vs : List Value}, i ∉ ids → Asn.of ids vs i = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: ids, v :: vs, h => by
    rw [List.mem_cons, not_or] at h
    simp only [Asn.of, ite_eq_right h.1]; exact keyed_out h.2

private theorem of_append {i : ColId} : ∀ {a b : List ColId} {u v : List Value}, u.length = a.length → Asn.of (a ++ b) (u ++ v) i = (Asn.of a u i).or (Asn.of b v i)
  | [], _, [], _, _ => rfl
  | c :: a, b, z :: u, v, h => by
    simp only [List.cons_append, Asn.of]
    split
    · rfl
    · exact of_append (Nat.succ.inj h)

/-- The columns the reader writes hold the shown keys, on every column but its own. -/
theorem written_row {first : Nat} {i : ColId} (hi : i < first) : ∀ {keys : List (Col × Expr)} {n : Nat} {shown k : List Value}, (keys.map (·.1.id)).Nodup →
    shown.length = keys.length → sameKey keys shown k = true →
    (Asn.of ((shownAggs keys).map (·.1.id)) (shownIn keys shown) i).or (Asn.of ((writtenKeys first n keys).map (·.1.id)) (keyTexts keys k) i) = Asn.of (keys.map (·.1.id)) shown i
  | [], _, [], [], _, _, _ => rfl
  | c :: ks, n, v :: vs, [], _, _, h => by cases h
  | c :: ks, n, v :: vs, u :: us, hn, hl, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [sameKey, Bool.and_eq_true] at h
    have ih := written_row hi (n := n + 1) hn.2 (Nat.succ.inj hl) h.2
    rw [writtenKeys_cons, keyTexts, List.map_cons, List.map_cons]
    cases he : c.1.inexact with
    | true =>
      have e1 : (shownAggs (c :: ks)).map (·.1.id) = c.1.id :: (shownAggs ks).map (·.1.id) := by simp [shownAggs, he]
      have e2 : shownIn (c :: ks) (v :: vs) = v :: shownIn ks vs := by simp [shownIn, he]
      rw [e1, e2]
      have : ¬ i = first + n := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      simp only [↓reduceIte, Asn.of, keyCol, ite_eq_right this]
      split
      · rfl
      · exact ih
    | false =>
      have e1 : (shownAggs (c :: ks)).map (·.1.id) = (shownAggs ks).map (·.1.id) := by simp [shownAggs, he]
      have e2 : shownIn (c :: ks) (v :: vs) = shownIn ks vs := by simp [shownIn, he]
      rw [e1, e2]
      have hu : v = u := by simpa [he] using h.1
      simp only [Bool.false_eq_true, ↓reduceIte, Asn.of]
      split
      · rename_i e
        have : i ∉ (shownAggs ks).map (·.1.id) := fun hm => hn.1 (by
          rw [← e]
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
          exact List.mem_map.2 ⟨k, (List.mem_filter.1 hk).1, rfl⟩)
        rw [keyed_out this, hu]; rfl
      · exact ih

/-! ## The groups -/

theorem sameKey_at : ∀ {ks : List (Col × Expr)} {a b : List Value}, sameKey ks a b = true ↔ a.length = ks.length ∧ b.length = ks.length ∧
    ∀ (j : Nat) c u v, ks[j]? = some c → a[j]? = some u → b[j]? = some v → (if c.1.inexact then Datum.sameGroupOpt u v else decide (u = v)) = true
  | [], [], [] => by simp [sameKey]
  | [], _ :: _, _ => by simp [sameKey]
  | [], [], _ :: _ => by simp [sameKey]
  | _ :: _, [], _ => by simp [sameKey]
  | _ :: _, _ :: _, [] => by simp [sameKey]
  | k :: ks, a :: as, b :: bs => by
    rw [sameKey, Bool.and_eq_true, sameKey_at]
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1, h2, fun j c u v => ?_⟩
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq]; rintro rfl rfl rfl; exact h0
      | succ j => simpa using h3 j c u v
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3 0 k a b rfl rfl rfl, h1, h2, fun j c u v e1 e2 e3 => h3 (j + 1) c u v (by simpa using e1) (by simpa using e2) (by simpa using e3)⟩

theorem shown_same {keys : List (Col × Expr)} {rows : List (Asn × List Value)} {k shown : List Value} (hk : k.length = keys.length) (hl : shown.length = keys.length)
    (hs : ShownOf shown (groupOf keys rows k)) : sameKey keys shown k = true := by
  refine sameKey_at.2 ⟨hl, hk, fun j c u v e1 e2 e3 => ?_⟩
  obtain ⟨r, hr, e⟩ := hs j u e2
  exact (sameKey_at.1 (List.mem_filter.1 hr).2).2.2 j c u v e1 e e3

theorem group_texts {keys : List (Col × Expr)} {l : List Asn} {kv : List (List Value)} {k : List Value} (hkv : ∀ v ∈ kv, v.length = keys.length) (hk : k.length = keys.length) :
    ((l.zip (kv.map (keyTexts keys))).filter fun r => r.2 = keyTexts keys k).map (·.1) = (groupOf keys (l.zip kv) k).map (·.1) := by
  unfold groupOf
  rw [List.zip_map_right, List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun r hr => ?_
  show decide (keyTexts keys r.2 = keyTexts keys k) = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sameKey_iff (hkv _ (List.of_mem_zip hr).2) hk]

theorem argRows_lengths {M : Meaning} {as : List Expr} : ∀ {l : List Asn} {kv}, ArgRows.Ev M x o as l (.ok kv) → ∀ v ∈ kv, v.length = as.length
  | _, _, .nil => nofun
  | _, _, .cons h h' => List.forall_mem_cons.2 ⟨exprs_length h, argRows_lengths h'⟩

theorem argRows_at {M : Meaning} {as : List Expr} : ∀ {l : List Asn} {kv}, ArgRows.Ev M x o as l (.ok kv) → ∀ r ∈ l.zip kv, Exprs.Ev M x o r.1 as (.ok r.2)
  | _, _, .nil => nofun
  | _, _, .cons h h' => List.forall_mem_cons.2 ⟨h, argRows_at h'⟩

/-- One group: the row of the scan is, on the columns that are passed on, the row of the meaning. -/
theorem group_row (hD : D.KeysOwn) {first : Nat} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup) {l : List Asn}
    {kv : List (List Value)} (hv : ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.ok kv)) {k shown vs : List Value} (hk : k.length = keys.length)
    (hl : shown.length = keys.length) (hs : ShownOf shown (groupOf keys (l.zip kv) k)) (ha : Aggs.Ev (meaning D w node) x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.ok vs)) :
    Aggs.Ev (meaning D w node) x o (shownAggs keys ++ aggs) ((groupOf keys (l.zip kv) k).map (·.1)) (.ok (shownIn keys shown ++ vs)) ∧
      ∀ i, i < first → ((Asn.of ((writtenKeys first 0 keys).map (·.1.id)) (keyTexts keys k)).with (.of ((shownAggs keys ++ aggs).map (·.1.id)) (shownIn keys shown ++ vs))) i =
        ((Asn.of (keys.map (·.1.id)) shown).with (.of (aggs.map (·.1.id)) vs)) i := by
  have hsh := shownAggs_ok (w := w) (node := node) hD hl (fun r hr => argRows_at hv r (List.mem_filter.1 hr).1) (fun a ha b hb => by
      have := argRows_lengths hv
      rw [List.length_map] at this
      have la := this _ (List.of_mem_zip (List.mem_filter.1 ha).1).2
      have lb := this _ (List.of_mem_zip (List.mem_filter.1 hb).1).2
      exact (sameKey_iff la lb).2 (((sameKey_iff la hk).1 (List.mem_filter.1 ha).2).trans ((sameKey_iff lb hk).1 (List.mem_filter.1 hb).2).symm)) hs
  refine ⟨aggs_append hsh ha, fun i hi => ?_⟩
  rw [List.map_append, List.map_map, List.map_map, List.nodup_append] at hn
  obtain ⟨n1, -, n3⟩ := hn
  have row := written_row hi (n := 0) (shown := shown) (k := k) n1 hl (shown_same hk hl hs)
  have hlen : (shownIn keys shown).length = ((shownAggs keys).map (·.1.id)).length := by rw [aggs_length hsh, List.length_map]
  unfold Asn.with
  rw [List.map_append, of_append hlen]
  by_cases hm : i ∈ (shownAggs keys).map (·.1.id)
  · have : i ∉ aggs.map (·.1.id) := fun h => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact n3 _ (List.mem_map.2 ⟨c, (List.mem_filter.1 hc).1, rfl⟩) _ h rfl
    rw [keyed_out this, Option.or_none, Option.none_or]; exact row
  · rw [keyed_out hm, Option.none_or] at row ⊢; rw [row]

theorem groups_shown (hD : D.KeysOwn) {first : Nat} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup) {l : List Asn}
    {kv : List (List Value)} (hv : ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.ok kv)) : ∀ {ks : List (List Value)} {g : List Asn}, (∀ k ∈ ks, k ∈ kv) →
    Each (fun k r => ∃ shown vs, shown.length = keys.length ∧ ShownOf shown (groupOf keys (l.zip kv) k) ∧
      Aggs.Ev (meaning D w node) x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.ok vs) ∧ r = (Asn.of (keys.map (·.1.id)) shown).with (.of (aggs.map (·.1.id)) vs)) ks g →
    ∃ g', Groups.Ev (meaning D w node) x o ((writtenKeys first 0 keys).map (·.1.id)) (shownAggs keys ++ aggs) (l.zip (kv.map (keyTexts keys))) (ks.map (keyTexts keys)) (.ok g') ∧
      Each (fun r r' => ∀ i, i < first → r' i = r i) g g'
  | [], [], _, _ => ⟨[], .nil, trivial⟩
  | k :: ks, r :: g, hk, ⟨⟨shown, vs, h1, h2, h3, e⟩, h4⟩ => by
    obtain ⟨g', h5, h6⟩ := groups_shown hD hn hv (fun a ha => hk a (.tail _ ha)) h4
    have len := argRows_lengths hv
    rw [List.length_map] at len
    have hkl := len k (hk k (.head _))
    obtain ⟨h7, h8⟩ := group_row (first := first) hD hn hv hkl h1 h2 h3
    refine ⟨_, .cons (vs := shownIn keys shown ++ vs) ?_ h5, ⟨?_, h6⟩⟩
    · rw [group_texts len hkl]; exact h7
    · rw [e]; exact h8

private theorem exists_nodup : ∀ kv : List (List Value), ∃ ks : List (List Value), ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv
  | [] => ⟨[], .nil, fun _ => Iff.rfl⟩
  | v :: kv => by
    obtain ⟨ks, h, h'⟩ := exists_nodup kv
    by_cases hm : v ∈ kv
    · exact ⟨ks, h, fun k => by rw [h', List.mem_cons]; exact ⟨.inr, fun e => e.elim (fun e => e ▸ hm) id⟩⟩
    · exact ⟨v :: ks, List.nodup_cons.2 ⟨fun e => hm ((h' v).1 e), h⟩, fun k => by rw [List.mem_cons, List.mem_cons, h']⟩

/-- 題名: 組を表す文字列でまとめる書き方は、値の等しさでまとめた結果を、エラーも含めて、どれも許す

**The scan the reader writes for GROUP BY of FLOAT64, INTERVAL and what holds them loses no result of `KeyGroups.Ev`.** Which value of the group is shown is free, per column.

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `h` — 渡す列
* `i`、`l` — 入力と、その行
* `keys`、`aggs` — キーと、作成者の書いた集約
* `res` — 値の等しさでまとめた結果 -/
theorem keyedAggregate_all (hD : D.KeysOwn) {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hc : PlainKeys keys) (hk : keys ≠ [])
    (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup) {l : List Asn} (hi : Scan.Ev (meaning D w node) x o i (.ok l)) {res : Except Err (List Asn)}
    (hr : KeyGroups.Ev (meaning D w node) x o keys aggs l res) :
    match res with
    | .ok g => ∀ l', Delivered h g l' → Scan.Ev (meaning D w node) x o (keyedAggregate h i keys aggs) (.ok l')
    | .error e => Scan.Ev (meaning D w node) x o (keyedAggregate h i keys aggs) (.error e) := by
  obtain ⟨first, hf, e⟩ := keyedAggregate_plain (h := h) (i := i) (aggs := aggs) hc
  rw [e]
  have hw : writtenKeys first 0 keys ≠ [] := by
    cases keys with
    | nil => exact absurd rfl hk
    | cons k ks => rw [writtenKeys_cons]; exact List.cons_ne_nil _ _
  have texts {kv} (hv : ArgRows.Ev (meaning D w node) x o (keys.map (·.2)) l (.ok kv)) := argRows_map (fun r k => writtenKeys_ok (n := 0) (first := first) hD hc) hv
  cases hr with
  | keyErr h1 => exact .keyErr hi (writtenKeys_err hc h1)
  | @aggErr kv k e h1 h2 h3 =>
    have len := argRows_lengths h1
    rw [List.length_map] at len
    obtain ⟨ks, n1, n2⟩ := exists_nodup (kv.map (keyTexts keys))
    refine .aggErr hi (texts h1) (by rw [ite_eq_right hw]; exact ⟨n1, n2⟩) (.err ((n2 _).2 (List.mem_map.2 ⟨k, h2, rfl⟩)) ?_)
    rw [group_texts len (len k h2)]
    cases h3 with
    | err h4 h5 => exact .err (List.mem_append.2 (.inr h4)) h5
  | @rows kv ks g h1 h2 h3 h4 h5 =>
    have len := argRows_lengths h1
    rw [List.length_map] at len
    obtain ⟨g', h6, h7⟩ := groups_shown (first := first) hD hn h1 h2 h5
    intro l' hd
    refine .aggregate hi (texts h1) (ks := ks.map (keyTexts keys)) (by
      rw [ite_eq_right hw]
      refine ⟨List.pairwise_map.2 (h3.imp_of_mem fun ha hb hab e => ?_), fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · rw [(sameKey_iff (len _ (h2 _ ha)) (len _ (h2 _ hb))).2 e] at hab; cases hab
      · obtain ⟨k, hm, rfl⟩ := List.mem_map.1 ht; exact List.mem_map.2 ⟨k, h2 k hm, rfl⟩
      · obtain ⟨k, hm, rfl⟩ := List.mem_map.1 ht
        obtain ⟨k', hm', hs⟩ := h4 k hm
        exact List.mem_map.2 ⟨k', hm', ((sameKey_iff (len _ hm) (len _ (h2 _ hm'))).1 hs).symm⟩) h6 ?_
    have same : ∀ {a b : List Asn}, Each (fun r r' => ∀ i, i < first → r' i = r i) a b → b.map (Asn.only h.ids) = a.map (Asn.only h.ids) := fun {a} => by
      induction a with
      | nil => intro b hb; cases b <;> first | rfl | cases hb
      | cons r a ih =>
        intro b hb
        cases b with
        | nil => cases hb
        | cons r' b =>
          rw [List.map_cons, List.map_cons, ih hb.2]
          congr 1
          funext j
          unfold Asn.only
          split
          · rename_i hj
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
            exact hb.1 _ (hf c (List.mem_filter.1 hc).1)
          · rfl
    unfold Delivered at hd ⊢
    rw [same h7]; exact hd

theorem keyedAggregate_input {M : Meaning} {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} (hc : PlainKeys keys) {e : Err}
    (hi : Scan.Ev M x o i (.error e)) : Scan.Ev M x o (keyedAggregate h i keys aggs) (.error e) := by
  obtain ⟨first, -, eq⟩ := keyedAggregate_plain (h := h) (i := i) (aggs := aggs) hc
  rw [eq]; exact .input (List.mem_singleton.2 rfl) hi

end Flowtract.GoogleSql.Tree
