import Flowtract.GoogleSql.Tree.KeyedMean
import Flowtract.GoogleSql.Tree.ArrayOnMean
import Flowtract.GoogleSql.Tree.Grouping

/-!
# Flowtract.GoogleSql.Tree.KeyedOnce — keys that are computed beforehand

Where a key of `GROUP BY` is an expression and equal values of a key may differ, the reader computes the keys on the rows of the input first (`keyInput`) and
groups what comes out (`keyedAggregate`). The rows are then others: they have more columns. `keyedOnce`: the groups are the same, because the reader
has checked (`keysApart`) that no expression reads a column that was added. `keyedAggregate_all` says so of the scan the reader makes, for all keys.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Each)

variable {M : Meaning} {x : Ctx} {o : Asn}

/-! ## An expression sees only the columns it reads -/

mutual
theorem inside_same {here : List ColId} : ∀ e : Expr, (∀ k ∈ e.around, k.2 = false → here.contains k.1.id = true) → e.inside here = e
  | .lit .., _ => rfl
  | .col c b, h => by
    have := h (c, b) (List.mem_singleton.2 rfl)
    cases b <;> simp_all [Expr.inside, outside]
  | .call f t as, h => by rw [Expr.inside, insides_same as h]
  | .cast t a s, h => by rw [Expr.inside, inside_same a h]
  | .makeStruct t as, h => by rw [Expr.inside, insides_same as h]
  | .getField t a i, h => by rw [Expr.inside, inside_same a h]
  | .withExpr t vs a b, h => by rw [Expr.inside, inside_same b h]
  | .subquery t k ps none s, h => by rw [Expr.inside, params_same ps h]
  | .subquery t k ps (some a) s, h => by
    rw [Expr.inside, params_same ps fun k hk => h k (List.mem_append_left _ hk), inside_same a fun k hk => h k (List.mem_append_right _ hk)]
theorem insides_same {here : List ColId} : ∀ as : List Expr, (∀ k ∈ Exprs.around as, k.2 = false → here.contains k.1.id = true) → Exprs.inside here as = as
  | [], _ => rfl
  | a :: as, h => by
    rw [Exprs.inside, inside_same a fun k hk => h k (List.mem_append_left _ hk), insides_same as fun k hk => h k (List.mem_append_right _ hk)]
theorem params_same {here : List ColId} : ∀ ps : List (Col × Bool), (∀ k ∈ ps, k.2 = false → here.contains k.1.id = true) →
    (ps.map fun c => (c.1, outside here c)) = ps
  | [], _ => rfl
  | (c, b) :: ps, h => by
    have := h (c, b) (.head _)
    rw [List.map_cons, params_same ps fun k hk => h k (.tail _ hk)]
    cases b <;> simp_all [outside]
end

/-- 題名: 式の結果は、式が読む列の値だけで決まる

変数:
* `r`、`r'` — 2 つの行
* `as` — 式の並び -/
theorem exprs_agree {r r' : Asn} {as : List Expr} (h : ∀ k ∈ Exprs.around as, k.2 = false → r k.1.id = r' k.1.id) : Each (Expr.To M x o r x o r') as as := by
  let here := ((Exprs.around as).filter fun k => !k.2).map (·.1.id)
  have hh : ∀ k ∈ Exprs.around as, k.2 = false → here.contains k.1.id = true := fun k hk hb =>
    List.contains_iff_mem.2 (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hk, by rw [hb]; rfl⟩, rfl⟩)
  have := (UnnestOn.insides_to (M := M) (x := x) (here := here) (o := o) (r := r) (o' := o) (r' := r') as fun k hk => by
    unfold UnnestOn.Moved outside
    cases hb : k.2 with
    | true => rfl
    | false => rw [hh k hk hb]; exact h k hk hb).1
  rwa [insides_same as hh] at this

theorem around_mem {a : Expr} {k : Col × Bool} : ∀ {as : List Expr}, a ∈ as → k ∈ a.around → k ∈ Exprs.around as
  | _ :: _, .head _, h => List.mem_append_left _ h
  | _ :: _, .tail _ hm, h => List.mem_append_right _ (around_mem hm h)

theorem around_of {k : Col × Bool} : ∀ {as : List Expr}, k ∈ Exprs.around as → ∃ a ∈ as, k ∈ a.around
  | a :: _, h => (List.mem_append.1 h).elim (fun h => ⟨a, .head _, h⟩) fun h => let ⟨b, h1, h2⟩ := around_of h; ⟨b, .tail _ h1, h2⟩

private theorem each_imp {α β : Type} {R S : α → β → Prop} (H : ∀ a b, R a b → S a b) : ∀ {l : List α} {m : List β}, Each R l m → Each S l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨H _ _ h.1, each_imp H h.2⟩

theorem argRows_agree {ι : Type} {f g : ι → Asn} {as : List Expr} {res} : ∀ {R : List ι}, (∀ p ∈ R, ∀ k ∈ Exprs.around as, k.2 = false → f p k.1.id = g p k.1.id) →
    ArgRows.Ev M x o as (R.map f) res → ArgRows.Ev M x o as (R.map g) res := fun {R} h hr => by
  cases res with
  | error e =>
    generalize hl : R.map f = l at hr
    cases hr with
    | err h1 h2 =>
      subst hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
      exact .err (List.mem_map_of_mem hp) (h2.to (exprs_agree (h p hp)))
  | ok vs =>
    induction R generalizing vs with
    | nil => rw [List.map_nil] at hr ⊢; cases hr with | nil => exact .nil
    | cons p R ih =>
      rw [List.map_cons] at hr ⊢
      cases hr with
      | cons h1 h2 => exact .cons (h1.to (exprs_agree (h p (.head _)))) (ih (fun q hq => h q (.tail _ hq)) _ h2)

theorem agg_agree {ι : Type} {f g : ι → Asn} {a : Agg} {res} {R : List ι} (h : ∀ p ∈ R, ∀ k ∈ Exprs.around a.args, k.2 = false → f p k.1.id = g p k.1.id)
    (hr : Agg.Ev M x o a (R.map f) res) : Agg.Ev M x o a (R.map g) res := by
  cases hr with
  | mk h1 h2 => exact .mk (argRows_agree h h1) h2
  | err h1 => exact .err (argRows_agree h h1)

theorem aggs_agree {ι : Type} {f g : ι → Asn} {R : List ι} : ∀ {as : List (Col × Agg)} {res}, (∀ a ∈ as, ∀ p ∈ R, ∀ k ∈ Exprs.around a.2.args, k.2 = false → f p k.1.id = g p k.1.id) →
    Aggs.Ev M x o as (R.map f) res → Aggs.Ev M x o as (R.map g) res
  | _, _, _, .nil => .nil
  | _, _, h, .cons h1 h2 => .cons (agg_agree (h _ (.head _)) h1) (aggs_agree (fun a ha => h a (.tail _ ha)) h2)
  | _, _, h, .err h1 h2 => .err h1 (agg_agree (h _ h1) h2)

/-! ## The columns that are added -/

/-- The keys that are computed. -/
def onceKeys (keys : List (Col × Expr)) : List (Col × Expr) := keys.filter fun k => !k.2.isCol

def onceVals (keys : List (Col × Expr)) (k : List Value) : List Value := ((keys.zip k).filter fun p => !p.1.2.isCol).map (·.2)

/-- The row with the columns that are added, and as the scan passes it on. -/
def withOnce (keys : List (Col × Expr)) (p : Asn × List Value) : Asn := p.1.with (.of ((onceKeys keys).map (·.1.id)) (onceVals keys p.2))
def onceRow (i : Scan) (keys : List (Col × Expr)) (p : Asn × List Value) : Asn := (withOnce keys p).only (keyInput i keys).head.ids

theorem keyed_in {c : ColId} : ∀ {ids : List ColId} {vs : List Value}, c ∈ ids → ids.length = vs.length → (Asn.of ids vs c).isSome = true
  | i :: ids, v :: vs, hm, hl => by
    simp only [Asn.of]
    split
    · rfl
    · rename_i hne; exact keyed_in ((List.mem_cons.1 hm).resolve_left hne) (Nat.succ.inj hl)

theorem onceVals_ok {r : Asn} : ∀ {keys : List (Col × Expr)} {k : List Value}, Exprs.Ev M x o r (keys.map (·.2)) (.ok k) →
    Exprs.Ev M x o r ((onceKeys keys).map (·.2)) (.ok (onceVals keys k))
  | [], _, .nil => .nil
  | c :: ks, _, .cons h1 h2 => by
    have ih := onceVals_ok h2
    cases hb : c.2.isCol
    · simpa [onceKeys, onceVals, hb] using Exprs.Ev.cons h1 ih
    · simpa [onceKeys, onceVals, hb] using ih

theorem computed_once {keys : List (Col × Expr)} : ∀ {l : List Asn} {kv}, ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) →
    Computed.Ev M x o (onceKeys keys) l (.ok ((l.zip kv).map (withOnce keys)))
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (onceVals_ok h1) (computed_once h2)

/-- The key as it is read from the row that has it. -/
theorem keyRead_ok {r g : Asn} : ∀ {keys : List (Col × Expr)} {k : List Value}, (keys.map (·.1.id)).Nodup → Exprs.Ev M x o r (keys.map (·.2)) (.ok k) →
    (∀ c ∈ keys, c.2.isCol = true → ∀ q ∈ c.2.around, q.2 = false → r q.1.id = g q.1.id) →
    (∀ c ∈ onceKeys keys, g c.1.id = Asn.of ((onceKeys keys).map (·.1.id)) (onceVals keys k) c.1.id) → Exprs.Ev M x o g ((keys.map keyRead).map (·.2)) (.ok k)
  | [], _, _, .nil, _, _ => .nil
  | c :: ks, _, hn, .cons (v := v) (vs := vs) h1 h2, hc, hg => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases hb : c.2.isCol with
    | true =>
      have e1 : onceKeys (c :: ks) = onceKeys ks := by simp [onceKeys, hb]
      have e2 : onceVals (c :: ks) (v :: vs) = onceVals ks vs := by simp [onceVals, hb]
      rw [e1, e2] at hg
      refine .cons ?_ (keyRead_ok hn.2 h2 (fun a ha => hc a (.tail _ ha)) hg)
      rw [keyRead, ite_eq_left hb]
      exact (exprs_agree (as := [c.2]) (by simpa [Exprs.around] using hc c (.head _) hb)).1.ev h1
    | false =>
      have e1 : onceKeys (c :: ks) = c :: onceKeys ks := by simp [onceKeys, hb]
      have e2 : onceVals (c :: ks) (v :: vs) = v :: onceVals ks vs := by simp [onceVals, hb]
      rw [e1, e2] at hg
      refine .cons ?_ (keyRead_ok hn.2 h2 (fun a ha => hc a (.tail _ ha)) fun a ha => ?_)
      · rw [keyRead, ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]
        exact .col (by rw [hg c (.head _)]; simp [Asn.of])
      · have : a.1.id ≠ c.1.id := fun e => hn.1 (e ▸ List.mem_map.2 ⟨a, (List.mem_filter.1 ha).1, rfl⟩)
        rw [hg a (.tail _ ha)]; simp [Asn.of, this]

theorem sameKey_read : ∀ {keys : List (Col × Expr)} {a b : List Value}, sameKey (keys.map keyRead) a b = sameKey keys a b
  | [], [], [] => rfl
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [sameKey]
  | c :: ks, a :: as, b :: bs => by
    rw [List.map_cons, sameKey, sameKey, sameKey_read]
    have : (keyRead c).1 = c.1 := by unfold keyRead; split <;> rfl
    rw [this]

theorem keyRead_ids (keys : List (Col × Expr)) : (keys.map keyRead).map (·.1) = keys.map (·.1) := by
  rw [List.map_map]; exact List.map_congr_left fun c _ => by simp only [Function.comp, keyRead]; split <;> rfl

theorem keyRead_plain (keys : List (Col × Expr)) : PlainKeys (keys.map keyRead) := fun k hk _ => by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hk
  unfold keyRead; split
  · assumption
  · rfl

theorem zip_onceRow {f : Asn × List Value → Asn} : ∀ {l : List Asn} {kv : List (List Value)}, l.length = kv.length → ((l.zip kv).map f).zip kv = (l.zip kv).map fun p => (f p, p.2)
  | [], [], _ => rfl
  | r :: l, k :: kv, h => by simp only [List.zip_cons_cons, List.map_cons, zip_onceRow (Nat.succ.inj h)]

/-! ## The same groups -/

variable {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)}

/-- What the check says of a column that is read. -/
theorem onceRow_read (ha : onceApart i.head keys aggs = true) {c : ColId} (hc : c ∈ readHere keys aggs) (p : Asn × List Value) : onceRow i keys p c = p.1 c := by
  unfold onceApart at ha
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 ha).2 c hc
  rw [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
  have hm : c ∈ (keyInput i keys).head.ids := by
    show c ∈ (List.filter _ (i.head.all ++ _)).map _
    rw [List.filter_append, List.map_append]; exact List.mem_append_left _ this.1
  unfold onceRow Asn.only withOnce Asn.with
  rw [ite_eq_left hm, show Asn.of ((onceKeys keys).map (·.1.id)) (onceVals keys p.2) c = none from keyed_out this.2]; rfl

theorem onceRow_key (ha : onceApart i.head keys aggs = true) {c : Col × Expr} (hc : c ∈ onceKeys keys) {p : Asn × List Value}
    (hp : (Asn.of ((onceKeys keys).map (·.1.id)) (onceVals keys p.2) c.1.id).isSome = true) :
    onceRow i keys p c.1.id = Asn.of ((onceKeys keys).map (·.1.id)) (onceVals keys p.2) c.1.id := by
  have hs := List.all_eq_true.1 (Bool.and_eq_true_iff.1 ha).1 c hc
  have hm : c.1.id ∈ (keyInput i keys).head.ids := by
    show _ ∈ (List.filter _ (i.head.all ++ _)).map _
    rw [List.filter_append, List.map_append]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem hc, hs⟩))
  unfold onceRow Asn.only withOnce Asn.with
  rw [ite_eq_left hm]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
  rw [hv]; rfl

/-- 題名: キーの式を先に計算しても、キーの値の等しさでまとめた結果は変わらない

**Every result of the grouping is one of the grouping on the rows on which the keys are computed**, or, if a key fails, an error of computing them.

変数:
* `i`、`l` — 入力と、その行
* `keys`、`aggs` — キーと集約
* `res` — まとめた結果 -/
theorem keyedOnce (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup) (ha : onceApart i.head keys aggs = true) {l : List Asn} (hi : Scan.Ev M x o i (.ok l))
    {res : Except Err (List Asn)} (hr : KeyGroups.Ev M x o keys aggs l res) :
    (∃ l', Scan.Ev M x o (keyInput i keys) (.ok l') ∧ KeyGroups.Ev M x o (keys.map keyRead) aggs l' res) ∨ ∃ e, res = .error e ∧ Scan.Ev M x o (keyInput i keys) (.error e) := by
  have hk : (keys.map (·.1.id)).Nodup := by
    rw [List.map_append, List.nodup_append, List.map_map] at hn; exact hn.1
  have readKey : ∀ c ∈ keys, ∀ q ∈ c.2.around, q.2 = false → q.1.id ∈ readHere keys aggs := fun c hc q hq hb => by
    refine List.mem_map.2 ⟨q, List.mem_filter.2 ⟨?_, by rw [hb]; rfl⟩, rfl⟩
    exact around_mem (List.mem_append_left _ (List.mem_map_of_mem hc)) hq
  have readAgg : ∀ a ∈ aggs, ∀ q ∈ Exprs.around a.2.args, q.2 = false → q.1.id ∈ readHere keys aggs := fun a hm q hq hb => by
    refine List.mem_map.2 ⟨q, List.mem_filter.2 ⟨?_, by rw [hb]; rfl⟩, rfl⟩
    obtain ⟨b, h1, h2⟩ := around_of hq
    exact around_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, hm, h1⟩)) h2
  have scan {kv} (h : ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv)) : Scan.Ev M x o (keyInput i keys) (.ok ((l.zip kv).map (onceRow i keys))) := by
    refine .project hi (computed_once h) ?_
    show List.Perm _ _
    rw [List.map_map]; exact List.Perm.refl _
  have rows : ∀ {l : List Asn} {kv}, ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) →
      l.length = kv.length ∧ ArgRows.Ev M x o ((keys.map keyRead).map (·.2)) ((l.zip kv).map (onceRow i keys)) (.ok kv) := fun {l kv} h => by
    induction l generalizing kv with
    | nil => cases h; exact ⟨rfl, .nil⟩
    | cons r l ih =>
      cases h with
      | @cons _ _ _ _ _ k ks h1 h2 =>
        obtain ⟨h3, h4⟩ := ih h2
        refine ⟨congrArg Nat.succ h3, .cons (keyRead_ok hk h1 (fun c hc _ q hq hb => (onceRow_read ha (readKey c hc q hq hb) (r, k)).symm) fun c hc => ?_) h4⟩
        refine onceRow_key ha hc (p := (r, k)) ?_
        exact keyed_in (List.mem_map_of_mem (f := (·.1.id)) hc) (by have := exprs_length (onceVals_ok h1); simpa using this.symm)
  have group {kv} (h : l.length = kv.length) (k : List Value) :
      groupOf (keys.map keyRead) (((l.zip kv).map (onceRow i keys)).zip kv) k = (groupOf keys (l.zip kv) k).map fun p => (onceRow i keys p, p.2) := by
    unfold groupOf
    rw [zip_onceRow h, List.filter_map]
    congr 1
    exact List.filter_congr fun p _ => by simp only [Function.comp, sameKey_read]
  have aggs' {kv k res} (h : l.length = kv.length) (he : Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) res) :
      Aggs.Ev M x o aggs ((groupOf (keys.map keyRead) (((l.zip kv).map (onceRow i keys)).zip kv) k).map (·.1)) res := by
    rw [group h, List.map_map]
    exact aggs_agree (g := onceRow i keys) (fun a hm p _ q hq hb => (onceRow_read ha (readAgg a hm q hq hb) p).symm) he
  cases hr with
  | keyErr h =>
    cases h with
    | err h1 h2 =>
      generalize hq : keys.map (·.2) = as at h2
      cases h2 with
      | err h3 h4 =>
        subst hq
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h3
        cases hb : c.2.isCol with
        | true => exact absurd h4 (col_noErr hb)
        | false => exact .inr ⟨_, rfl, .projectErr hi (.err h1 (.err (List.mem_map_of_mem (f := (·.2)) (List.mem_filter.2 ⟨hc, by rw [hb]; rfl⟩)) h4))⟩
  | aggErr h1 h2 h3 => exact .inl ⟨_, scan h1, .aggErr (rows h1).2 h2 (aggs' (rows h1).1 h3)⟩
  | rows h1 h2 h3 h4 h5 =>
    refine .inl ⟨_, scan h1, .rows (rows h1).2 h2 (h3.imp fun h => by rw [sameKey_read]; exact h) (fun k hk => by obtain ⟨k', h, e⟩ := h4 k hk; exact ⟨k', h, by rw [sameKey_read]; exact e⟩) ?_⟩
    refine each_imp (fun k r ⟨shown, vs, e1, e2, e3, e4⟩ => ⟨shown, vs, by rw [List.length_map]; exact e1, ?_, aggs' (rows h1).1 e3, ?_⟩) h5
    · rw [group (rows h1).1]
      intro j v hv
      obtain ⟨p, hp, e⟩ := e2 j v hv
      exact ⟨_, List.mem_map_of_mem hp, e⟩
    · have := congrArg (List.map Col.id) (keyRead_ids keys)
      rw [e4]; refine congrArg (fun q => (Asn.of q shown).with _) ?_
      simp only [List.map_map] at this ⊢; exact this.symm

/-! ## The scan the reader makes -/

theorem keysApart_nodup (h : keysApart i.head keys aggs = true) : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup :=
  distinct_nodup.1 (Bool.and_eq_true_iff.1 h).1

/-- The check of all keys holds of some of them. -/
theorem keysApart_filter (q : Col × Expr → Bool) (h : keysApart i.head keys aggs = true) : keysApart i.head (keys.filter q) aggs = true := by
  refine Bool.and_eq_true_iff.2 ⟨distinct_nodup.2 ((keysApart_nodup h).sublist (((List.filter_sublist.map _).append (List.Sublist.refl _)).map _)), ?_⟩
  have := (Bool.and_eq_true_iff.1 h).2
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true] at this ⊢
  rcases this with (h | h) | h
  · exact .inl (.inl fun k hk => h k (List.mem_filter.1 hk).1)
  · exact .inl (.inr fun k hk => h k (List.mem_filter.1 hk).1)
  · refine .inr (Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun k hk => ?_, List.all_eq_true.2 fun c hc => ?_⟩)
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
      exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 k (List.mem_filter.2 ⟨(List.mem_filter.1 h1).1, h2⟩)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hk
      obtain ⟨b, h3, h4⟩ := around_of h1
      have hm : k.1.id ∈ readHere keys aggs := List.mem_map.2 ⟨k, List.mem_filter.2 ⟨around_mem (a := b) (by
        rcases List.mem_append.1 h3 with h | h
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.1 hc).1)
        · exact List.mem_append_right _ h) h4, h2⟩, rfl⟩
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ hm
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at this ⊢
      refine ⟨this.1, fun hc => this.2 ?_⟩
      obtain ⟨c, hc, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
      exact List.contains_iff_mem.2 <| List.mem_map.2 ⟨c, List.mem_filter.2 ⟨(List.mem_filter.1 h1).1, h2⟩, e⟩

variable {D : Decls} {w : Core.World} {node : String}

/-- 題名: 組を表す文字列でまとめる書き方は、値の等しさでまとめた結果を、エラーも含めて、どれも許す

**The scan the reader writes for GROUP BY of FLOAT64, INTERVAL and what holds them loses no result of `KeyGroups.Ev`.** Which value of the group is shown is free, per column.
That the numbers of the columns can be told apart (`keysApart`) is what the reader checks before it makes the scan (`groupingReasons`).

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `h` — 渡す列
* `i`、`l` — 入力と、その行
* `keys`、`aggs` — キーと、作成者の書いた集約
* `res` — 値の等しさでまとめた結果 -/
theorem keyedAggregate_all (hD : D.KeysOwn) {h : Head} (hk : keys ≠ []) (ha : keysApart i.head keys aggs = true) {l : List Asn} (hi : Scan.Ev (meaning D w node) x o i (.ok l))
    {res : Except Err (List Asn)} (hr : KeyGroups.Ev (meaning D w node) x o keys aggs l res) :
    Scan.Passes (meaning D w node) x o h (keyedAggregate h i keys aggs) res := by
  have hn := keysApart_nodup ha
  by_cases he : (keys.filter (·.1.inexact)).isEmpty = true
  · have hf := List.isEmpty_iff.1 he
    have := textAggregate_all hD (h := h) (fun k hm hx => absurd hx (List.filter_eq_nil_iff.1 hf k hm)) hk hn hi hr
    have e : textAggregate h i keys aggs = keyedAggregate h i keys aggs := by
      obtain ⟨first, -, e⟩ := textAggregate_eq h i keys aggs
      rw [e, writtenKeys_exact hf, keyedAggregate, ite_eq_left he]; unfold shownAggs; rw [hf]; rfl
    rwa [e] at this
  by_cases hc : keys.all (·.2.isCol) = true
  · rw [show keyedAggregate h i keys aggs = textAggregate h i keys aggs by rw [keyedAggregate, ite_eq_right he, ite_eq_left hc]]
    exact textAggregate_all hD (fun k hm _ => List.all_eq_true.1 hc k hm) hk hn hi hr
  rw [show keyedAggregate h i keys aggs = textAggregate h (keyInput i keys) (keys.map keyRead) aggs by rw [keyedAggregate, ite_eq_right he, ite_eq_right hc]]
  have ho : onceApart i.head keys aggs = true := by
    have := (Bool.and_eq_true_iff.1 ha).2
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with (h | h) | h
    · exact absurd (List.isEmpty_iff.2 (List.filter_eq_nil_iff.2 fun k hm => List.any_eq_false.1 h k hm)) he
    · exact absurd h hc
    · exact h
  rcases keyedOnce hn ho hi hr with ⟨l', h1, h2⟩ | ⟨e, rfl, h1⟩
  · exact textAggregate_all hD (keyRead_plain keys) (fun e => hk (List.map_eq_nil_iff.1 e)) (by rw [keyRead_ids]; exact hn) h1 h2
  · exact textAggregate_input h1

theorem keyedAggregate_input {h : Head} {e : Err} (hi : Scan.Ev M x o i (.error e)) : Scan.Ev M x o (keyedAggregate h i keys aggs) (.error e) := by
  unfold keyedAggregate
  split
  · exact .input (List.mem_singleton.2 rfl) hi
  split
  · exact textAggregate_input hi
  · exact textAggregate_input (.input (List.mem_singleton.2 rfl) hi)

end Flowtract.GoogleSql.Tree
