import Flowtract.GoogleSql.Tree.PlainSet
import Flowtract.GoogleSql.Tree.Settled

/-!
# Flowtract.GoogleSql.Tree.PlainTvf — the arguments of a table function as a table with one row

The values of the arguments are handed over as the one row of a query without FROM. The contract says that the external processing receives
them so (`byRow`), and `meaning` gives the call that meaning; here the written table permits exactly the values the arguments may have.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

variable {D : Decls} {w : World} {node : String} {M : Meaning} {x : Ctx} {o : Asn}

theorem argCols_length (es : List Expr) : (argCols es).length = es.length := by simp [argCols]

theorem argCols_ids (es : List Expr) : (argCols es).map (·.id) = (List.range es.length).map (· + 1) := by
  rw [List.range_eq_range', ← List.zipIdx_map_snd 0 es]
  simp only [argCols, List.map_map, Function.comp_def]

theorem argCols_nodup (es : List Expr) : ((argCols es).map (·.id)).Nodup := by
  rw [argCols_ids]
  exact List.Pairwise.map _ (fun a b h e => h (Nat.add_right_cancel e)) List.nodup_range

theorem argCols_kept {es : List Expr} (h : es.all (·.type.sql?.isSome) = true) : kept (argCols es) = argCols es := by
  refine List.filter_eq_self.2 fun c hc => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
  exact List.all_eq_true.1 h _ (List.fst_mem_of_mem_zipIdx hy)

/-- The values of the row of arguments. -/
theorem argRow_vals {es : List Expr} (hk : es.all (·.type.sql?.isSome) = true) {vs : List Value} (hl : vs.length = es.length) :
    (Asn.only (Head.ids ⟨argCols es, false, []⟩) (Asn.empty.with (.of ((argCols es).map (·.id)) vs))).vals ((argCols es).map (·.id)) = some vs := by
  have h1 : Head.ids ⟨argCols es, false, []⟩ = (argCols es).map (·.id) := by simp only [Head.ids, Head.cols, argCols_kept hk]
  rw [h1]
  refine (vals_congr fun i hi => ?_).trans (of_vals (argCols_nodup es) (by simp [argCols_length, hl]))
  simp [Asn.only, Asn.with, Asn.empty, hi]

theorem argRow_ev {es : List Expr} {res : Except Err (List Asn)} :
    Scan.Ev M x o (argScan es) res ↔
      (∃ vs, Exprs.Ev M x o .empty es (.ok vs) ∧ res = .ok [Asn.only (Head.ids ⟨argCols es, false, []⟩) (Asn.empty.with (.of ((argCols es).map (·.id)) vs))]) ∨
        ∃ e, Exprs.Ev M x o .empty es (.error e) ∧ res = .error e := by
  have e1 : ((argCols es).zip es).map (·.2) = es := List.map_snd_zip (Nat.le_of_eq (argCols_length es).symm)
  have e2 : ((argCols es).zip es).map (·.1.id) = (argCols es).map (·.id) := by
    rw [← congrArg (List.map (·.id)) (List.map_fst_zip (Nat.le_of_eq (argCols_length es))), List.map_map]; rfl
  constructor
  · intro hv
    cases hv with
    | project h1 h2 h3 =>
      cases h1 with
      | singleRow =>
        cases h2 with
        | cons h4 h5 =>
          cases h5
          rw [e1] at h4
          refine .inl ⟨_, h4, ?_⟩
          rw [e2] at h3
          exact congrArg _ (List.perm_singleton.1 (by simpa [Delivered] using h3))
    | projectErr h1 h2 =>
      cases h1 with
      | singleRow =>
        cases h2 with
        | err hm h4 =>
          cases List.mem_singleton.1 hm
          rw [e1] at h4
          exact .inr ⟨_, h4, rfl⟩
    | input hm h1 =>
      cases List.mem_singleton.1 hm
      cases h1 with
      | input hm _ => cases hm
  · rintro (⟨vs, h1, rfl⟩ | ⟨e, h1, rfl⟩)
    · refine .project .singleRow (.cons (e1.symm ▸ h1) .nil) ?_
      rw [e2]
      simp [Delivered]
    · exact .projectErr .singleRow (.err (.head _) (e1.symm ▸ h1))

/-! ## The arguments one by one -/

theorem split_ok : ∀ {as : List TvfArg} {vs : List ArgVal}, TvfArgs.Ev M x o as (.ok vs) →
    Exprs.Ev M x o .empty (as.filterMap (·.value?)) (.ok (vs.filterMap (·.value?))) ∧
      TvfArgs.Ev M x o (as.filter (·.value?.isNone)) (.ok (vs.filter (·.value?.isNone)))
  | [], _, h => by cases h; exact ⟨.nil, .nil⟩
  | _ :: as, _, h => by
    cases h with
    | scalar h1 h2 => exact ⟨.cons h1 (split_ok h2).1, (split_ok h2).2⟩
    | relation h1 h2 h3 h4 => exact ⟨(split_ok h4).1, .relation h1 h2 h3 (split_ok h4).2⟩
    | model h1 => exact ⟨(split_ok h1).1, .model (split_ok h1).2⟩

theorem join_ok : ∀ {as : List TvfArg} {us : List Value} {ts : List ArgVal}, Exprs.Ev M x o .empty (as.filterMap (·.value?)) (.ok us) →
    TvfArgs.Ev M x o (as.filter (·.value?.isNone)) (.ok ts) →
    ∃ vs, TvfArgs.Ev M x o as (.ok vs) ∧ vs.filterMap (·.value?) = us ∧ vs.filter (·.value?.isNone) = ts
  | [], _, _, h, h' => by cases h; cases h'; exact ⟨[], .nil, rfl, rfl⟩
  | .scalar e :: as, _, _, h, h' => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨vs, h3, rfl, rfl⟩ := join_ok h2 h'
      exact ⟨_, .scalar h1 h3, rfl, rfl⟩
  | .relation s cs :: as, _, _, h, h' => by
    cases h' with
    | relation h1 h2 h3 h4 =>
      obtain ⟨vs, h5, rfl, rfl⟩ := join_ok (as := as) h h4
      exact ⟨_, .relation h1 h2 h3 h5, rfl, rfl⟩
  | .model n i :: as, _, _, h, h' => by
    cases h' with
    | model h4 =>
      obtain ⟨vs, h5, rfl, rfl⟩ := join_ok (as := as) h h4
      exact ⟨_, .model h5, rfl, rfl⟩

theorem mem_value {as : List TvfArg} {e : Expr} : e ∈ as.filterMap (·.value?) ↔ .scalar e ∈ as := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> cases h
    exact ha
  · exact fun h => ⟨_, h, rfl⟩

/-- The arguments followed by the table of the values. -/
theorem add_ok : ∀ {ts : List TvfArg} {us : List ArgVal} {s : Scan} {cs : List Col} {l : List Asn} {rows : List (List Value)}, TvfArgs.Ev M x o ts (.ok us) →
    Scan.Ev M x o s (.ok l) → l.mapM (Asn.vals · (cs.map (·.id))) = some rows → TvfArgs.Ev M x o (ts ++ [.relation s cs]) (.ok (us ++ [.relation rows]))
  | [], _, _, _, _, _, h, h1, h2 => by cases h; exact .relation h1 h2 (.refl _) .nil
  | _ :: _, _, _, _, _, _, h, h1, h2 => by
    cases h with
    | scalar g1 g2 => exact .scalar g1 (add_ok g2 h1 h2)
    | relation g1 g2 g3 g4 => exact .relation g1 g2 g3 (add_ok g4 h1 h2)
    | model g1 => exact .model (add_ok g1 h1 h2)

theorem add_split : ∀ {ts : List TvfArg} {us : List ArgVal} {s : Scan} {cs : List Col}, TvfArgs.Ev M x o (ts ++ [.relation s cs]) (.ok us) →
    ∃ us' l rows₀ rows, us = us' ++ [.relation rows] ∧ TvfArgs.Ev M x o ts (.ok us') ∧ Scan.Ev M x o s (.ok l) ∧
      l.mapM (Asn.vals · (cs.map (·.id))) = some rows₀ ∧ rows.Perm rows₀
  | [], _, _, _, h => by
    cases h with
    | relation h1 h2 h3 h4 => cases h4; exact ⟨[], _, _, _, rfl, .nil, h1, h2, h3⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | scalar g1 g2 => obtain ⟨u, l, r0, r, rfl, h1, h2⟩ := add_split g2; exact ⟨_ :: u, l, r0, r, rfl, .scalar g1 h1, h2⟩
    | relation g1 g2 g3 g4 => obtain ⟨u, l, r0, r, rfl, h1, h2⟩ := add_split g4; exact ⟨_ :: u, l, r0, r, rfl, .relation g1 g2 g3 h1, h2⟩
    | model g1 => obtain ⟨u, l, r0, r, rfl, h1, h2⟩ := add_split g1; exact ⟨_ :: u, l, r0, r, rfl, .model h1, h2⟩

/-- **The values of the arguments are the one row of the table written for them**: what a call permits, every failure of an argument included, is the same.

題名: 引数の値を 1 行の表として受け取る契約の呼び出しは、引数をその表に書き直しても、許される結果が変わらない

変数:
* `h`、`n`、`a`、`rs`、`out`、`as`、`is`、`sig` — テーブル関数の呼び出し。例: `mart.orders_of(v + 1)`
* `res` — 結果（行の並びか失敗） -/
theorem plainTvf_ev (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) (res : Except Err (List Asn)) :
    Scan.Ev (meaning D w node) x o (.tvf h n a rs out as is sig) res ↔ Scan.Ev (meaning D w node) x o (plainTvf D.externs h n a rs out as is sig) res := by
  unfold plainTvf
  dsimp only
  split
  case h_2 => exact .rfl
  rename_i c hc
  split at hc
  case isFalse => cases hc
  rename_i hes
  obtain ⟨h0, hk⟩ := hes
  generalize he : as.filterMap (·.value?) = es at h0 hk
  -- what the function permits, for the values and for the table
  have key : ∀ {vs : List ArgVal} {res}, vs.filterMap (·.value?) ≠ [] →
      ((meaning D w node).tvf n sig rs vs res ↔ (meaning D w node).tvf n sig.withoutValues (withRow c rs) (asRow vs) res) := by
    intro vs res hv
    have h1 : (vs.any fun a => a.value?.isSome) = true := by
      rw [List.any_eq_true]
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hv
      obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 hv
      exact ⟨a, ha, by rw [h]; rfl⟩
    have h2 : (asRow vs).filterMap (·.value?) = [] := by
      refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
      rcases List.mem_append.1 ha with ha | ha
      · exact Option.isNone_iff_eq_none.1 (List.mem_filter.1 ha).2
      · cases List.mem_singleton.1 ha; rfl
    rw [tvf_plain h2]
    simp only [meaning, h1, ite_true, hc]
  have hlen : ∀ {es : List Expr} {vs : List Value}, Exprs.Ev (meaning D w node) x o .empty es (.ok vs) → vs.length = es.length := by
    intro es
    induction es with
    | nil => intro vs h; cases h; rfl
    | cons e es ih => intro vs h; cases h with | cons _ h => simp only [List.length_cons, ih h]
  have ok1 : ∀ {vs : List ArgVal}, TvfArgs.Ev (meaning D w node) x o as (.ok vs) → vs.filterMap (·.value?) ≠ [] ∧
      TvfArgs.Ev (meaning D w node) x o (as.filter (·.value?.isNone) ++ [.relation (argScan es) (argCols es)]) (.ok (asRow vs)) := by
    intro vs hv
    obtain ⟨h1, h2⟩ := split_ok hv
    rw [he] at h1
    refine ⟨fun e => h0 (List.length_eq_zero_iff.1 ((hlen h1).symm.trans (by rw [e]; rfl))), add_ok h2 (argRow_ev.2 (.inl ⟨_, h1, rfl⟩)) ?_⟩
    simp only [List.mapM_cons, List.mapM_nil, argRow_vals hk (hlen h1)]; rfl
  have ok2 : ∀ {us : List ArgVal}, TvfArgs.Ev (meaning D w node) x o (as.filter (·.value?.isNone) ++ [.relation (argScan es) (argCols es)]) (.ok us) →
      ∃ vs, TvfArgs.Ev (meaning D w node) x o as (.ok vs) ∧ us = asRow vs := by
    intro us hu
    obtain ⟨u, l, r0, r, rfl, h1, h2, h3, h4⟩ := add_split hu
    rcases argRow_ev.1 h2 with ⟨vs, h5, h6⟩ | ⟨_, _, h6⟩
    · cases h6
      simp only [List.mapM_cons, List.mapM_nil, argRow_vals hk (hlen h5)] at h3
      cases h3
      cases List.perm_singleton.1 h4
      obtain ⟨ws, h7, h8, h9⟩ := join_ok (he.symm ▸ h5) h1
      exact ⟨ws, h7, by rw [asRow, h8, h9]⟩
    · cases h6
  have bad : ∀ {e}, TvfArgs.Ev (meaning D w node) x o as (.error e) ↔
      TvfArgs.Ev (meaning D w node) x o (as.filter (·.value?.isNone) ++ [.relation (argScan es) (argCols es)]) (.error e) := by
    intro e
    constructor
    · intro hv
      cases hv with
      | scalarErr hm h1 => exact .relationErr (List.mem_append_right _ (.head _)) (argRow_ev.2 (.inr ⟨_, .err (he ▸ mem_value.2 hm) h1, rfl⟩))
      | relationErr hm h1 => exact .relationErr (List.mem_append_left _ (List.mem_filter.2 ⟨hm, rfl⟩)) h1
    · intro hv
      generalize hz : as.filter (·.value?.isNone) ++ [.relation (argScan es) (argCols es)] = zs at hv
      cases hv with
      | scalarErr hm h1 =>
        subst hz
        rcases List.mem_append.1 hm with hm | hm
        · exact absurd (List.mem_filter.1 hm).2 (by simp [TvfArg.value?])
        · cases List.mem_singleton.1 hm
      | relationErr hm h1 =>
        subst hz
        rcases List.mem_append.1 hm with hm | hm
        · exact .relationErr (List.mem_filter.1 hm).1 h1
        · cases List.mem_singleton.1 hm
          rcases argRow_ev.1 h1 with ⟨_, _, h6⟩ | ⟨_, h5, h6⟩
          · cases h6
          · cases h6
            cases h5 with
            | err hm h5 => exact .scalarErr (mem_value.1 (he.symm ▸ hm)) h5
  constructor
  · intro hv
    cases hv with
    | tvf h1 h2 h3 h4 h5 => exact .tvf (ok1 h1).2 ((key (ok1 h1).1).1 h2) h3 h4 h5
    | tvfErr h1 h2 => exact .tvfErr (ok1 h1).2 ((key (ok1 h1).1).1 h2)
    | tvfArgErr h1 => exact .tvfArgErr (bad.1 h1)
    | input hm _ => cases hm
  · intro hv
    cases hv with
    | tvf h1 h2 h3 h4 h5 => obtain ⟨vs, h6, rfl⟩ := ok2 h1; exact .tvf h6 ((key (ok1 h6).1).2 h2) h3 h4 h5
    | tvfErr h1 h2 => obtain ⟨vs, h6, rfl⟩ := ok2 h1; exact .tvfErr h6 ((key (ok1 h6).1).2 h2)
    | tvfArgErr h1 => exact .tvfArgErr (bad.2 h1)
    | input hm _ => cases hm

theorem plainTvf_head (E : List Extern) (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) :
    (plainTvf E h n a rs out as is sig).head = h := by
  unfold plainTvf; dsimp only; split <;> rfl

end Flowtract.GoogleSql.Tree
