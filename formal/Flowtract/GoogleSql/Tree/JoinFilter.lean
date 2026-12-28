import Flowtract.GoogleSql.Tree.SimNode

/-!
# Flowtract.GoogleSql.Tree.JoinFilter — an inner join with a condition is the filter over all pairs of rows

The conversion of an inner join whose condition has a subquery or an external call goes through the filter: its subqueries are
evaluated for every pair of rows. The theorems of the filter and of the join without a condition then say what the join needs.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {db : Source} {node : String}

theorem pick_cols {cur : Slots} {cols : List Col} {q : Rel} {P : Plan} (h : pick cur cols q = .ok P) : P.cols = cols := (pick_ok h).1

theorem checked_pick {O : Outer} {cur : Slots} {cols : List Col} {q : Rel} {P0 P : Plan} (h : pick cur cols q = .ok P0) (h' : checked D O P0 = .ok P) :
    P.cols = cols := by cases checked_ok h'; exact pick_cols h

theorem checked_cols {O : Outer} {cols : List Col} {q : Rel} {P : Plan} (h' : checked D O ⟨q, cols⟩ = .ok P) : P.cols = cols := by cases checked_ok h'; rfl

theorem joinPlan_ok {O : Outer} {h : Head} {k : String} {j : Core.JoinKind × Plan × Plan} {c : Core.Expr} {hs : List Hoist} {P : Plan}
    (hj : joinPlan D O h k j c hs = .ok P) :
    (hs = [] ∧ ∃ P0, pick (slots (j.2.1.cols ++ j.2.2.cols)) h.cols (.join j.1 j.2.1.cols.length j.2.2.cols.length c j.2.1.rel j.2.2.rel) = .ok P0 ∧
      checked D O P0 = .ok P) ∨
    (hs ≠ [] ∧ k = "INNER" ∧ ∃ P1 q P0, pick (slots (j.2.1.cols ++ j.2.2.cols)) (j.2.1.cols ++ j.2.2.cols)
        (.join j.1 j.2.1.cols.length j.2.2.cols.length yesExpr j.2.1.rel j.2.2.rel) = .ok P1 ∧ checked D O P1 = .ok q ∧
      pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter c (hoist hs q.cols.length q.rel)) = .ok P0 ∧ checked D O P0 = .ok P) := by
  unfold joinPlan at hj
  cases hs with
  | nil => simp only [bind_ok] at hj; exact .inl ⟨rfl, hj⟩
  | cons x hs =>
    simp only [bind_ok, refuse_else, ne_eq, Decidable.not_not] at hj
    obtain ⟨hk, P1, h1, q, h2, P0, h3, h4⟩ := hj
    exact .inr ⟨by simp, hk, P1, q, P0, h1, h2, h3, h4⟩

/-- A converted scan has the columns the tree states.

意味: 変換が作る計画の列は、木の走査が上に渡す列そのものであること。 -/
theorem conv_cols {W : Withs} {O : Outer} {s : Scan} {P : Plan} (h : s.conv D W O = .ok P) : P.cols = s.head.cols := by
  cases s with
  | singleRow hd =>
    simp only [Scan.conv] at h
    split at h
    · cases h; symm; assumption
    · simp at h
  | table hd n a is =>
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | filter hd i p =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | project hd cs i =>
    cases cs with
    | nil =>
      simp only [Scan.conv, bind_ok] at h
      obtain ⟨_, _, _, h1, h⟩ := h; exact checked_pick h1 h
    | cons c cs =>
      simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | join hd k l r on u =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h
    rcases joinPlan_ok h with ⟨_, _, h1, h⟩ | ⟨_, _, _, _, _, _, _, h1, h⟩ <;> exact checked_pick h1 h
  | aggregate hd i keys as =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | analytic hd i gs =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | setOp hd k is =>
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · exact checked_cols h
    · split at h
      · exact checked_cols h
      · simp at h
  | array hd i as cs off on out =>
    match as, cs with
    | [a], [c] =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
    | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp [Scan.conv, bind_ok] at h
  | pivot | unpivot | sample => simp [Scan.conv] at h
  | grouping hd i ks as gs cs b =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | keyed hd s b =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | withs hd es q =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | withRef hd n =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, h⟩ := h; exact checked_cols h
  | recursive hd b st =>
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | recursiveRef hd =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | tvf hd n a rs out args is sig =>
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | orderBy hd i is =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | limit hd i c off =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
    · split at h <;> simp only [bind_ok] at h
      all_goals obtain ⟨_, _, _, h1, h⟩ := h; exact checked_pick h1 h

/-! ## The columns of the rows of a scan -/

theorem delivered_within {h : Head} {k l : List Asn} (hd : Delivered h k l) : ∀ r ∈ l, r.Within h.cols := by
  have key : ∀ r ∈ k.map (Asn.only h.ids), r.Within h.cols := fun r hr => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr; exact within_only
  unfold Delivered at hd
  split at hd
  · subst hd; exact key
  · exact fun r hr => key r (hd.mem_iff.1 hr)

theorem of_within {h : Head} {vs : List (List Value)} {l : List Asn} (hp : l.Perm (vs.map (Asn.of h.ids))) : ∀ r ∈ l, r.Within h.cols := fun r hr => by
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr); exact within_of

theorem same_rows {b : Bool} {l l' : List Asn} (h : if b then l' = l else l'.Perm l) : ∀ r ∈ l', r ∈ l := fun r hr => by
  split at h
  · exact h ▸ hr
  · exact h.mem_iff.1 hr

/-- The rows of a converted scan have no other columns than the scan says. -/
theorem Scan.rows_within {M : Meaning} {O : Outer} : ∀ (s : Scan) {W : Withs} {P : Plan} {x : Ctx} {o : Asn} {l : List Asn},
    s.conv D W O = .ok P → Scan.Ev M x o s (.ok l) → ∀ r ∈ l, r.Within s.head.cols
  | .singleRow _, _, _, _, _, _, _, .singleRow => fun r hr => by
    cases List.mem_singleton.1 hr; exact fun _ _ => rfl
  | .table .., _, _, _, _, _, _, .table _ _ h => of_within h
  | .filter .., _, _, _, _, _, _, .filter _ _ h => delivered_within h
  | .project .., _, _, _, _, _, _, .project _ _ h => delivered_within h
  | .join .., _, _, _, _, _, _, .join _ _ _ _ h => delivered_within h
  | .aggregate .., _, _, _, _, _, _, .aggregate _ _ _ _ h => delivered_within h
  | .analytic .., _, _, _, _, _, _, .analytic _ _ h => delivered_within h
  | .setOp .., _, _, _, _, _, _, hv => by
    cases hv with
    | unionAll _ h => exact of_within h
    | unionDistinct | setRows => exact of_within (.refl _)
  | .array .., _, _, _, _, _, _, .array _ _ h => delivered_within h
  | .withRef .., _, _, _, _, _, _, .withRef _ _ _ h => of_within h
  | .recursive .., _, _, _, _, _, _, .recursive _ _ h => of_within h
  | .recursiveRef .., _, _, _, _, _, _, .recursiveRef (.table _ _ h) => of_within h
  | .tvf .., _, _, _, _, _, _, .tvf _ _ _ _ h => of_within h
  | .orderBy .., _, _, _, _, _, _, .orderBy _ _ h => delivered_within h
  | .limit .., _, _, _, _, _, _, .limit _ _ _ h => delivered_within h
  | .pivot .., _, _, _, _, _, hc, _ | .unpivot .., _, _, _, _, _, hc, _ | .sample .., _, _, _, _, _, hc, _ => by simp [Scan.conv] at hc
  | .grouping hd i ks as gs cs b, _, _, _, _, _, hc, .grouping h1 h2 => fun r hr => by
    simp only [Scan.conv, bind_ok] at hc
    obtain ⟨p, h3, h⟩ := hc
    split at h
    · rename_i e; exact show r.Within hd.cols from e ▸ conv_cols h3 ▸ Scan.rows_within b h3 h1 r (same_rows h2 r hr)
    · simp at h
  | .keyed hd s b, _, _, _, _, _, hc, .keyed h1 h2 => fun r hr => by
    simp only [Scan.conv, bind_ok] at hc
    obtain ⟨p, h3, h⟩ := hc
    split at h
    · rename_i e; exact show r.Within hd.cols from e ▸ conv_cols h3 ▸ Scan.rows_within b h3 h1 r (same_rows h2 r hr)
    · simp at h
  | .withs hd es q, _, _, _, _, _, hc, .withs h1 h2 => fun r hr => by
    simp only [Scan.conv, bind_ok] at hc
    obtain ⟨W', _, p, h3, h⟩ := hc
    split at h
    · rename_i e; exact show r.Within hd.cols from e ▸ conv_cols h3 ▸ Scan.rows_within q h3 h1 r (same_rows h2 r hr)
    · simp at h

/-! ## The filter over the pairs -/

section
variable {M : Meaning} {x : Ctx} {o : Asn} {c : Expr}

theorem keep_split : ∀ {a b k : List Asn}, Keep.Ev M x o (some c) (a ++ b) (.ok k) →
    ∃ k₁ k₂, k = k₁ ++ k₂ ∧ Keep.Ev M x o (some c) a (.ok k₁) ∧ Keep.Ev M x o (some c) b (.ok k₂)
  | [], _, k, h => ⟨[], k, rfl, .nil, h⟩
  | _ :: a, b, _, h => by
    cases h with
    | yes h1 h2 => obtain ⟨k₁, k₂, rfl, h3, h4⟩ := keep_split h2; exact ⟨_ :: k₁, k₂, rfl, .yes h1 h3, h4⟩
    | no h1 h5 h2 => obtain ⟨k₁, k₂, rfl, h3, h4⟩ := keep_split h2; exact ⟨k₁, k₂, rfl, .no h1 h5 h3, h4⟩

theorem keep_join : ∀ {a b k₁ k₂ : List Asn}, Keep.Ev M x o (some c) a (.ok k₁) → Keep.Ev M x o (some c) b (.ok k₂) →
    Keep.Ev M x o (some c) (a ++ b) (.ok (k₁ ++ k₂))
  | [], _, _, _, h, h' => by cases h; exact h'
  | _ :: a, b, _, _, h, h' => by
    cases h with
    | yes h1 h2 => exact .yes h1 (keep_join h2 h')
    | no h1 h5 h2 => exact .no h1 h5 (keep_join h2 h')

theorem keep_perm {a b : List Asn} (hp : a.Perm b) : ∀ {k : List Asn}, Keep.Ev M x o (some c) a (.ok k) →
    ∃ k', Keep.Ev M x o (some c) b (.ok k') ∧ k.Perm k' := by
  induction hp with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons r _ ih =>
    intro k h
    cases h with
    | yes h1 h2 => obtain ⟨k', h3, h4⟩ := ih h2; exact ⟨_, .yes h1 h3, h4.cons _⟩
    | no h1 h5 h2 => obtain ⟨k', h3, h4⟩ := ih h2; exact ⟨_, .no h1 h5 h3, h4⟩
  | swap r s l =>
    intro k h
    cases h with
    | yes h1 h2 =>
      cases h2 with
      | yes h3 h4 => exact ⟨_, .yes h3 (.yes h1 h4), .swap ..⟩
      | no h3 h5 h4 => exact ⟨_, .no h3 h5 (.yes h1 h4), .refl _⟩
    | no h1 h6 h2 =>
      cases h2 with
      | yes h3 h4 => exact ⟨_, .yes h3 (.no h1 h6 h4), .refl _⟩
      | no h3 h5 h4 => exact ⟨_, .no h3 h5 (.no h1 h6 h4), .refl _⟩
  | trans _ _ ih ih' =>
    intro k h
    obtain ⟨k', h1, h2⟩ := ih h
    obtain ⟨k'', h3, h4⟩ := ih' h1
    exact ⟨_, h3, h2.trans h4⟩

/-- All pairs of rows. -/
def allPairs (ls rs : List Asn) : List Asn := ls.flatMap fun a => rs.map a.with

theorem zip_all_true : ∀ {rs : List Asn} {a : Asn}, ((rs.zip (rs.map fun _ => true)).filter (·.2)).map (fun b => a.with b.1) = rs.map a.with
  | [], _ => rfl
  | r :: rs, a => by simpa using zip_all_true (rs := rs) (a := a)

theorem pairs_cross {n : Asn} : ∀ {ls rs : List Asn}, Pairs.Ev M x o none false n ls rs (.ok (allPairs ls rs, ls.map fun _ => rs.map fun _ => true))
  | [], _ => .nil
  | a :: ls, rs => by
    have := Pairs.Ev.cons (k := false) (n := n) (OnEach.Ev.cross (M := M) (x := x) (o := o) (a := a) (rs := rs)) (pairs_cross (ls := ls))
    have e : (if (rs.map fun _ => true).any id then ((rs.zip (rs.map fun _ => true)).filter (·.2)).map fun b => a.with b.1
        else if false then [a.with n] else []) = rs.map a.with := by
      rw [zip_all_true]; cases rs <;> simp
    rw [e] at this
    exact this

theorem pairs_cross_iff {n : Asn} : ∀ {ls rs : List Asn} {res}, Pairs.Ev M x o none false n ls rs res → ∃ hits, res = .ok (allPairs ls rs, hits)
  | [], _, _, .nil => ⟨_, rfl⟩
  | a :: ls, rs, _, .cons .cross h2 => by
    obtain ⟨hits, h⟩ := pairs_cross_iff h2
    cases h
    refine ⟨_, congrArg (fun k => Except.ok (k ++ allPairs ls rs, _)) ?_⟩
    rw [zip_all_true]; cases rs <;> simp

theorem onEach_keep {a : Asn} : ∀ {rs : List Asn} {bs : List Bool}, OnEach.Ev M x o (some c) a rs (.ok bs) →
    Keep.Ev M x o (some c) (rs.map a.with) (.ok (((rs.zip bs).filter (·.2)).map fun b => a.with b.1))
  | [], _, .nil => .nil
  | b :: rs, _, .cons (v := v) h1 h2 => by
    by_cases hv : v = some (.bool true)
    · subst hv; simpa using Keep.Ev.yes h1 (onEach_keep h2)
    · simpa [hv] using Keep.Ev.no h1 hv (onEach_keep h2)

theorem keep_onEach {a : Asn} : ∀ {rs k : List Asn}, Keep.Ev M x o (some c) (rs.map a.with) (.ok k) →
    ∃ bs, OnEach.Ev M x o (some c) a rs (.ok bs) ∧ k = ((rs.zip bs).filter (·.2)).map fun b => a.with b.1
  | [], _, .nil => ⟨_, .nil, rfl⟩
  | b :: rs, _, h => by
    cases h with
    | yes h1 h2 => obtain ⟨bs, h3, rfl⟩ := keep_onEach h2; exact ⟨_, .cons h1 h3, by simp⟩
    | no h1 h5 h2 => obtain ⟨bs, h3, rfl⟩ := keep_onEach h2; exact ⟨_, .cons h1 h3, by simp [h5]⟩

/-- A list of answers without a TRUE keeps nothing. -/
theorem kept_some {α : Type} {f : α → Asn} : ∀ {rs : List α} {bs : List Bool},
    (if bs.any id then ((rs.zip bs).filter (·.2)).map (fun b => f b.1) else if false then [Asn.empty] else []) = ((rs.zip bs).filter (·.2)).map fun b => f b.1
  | [], bs => by simp
  | _ :: _, [] => by simp
  | r :: rs, true :: bs => by simp
  | r :: rs, false :: bs => by simpa using kept_some (f := f) (rs := rs) (bs := bs)

theorem pairs_keep {n : Asn} : ∀ {ls rs l : List Asn} {hits}, Pairs.Ev M x o (some c) false n ls rs (.ok (l, hits)) → Keep.Ev M x o (some c) (allPairs ls rs) (.ok l)
  | [], _, _, _, .nil => .nil
  | a :: ls, rs, _, _, .cons h1 h2 => by
    have := keep_join (onEach_keep h1) (pairs_keep h2)
    rw [← kept_some] at this
    exact this

theorem keep_pairs {n : Asn} : ∀ {ls rs l : List Asn}, Keep.Ev M x o (some c) (allPairs ls rs) (.ok l) → ∃ hits, Pairs.Ev M x o (some c) false n ls rs (.ok (l, hits))
  | [], _, _, .nil => ⟨_, .nil⟩
  | a :: ls, rs, _, h => by
    obtain ⟨k₁, k₂, rfl, h1, h2⟩ := keep_split (show Keep.Ev M x o (some c) (rs.map a.with ++ allPairs ls rs) _ from h)
    obtain ⟨bs, h3, rfl⟩ := keep_onEach h1
    obtain ⟨hits, h4⟩ := keep_pairs h2
    have := Pairs.Ev.cons (k := false) (n := n) h3 h4
    refine ⟨bs :: hits, ?_⟩
    rw [← kept_some]
    exact this

theorem mem_allPairs {ls rs : List Asn} {r : Asn} : r ∈ allPairs ls rs ↔ ∃ a ∈ ls, ∃ b ∈ rs, a.with b = r := by
  simp [allPairs]

theorem pairs_error {k : Bool} {n : Asn} {ls rs : List Asn} {e : Err} :
    Pairs.Ev M x o (some c) k n ls rs (.error e) ↔ ∃ r ∈ allPairs ls rs, Expr.Ev M x o r c (.error e) := by
  constructor
  · rintro (_ | _ | ⟨ha, (_ | _ | _ | ⟨hb, h⟩)⟩)
    exact ⟨_, mem_allPairs.2 ⟨_, ha, _, hb, rfl⟩, h⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_allPairs.1 hr
    exact .err ha (.err hb h)

/-- The head of the pairs of rows of `l` and `r`, in the order the join delivers. -/
def pairHead (h : Head) (l r : Scan) : Head := { h with all := l.head.all ++ r.head.all }

theorem pairHead_cols {h : Head} {l r : Scan} : (pairHead h l r).cols = l.head.cols ++ r.head.cols := List.filter_append ..

/-- 題名: 条件の付いた内部結合は、すべての行の組を条件で絞り込んだものと同じ結果になる（エラーも同じ）

変数:
* `h` — 結合の見出し
* `l`、`r` — 左右の走査
* `c` — 条件
* `res` — 結果 -/
theorem join_iff_filter {h : Head} {l r : Scan} {u : _} {res : _} (hl : ∀ ls, Scan.Ev M x o l (.ok ls) → ∀ a ∈ ls, a.Within l.head.cols)
    (hr : ∀ rs, Scan.Ev M x o r (.ok rs) → ∀ b ∈ rs, b.Within r.head.cols) :
    Scan.Ev M x o (.join h "INNER" l r (some c) u) res ↔ Scan.Ev M x o (.filter h (.join (pairHead h l r) "INNER" l r none u) c) res := by
  have only : ∀ {ls rs}, Scan.Ev M x o l (.ok ls) → Scan.Ev M x o r (.ok rs) → (allPairs ls rs).map (Asn.only (pairHead h l r).ids) = allPairs ls rs := by
    intro ls rs h1 h2
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    obtain ⟨a, ha', b, hb, rfl⟩ := mem_allPairs.1 ha
    funext i
    simp only [Asn.only, id]
    split
    · rfl
    · rename_i hi
      simp only [Head.ids, pairHead_cols, List.map_append, List.mem_append, not_or] at hi
      simp [Asn.with, hl _ h1 a ha' i hi.1, hr _ h2 b hb i hi.2]
  have cross : ∀ {ls rs l'}, Scan.Ev M x o l (.ok ls) → Scan.Ev M x o r (.ok rs) → Delivered (pairHead h l r) (allPairs ls rs) l' →
      Scan.Ev M x o (.join (pairHead h l r) "INNER" l r none u) (.ok l') := fun h1 h2 h3 =>
    .join (by simp) h1 h2 pairs_cross (by simpa using h3)
  constructor
  · intro hv
    cases hv with
    | join _ h1 h2 h3 h4 =>
      refine .filter (cross h1 h2 (l' := allPairs _ _) ?_) (pairs_keep h3) (by simpa using h4)
      unfold Delivered; rw [only h1 h2]; split
      · rfl
      · exact .refl _
    | joinErr h1 h2 h3 =>
      obtain ⟨a, ha, h5⟩ := pairs_error.1 h3
      refine .filterErr (cross h1 h2 (l' := allPairs _ _) ?_) (.err ha h5)
      unfold Delivered; rw [only h1 h2]; split
      · rfl
      · exact .refl _
    | input hm h3 => exact .input (.head _) (.input hm h3)
  · have back : ∀ {k}, Scan.Ev M x o (.join (pairHead h l r) "INNER" l r none u) (.ok k) → ∃ ls rs, Scan.Ev M x o l (.ok ls) ∧
        Scan.Ev M x o r (.ok rs) ∧ if h.ordered then k = allPairs ls rs else k.Perm (allPairs ls rs) := by
      intro k hv
      cases hv with
      | join _ h1 h2 h3 h4 =>
        rw [show decide ("INNER" = "LEFT" ∨ "INNER" = "FULL") = false by decide] at h3
        obtain ⟨hits, e⟩ := pairs_cross_iff h3
        cases e
        refine ⟨_, _, h1, h2, ?_⟩
        rw [ite_eq_right (by decide), List.append_nil] at h4
        unfold Delivered at h4; rw [only h1 h2] at h4; exact h4
    intro hv
    cases hv with
    | @filter _ _ _ _ _ _ _ l' h1 h2 h3 =>
      obtain ⟨ls, rs, h4, h5, h6⟩ := back h1
      have : ∃ k', Keep.Ev M x o (some c) (allPairs ls rs) (.ok k') ∧ Delivered h k' l' := by
        split at h6
        · subst h6; exact ⟨_, h2, h3⟩
        · rename_i ho
          obtain ⟨k', h7, h8⟩ := keep_perm h6 h2
          refine ⟨k', h7, ?_⟩
          unfold Delivered at h3 ⊢
          rw [ite_eq_right ho] at h3 ⊢
          exact h3.trans (h8.map _)
      obtain ⟨k', h7, h8⟩ := this
      obtain ⟨hits, h9⟩ := keep_pairs (n := nullRow r.head) h7
      exact .join (hits := hits) (by simp) h4 h5 h9 (by rw [ite_eq_right (by decide), List.append_nil]; exact h8)
    | filterErr h1 h2 =>
      obtain ⟨ls, rs, h4, h5, h6⟩ := back h1
      cases h2 with
      | err hm h2 =>
        exact .joinErr h4 h5 (pairs_error.2 ⟨_, same_rows h6 _ hm, h2⟩)
    | input hm h3 =>
      cases List.mem_singleton.1 hm
      cases h3 with
      | joinErr h1 h2 h3 =>
        rw [show decide ("INNER" = "LEFT" ∨ "INNER" = "FULL") = false by decide] at h3
        obtain ⟨_, e⟩ := pairs_cross_iff h3; cases e
      | input hm h3 => exact .input hm h3

end

end Flowtract.GoogleSql.Tree
