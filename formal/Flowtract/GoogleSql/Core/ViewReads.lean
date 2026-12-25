import Flowtract.GoogleSql.Core.ClockUse
import Flowtract.GoogleSql.Core.ViewSizes

/-!
# Flowtract.GoogleSql.Core.ViewReads — what a pipeline reads and calls, with every view looked at once

The plan of a reader has every view in the place where it is read (`Views.plan`). It is small as long as nobody goes through it, because equal views are
one object; going through it takes a time that doubles with every layer of views that reads the one below twice. What is asked of such a plan is known from
the query itself and from the answers for the views it reads:

* the tables (`Rel.bases`, `Rel.bases_eq`), with every name once and in the order of the plan;
* whether it calls a function of some kind (`Rel.usesOver`, `Rel.uses_plan`); placing the conditions changes nothing (`Rel.push_uses`).

`Stages.clockedBy` finds the statements that read the clock so, and the compiled program runs it in the place of `Stages.clocked`.
-/

namespace Flowtract.GoogleSql.Core

/-! ## The tables -/

/-- 意味: 問い合わせが読むテーブルの名前の並び。`m` が答える名前は、その並びに置き換える。 -/
def Rel.leaves (m : String → Option (List String)) : Rel → List String
  | .scan n => (m n).getD [n]
  | .values _ _ => []
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => q.leaves m
  | .join _ _ _ _ l r | .union l r => l.leaves m ++ r.leaves m
  | .apply _ _ sub q => sub.leaves m ++ q.leaves m
  | .recur _ b st => b.leaves m ++ (st.leaves fun n => if n = workName then none else m n).filter fun n => decide (n ≠ workName)

theorem Rel.tables_inline : ∀ (q : Rel) (v : String → Option Rel), (q.inline v).tables = q.leaves fun n => (v n).map Rel.tables
  | .scan n, v => by
    show ((v n).getD (.scan n)).tables = ((v n).map Rel.tables).getD [n]
    cases v n <;> rfl
  | .values .., _ => rfl
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => Rel.tables_inline q v
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by simp only [Rel.inline, Rel.tables, Rel.leaves, Rel.tables_inline l, Rel.tables_inline r]
  | .recur _ l r, v => by
    simp only [Rel.inline, Rel.tables, Rel.leaves, Rel.tables_inline l, Rel.tables_inline r]
    refine congrArg (fun m => _ ++ (Rel.leaves m r).filter _) (funext fun n => ?_)
    by_cases h : n = workName <;> simp only [h, ↓reduceIte, Option.map_none]

/-! ### Every name once -/

private theorem filter_dedup (p : String → Bool) : ∀ (n : Nat) (xs : List String), xs.length ≤ n → (xs.filter p).eraseDups = xs.eraseDups.filter p
  | _, [], _ => by simp
  | n + 1, x :: xs, h => by
    have hl : (xs.filter fun y => !y == x).length ≤ n := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
    have ih := filter_dedup p n _ hl
    rw [List.eraseDups_cons, List.filter_cons, List.filter_cons]
    split
    · rw [List.eraseDups_cons, ← ih, List.filter_filter, List.filter_filter]
      exact congrArg (fun l => x :: List.eraseDups l) (List.filter_congr fun y _ => Bool.and_comm ..)
    · rename_i hx
      rw [← ih, List.filter_filter]
      refine congrArg List.eraseDups (List.filter_congr fun y _ => ?_)
      by_cases e : y = x
      · simp [e, hx]
      · simp [e]

/-- Two lists with the same names in the order of their first places. -/
private def Alike (xs ys : List String) : Prop := xs.eraseDups = ys.eraseDups

private theorem Alike.append {a b c d : List String} (h : Alike a b) (h' : Alike c d) : Alike (a ++ c) (b ++ d) := by
  unfold Alike at *
  rw [List.eraseDups_append, List.eraseDups_append, h]
  refine congrArg _ ?_
  have hm : ∀ x, a.elem x = b.elem x := fun x => Bool.eq_iff_iff.2 (by
    rw [List.elem_iff, List.elem_iff, ← List.mem_eraseDups (l := a), h, List.mem_eraseDups])
  simp only [List.removeAll]
  rw [filter_dedup _ _ _ (Nat.le_refl _), filter_dedup _ _ _ (Nat.le_refl _), h']
  exact List.filter_congr fun x _ => by rw [hm]

private theorem Alike.filter {a b : List String} (h : Alike a b) (p : String → Bool) : Alike (a.filter p) (b.filter p) := by
  unfold Alike at *
  rw [filter_dedup _ _ _ (Nat.le_refl _), filter_dedup _ _ _ (Nat.le_refl _), h]

private theorem dedup_twice (xs : List String) : Alike xs.eraseDups xs := by
  have key : ∀ (n : Nat) (xs : List String), xs.length ≤ n → xs.eraseDups.eraseDups = xs.eraseDups := by
    intro n
    induction n with
    | zero => intro xs h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp
    | succ n ih =>
      intro xs h
      cases xs with
      | nil => simp
      | cons x xs =>
        have hl : (xs.filter fun y => !y == x).length ≤ n := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
        rw [List.eraseDups_cons, List.eraseDups_cons, ← filter_dedup _ _ _ (Nat.le_refl _), List.filter_filter]
        simp only [Bool.and_self]
        rw [ih _ hl]
  exact key _ xs (Nat.le_refl _)

private theorem leaves_same : ∀ (q : Rel) {m m' : String → Option (List String)}, (∀ n, m' n = (m n).map List.eraseDups) → Alike (q.leaves m') (q.leaves m)
  | .scan n, m, m', h => by
    simp only [Rel.leaves, h n]
    cases m n with
    | none => rfl
    | some l => exact dedup_twice l
  | .values .., _, _, _ => rfl
  | .filter _ q, _, _, h | .project _ q, _, _, h | .agg _ _ q, _, _, h | .window _ _ _ _ q, _, _, h | .unnest _ _ q, _, _, h | .distinct q, _, _, h
  | .limit _ _ q, _, _, h | .call _ _ _ q, _, _, h | .rowwise _ _ _ _ q, _, _, h | .table _ _ q, _, _, h => leaves_same q h
  | .join _ _ _ _ l r, _, _, h | .union l r, _, _, h | .apply _ _ l r, _, _, h => (leaves_same l h).append (leaves_same r h)
  | .recur _ l r, _, _, h => (leaves_same l h).append ((leaves_same r fun n => by split <;> simp [h]).filter _)

/-- 意味: ビューごとの、もとのテーブルの名前。どの名前も 1 回だけ挙げる。新しいものが先。 -/
abbrev ViewBases := List (String × List String)

/-- 意味: `ms` が、ビュー `vs` のもとのテーブルの名前であること。 -/
def Views.RestOn (vs : Views) (ms : ViewBases) : Prop := ∀ n, ms.lookup n = (vs.lookup n).map (·.tables.eraseDups)

/-- 意味: ビューを開いた問い合わせが読むテーブルの名前。どの名前も 1 回だけ挙げる。`ms` は、ビューのもとのテーブルの名前。 -/
def Rel.bases (ms : ViewBases) (q : Rel) : List String := (q.leaves fun n => ms.lookup n).eraseDups

section
variable {vs : Views} {ms : ViewBases}

/-- 題名: 問い合わせと、読むビューのもとのテーブルから求めた名前の並びは、ビューをその場所に置いた計画のものと、順序も含めて同じである -/
theorem Rel.bases_eq (h : vs.RestOn ms) (q : Rel) : q.bases ms = (vs.plan q).tables.eraseDups := by
  unfold Rel.bases Views.plan
  rw [Rel.tables_inline]
  exact leaves_same (m := fun n => (vs.lookup n).map Rel.tables) q fun n => by rw [h n, Option.map_map]; rfl

theorem Views.RestOn.nil : Views.RestOn [] [] := fun _ => rfl

theorem Views.RestOn.cons (h : vs.RestOn ms) (n : String) (q : Rel) : Views.RestOn ((n, vs.plan q) :: vs) ((n, q.bases ms) :: ms) := by
  intro m
  simp only [List.lookup_cons]
  split
  · simp [Rel.bases_eq h]
  · exact h m

end

/-- 意味: 閉包の処理が読むテーブルの名前の並び。どの処理も読まないビューの読むものは、対象がそのビューであるときだけ数える。`ms` は、前のビューのもとのテーブル
の名前。文の条件が読むものは、条件が成り立つかどうかによらず数える。`Closure.reads` と同じ名前を挙げ、ビューは 1 度だけ見る。 -/
def Closure.sources (target : String) : ViewBases → Closure → List String
  | ms, [] => (ms.lookup target).getD []
  | ms, (n, .view q _) :: rest => sources target ((n, q.bases ms) :: ms) rest
  | ms, (_, .result q d) :: rest => d.readsBy (·.bases ms) q ++ sources target ms rest

theorem Closure.mem_sources {target t : String} : ∀ (nodes : Closure) {vs : Views} {ms : ViewBases}, vs.RestOn ms →
    (t ∈ sources target ms nodes ↔ t ∈ reads target vs nodes)
  | [], vs, ms, h => by
    simp only [sources, reads, h target]
    cases vs.lookup target <;> simp
  | (n, .view q _) :: rest, _, _, h => mem_sources rest (h.cons n q)
  | (_, .result q _) :: rest, _, _, h => by
    simp only [sources, reads, List.mem_append, Rel.bases_eq h, List.mem_eraseDups, mem_sources rest h]

/-- 題名: 実行は、処理が読むテーブルだけによる。エラーの無い実行は、ほかのテーブルの行を替えても、同じ結果を与える

`sources` は、結果に関わるテーブルを、1 つも落とさない。

変数:
* `nodes`、`target` — パイプラインのノードの並びと、対象の名前
* `db`、`db'` — 処理が読むテーブルの内容が同じ、2 つの入力 -/
theorem Closure.run_sources {E : RunWorld} {target : String} {nodes : Closure} {st : Nat → Step} {db db' : Database}
    (hd : ∀ n ∈ sources target [] nodes, db n = db' n) (he : (run E nodes target st db).errs = []) :
    run E nodes target st db' = run E nodes target st db :=
  run_reads (fun n hn => hd n ((mem_sources nodes .nil).2 hn)) he

/-! ## What is called -/

section
variable {p : Fn → Bool}

theorem Expr.usesAny_iff : ∀ {es : List Expr}, Expr.usesAny p es = true ↔ ∃ e ∈ es, e.uses p = true
  | [] => by simp [Expr.usesAny]
  | e :: es => by simp only [Expr.usesAny, Bool.or_eq_true, Expr.usesAny_iff (es := es), List.mem_cons, exists_eq_or_imp]

private theorem usesAny_append {es fs : List Expr} : Expr.usesAny p (es ++ fs) = true ↔ Expr.usesAny p es = true ∨ Expr.usesAny p fs = true := by
  simp only [Expr.usesAny_iff, List.mem_append, or_and_right, exists_or]

mutual
theorem Expr.conjs_uses : ∀ e : Expr, Expr.usesAny p e.conjs = true ↔ e.uses p = true
  | .conn false es => by unfold Expr.conjs; simp only [Expr.uses]; exact Expr.conjsAll_uses es
  | .conn true es => by simp [Expr.conjs, Expr.usesAny]
  | .lit t v => by unfold Expr.conjs; split <;> simp_all [Expr.usesAny, Expr.uses]
  | .col _ | .outer _ | .call .. | .safe .. | .ite .. | .ifNull .. => by simp [Expr.conjs, Expr.usesAny]
theorem Expr.conjsAll_uses : ∀ es : List Expr, Expr.usesAny p (Expr.conjsAll es) = true ↔ Expr.usesAny p es = true
  | [] => Iff.rfl
  | e :: es => by
    simp only [Expr.conjsAll, usesAny_append, Expr.usesAny, Bool.or_eq_true]
    rw [Expr.conjs_uses e, Expr.conjsAll_uses es]
end

mutual
theorem Expr.drop_uses (n : Nat) : ∀ e : Expr, (e.drop n).uses p = e.uses p
  | .col _ | .outer _ | .lit _ _ => rfl
  | .call _ as | .safe _ as | .conn _ as => by simp only [Expr.drop, Expr.uses, Expr.dropList_uses n as]
  | .ite c a b => by simp only [Expr.drop, Expr.uses, Expr.drop_uses n c, Expr.drop_uses n a, Expr.drop_uses n b]
  | .ifNull a b => by simp only [Expr.drop, Expr.uses, Expr.drop_uses n a, Expr.drop_uses n b]
theorem Expr.dropList_uses (n : Nat) : ∀ es : List Expr, Expr.usesAny p (Expr.dropList n es) = Expr.usesAny p es
  | [] => rfl
  | e :: es => by simp only [Expr.dropList, Expr.usesAny, Expr.drop_uses n e, Expr.dropList_uses n es]
end

private theorem on_uses (wl : Nat) (cs : List Expr) :
    (Expr.usesAny p (onLeft wl cs) = true ∨ Expr.usesAny p (onRight wl cs) = true ∨ Expr.usesAny p (onBoth wl cs) = true) ↔ Expr.usesAny p cs = true := by
  simp only [Expr.usesAny_iff, onLeft, onRight, onBoth, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨e, ⟨h, -⟩, hk⟩ | ⟨_, ⟨e, ⟨h, -⟩, rfl⟩, hk⟩ | ⟨e, ⟨h, -⟩, hk⟩)
    · exact ⟨e, h, hk⟩
    · exact ⟨e, h, Expr.drop_uses wl e ▸ hk⟩
    · exact ⟨e, h, hk⟩
  · rintro ⟨e, h, hk⟩
    by_cases h1 : e.colsAll (· < wl) = true
    · exact .inl ⟨e, ⟨h, h1⟩, hk⟩
    · by_cases h2 : e.colsAll (wl ≤ ·) = true
      · exact .inr (.inl ⟨_, ⟨e, ⟨h, by simp only [h1, h2]; rfl⟩, rfl⟩, (Expr.drop_uses wl e).symm ▸ hk⟩)
      · exact .inr (.inr ⟨e, ⟨h, by simp only [h1, h2]; rfl⟩, hk⟩)

private theorem where_uses (cs : List Expr) (q : Rel) : (Rel.where cs q).uses p = true ↔ q.uses p = true ∨ Expr.usesAny p cs = true := by
  cases cs with
  | nil => simp [Rel.where, Expr.usesAny]
  | cons c cs => simp only [Rel.where, Rel.uses, Expr.uses, Bool.or_eq_true, or_comm]

/-- 題名: 条件を下の場所に置いても、計画が呼び出す関数の種類は変わらない -/
theorem Rel.push_uses : ∀ (q : Rel) (cs : List Expr), (q.push cs).uses p = true ↔ q.uses p = true ∨ Expr.usesAny p cs = true
  | .filter e q, cs => by
    simp only [Rel.push, Rel.push_uses q, Rel.uses, usesAny_append, Bool.or_eq_true, Expr.conjs_uses, or_assoc, or_left_comm]
  | .join .inner wl wr on l r, cs => by
    have h := on_uses (p := p) wl (on.conjs ++ cs)
    rw [usesAny_append, Expr.conjs_uses] at h
    simp only [Rel.push, Rel.uses, Bool.or_eq_true, Rel.push_uses l, Rel.push_uses r, Expr.uses]
    grind
  | .join .left wl wr on l r, cs | .join .full wl wr on l r, cs | .union l r, cs | .recur _ l r, cs => by
    simp only [Rel.push, where_uses, Rel.uses, Bool.or_eq_true, Rel.push_uses l, Rel.push_uses r, Expr.usesAny, Bool.false_eq_true, or_false]
  | .scan _, cs | .values .., cs => by simp only [Rel.push, where_uses]
  | .project _ q, cs | .agg _ _ q, cs | .window _ _ _ _ q, cs | .unnest _ _ q, cs | .distinct q, cs | .limit _ _ q, cs
  | .call _ _ _ q, cs | .rowwise _ _ _ _ q, cs | .table _ _ q, cs => by
    simp only [Rel.push, where_uses, Rel.uses, Bool.or_eq_true, Rel.push_uses q, Expr.usesAny, Bool.false_eq_true, or_false]
  | .apply _ _ sub q, cs => by
    simp only [Rel.push, where_uses, Rel.uses, Bool.or_eq_true, Rel.push_uses q, Rel.push_uses sub, Expr.usesAny, Bool.false_eq_true, or_false]

end

/-- What is asked of a plan part by part: the answer for a plan is yes if it is yes for some operator, and a view answers for the place where it is read. -/
theorem recur_reads {P : Rel → Prop} {v : String → Option Rel} (r : Rel) :
    (∃ n ∈ r.tables, ∃ q, (if n = workName then none else v n) = some q ∧ P q) ↔ ∃ n ∈ r.tables.filter fun n => decide (n ≠ workName), ∃ q, v n = some q ∧ P q := by
  constructor
  · rintro ⟨n, hn, q, hq, hk⟩
    by_cases he : n = workName
    · simp [he] at hq
    · exact ⟨n, List.mem_filter.2 ⟨hn, by simpa using he⟩, q, by simpa only [he, ↓reduceIte] using hq, hk⟩
  · rintro ⟨n, hn, q, hq, hk⟩
    obtain ⟨hn, he⟩ := List.mem_filter.1 hn
    have he : n ≠ workName := of_decide_eq_true he
    exact ⟨n, hn, q, by simpa only [he, ↓reduceIte] using hq, hk⟩

theorem Rel.uses_inline {p : Fn → Bool} : ∀ (q : Rel) (v : String → Option Rel),
    (q.inline v).uses p = true ↔ q.uses p = true ∨ ∃ n ∈ q.tables, ∃ r, v n = some r ∧ r.uses p = true
  | .scan n, v => by
    show ((v n).getD (.scan n)).uses p = true ↔ _
    cases h : v n <;> simp [Rel.uses, Rel.tables, h]
  | .values .., _ => by simp [Rel.inline, Rel.uses, Rel.tables]
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => by
    simp only [Rel.inline, Rel.uses, Rel.tables, Bool.or_eq_true, Rel.uses_inline q, or_assoc]
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by
    simp only [Rel.inline, Rel.uses, Rel.tables, Bool.or_eq_true, List.mem_append, Rel.uses_inline l, Rel.uses_inline r, or_and_right, exists_or]
    simp only [or_assoc, or_left_comm]
  | .recur _ l r, v => by
    simp only [Rel.inline, Rel.uses, Rel.tables, Bool.or_eq_true, List.mem_append, Rel.uses_inline l, Rel.uses_inline r,
      recur_reads (P := fun q => q.uses p = true) r, or_and_right, exists_or]
    simp only [or_assoc, or_left_comm]

/-- 意味: ビューごとの、ある問いへの答え。新しいものが先。 -/
abbrev ViewMarks := List (String × Bool)

/-- 意味: `us` が、ビュー `vs` の計画についての問い `f` の答えであること。 -/
def Views.Marked (f : Rel → Bool) (vs : Views) (us : ViewMarks) : Prop := ∀ n, us.lookup n = (vs.lookup n).map f

/-- 意味: 問い合わせ自身か、読むビューのどれかについて、答えが「はい」であること。`own` は、問い合わせ自身についての答え。 -/
def Rel.marked (us : ViewMarks) (own : Bool) (q : Rel) : Bool := own || q.tables.any fun n => (us.lookup n).getD false

section
variable {p : Fn → Bool} {vs : Views} {us : ViewMarks}

theorem Rel.marked_iff {f : Rel → Bool} (h : vs.Marked f us) {own : Bool} (q : Rel) :
    q.marked us own = true ↔ own = true ∨ ∃ n ∈ q.tables, ∃ r, vs.lookup n = some r ∧ f r = true := by
  simp only [Rel.marked, Bool.or_eq_true, List.any_eq_true]
  refine or_congr_right (exists_congr fun n => and_congr_right fun _ => ?_)
  rw [h n]; cases vs.lookup n <;> simp

theorem Views.Marked.nil {f : Rel → Bool} : Views.Marked f [] [] := fun _ => rfl

theorem Views.Marked.cons {f : Rel → Bool} (h : vs.Marked f us) (n : String) {r : Rel} {b : Bool} (hb : f r = b) : Views.Marked f ((n, r) :: vs) ((n, b) :: us) := by
  intro m
  simp only [List.lookup_cons]
  split
  · simp [hb]
  · exact h m

/-- 意味: ビューを開いた問い合わせが、`p` の成り立つ関数を呼び出すこと。`us` は、ビューについての答え。 -/
def Rel.usesOver (p : Fn → Bool) (us : ViewMarks) (q : Rel) : Bool := q.marked us (q.uses p)

/-- 題名: 問い合わせと、読むビューについての答えから求めた、関数を呼び出すかどうかは、ビューをその場所に置いた計画のものと同じである -/
theorem Rel.uses_plan (h : vs.Marked (Rel.uses p) us) (q : Rel) : (vs.plan q).uses p = q.usesOver p us :=
  Bool.eq_iff_iff.2 ((Rel.uses_inline q _).trans (Rel.marked_iff h q).symm)

theorem Rel.placed_uses (q : Rel) : (q.push []).uses p = q.uses p := Bool.eq_iff_iff.2 ((Rel.push_uses q []).trans (by simp [Expr.usesAny]))

end

/-! ## The statements that read the clock -/

namespace Stages

/-- 意味: `Stages.clocked` の一覧を、ビューごとに 1 回だけ調べて求めたもの。`us` は、前のビューが現在の日付か時刻を求めるか。 -/
def clockedOver : ViewMarks → Stages → List (String × String)
  | _, [] => []
  | us, (n, .view q _) :: rest => clockedOver ((n, q.usesOver Fn.readsClock us) :: us) rest
  | us, (n, .result q _) :: rest => own us n [(n, q)] ++ clockedOver us rest
  | us, (n, .cached q _) :: rest => own us n [(refreshOf n, q)] ++ clockedOver ((n, q.usesOver Fn.readsClock us) :: us) rest
  | us, (n, .script s _) :: rest => own us n (s.map fun x => (x.1, x.2.rel)) ++ clockedOver us rest
  | us, (n, .update u) :: rest => own us n ((u.create ++ u.update ++ u.refresh.getD []).map fun x => (x.1, x.2.rel)) ++ clockedOver us rest
where own (us : ViewMarks) (n : String) (qs : List (String × Rel)) : List (String × String) :=
  (qs.filter fun x => x.2.usesOver Fn.readsClock us).map fun x => (n, x.1)

/-- 意味: ノードの並びの後の、ビューが現在の日付か時刻を求めるか。 -/
def clockViews : ViewMarks → Stages → ViewMarks
  | us, [] => us
  | us, (n, .view q _) :: rest | us, (n, .cached q _) :: rest => clockViews ((n, q.usesOver Fn.readsClock us) :: us) rest
  | us, _ :: rest => clockViews us rest

/-- 意味: `Stages.clocked` と同じ一覧。どのビューも 1 回だけ調べる。 -/
def clockedBy (es : Stages) (target : String) : List (String × String) :=
  if es.states = [] ∧ (es.closure fun _ => ⟨true, false⟩).all (·.2.isView) = true then
    if ((clockViews [] es).lookup target).getD false then [(target, target)] else []
  else (clockedOver [] es).eraseDups

private theorem own_eq {vs : Views} {us : ViewMarks} (h : vs.Marked (Rel.uses Fn.readsClock) us) (n : String) (qs : List (String × Rel)) :
    clockedOver.own us n qs = clocked.go.own vs n qs := by
  unfold clockedOver.own clocked.go.own
  refine congrArg _ (List.filter_congr fun x _ => ?_)
  rw [Rel.placed_uses, Rel.uses_plan h]

private theorem clockedOver_eq : ∀ (es : Stages) {vs : Views} {us : ViewMarks}, vs.Marked (Rel.uses Fn.readsClock) us → clockedOver us es = clocked.go vs es
  | [], _, _, _ => rfl
  | (n, .view q _) :: rest, _, _, h => clockedOver_eq rest (h.cons n (Rel.uses_plan h q))
  | (n, .cached q _) :: rest, _, _, h => by
    simp only [clockedOver, clocked.go, own_eq h, clockedOver_eq rest (h.cons n (Rel.uses_plan h q))]
  | (n, .result q _) :: rest, _, _, h | (n, .script s _) :: rest, _, _, h | (n, .update _) :: rest, _, _, h => by
    simp only [clockedOver, clocked.go, own_eq h, clockedOver_eq rest h]

private theorem segment_views (vs : Views) (rest : Closure) : ∀ s : Segment, Closure.views vs (s.closure ++ rest) = Closure.views vs rest
  | [] => rfl
  | _ :: s => segment_views vs rest s

private theorem clockViews_marked (p : String → Branch) : ∀ (es : Stages) {vs : Views} {us : ViewMarks}, vs.Marked (Rel.uses Fn.readsClock) us →
    (Closure.views vs (es.closure p)).Marked (Rel.uses Fn.readsClock) (clockViews us es)
  | [], _, _, h => h
  | (n, .view q _) :: rest, _, _, h | (n, .cached q _) :: rest, _, _, h => clockViews_marked p rest (h.cons n (Rel.uses_plan h q))
  | (n, .result q _) :: rest, _, _, h => clockViews_marked p rest h
  | (n, .script s _) :: rest, vs, _, h => by
    rw [closure_cons]
    show (Closure.views vs (s.closure ++ closure rest p)).Marked _ _
    rw [segment_views]; exact clockViews_marked p rest h
  | (n, .update u) :: rest, vs, _, h => by
    rw [closure_cons]
    show (Closure.views vs ((u.segment (p n)).closure ++ closure rest p)).Marked _ _
    rw [segment_views]; exact clockViews_marked p rest h

/-- 題名: どのビューも 1 回だけ調べて求めた、現在の日付や時刻を求める文の一覧は、定義どおりの一覧と同じである

**The compiled program looks at every view once**, in the place of the plans with the views in them. -/
@[csimp] theorem clocked_eq_by : @clocked = @clockedBy := by
  funext es target
  unfold clocked clockedBy
  split
  · rename_i he
    have hm := clockViews_marked (fun _ => ⟨true, false⟩) es .nil target
    simp only [Closure.readsClock, Closure.plans, he.2, ↓reduceIte, hm]
    cases (Closure.views [] (es.closure fun _ => ⟨true, false⟩)).lookup target with
    | none => rfl
    | some q => simp only [Option.all_some, Option.map_some, Option.getD_some, Bool.not_not, Rel.placed_uses]
  · rw [clockedOver_eq es .nil]

/-! ## What a full refresh reads, against the creation -/

/-- 意味: 文の並びと、文の条件が読むテーブルの名前。`ms` は、ビューのもとのテーブルの名前。 -/
def segmentReads (ms : ViewBases) (s : Segment) : List String := s.flatMap fun x => x.2.delivery.readsBy (·.bases ms) x.2.rel

/-- 意味: ノード `n` の全件更新の文が、名前 `rs` のうち、作成の文と同じものを読むこと。テーブルが前にあってもなくてもである。ほかのノードの文は見ない。`ms` は、
前のビューのもとのテーブルの名前。 -/
def refreshReads (rs : List String) (n : String) : ViewBases → Stages → Bool
  | _, [] => true
  | ms, (m, .view q _) :: es | ms, (m, .cached q _) :: es => refreshReads rs n ((m, q.bases ms) :: ms) es
  | ms, (m, .update u) :: es => (m != n || [true, false].all fun b => rs.all fun r =>
      (segmentReads ms (u.segment ⟨b, true⟩)).contains r == (segmentReads ms u.create).contains r) && refreshReads rs n ms es
  | ms, (_, .result ..) :: es | ms, (_, .script ..) :: es => refreshReads rs n ms es

private theorem sources_segment (target : String) (ms : ViewBases) (rest : Closure) : ∀ s : Segment,
    Closure.sources target ms (s.closure ++ rest) = segmentReads ms s ++ Closure.sources target ms rest
  | [] => rfl
  | x :: s => (congrArg (x.2.rel.bases ms ++ x.2.delivery.reads ++ ·) (sources_segment target ms rest s)).trans (List.append_assoc ..).symm

/-- 題名: 全件更新の文が、名前のうち作成の文と同じものを読むなら、ほかのテーブルの場合が何であっても、パイプラインの読むものは、その名前については変わらない

変数:
* `rs` — 名前。例: `raw.orders@mart.log`
* `n` — 実行の前の内容を持つノード。例: `mart.log`
* `p`、`q` — `n` の全件更新の場合と、作成の場合。ほかのノードの場合は同じ
* `target`、`ms` — 対象と、前のビューのもとのテーブルの名前 -/
theorem refresh_sources {rs : List String} {n target : String} {p q : String → Branch} (hp : (p n).refresh = true) (hq : q n = ⟨false, false⟩)
    (hpq : ∀ m, m ≠ n → q m = p m) : ∀ (es : Stages) {ms : ViewBases}, refreshReads rs n ms es = true →
      ∀ r ∈ rs, r ∈ Closure.sources target ms (es.closure p) ↔ r ∈ Closure.sources target ms (es.closure q)
  | [], _, _, _, _ => .rfl
  | (m, .view v _) :: es, _, h, r, hr => refresh_sources hp hq hpq es h r hr
  | (m, .cached v _) :: es, _, h, r, hr => by
    refine (List.mem_append (s := _ ++ _)).trans (.trans ?_ (List.mem_append (s := _ ++ _)).symm)
    exact or_congr_right (refresh_sources hp hq hpq es h r hr)
  | (m, .result v _) :: es, _, h, r, hr => by
    refine (List.mem_append (s := _ ++ _)).trans (.trans ?_ (List.mem_append (s := _ ++ _)).symm)
    exact or_congr_right (refresh_sources hp hq hpq es h r hr)
  | (m, .script s _) :: es, ms, h, r, hr => by
    rw [closure_cons, closure_cons]
    show r ∈ Closure.sources target ms (s.closure ++ _) ↔ r ∈ Closure.sources target ms (s.closure ++ _)
    rw [sources_segment, sources_segment, List.mem_append, List.mem_append]
    exact or_congr_right (refresh_sources hp hq hpq es h r hr)
  | (m, .update u) :: es, ms, h, r, hr => by
    simp only [refreshReads, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at h
    rw [closure_cons, closure_cons]
    show r ∈ Closure.sources target ms ((u.segment (p m)).closure ++ _) ↔ r ∈ Closure.sources target ms ((u.segment (q m)).closure ++ _)
    rw [sources_segment, sources_segment, List.mem_append, List.mem_append]
    refine or_congr ?_ (refresh_sources hp hq hpq es h.2 r hr)
    by_cases hm : m = n
    · subst hm
      have h := h.1.resolve_left (fun h => h rfl) (p m).present (by cases (p m).present <;> simp) r hr
      rw [show (⟨(p m).present, true⟩ : Branch) = p m from hp ▸ rfl] at h
      rw [hq, show u.segment ⟨false, false⟩ = u.create from rfl, ← List.contains_iff_mem, ← List.contains_iff_mem, h]
    · rw [hpq m hm]

end Stages

end Flowtract.GoogleSql.Core
