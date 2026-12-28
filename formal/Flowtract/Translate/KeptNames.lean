import Flowtract.Translate.Step

/-!
# Flowtract.Translate.KeptNames — how many names the checks of views keep

With the views in place, a query can name a table twice as often with every layer of views. The checks that follow the views of a
pipeline (`momentsInBy`, `readInBy`, `Stages.refreshReads`, `Closure.sources`) therefore keep, for each view, the names of the tables below it, every name
once (`Rel.bases`). Shown here: no such list is longer than the number of different names written in the queries of the pipeline,
`(namesIn es).length`, however the views stand above one another, and without a premise about the pipeline.

* `basesAfter_length`: the lists kept after any number of nodes. That the earlier lists are small is part of the induction, not a premise.
* `bases_length`: the list made for a query that is looked at.
* `momentsInBy_append`, `readInBy_append`, `refreshReads_append`, `sources_append`: `basesAfter` is what these functions carry. Each of them, given a pipeline
  in two parts, goes on in the second part with the lists `basesAfter` gives for the first.
* `momentsInBy_small`, `readInBy_small`: both together, for the functions as they are run.
* `Closure.basesAfter_length`: the same for `Closure.sources`, which speaks about a pipeline in one case.
* `viewReach_length`, `viewBases_length`, `viewRefersBy_length`: the other lists of this kind.

**From `step` to here.** `step` calls `run`, `run` calls `finished`, and `finished` calls `pastFault?` with the converted nodes; `pastFault?` calls
`momentsInBy` with no list kept, and `oneMoment`, in whose place the compiled program runs `oneMomentBy` (`oneMoment_eq_by`), which calls `readInBy` with
none. `assess` calls the same `pastFault?` (`Assess.finished`). The theorems hold for every pipeline, so nothing about these callers is used.

**Not shown.** The list made on the way, before equal names are dropped (`Rel.leaves`), can be longer: one list for each name the query writes. Lengths of lists
are no measurements of time or memory. That two functions are equal says nothing about how they compute: what ties the bound to the
functions is that the proofs of the `_append` theorems unfold them.
-/

namespace Flowtract.GoogleSql.Core

/-- What a query reads with the views in place are names it writes itself, or names below the views. -/
theorem Rel.leaves_within : ∀ (q : Rel) {P : String → Prop} {m : String → Option (List String)}, (∀ x ∈ q.tables, P x) → (∀ n l, m n = some l → ∀ x ∈ l, P x) →
    ∀ x ∈ q.leaves m, P x
  | .scan n, _, m, hq, hm, x, h => by
    simp only [Rel.leaves] at h
    cases e : m n with
    | none => rw [e] at h; exact hq x h
    | some l => rw [e] at h; exact hm n l e x h
  | .values .., _, _, _, _, _, h => nomatch h
  | .filter _ q, _, _, hq, hm, x, h | .project _ q, _, _, hq, hm, x, h | .agg _ _ q, _, _, hq, hm, x, h | .window _ _ _ _ q, _, _, hq, hm, x, h
  | .unnest _ _ q, _, _, hq, hm, x, h | .distinct q, _, _, hq, hm, x, h | .limit _ _ q, _, _, hq, hm, x, h | .call _ _ _ q, _, _, hq, hm, x, h
  | .rowwise _ _ _ _ q, _, _, hq, hm, x, h | .table _ _ q, _, _, hq, hm, x, h => leaves_within q hq hm x h
  | .join _ _ _ _ l r, _, _, hq, hm, x, h | .union l r, _, _, hq, hm, x, h | .apply _ _ l r, _, _, hq, hm, x, h =>
    (List.mem_append.1 h).elim (leaves_within l (fun y hy => hq y (List.mem_append_left _ hy)) hm x) (leaves_within r (fun y hy => hq y (List.mem_append_right _ hy)) hm x)
  | .recur _ l r, P, m, hq, hm, x, h => by
    rcases List.mem_append.1 h with h | h
    · exact leaves_within l (fun y hy => hq y (List.mem_append_left _ hy)) hm x h
    · obtain ⟨h, hw⟩ := List.mem_filter.1 h
      refine (leaves_within r (P := fun y => y = workName ∨ P y) (fun y hy => ?_) (fun n l e y hy => ?_) x h).resolve_left (of_decide_eq_true hw)
      · exact Decidable.or_iff_not_imp_left.2 fun e => hq y (List.mem_append_right _ (List.mem_filter.2 ⟨hy, decide_eq_true e⟩))
      · split at e
        · cases e
        · exact .inr (hm n l e y hy)

/-- 意味: `ms` のどの並びも、同じ名前を 2 度挙げず、`T` の名前だけを挙げること。後のビューに隠れて、もう引かれない並びも含む。 -/
def ViewBases.Within (T : List String) (ms : ViewBases) : Prop := ∀ y ∈ ms, y.2.Nodup ∧ ∀ x ∈ y.2, x ∈ T

theorem ViewBases.Within.lookup {T : List String} {ms : ViewBases} (h : ms.Within T) {n x : String} (hx : x ∈ (ms.lookup n).getD []) : x ∈ T := by
  cases e : ms.lookup n with
  | none => rw [e] at hx; cases hx
  | some l =>
    rw [e] at hx
    obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e
    exact (h (n, l) (by simp)).2 x hx

theorem Rel.bases_within {T : List String} {ms : ViewBases} (h : ms.Within T) (q : Rel) (hq : ∀ x ∈ q.tables, x ∈ T) :
    (q.bases ms).Nodup ∧ ∀ x ∈ q.bases ms, x ∈ T := by
  refine ⟨nodup_eraseDups _ _ (Nat.le_refl _), fun x hx => q.leaves_within hq (fun n l e x hx => h.lookup (n := n) (by rw [e]; exact hx)) x (List.mem_eraseDups.1 hx)⟩

/-- 意味: ノードの並びを見た後で持つ、ビューごとのもとのテーブルの名前。`ms` は、その前に持つもの。 -/
def basesAfter : ViewBases → Stages → ViewBases
  | ms, [] => ms
  | ms, (n, .view q _) :: es | ms, (n, .cached q _) :: es => basesAfter ((n, q.bases ms) :: ms) es
  | ms, _ :: es => basesAfter ms es

theorem Stages.refreshReads_append (rs : List String) (n : String) : ∀ (es fs : Stages) (ms : ViewBases),
    refreshReads rs n ms (es ++ fs) = (refreshReads rs n ms es && refreshReads rs n (basesAfter ms es) fs)
  | [], _, _ => rfl
  | (_, .view ..) :: es, fs, _ | (_, .cached ..) :: es, fs, _ | (_, .result ..) :: es, fs, _ | (_, .script ..) :: es, fs, _ => refreshReads_append rs n es fs _
  | (_, .update _) :: es, fs, ms => (congrArg _ (refreshReads_append rs n es fs ms)).trans (Bool.and_assoc ..).symm

/-- 意味: `basesAfter` と同じものを、場合を 1 つに決めたパイプラインについて求めたもの。 -/
def Closure.basesAfter : ViewBases → Closure → ViewBases
  | ms, [] => ms
  | ms, (n, .view q _) :: es => basesAfter ((n, q.bases ms) :: ms) es
  | ms, _ :: es => basesAfter ms es

theorem Closure.sources_append (target : String) : ∀ (es fs : Closure) (ms : ViewBases),
    ∃ l, sources target ms (es ++ fs) = l ++ sources target (basesAfter ms es) fs
  | [], _, _ => ⟨[], rfl⟩
  | (_, .view ..) :: es, fs, _ => sources_append target es fs _
  | (_, .result q d) :: es, fs, ms =>
    have ⟨l, h⟩ := sources_append target es fs ms
    ⟨d.readsBy (·.bases ms) q ++ l, (congrArg _ h).trans (List.append_assoc ..).symm⟩

/-- 意味: 場合を 1 つに決めたパイプラインの問い合わせに書かれた、テーブルとビューの名前。どの名前も 1 回だけ挙げる。 -/
def Closure.namesIn (es : Closure) : List String := (es.flatMap fun x => match x.2 with | .result q _ | .view q _ => q.tables).eraseDups

/-- 題名: 閉包の処理が読むテーブルを求める間、ビューごとに持つ名前の数は、見終わったノードの問い合わせに書かれた、異なる名前の数を超えない -/
theorem Closure.basesAfter_length (es : Closure) : ∀ y ∈ basesAfter [] es, y.2.length ≤ (namesIn es).length := by
  have within {T : List String} : ∀ (es : Closure) {ms : ViewBases}, ms.Within T → (∀ x ∈ es, ∀ q c, x.2 = .view q c → ∀ t ∈ q.tables, t ∈ T) →
      (basesAfter ms es).Within T := by
    intro es
    induction es with
    | nil => exact fun h _ => h
    | cons x es ih =>
      obtain ⟨n, x⟩ := x
      intro ms h hT
      cases x with
      | view q c => exact ih (List.forall_mem_cons.2 ⟨Rel.bases_within h q (hT _ (.head _) q c rfl), h⟩) fun x hx => hT x (.tail _ hx)
      | result q c => exact ih h fun x hx => hT x (.tail _ hx)
  intro y hy
  have := within (T := namesIn es) es (ms := []) nofun (fun x hx q c e t ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, hx, by rw [e]; exact ht⟩)) y hy
  exact this.1.length_le_of_subset this.2

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate

open GoogleSql.Core (Rel Stage Stages Closure ViewBases basesAfter)

/-- 意味: パイプラインの問い合わせに書かれた、テーブルとビューの名前。どの名前も 1 回だけ挙げる。 -/
def namesIn (es : Stages) : List String := (es.flatMap fun x => (runsOf x.2).flatten.flatMap Rel.tables).eraseDups

theorem mem_namesIn {es : Stages} {x : String × Stage} (hx : x ∈ es) {q : Rel} (hq : q ∈ (runsOf x.2).flatten) : ∀ t ∈ q.tables, t ∈ namesIn es :=
  fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨q, hq, ht⟩⟩)

theorem basesAfter_within {T : List String} : ∀ (es : Stages) {ms : ViewBases}, ms.Within T → (∀ x ∈ es, ∀ q ∈ (runsOf x.2).flatten, ∀ t ∈ q.tables, t ∈ T) →
    (basesAfter ms es).Within T
  | [], _, h, _ => h
  | (_, .view q _) :: es, _, h, hT | (_, .cached q _) :: es, _, h, hT =>
    basesAfter_within es (List.forall_mem_cons.2 ⟨Rel.bases_within h q (hT _ (.head _) q (by simp [runsOf])), h⟩) fun x hx => hT x (.tail _ hx)
  | (_, .result ..) :: es, _, h, hT | (_, .script ..) :: es, _, h, hT | (_, .update _) :: es, _, h, hT => basesAfter_within es h fun x hx => hT x (.tail _ hx)

section
variable {es pre post : Stages}

private theorem before_within (h : es = pre ++ post) : (basesAfter [] pre).Within (namesIn es) :=
  basesAfter_within pre nofun fun _ hx _ hq => mem_namesIn (h ▸ List.mem_append_left _ hx) hq

/-- 題名: ビューの検査がビューごとに持つ名前の数は、パイプラインの問い合わせに書かれた、異なる名前の数を超えない

変数:
* `es` — パイプラインのノードの並び
* `pre`、`post` — その並びの、見終わった部分と、残りの部分
* `y` — ビューの名前と、そのもとのテーブルの名前 -/
theorem basesAfter_length (h : es = pre ++ post) : ∀ y ∈ basesAfter [] pre, y.2.length ≤ (namesIn es).length := fun y hy =>
  have := before_within h y hy
  this.1.length_le_of_subset this.2

/-- 題名: 見ている問い合わせについて求める名前の数も、パイプラインの問い合わせに書かれた、異なる名前の数を超えない -/
theorem bases_length (h : es = pre ++ post) {x : String × Stage} (hx : x ∈ es) {q : Rel} (hq : q ∈ (runsOf x.2).flatten) :
    (q.bases (basesAfter [] pre)).length ≤ (namesIn es).length :=
  have := Rel.bases_within (before_within h) q (mem_namesIn hx hq)
  this.1.length_le_of_subset this.2

end

/-- `momentsInBy` goes on with the lists of `basesAfter`. -/
theorem momentsInBy_append (moved : List String) : ∀ (es fs : Stages) (ms : ViewBases),
    momentsInBy moved ms (es ++ fs) = (momentsInBy moved ms es).or (momentsInBy moved (basesAfter ms es) fs)
  | [], _, _ => rfl
  | (_, .view ..) :: es, fs, _ | (_, .cached ..) :: es, fs, _ | (_, .result ..) :: es, fs, _ | (_, .script ..) :: es, fs, _ | (_, .update _) :: es, fs, _ =>
    (congrArg _ (momentsInBy_append moved es fs _)).trans Option.or_assoc.symm

/-- `readInBy` goes on with the lists of `basesAfter`. -/
theorem readInBy_append (n : String) : ∀ (es fs : Stages) (ms : ViewBases), readInBy n ms (es ++ fs) = readInBy n ms es + readInBy n (basesAfter ms es) fs
  | [], _, _ => (Nat.zero_add _).symm
  | (_, .view ..) :: es, fs, _ => readInBy_append n es fs _
  | (_, .cached ..) :: es, fs, _ | (_, .result ..) :: es, fs, _ | (_, .script ..) :: es, fs, _ | (_, .update _) :: es, fs, _ =>
    (congrArg _ (readInBy_append n es fs _)).trans (Nat.add_assoc ..).symm

/-- 題名: 同じテーブルを 2 つ以上の時点で読む文を探す検査は、どのノードに進むときも、ビューごとに、書かれた異なる名前の数以下の名前だけを持つ

変数:
* `moved` — 検査に渡す、入力テーブルとノードの名前
* `pre`、`x`、`post` — パイプラインのノードの並びの、見終わった部分、次のノード、その後の部分 -/
theorem momentsInBy_small (moved : List String) (pre : Stages) (x : String × Stage) (post : Stages) :
    momentsInBy moved [] (pre ++ x :: post) = (momentsInBy moved [] pre).or (momentsInBy moved (basesAfter [] pre) (x :: post)) ∧
      (∀ y ∈ basesAfter [] pre, y.2.length ≤ (namesIn (pre ++ x :: post)).length) ∧
        ∀ q ∈ (runsOf x.2).flatten, (q.bases (basesAfter [] pre)).length ≤ (namesIn (pre ++ x :: post)).length :=
  ⟨momentsInBy_append moved pre _ [], basesAfter_length rfl, fun _ => bases_length rfl (by simp)⟩

/-- 題名: 過去の版を読む文を数える検査は、どのノードに進むときも、ビューごとに、書かれた異なる名前の数以下の名前だけを持つ

変数:
* `n` — 過去の版の名前
* `pre`、`x`、`post` — パイプラインのノードの並びの、見終わった部分、次のノード、その後の部分 -/
theorem readInBy_small (n : String) (pre : Stages) (x : String × Stage) (post : Stages) :
    readInBy n [] (pre ++ x :: post) = readInBy n [] pre + readInBy n (basesAfter [] pre) (x :: post) ∧
      (∀ y ∈ basesAfter [] pre, y.2.length ≤ (namesIn (pre ++ x :: post)).length) ∧
        ∀ q ∈ (runsOf x.2).flatten, (q.bases (basesAfter [] pre)).length ≤ (namesIn (pre ++ x :: post)).length :=
  ⟨readInBy_append n pre _ [], basesAfter_length rfl, fun _ => bases_length rfl (by simp)⟩

/-! ## The other lists of names below the views

`step` makes two more lists of this kind: `viewReach` (the names of the readings, `readers?`) and `viewBases` (a materialized view that may answer with older
rows, `staleFault?`). The premises of an answer need `viewRefersBy` (`repeated`, in whose place the compiled program runs `repeatedBy`; `repeated_run`). Each
function returns its lists, so the bound can be said of the result. -/

/-- 題名: 読み取りに名前を付けるためにビューごとに持つ名前の数は、ビューの問い合わせに書かれた、異なる名前の数を超えない -/
theorem viewReach_length (es : GoogleSql.Tree.Stages) :
    ∀ y ∈ viewReach es, y.2.length ≤ (es.flatMap fun e => e.2.query?.toList.flatMap (·.scan.mentions)).eraseDups.length := by
  suffices h : ViewBases.Within (es.flatMap fun e => e.2.query?.toList.flatMap (·.scan.mentions)).eraseDups (viewReach es) from
    fun y hy => (h y hy).1.length_le_of_subset (h y hy).2
  unfold viewReach
  refine List.foldlRecOn (motive := ViewBases.Within _) es _ nofun fun vs h e he => ?_
  split
  · rename_i s hs
    refine List.forall_mem_cons.2 ⟨⟨GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _), fun x hx => ?_⟩, h⟩
    obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨e, he, by simpa [hs] using hm⟩)
    · exact h.lookup hx
  · exact h

/-- 題名: 古い行を返しうるビューの検査がビューごとに持つ名前の数は、ノードが読む、異なる名前の数を超えない -/
theorem viewBases_length (done : List Done) : ∀ y ∈ viewBases done, y.2.length ≤ (done.flatMap (·.reads)).eraseDups.length := by
  suffices h : ViewBases.Within (done.flatMap (·.reads)).eraseDups (viewBases done) from fun y hy => (h y hy).1.length_le_of_subset (h y hy).2
  unfold viewBases
  refine List.foldlRecOn (motive := ViewBases.Within _) done _ nofun fun vs h d hd => ?_
  split
  · refine List.forall_mem_cons.2 ⟨⟨GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _), fun x hx => ?_⟩, h⟩
    obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
    cases e : vs.lookup m with
    | none =>
      rw [e] at hx
      exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨d, hd, List.mem_singleton.1 hx ▸ hm⟩)
    | some l => exact h.lookup (n := m) (by rw [e] at hx ⊢; exact hx)
  · exact h

private theorem length_le_twice : ∀ (T : List String) {l : List String}, (∀ t, l.count t ≤ 2) → (∀ x ∈ l, x ∈ T) → l.length ≤ 2 * T.length
  | [], l, _, h => by cases l with | nil => simp | cons x _ => exact nomatch h x (.head _)
  | t :: T, l, hc, h => by
    have hr := length_le_twice T (l := l.filter (· != t)) (fun x => Nat.le_trans (List.filter_sublist.count_le x) (hc x)) fun x hx => by
      obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
      exact (List.mem_cons.1 (h x hx)).resolve_left (bne_iff_ne.1 hn)
    have hl := List.length_eq_countP_add_countP (l := l) (· == t)
    have : l.countP (fun a => decide ¬(a == t) = true) = (l.filter (· != t)).length := by
      rw [← List.countP_eq_length_filter]; exact List.countP_congr fun x _ => by simp
    have := hc t
    rw [List.length_cons]; simp only [List.count] at this; omega

private theorem mem_upToTwice {x : String} {l : List String} (h : x ∈ Delivered.upToTwice l) : x ∈ l := by
  have := Delivered.upToTwice_count x l
  have h := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

/-- 題名: 2 度以上の参照を探す検査がビューごとに持つ名前の数は、パイプラインの問い合わせに書かれた、異なる名前の数の 2 倍を超えない -/
theorem viewRefersBy_length (d : Delivered) : ∀ y ∈ d.viewRefersBy, y.2.length ≤ 2 * (namesIn d.stages).length := by
  suffices h : ∀ y ∈ d.viewRefersBy, (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages from
    fun y hy => length_le_twice _ (h y hy).1 (h y hy).2
  unfold Delivered.viewRefersBy
  refine List.foldlRecOn (motive := fun vs : ViewBases => ∀ y ∈ vs, (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages) d.nodes _ nofun fun vs h n hn => ?_
  have one (q : Rel) (hq : q ∈ (runsOf n.stage).flatten) : ∀ y ∈ (n.name, Delivered.upToTwice (Delivered.refers vs q)) :: vs,
      (∀ t, y.2.count t ≤ 2) ∧ ∀ x ∈ y.2, x ∈ namesIn d.stages := by
    refine List.forall_mem_cons.2 ⟨⟨fun t => ?_, fun x hx => ?_⟩, h⟩
    · rw [Delivered.upToTwice_count]; omega
    · obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 (mem_upToTwice hx)
      cases e : vs.lookup m with
      | none =>
        rw [e] at hl
        exact mem_namesIn (x := (n.name, n.stage)) (List.mem_map.2 ⟨n, hn, rfl⟩) hq x (List.mem_singleton.1 hl ▸ hm)
      | some l =>
        rw [e] at hl
        obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 e
        exact (h (m, l) (by simp)).2 x hl
  cases hs : n.stage with
  | view q _ | cached q _ => exact one q (by simp [hs, runsOf])
  | _ => exact h

end Flowtract.Translate
