import Flowtract.GoogleSql.Core.Places

/-!
# Flowtract.GoogleSql.Core.Alike — two results that differ only in columns nobody reads

`Den.Alike R d d'`: the rows of `d` and `d'` agree in the columns `R`, one by one, also the early ones, and both succeed alike, with the same errors. Every operator turns inputs
that are alike in the columns it reads into results that are alike (`Alike.filter`, `Alike.join`, …). What the engine chooses may have to follow the other content (which part of the early
rows, which order); each statement says that such a choice exists.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Lists that agree place by place -/

section
variable {α α' β γ : Type} {m : α → β} {m' : α' → β}

theorem flat_through {f : α → List γ} {f' : α' → List γ} : ∀ {l : List α} {l' : List α'}, l.map m = l'.map m' →
    (∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') → l.flatMap f = l'.flatMap f'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | a :: l, a' :: l', h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, hf a List.mem_cons_self a' List.mem_cons_self h.1,
      flat_through h.2 fun b hb b' hb' => hf b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb')]

theorem map_through {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'} (h : l.map m = l'.map m')
    (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') : l.map f = l'.map f' := by
  rw [List.map_eq_flatMap, List.map_eq_flatMap]
  exact flat_through h fun a ha a' ha' e => by rw [hf a ha a' ha' e]

theorem filter_through {p : α → Bool} {p' : α' → Bool} {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'} (h : l.map m = l'.map m')
    (hp : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → p a = p' a') (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') : (l.filter p).map f = (l'.filter p').map f' := by
  have e : ∀ {δ : Type} {p : δ → Bool} {f : δ → γ} (l : List δ), (l.filter p).map f = l.flatMap fun a => if p a then [f a] else [] := fun {δ p f} l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filter_cons, List.flatMap_cons, ← ih]; split <;> rfl
  rw [e, e]
  exact flat_through h fun a ha a' ha' x => by rw [hp a ha a' ha' x, hf a ha a' ha' x]

theorem idx_through {l : List α} {l' : List α'} (h : l.map m = l'.map m') : l.zipIdx.map (fun x => (m x.1, x.2)) = l'.zipIdx.map fun x => (m' x.1, x.2) := by
  have := congrArg (List.zipIdx · 0) h
  simp only [List.zipIdx_map] at this
  exact this

theorem at_through {l : List α} {l' : List α'} (h : l.map m = l'.map m') {j : Nat} {a : α} {a' : α'} (ha : l[j]? = some a) (ha' : l'[j]? = some a') : m a = m' a' := by
  have h1 : (l.map m)[j]? = some (m a) := by rw [List.getElem?_map, ha]; rfl
  have h2 : (l'.map m')[j]? = some (m' a') := by rw [List.getElem?_map, ha']; rfl
  exact Option.some.inj (h1.symm.trans (h ▸ h2))

/-- One choice for every place of two lists. -/
theorem choose_each {κ : Type} [Inhabited κ] {l : List α} {l' : List α'} {P : Nat → α → α' → κ → Prop} (h : ∀ j a a', l[j]? = some a → l'[j]? = some a' → ∃ k, P j a a' k) :
    ∃ g : Nat → κ, ∀ j a a', l[j]? = some a → l'[j]? = some a' → P j a a' (g j) := by
  suffices h : ∀ j, ∃ k, ∀ a a', l[j]? = some a → l'[j]? = some a' → P j a a' k from ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩
  intro j
  by_cases e : ∃ a a', l[j]? = some a ∧ l'[j]? = some a'
  · obtain ⟨a, a', e1, e2⟩ := e
    obtain ⟨k, hk⟩ := h j a a' e1 e2
    exact ⟨k, fun b b' h1 h2 => Option.some.inj (e1.symm.trans h1) ▸ Option.some.inj (e2.symm.trans h2) ▸ hk⟩
  · exact ⟨default, fun a a' h1 h2 => absurd ⟨a, a', h1, h2⟩ e⟩

theorem insert_through {le : α → α → Bool} {le' : α' → α' → Bool} (hl : ∀ a b a' b', m a = m' a' → m b = m' b' → le a b = le' a' b') {a : α} {a' : α'} (ha : m a = m' a') :
    ∀ {l : List α} {l' : List α'}, l.map m = l'.map m' → (insertBy le a l).map m = (insertBy le' a' l').map m'
  | [], [], _ => by simp [insertBy, ha]
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: l, b' :: l', h => by
    have h0 := h
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [insertBy, hl a b a' b' ha h.1]
    split
    · simp only [List.map_cons, ha, h.1, h.2]
    · simp only [List.map_cons, h.1, insert_through hl ha h.2]

theorem sort_through {le : α → α → Bool} {le' : α' → α' → Bool} (hl : ∀ a b a' b', m a = m' a' → m b = m' b' → le a b = le' a' b') :
    ∀ {l : List α} {l' : List α'}, l.map m = l'.map m' → (sortBy le l).map m = (sortBy le' l').map m'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: l, b' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact insert_through hl h.1 (sort_through hl h.2)

/-- An order of the values is the order of some arrangement of the rows that have them. -/
theorem perm_lift {k p : List β} (h : k.Perm p) : ∀ {l : List α}, l.map m = k → ∃ l' : List α, l'.Perm l ∧ l'.map m = p := by
  induction h with
  | nil => exact fun {l} e => ⟨l, .refl _, e⟩
  | cons x _ ih =>
    intro l e
    obtain ⟨a, t, rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨t', h, e''⟩ := ih e'
    exact ⟨a :: t', h.cons a, by simp [e'']⟩
  | swap x y _ =>
    intro l e
    obtain ⟨a, t, rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, t, rfl, rfl, e''⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨b :: a :: t, .swap a b t, by simp [e'']⟩
  | trans _ _ ih1 ih2 =>
    intro l e
    obtain ⟨l1, h1, e1⟩ := ih1 e
    obtain ⟨l2, h2, e2⟩ := ih2 e1
    exact ⟨l2, h2.trans h1, e2⟩
end


/-- What one engine does with the rows `l`, another may do with rows that look the same. -/
theorem Shuffle.like {α β : Type} {m : α → β} (sh : Shuffle α) {l l' : List α} (h : (l.map m).Perm (l'.map m)) :
    ∃ sh' : Shuffle α, (sh'.run l').map m = (sh.run l).map m := by
  obtain ⟨k, hk, e⟩ := perm_lift (l := l') (h.symm.trans ((sh.perm l).symm.map m)) rfl
  obtain ⟨sh', hs, -⟩ := Shuffle.exists_like (α := α) default hk
  exact ⟨sh', by rw [hs]; exact e⟩

/-- The part of the early rows one engine meets, another may meet of rows that look the same. -/
theorem Part.like {β : Type} {m : Cells → β} (p : Part) {l l' : List Cells} (h : l.map m = l'.map m) : ∃ p' : Part, (p'.run l').map m = (p.run l).map m := by
  classical
  have := (p.sub l).map m
  rw [h] at this
  obtain ⟨k, hk, e⟩ := List.sublist_map_iff.1 this
  refine ⟨{ run := fun x => if x = l' then k else [], sub := fun x => ?_ }, by simp [e]⟩
  split
  · next e => rw [e]; exact hk
  · exact List.nil_sublist _

theorem all_through {α α' β : Type} {m : α → β} {m' : α' → β} {p : α → Bool} {p' : α' → Bool} {l : List α} {l' : List α'} (h : l.map m = l'.map m')
    (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → p a = p' a') : l.all p = l'.all p' := by
  have := congrArg (List.all · id) (map_through h hf)
  simpa only [List.all_map, Function.id_comp] using this

theorem groups_through {α β γ : Type} [DecidableEq β] {m : α → γ} {key key' : α → β} (hk : ∀ r r', m r = m r' → key r = key' r') {l l' : List α} (h : l.map m = l'.map m) :
    (Den.groups key l).map (fun x => (x.1, x.2.map m)) = (Den.groups key' l').map fun x => (x.1, x.2.map m) := by
  unfold Den.groups Den.keysOf
  rw [map_through h fun a _ a' _ e => hk a a' e, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Den.groupOf]
  rw [filter_through (p' := fun r => decide (key' r = k)) h (fun a _ a' _ e => by rw [hk a a' e]) fun _ _ _ _ e => e]

theorem kept_through {γ : Type} {m : Row → γ} {keys keys' : List CellFn} (hl : keys.length = keys'.length) (hk : ∀ r r', m r = m r' → rowOf keys r = rowOf keys' r')
    {l l' : List Row} (h : l.map m = l'.map m) :
    (Den.keptGroups keys l).map (fun x => (x.1, x.2.map m)) = (Den.keptGroups keys' l').map fun x => (x.1, x.2.map m) := by
  unfold Den.keptGroups
  have e : keys'.isEmpty = keys.isEmpty := by cases keys <;> cases keys' <;> simp_all
  rw [e]
  split
  · simp [h]
  · exact groups_through hk h


theorem mask_full {R : Columns} {r r' : Row} (h : mask R r = mask R r') : mask R r.full = mask R r'.full :=
  mask_eq.2 ⟨by simpa [Row.full] using (mask_eq.1 h).1, fun i hi => by simp only [Row.full, List.getElem?_map, (mask_eq.1 h).2 i hi]⟩

theorem mask_full_map {R : Columns} {l l' : List Row} (h : l.map (mask R) = l'.map (mask R)) : (l.map Row.full).map (mask R) = (l'.map Row.full).map (mask R) := by
  rw [List.map_map, List.map_map]; exact map_through h fun _ _ _ _ e => mask_full e

private theorem app2 {α : Type} {a a' b b' : List α} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := by rw [h, h']

namespace Den

/-- **Results that nobody can tell apart in the columns `R`.**

意味: 2 つの計算の結果 `d` と `d'` が、列 `R` だけを見れば同じであること。成功するかも、起こりうるエラーも同じで、結果の行、早く計算された行、式だけが早く評価されうる行のそれぞれが、
初めから順に、列 `R` の値で一致する。 -/
structure Alike (R : Columns) (d d' : Den) : Prop where
  rows : d.rows.map (mask R) = d'.rows.map (mask R)
  ok : d.ok = d'.ok
  errs : d.errs = d'.errs
  late : d.late.map (mask R) = d'.late.map (mask R)
  lone : d.lone.map (mask R) = d'.lone.map (mask R)

variable {R S : Columns} {d d' : Den} {ts : List SqlType}

theorem Alike.refl : Alike R d d := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem maps_mono {α : Type} (h : ∀ i, R i = true → S i = true) {l l' : List (List α)} (e : l.map (mask S) = l'.map (mask S)) : l.map (mask R) = l'.map (mask R) :=
  map_through e fun _ _ _ _ => mask_mono h

theorem Alike.reach (h : Alike R d d') : d.reach.map (mask R) = d'.reach.map (mask R) := by
  simp only [Den.reach, List.map_append]
  rw [mask_full_map h.rows, h.late, h.lone]

theorem Alike.settle (h : Alike R d d') {b b' : Bool} (e : b = b') (p : Part) : ∃ p', Alike R (d.settle b p) (d'.settle b' p') := by
  subst e
  cases b with
  | true => exact ⟨p, h⟩
  | false =>
    have early : (d.rows.map Row.full ++ d.late).map (mask R) = (d'.rows.map Row.full ++ d'.late).map (mask R) := by
      simp only [List.map_append]; rw [mask_full_map h.rows, h.late]
    obtain ⟨p', hp⟩ := p.like early
    refine ⟨p', rfl, rfl, h.errs, hp.symm, ?_⟩
    simp only [Den.settle, Bool.false_eq_true, ↓reduceIte, List.map_append] at early ⊢
    rw [early, h.lone]

/-- **What the expressions of an operator do is the same on rows that agree in the columns `S`**: their errors, and whether they have a value on a row. -/
structure Fits (S : Columns) (ts : List SqlType) (fs fs' : List CellFn) : Prop where
  errs : ∀ c c', CellsTyped c ts → CellsTyped c' ts → mask S c = mask S c' → (fs.flatMap fun f => (f c).errs) = fs'.flatMap fun f => (f c').errs
  ok : ∀ r r' : Row, r.Typed ts → r'.Typed ts → mask S r = mask S r' → rowOk fs r = rowOk fs' r'

/-- The expressions have the same results on rows that agree in the columns `S`. -/
def Reads (S : Columns) (fs fs' : List CellFn) : Prop := ∀ c c', mask S c = mask S c' → fs.map (· c) = fs'.map (· c')

theorem Reads.cells {fs fs' : List CellFn} (h : Reads S fs fs') {c c' : Cells} (e : mask S c = mask S c') : cellsOf fs c = cellsOf fs' c' := by
  simpa [cellsOf, Function.comp_def] using congrArg (List.map EDen.cell) (h c c' e)
theorem Reads.row {fs fs' : List CellFn} (h : Reads S fs fs') {r r' : Row} (e : mask S r = mask S r') : rowOf fs r = rowOf fs' r' := by
  simpa [rowOf, Function.comp_def] using congrArg (List.map EDen.val) (h _ _ (mask_full e))
theorem Reads.fits {fs fs' : List CellFn} (h : Reads S fs fs') : Fits S ts fs fs' where
  errs c c' _ _ e := by simpa only [List.flatMap_map] using congrArg (List.flatMap EDen.errs) (h c c' e)
  ok r r' _ _ e := by simpa only [List.all_map, rowOk, Function.comp_def] using congrArg (List.all · EDen.ok) (h _ _ (mask_full e))
theorem Reads.one {f f' : CellFn} (h : Reads S [f] [f']) {c c' : Cells} (e : mask S c = mask S c') : f c = f' c' := by simpa using h c c' e
theorem Reads.length {fs fs' : List CellFn} (h : Reads S fs fs') : fs.length = fs'.length := by simpa using congrArg List.length (h [] [] rfl)

variable (t : d.Typed ts) (t' : d'.Typed ts)
include t t'

theorem Alike.ready (h : Alike S d d') {fs fs' : List CellFn} (f : Fits S ts fs fs') : d.ready fs = d'.ready fs' := by
  unfold Den.ready
  rw [h.ok, all_through h.rows fun r hr r' hr' e => f.ok r r' (t.rows r hr) (t'.rows r' hr') e]

theorem Alike.errsOn (h : Alike S d d') {fs fs' : List CellFn} (f : Fits S ts fs fs') : errsOn fs d.reach = errsOn fs' d'.reach :=
  flat_through h.reach fun c hc c' hc' e => f.errs c c' (t c hc) (t' c' hc') e

theorem Alike.filter (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {p p' : CellFn} (hp : Reads S [p] [p']) (part : Nat → Part) :
    ∃ part', Alike R (d.filter p part) (d'.filter p' part') := by
  obtain ⟨a, ha⟩ := h.settle (h.ready t t' hp.fits) (part 1)
  have cond : ∀ r r' : Row, mask S r = mask S r' → p r.full = p' r'.full := fun r r' e => hp.one (mask_full e)
  have early : (((d.settle (d.ready [p]) (part 1)).rows.filter fun r => !(p r.full).val.isTrue).map Row.full ++ (d.settle (d.ready [p]) (part 1)).late).map (mask R) =
      (((d'.settle (d'.ready [p']) a).rows.filter fun r => !(p' r.full).val.isTrue).map Row.full ++ (d'.settle (d'.ready [p']) a).late).map (mask R) := by
    simp only [List.map_append, List.map_map]
    rw [maps_mono hR ha.late]
    exact congrArg (· ++ _) (filter_through ha.rows (fun r _ r' _ e => by rw [cond r r' e]) fun r _ r' _ e => mask_full (mask_mono hR e))
  obtain ⟨b, hb⟩ := (part 0).like early
  refine ⟨fun i => if i = 0 then b else a, ?_, ha.ok, ?_, hb.symm, ?_⟩
  · exact filter_through ha.rows (fun r _ r' _ e => by rw [cond r r' e]) fun r _ r' _ e => mask_mono hR e
  · exact app2 ha.errs (h.errsOn t t' hp.fits)
  · have := app2 early (maps_mono hR ha.lone)
    rw [← List.map_append, ← List.map_append] at this
    exact this

theorem Alike.project (h : Alike S d d') {fs fs' : List CellFn} (f : Fits S ts fs fs')
    (hc : ∀ c c', CellsTyped c ts → CellsTyped c' ts → mask S c = mask S c' → mask R (cellsOf fs c) = mask R (cellsOf fs' c'))
    (hr : ∀ r r' : Row, mask S r = mask S r' → mask R (rowOf fs r) = mask R (rowOf fs' r')) (part : Nat → Part) :
    ∃ part', Alike R (d.project fs part) (d'.project fs' part') := by
  obtain ⟨a, ha⟩ := h.settle (h.ready t t' f) (part 1)
  have ty := t.settle (d.ready fs) (part 1)
  have ty' := t'.settle (d'.ready fs') a
  have go : ∀ {l l' : List Cells}, l.map (mask S) = l'.map (mask S) → (∀ c ∈ l, CellsTyped c ts) → (∀ c ∈ l', CellsTyped c ts) →
      (l.map (cellsOf fs)).map (mask R) = (l'.map (cellsOf fs')).map (mask R) := fun e x y => by
    rw [List.map_map, List.map_map]; exact map_through e fun c h1 c' h2 e => hc c c' (x c h1) (y c' h2) e
  refine ⟨fun _ => a, ?_, ha.ok, app2 ha.errs (h.errsOn t t' f), go ha.late ty.late ty'.late, go ha.lone ty.lone ty'.lone⟩
  simp only [Den.project, List.map_map]
  exact map_through ha.rows fun r _ r' _ e => hr r r' e

omit t t' in
theorem Alike.union {e e' : Den} (h : Alike R d d') (h2 : Alike R e e') : Alike R (d.union e) (d'.union e') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Den.union, List.map_append, h.rows, h.ok, h.errs, h.late, h.lone, h2.rows, h2.ok, h2.errs, h2.late, h2.lone]

omit t t' in
/-- Rows that agree in every column are the same. -/
theorem same_all {α : Type} {l l' : List (List α)} (e : l.map (mask .all) = l'.map (mask .all)) : l = l' := by
  simpa using map_through (f := id) (f' := id) e fun _ _ _ _ e => mask_all_inj e

omit t t' in
theorem Alike.eq (h : Alike .all d d') : d = d' := by
  cases d; cases d'
  simp only [Den.mk.injEq]
  exact ⟨same_all h.rows, h.ok, h.errs, same_all h.late, same_all h.lone⟩

/-! ### Joins -/
omit t t'
theorem Alike.mono (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) : Alike R d d' :=
  ⟨maps_mono hR h.rows, h.ok, h.errs, maps_mono hR h.late, maps_mono hR h.lone⟩

theorem maps_app {l1 l2 l1' l2' : List Cells} (h : l1.map (mask R) = l1'.map (mask R)) (h2 : l2.map (mask R) = l2'.map (mask R)) :
    (l1 ++ l2).map (mask R) = (l1' ++ l2').map (mask R) := by rw [List.map_append, List.map_append, h, h2]

section join
variable {T : Columns} {wl wr : Nat} {on on' : CellFn}

private theorem beside {α : Type} {a a' b b' : List α} (la : a.length = wl) (ha : mask T a = mask T a') (hb : mask (fun i => T (wl + i)) b = mask (fun i => T (wl + i)) b') :
    mask T (a ++ b) = mask T (a' ++ b') := mask_append ha (by rw [la]; exact hb)

private theorem leftRows_like {outer : Bool} {a a' : Row} (la : a.length = wl) (ea : mask T a = mask T a') {bs bs' : List Row}
    (hb : bs.map (mask fun i => T (wl + i)) = bs'.map (mask fun i => T (wl + i))) : (leftRows outer wr a bs).map (mask T) = (leftRows outer wr a' bs').map (mask T) := by
  have e : bs.isEmpty = bs'.isEmpty := by simpa only [List.isEmpty_map] using congrArg List.isEmpty hb
  unfold Den.leftRows
  rw [e]
  split
  · exact congrArg (fun z => [z]) (beside la ea rfl)
  · rw [List.map_map, List.map_map]
    exact map_through hb fun b _ b' _ eb => beside la ea eb

private theorem pairs_like {α : Type} {xs xs' ys ys' : List (List α)} (lx : ∀ a ∈ xs, a.length = wl) (hx : xs.map (mask T) = xs'.map (mask T))
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) : (pairs xs ys).map (mask T) = (pairs xs' ys').map (mask T) := by
  unfold pairs
  rw [List.map_flatMap, List.map_flatMap]
  refine flat_through hx fun a ha a' _ ea => ?_
  rw [List.map_map, List.map_map]
  exact map_through hy fun b _ b' _ eb => beside (lx a ha) ea eb

private theorem onCells_like {xs xs' ys ys' : List Cells} (lx : ∀ a ∈ xs, a.length = wl) (hx : xs.map (mask T) = xs'.map (mask T))
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) : (onCells wl wr xs ys).map (mask T) = (onCells wl wr xs' ys').map (mask T) := by
  unfold onCells besideL besideR
  refine maps_app (maps_app (pairs_like lx hx hy) ?_) ?_ <;> rw [List.map_map, List.map_map]
  · exact map_through hx fun a ha a' _ ea => beside (lx a ha) ea rfl
  · exact map_through hy fun b _ b' _ eb => beside (by simp [absent]) rfl eb

private theorem unmatched_same {c c' : Cells} {cs cs' : List Cells} (e : on c = on' c') (h : cs.map on = cs'.map on') : unmatched on c cs = unmatched on' c' cs' := by
  unfold unmatched
  rw [e]
  have := congrArg (List.all · fun x => x.ok && !x.val.isTrue) h
  simp only [List.all_map, Function.comp_def] at this
  rw [this]

variable (hon : ∀ c c', mask T c = mask T c' → on c = on' c')
include hon

private theorem lostL {c c' : Cells} (lc : c.length = wl) (e : mask T c = mask T c') {ys ys' : List Row}
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) :
    unmatched on (c ++ (nulls wr).full) (ys.map (c ++ ·.full)) = unmatched on' (c' ++ (nulls wr).full) (ys'.map (c' ++ ·.full)) := by
  refine unmatched_same (hon _ _ (beside lc e rfl)) ?_
  rw [List.map_map, List.map_map]
  exact map_through hy fun b _ b' _ eb => hon _ _ (beside lc e (mask_full eb))

private theorem lostR {c c' : Cells} (e : mask (fun i => T (wl + i)) c = mask (fun i => T (wl + i)) c') {xs xs' : List Row} (lx : ∀ a ∈ xs, a.length = wl)
    (hx : xs.map (mask T) = xs'.map (mask T)) :
    unmatched on ((nulls wl).full ++ c) (xs.map (·.full ++ c)) = unmatched on' ((nulls wl).full ++ c') (xs'.map (·.full ++ c')) := by
  refine unmatched_same (hon _ _ (beside (by simp [nulls, Row.full]) rfl e)) ?_
  rw [List.map_map, List.map_map]
  exact map_through hx fun a ha a' _ ea => hon _ _ (beside (by simpa [Row.full] using lx a ha) (mask_full ea) e)

private theorem partners_like {a a' : Cells} (la : a.length = wl) (ea : mask T a = mask T a') {bs bs' : List Cells}
    (hy : bs.map (mask fun i => T (wl + i)) = bs'.map (mask fun i => T (wl + i))) : (partners on a bs).map (mask T) = (partners on' a' bs').map (mask T) := by
  unfold partners
  refine filter_through (m := mask T) (m' := mask T) ?_ (fun c _ c' _ e => by rw [hon c c' e]) fun _ _ _ _ e => e
  rw [List.map_map, List.map_map]
  exact map_through hy fun b _ b' _ eb => beside la ea eb

private theorem reordered_like {k : JoinKind} {l l' r r' : Den} (hl : Alike T l l') (hr : Alike (fun i => T (wl + i)) r r') (ll : ∀ c ∈ l.reach, c.length = wl) :
    (reordered k wr on l r).map (mask T) = (reordered k wr on' l' r').map (mask T) := by
  have late : ∀ c ∈ l.late, c.length = wl := fun c h => ll c (List.mem_append_left _ (List.mem_append_right _ h))
  have rows : ∀ c ∈ l.rows.map Row.full, c.length = wl := fun c h => ll c (List.mem_append_left _ (List.mem_append_left _ h))
  cases k with
  | inner =>
    simp only [reordered]
    refine maps_app ?_ ?_ <;> rw [List.map_flatMap, List.map_flatMap]
    · exact flat_through (mask_full_map hl.rows) fun a ha a' _ ea => partners_like hon (rows a ha) ea hr.late
    · exact flat_through hl.late fun a ha a' _ ea => partners_like hon (late a ha) ea (maps_app (mask_full_map hr.rows) hr.late)
  | left =>
    simp only [reordered]
    rw [List.map_flatMap, List.map_flatMap]
    refine flat_through hl.late fun a ha a' _ ea => ?_
    rw [lostL hon (late a ha) ea hr.rows]
    refine maps_app (partners_like hon (late a ha) ea (mask_full_map hr.rows)) ?_
    split
    · exact congrArg (fun z => [z]) (beside (late a ha) ea rfl)
    · rfl
  | full => rfl

private theorem padded_like {k : JoinKind} {gl gr : Bool} {l l' r r' : List Row} {xs xs' ys ys' : List Cells} (hl : l.map (mask T) = l'.map (mask T))
    (hr : r.map (mask fun i => T (wl + i)) = r'.map (mask fun i => T (wl + i))) (ll : ∀ a ∈ l, a.length = wl) (lx : ∀ a ∈ xs, a.length = wl) (hx : xs.map (mask T) = xs'.map (mask T))
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) : (padded k wl wr on gl gr l r xs ys).map (mask T) = (padded k wl wr on' gl gr l' r' xs' ys').map (mask T) := by
  unfold padded
  refine maps_app ?_ ?_ <;> split
  · rw [List.map_map, List.map_map]
    exact filter_through hx (fun a ha a' _ e => by rw [lostL hon (lx a ha) e hr]) fun a ha a' _ e => beside (lx a ha) e rfl
  · rfl
  · rw [List.map_map, List.map_map]
    exact filter_through hy (fun b _ b' _ e => by rw [lostR hon e ll hl]) fun b _ b' _ e => beside (by simp [nulls, Row.full]) rfl e
  · rfl

private theorem fillL_like {keep : Bool} {c c' : Cells} (lc : c.length = wl) (e : mask T c = mask T c') {ys ys' : List Row}
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) : mask T (fillL keep wr on ys c) = mask T (fillL keep wr on' ys' c') := by
  unfold fillL; rw [lostL hon lc e hy]; exact beside lc e rfl

private theorem fillR_like {keep : Bool} {c c' : Cells} (e : mask (fun i => T (wl + i)) c = mask (fun i => T (wl + i)) c') {xs xs' : List Row} (lx : ∀ a ∈ xs, a.length = wl)
    (hx : xs.map (mask T) = xs'.map (mask T)) : mask T (fillR keep wl on xs c) = mask T (fillR keep wl on' xs' c') := by
  unfold fillR; rw [lostR hon e lx hx]; exact beside (by split <;> simp [nulls, Row.full, absent]) rfl e

private theorem matched_like {a a' : Row} (la : a.length = wl) (ea : mask T a = mask T a') {ys ys' : List Row}
    (hy : ys.map (mask fun i => T (wl + i)) = ys'.map (mask fun i => T (wl + i))) :
    (matched on a ys).map (mask fun i => T (wl + i)) = (matched on' a' ys').map (mask fun i => T (wl + i)) :=
  filter_through hy (fun b _ b' _ eb => by rw [hon _ _ (mask_full (beside la ea eb))]) fun _ _ _ _ e => e

theorem Alike.join {k : JoinKind} {gl gr joined : Bool} {l l' r r' : Den} (hl : Alike T l l') (hr : Alike (fun i => T (wl + i)) r r') (ll : ∀ c ∈ l.reach, c.length = wl)
    (part : Nat → Part) : ∃ part', Alike T (Den.join k wl wr on gl gr part joined l r) (Den.join k wl wr on' gl gr part' joined l' r') := by
  have rowsL : ∀ a ∈ l.rows, a.length = wl := fun a h => by simpa [Row.full] using ll _ (rows_reach h)
  have ready : (l.ok && r.ok && (pairs l.rows r.rows).all fun x => (on (Row.full x)).ok) = (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) := by
    rw [hl.ok, hr.ok, all_through (pairs_like rowsL hl.rows hr.rows) fun a _ a' _ e => by rw [hon _ _ (mask_full e)]]
  generalize hb : (l.ok && r.ok && (pairs l.rows r.rows).all fun x => (on (Row.full x)).ok) = b at ready
  obtain ⟨a1, h1⟩ := hl.settle ready (part 1)
  obtain ⟨a2, h2⟩ := hr.settle ready (part 2)
  have l1 : ∀ c ∈ (l.settle b (part 1)).reach, c.length = wl := fun c h => ll c (settle_reach_mem h)
  have rows1 : ∀ a ∈ (l.settle b (part 1)).rows, a.length = wl := fun a h => by simpa [Row.full] using l1 _ (rows_reach h)
  have late1 : ∀ c ∈ (l.settle b (part 1)).late, c.length = wl := fun c h => l1 c (List.mem_append_left _ (List.mem_append_right _ h))
  have some : ∀ a ∈ (l.settle b (part 1)).rows, ∀ a' ∈ (l'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a1).rows, mask T a = mask T a' →
      (matched on a (r.settle b (part 2)).rows).isEmpty = (matched on' a' (r'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a2).rows).isEmpty := fun a ha a' _ e => by
    simpa only [List.isEmpty_map] using congrArg List.isEmpty (matched_like hon (rows1 a ha) e h2.rows)
  have none : ∀ c ∈ (r.settle b (part 2)).rows, ∀ c' ∈ (r'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a2).rows, mask (fun i => T (wl + i)) c = mask (fun i => T (wl + i)) c' →
      ((l.settle b (part 1)).rows.all fun a => !(on (Row.full (a ++ c))).val.isTrue) = ((l'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a1).rows.all fun a => !(on' (Row.full (a ++ c'))).val.isTrue) := fun c _ c' _ e =>
    all_through h1.rows fun a ha a' _ ea => by rw [hon _ _ (mask_full (beside (rows1 a ha) ea e))]
  have early : (if joined then reordered k wr on l r else
      ((if k.outerLeft then [] else ((l.settle b (part 1)).rows.filter fun a => (matched on a (r.settle b (part 2)).rows).isEmpty).map Row.full) ++ (l.settle b (part 1)).late).map (fillL k.outerLeft wr on r.rows) ++
        ((if k.outerRight then [] else ((r.settle b (part 2)).rows.filter fun c => (l.settle b (part 1)).rows.all fun a => !(on (Row.full (a ++ c))).val.isTrue).map Row.full) ++ (r.settle b (part 2)).late).map (fillR k.outerRight wl on l.rows)).map (mask T) =
      (if joined then reordered k wr on' l' r' else
      ((if k.outerLeft then [] else ((l'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a1).rows.filter fun a => (matched on' a (r'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a2).rows).isEmpty).map Row.full) ++ (l'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a1).late).map (fillL k.outerLeft wr on' r'.rows) ++
        ((if k.outerRight then [] else ((r'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a2).rows.filter fun c => (l'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a1).rows.all fun a => !(on' (Row.full (a ++ c))).val.isTrue).map Row.full) ++ (r'.settle (l'.ok && r'.ok && (pairs l'.rows r'.rows).all fun x => (on' (Row.full x)).ok) a2).late).map (fillR k.outerRight wl on' l'.rows)).map (mask T) := by
    split
    · exact reordered_like hon hl hr ll
    · refine maps_app ?_ ?_ <;> rw [List.map_map, List.map_map]
      · refine map_through (m := mask T) (m' := mask T) (maps_app ?_ h1.late) fun c hc c' _ e => fillL_like hon ?_ e hr.rows
        · split
          · rfl
          · rw [List.map_map, List.map_map]; exact filter_through h1.rows some fun _ _ _ _ e => mask_full e
        · rcases List.mem_append.1 hc with hc | hc
          · split at hc
            · cases hc
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc; simpa [Row.full] using rows1 a (List.mem_filter.1 ha).1
          · exact late1 c hc
      · refine map_through (m := mask fun i => T (wl + i)) (m' := mask fun i => T (wl + i)) (maps_app ?_ h2.late) fun c hc c' _ e => fillR_like hon e rowsL hl.rows
        split
        · rfl
        · rw [List.map_map, List.map_map]; exact filter_through h2.rows none fun _ _ _ _ e => mask_full e
  obtain ⟨a0, h0⟩ := (part 0).like early
  refine ⟨fun i => if i = 0 then a0 else if i = 1 then a1 else a2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Den.join, hb]
    refine (List.map_append).trans (Eq.trans (app2 ?_ ?_) List.map_append.symm)
    · rw [List.map_flatMap, List.map_flatMap]
      exact flat_through h1.rows fun a ha a' _ ea => leftRows_like (rows1 a ha) ea (matched_like hon (rows1 a ha) ea h2.rows)
    · split
      · rw [List.map_map, List.map_map]
        exact filter_through h2.rows none fun b _ b' _ eb => beside (by simp [nulls]) rfl eb
      · rfl
  · simp only [Den.join, hb]; exact ready
  · simp only [Den.join]
    refine app2 (app2 hl.errs hr.errs) ?_
    exact flat_through (onCells_like ll hl.reach hr.reach) fun c _ c' _ e => by simp only [List.flatMap_cons, List.flatMap_nil, hon c c' e]
  · simp only [Den.join, hb]; exact h0.symm
  · simp only [Den.join, hb]
    exact maps_app (onCells_like l1 h1.reach h2.reach) (padded_like hon hl.rows hr.rows rowsL l1 h1.reach h2.reach)
end join


/-! ### The other operators on rows -/

variable (t : d.Typed ts) (t' : d'.Typed ts)

theorem Alike.distinct (h : Alike .all d d') (part : Part) : Alike R (d.distinct part) (d'.distinct part) := by rw [h.eq]; exact .refl

theorem Alike.table (h : Alike .all d d') {ext : Nat → List Row → Except Err Table} {place : Nat → Nat} : Alike R (d.table ext place) (d'.table ext place) := by rw [h.eq]; exact .refl

theorem maps_cut {n : Span} {l l' : List Row} (h : l.map (mask S) = l'.map (mask S)) : (n.cut l).map (mask S) = (n.cut l').map (mask S) := by
  simp only [Span.cut, List.map_take, List.map_drop, h]

include t t' in
theorem Alike.limit (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {order order' : List CellFn} (ho : Reads S order order') {dirs : List Dir} {n : Span} (sh : Shuffle Row)
    (part : Nat → Part) : ∃ sh' part', Alike R (d.limit order dirs n sh part) (d'.limit order' dirs n sh' part') := by
  obtain ⟨a, ha⟩ := h.settle (h.ready t t' ho.fits) (part 1)
  obtain ⟨sh', hs⟩ := sh.like (.of_eq ha.rows)
  have so : (sorted (rowOf order) dirs sh (d.settle (d.ready order) (part 1)).rows).map (mask S) = (sorted (rowOf order') dirs sh' (d'.settle (d'.ready order') a).rows).map (mask S) :=
    sort_through (fun a b a' b' ea eb => by rw [ho.row ea, ho.row eb]) hs.symm
  have early : ((n.rest (sorted (rowOf order) dirs sh (d.settle (d.ready order) (part 1)).rows)).map Row.full ++ (d.settle (d.ready order) (part 1)).late).map (mask S) =
      ((n.rest (sorted (rowOf order') dirs sh' (d'.settle (d'.ready order') a).rows)).map Row.full ++ (d'.settle (d'.ready order') a).late).map (mask S) :=
    maps_app (mask_full_map (by simp only [Span.rest, List.map_append, List.map_take, List.map_drop, so])) ha.late
  obtain ⟨b, hb⟩ := (part 0).like early
  refine ⟨sh', fun i => if i = 0 then b else a, Alike.mono (S := S) ⟨maps_cut so, ha.ok, app2 ha.errs (h.errsOn t t' ho.fits), hb.symm, ?_⟩ hR⟩
  exact maps_app early ha.lone

include t t' in
theorem Alike.unnest (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {e e' : CellFn} (he : Reads S [e] [e']) {outer gone : Bool} (part : Nat → Part) :
    ∃ part', Alike R (d.unnest e outer gone part) (d'.unnest e' outer gone part') := by
  obtain ⟨a, ha⟩ := h.settle (h.ready t t' he.fits) (part 1)
  have cells : ∀ c c' : Cells, mask S c = mask S c' → (unnestCells e outer c).map (mask R) = (unnestCells e' outer c').map (mask R) := fun c c' x => by
    unfold unnestCells; rw [he.one x]
    split
    · rw [List.map_map, List.map_map]; exact List.map_congr_left fun b _ => mask_append (mask_mono hR x) rfl
    · rfl
  have many : ∀ {l l' : List Cells}, l.map (mask S) = l'.map (mask S) → (l.flatMap (unnestCells e outer)).map (mask R) = (l'.flatMap (unnestCells e' outer)).map (mask R) := fun x => by
    rw [List.map_flatMap, List.map_flatMap]; exact flat_through x fun c _ c' _ e => cells c c' e
  have more : ∀ {l l' : List Cells} (b : Cells), l.map (mask S) = l'.map (mask S) → (l.map (· ++ b)).map (mask R) = (l'.map (· ++ b)).map (mask R) := fun b x => by
    rw [List.map_map, List.map_map]; exact map_through x fun c _ c' _ e => mask_append (mask_mono hR e) rfl
  refine ⟨fun _ => a, ?_, ha.ok, app2 ha.errs (h.errsOn t t' he.fits), many ha.late, ?_⟩
  · simp only [Den.unnest]
    rw [List.map_flatMap, List.map_flatMap]
    refine flat_through ha.rows fun r _ r' _ x => ?_
    unfold unnestRow
    rw [he.one (mask_full x)]
    exact leftRows_like rfl (mask_mono hR x) rfl
  · refine maps_app (maps_app (many (maps_app ha.late ha.lone)) (more _ ha.reach)) ?_
    split
    · exact more _ ha.reach
    · rfl

/-- **A column computed for every row.** `one`: its value on the row with this number. The two computations agree on the kept rows, and on the early rows of the settled input. -/
theorem Alike.append {one one' : Nat → Cells → EDen} {more more' : Nat → Cells → List Cell} {part part' : Nat → Part} {place place' : Nat → Nat} (h : Alike S d d') (hR : ∀ i, R i = true → S i = true)
    (kept : ∀ j x x', d.rows[j]? = some x → d'.rows[j]? = some x' → one j x.full = one' j x'.full ∧ more j x.full = more' j x'.full)
    (hs : Alike S (d.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (part 1)) (d'.settle (d'.ok && d'.rows.zipIdx.all fun x => (one' x.2 x.1.full).ok) (part' 1)))
    (early : ∀ j c c', (d.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (part 1)).reach[j]? = some c → (d'.settle (d'.ok && d'.rows.zipIdx.all fun x => (one' x.2 x.1.full).ok) (part' 1)).reach[j]? = some c' →
      one (d.rows.length + place j) c = one' (d'.rows.length + place' j) c' ∧ more (d.rows.length + place j) c = more' (d'.rows.length + place' j) c') :
    Alike R (d.append one more part place) (d'.append one' more' part' place') := by
  generalize hd : d.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (part 1) = e at hs early
  generalize hd' : d'.settle (d'.ok && d'.rows.zipIdx.all fun x => (one' x.2 x.1.full).ok) (part' 1) = e' at hs early
  have at_ : ∀ {α : Type} {l : List α} {x : α × Nat}, x ∈ l.zipIdx → l[x.2]? = some x.1 := fun h => List.mem_zipIdx_iff_getElem?.1 h
  have k1 : ∀ x ∈ d.rows.zipIdx, ∀ x' ∈ d'.rows.zipIdx, (mask S x.1, x.2) = (mask S x'.1, x'.2) → one x.2 x.1.full = one' x'.2 x'.1.full ∧ more x.2 x.1.full = more' x'.2 x'.1.full := fun x hx x' hx' q => by
    have q2 : x.2 = x'.2 := (Prod.mk.inj q).2
    exact q2 ▸ kept x.2 x.1 x'.1 (at_ hx) (q2 ▸ at_ hx')
  have k2 : ∀ x ∈ e.reach.zipIdx, ∀ x' ∈ e'.reach.zipIdx, (mask S x.1, x.2) = (mask S x'.1, x'.2) → one (d.rows.length + place x.2) x.1 = one' (d'.rows.length + place' x'.2) x'.1 ∧
      more (d.rows.length + place x.2) x.1 = more' (d'.rows.length + place' x'.2) x'.1 := fun x hx x' hx' q => by
    have q2 : x.2 = x'.2 := (Prod.mk.inj q).2
    exact q2 ▸ early x.2 x.1 x'.1 (at_ hx) (q2 ▸ at_ hx')
  have sub : ∀ x ∈ e.rows.zipIdx, x ∈ d.rows.zipIdx := fun x hx => by
    rw [← hd, settle_rows] at hx; split at hx
    · exact hx
    · cases hx
  have sub' : ∀ x ∈ e'.rows.zipIdx, x ∈ d'.rows.zipIdx := fun x hx => by
    rw [← hd', settle_rows] at hx; split at hx
    · exact hx
    · cases hx
  have len : e.rows.length = e'.rows.length := by simpa using congrArg List.length hs.rows
  have inReach : ∀ {f : Den} {x : Cells × Nat}, x ∈ f.late.zipIdx f.rows.length → x ∈ f.reach.zipIdx := fun {f x} hx => by
    unfold Den.reach
    rw [List.zipIdx_append, List.zipIdx_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by simpa using hx))
  have cat : ∀ {x x' : Cells} (v : Cell), mask S x = mask S x' → mask R (x ++ [v]) = mask R (x' ++ [v]) := fun v q => mask_append (mask_mono hR q) rfl
  unfold Den.append
  simp only [hd, hd']
  refine ⟨?_, hs.ok, app2 (app2 hs.errs ?_) ?_, ?_, maps_app (maps_app ?_ ?_) ?_⟩
  · rw [List.map_map, List.map_map]
    refine map_through (idx_through hs.rows) fun x hx x' hx' q => ?_
    simp only [Function.comp_apply]
    rw [(k1 x (sub x hx) x' (sub' x' hx') q).1]
    exact mask_append (mask_mono hR (Prod.mk.inj q).1) rfl
  · exact flat_through (idx_through h.rows) fun x hx x' hx' q => by rw [(k1 x hx x' hx' q).1]
  · exact flat_through (idx_through hs.reach) fun x hx x' hx' q => by rw [(k2 x hx x' hx' q).1]
  · rw [List.map_map, List.map_map]
    have q : (e.late.zipIdx e.rows.length).map (fun x => (mask S x.1, x.2)) = (e'.late.zipIdx e'.rows.length).map fun x => (mask S x.1, x.2) := by
      have := congrArg (List.zipIdx · e.rows.length) hs.late
      simp only [List.zipIdx_map] at this
      rw [← len]; exact this
    refine map_through q fun x hx x' hx' q => ?_
    simp only [Function.comp_apply]
    rw [(k2 x (inReach hx) x' (inReach hx') q).1]
    exact cat _ (Prod.mk.inj q).1
  · rw [List.map_flatMap, List.map_flatMap]
    refine flat_through (idx_through hs.reach) fun x hx x' hx' q => ?_
    rw [(k2 x hx x' hx' q).1, (k2 x hx x' hx' q).2, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => cat v (Prod.mk.inj q).1
  · rw [List.map_flatMap, List.map_flatMap]
    refine flat_through (idx_through h.rows) fun x hx x' hx' q => ?_
    rw [(k1 x hx x' hx' q).2, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => cat v (mask_full (Prod.mk.inj q).1)
  · rw [List.map_map, List.map_map]
    exact map_through hs.reach fun c _ c' _ q => mask_append (mask_mono hR q) rfl

include t t' in
theorem Alike.call (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {args args' : List CellFn} (ha : Reads S args args') {ext : Nat → Row → EDen} {place : Nat → Nat} (part : Nat → Part) :
    ∃ part', Alike R (d.call args ext part place) (d'.call args' ext part' place) := by
  have one : ∀ j (c c' : Cells), mask S c = mask S c' → (match fullRow? (cellsOf args c) with | some r => ext j r | none => .absent) = match fullRow? (cellsOf args' c') with | some r => ext j r | none => .absent :=
    fun j c c' e => by rw [ha.cells e]
  have ready : (d.ok && d.rows.zipIdx.all fun x => (match fullRow? (cellsOf args x.1.full) with | some r => ext x.2 r | none => EDen.absent).ok) =
      (d'.ok && d'.rows.zipIdx.all fun x => (match fullRow? (cellsOf args' x.1.full) with | some r => ext x.2 r | none => EDen.absent).ok) := by
    rw [h.ok, all_through (idx_through h.rows) fun x _ x' _ q => by rw [one x.2 _ _ (mask_full (Prod.mk.inj q).1), (Prod.mk.inj q).2]]
  obtain ⟨a, hs⟩ := h.settle ready (part 1)
  have len : d.rows.length = d'.rows.length := by simpa using congrArg List.length h.rows
  have := Alike.append (R := R) (one := fun i c => match fullRow? (cellsOf args c) with | some r => ext i r | none => .absent)
    (one' := fun i c => match fullRow? (cellsOf args' c) with | some r => ext i r | none => .absent) (more := fun _ _ => []) (more' := fun _ _ => []) (part := part) (part' := fun _ => a) (place := place) (place' := place)
    h hR (fun j x x' e e' => ⟨one j _ _ (mask_full (at_through h.rows e e')), rfl⟩) hs fun j c c' e e' => ⟨by rw [len]; exact one _ _ _ (at_through hs.reach e e'), rfl⟩
  exact ⟨fun _ => a, this.rows, this.ok, app2 this.errs (h.errsOn t t' ha.fits), this.late, this.lone⟩

theorem Alike.rowwise (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {is : List Nat} (hi : ∀ i ∈ is, S i = true) {n : Nat} {ext : Nat → Row → Except Err Table} {place : Nat → Nat} :
    Alike R (d.rowwise is n ext place) (d'.rowwise is n ext place) := by
  have len : d.rows.length = d'.rows.length := by simpa using congrArg List.length h.rows
  have arg : ∀ r r' : Row, mask S r = mask S r' → argRow is r = argRow is r' := fun r r' e => List.map_congr_left fun i hm => by
    simp only [List.getD_eq_getElem?_getD, (mask_eq.1 e).2 i (hi i hm)]
  have argC : ∀ c c' : Cells, mask S c = mask S c' → argRow? is c = argRow? is c' := fun c c' e => congrArg fullRow? (List.map_congr_left fun i hm => by
    simp only [List.getD_eq_getElem?_getD, (mask_eq.1 e).2 i (hi i hm)])
  have cells : ∀ (c c' : Cells) j, mask S c = mask S c' → (rowwiseCells is ext j c).map (mask R) = (rowwiseCells is ext j c').map (mask R) := fun c c' j e => by
    unfold rowwiseCells; rw [argC c c' e]
    split
    · rw [List.map_map, List.map_map]; exact List.map_congr_left fun b _ => mask_append (mask_mono hR e) rfl
    · rfl
  refine ⟨?_, ?_, app2 (app2 h.errs ?_) ?_, ?_, maps_app ?_ ?_⟩
  · simp only [Den.rowwise]
    rw [List.map_flatMap, List.map_flatMap]
    refine flat_through (idx_through h.rows) fun x _ x' _ q => ?_
    rw [arg _ _ (Prod.mk.inj q).1, (Prod.mk.inj q).2, List.map_map, List.map_map]
    exact List.map_congr_left fun b _ => mask_append (mask_mono hR (Prod.mk.inj q).1) rfl
  · simp only [Den.rowwise]
    rw [h.ok, all_through (idx_through h.rows) fun x _ x' _ q => by rw [arg _ _ (Prod.mk.inj q).1, (Prod.mk.inj q).2]]
  · exact flat_through (idx_through h.rows) fun x _ x' _ q => by rw [arg _ _ (Prod.mk.inj q).1, (Prod.mk.inj q).2]
  · refine flat_through (idx_through h.reach) fun x _ x' _ q => ?_
    unfold rowwiseErrs; rw [argC _ _ (Prod.mk.inj q).1, (Prod.mk.inj q).2, len]
  · simp only [Den.rowwise]
    rw [List.map_flatMap, List.map_flatMap]
    have q : (d.late.zipIdx d.rows.length).map (fun x => (mask S x.1, x.2)) = (d'.late.zipIdx d'.rows.length).map fun x => (mask S x.1, x.2) := by
      have := congrArg (List.zipIdx · d.rows.length) h.late
      simp only [List.zipIdx_map] at this
      rw [← len]; exact this
    refine flat_through q fun x _ x' _ q => ?_
    rw [(Prod.mk.inj q).2, len]; exact cells _ _ _ (Prod.mk.inj q).1
  · rw [List.map_flatMap, List.map_flatMap]
    refine flat_through (idx_through h.reach) fun x _ x' _ q => ?_
    rw [(Prod.mk.inj q).2, len]; exact cells _ _ _ (Prod.mk.inj q).1
  · rw [List.map_map, List.map_map]
    exact map_through h.reach fun c _ c' _ q => mask_append (mask_mono hR q) rfl


/-! ### Groups, partitions, subqueries -/

/-- What the aggregates of one group give: their errors, whether they succeed, their values in the columns `Q`. -/
structure Values (Q : Columns) (xs xs' : List EDen) : Prop where
  errs : xs.flatMap (·.errs) = xs'.flatMap (·.errs)
  ok : xs.all (·.ok) = xs'.all (·.ok)
  val : mask Q (xs.map (·.val)) = mask Q (xs'.map (·.val))

/-- The same for a group of early rows, of which a value may not be there yet. -/
structure Early (Q : Columns) (xs xs' : List EDen) : Prop where
  errs : xs.flatMap (·.errs) = xs'.flatMap (·.errs)
  cell : mask Q (xs.map (·.cell)) = mask Q (xs'.map (·.cell))

include t t' in
theorem Alike.agg (h : Alike S d d') {keys keys' : List CellFn} {aggs aggs' : AggSpec} (hk : Reads S keys keys') (ha : Fits S ts (keys ++ aggs.args) (keys' ++ aggs'.args)) (hl : aggs.length = aggs'.length)
    (kept : ∀ i (g g' : List Row), (∀ r ∈ g, r.Typed ts) → (∀ r ∈ g', r.Typed ts) → g.map (mask S) = g'.map (mask S) → Values (fun j => R (keys.length + j)) (aggs.kept i g) (aggs'.kept i g'))
    (early : ∀ i (g g' : List Cells), (∀ c ∈ g, CellsTyped c ts) → (∀ c ∈ g', CellsTyped c ts) → g.map (mask S) = g'.map (mask S) → Early (fun j => R (keys.length + j)) (aggs.early i g) (aggs'.early i g'))
    {place : Nat → Nat} (part : Nat → Part) : ∃ part', Alike R (d.agg keys aggs part place) (d'.agg keys' aggs' part' place) := by
  obtain ⟨a, hs⟩ := h.settle (h.ready t t' ha) (part 1)
  refine ⟨fun _ => a, ?_⟩
  have ty := t.settle (d.ready (keys ++ aggs.args)) (part 1)
  have ty' := t'.settle (d'.ready (keys' ++ aggs'.args)) a
  unfold Den.agg
  dsimp only
  have err := h.errsOn t t' ha
  generalize d.settle (d.ready (keys ++ aggs.args)) (part 1) = e at hs ty
  generalize d'.settle (d'.ready (keys' ++ aggs'.args)) a = e' at hs ty'
  have gk : ((if e.ok then keptGroups keys e.rows else []).zipIdx.map fun x => ((x.1.1, x.1.2.map (mask S)), x.2)) = ((if e'.ok then keptGroups keys' e'.rows else []).zipIdx.map fun x => ((x.1.1, x.1.2.map (mask S)), x.2)) :=
    idx_through (m := fun x : Row × List Row => (x.1, x.2.map (mask S))) (m' := fun x : Row × List Row => (x.1, x.2.map (mask S))) (by
      rw [hs.ok]; split
      · exact kept_through hk.length (fun _ _ e => hk.row e) hs.rows
      · rfl)
  have gm : ∀ x ∈ (if e.ok then keptGroups keys e.rows else []).zipIdx, (∀ r ∈ x.1.2, r.Typed ts) ∧ x.1.1.length = keys.length := fun x hx => by
    have := List.fst_mem_of_mem_zipIdx hx
    split at this
    · have m := keptGroups_mem this
      exact ⟨fun r hr => ty.rows r (List.mem_filter.1 (m.1 ▸ hr)).1, m.2⟩
    · cases this
  have gm' : ∀ x ∈ (if e'.ok then keptGroups keys' e'.rows else []).zipIdx, (∀ r ∈ x.1.2, r.Typed ts) := fun x hx => by
    have := List.fst_mem_of_mem_zipIdx hx
    split at this
    · have m := keptGroups_mem this
      exact fun r hr => ty'.rows r (List.mem_filter.1 (m.1 ▸ hr)).1
    · cases this
  generalize (if e.ok then keptGroups keys e.rows else []) = G at gk gm
  generalize (if e'.ok then keptGroups keys' e'.rows else []) = G' at gk gm'
  have len : G.length = G'.length := by simpa using congrArg List.length gk
  have V : ∀ x ∈ G.zipIdx, ∀ x' ∈ G'.zipIdx, ((x.1.1, x.1.2.map (mask S)), x.2) = ((x'.1.1, x'.1.2.map (mask S)), x'.2) → Values (fun j => R (keys.length + j)) (aggs.kept x.2 x.1.2) (aggs'.kept x'.2 x'.1.2) := fun x hx x' hx' q => by
    rw [← (Prod.mk.inj q).2]; exact kept _ _ _ (gm x hx).1 (gm' x' hx') (Prod.mk.inj (Prod.mk.inj q).1).2
  have gl : (groups (cellsOf keys) e.late).zipIdx.map (fun x => ((x.1.1, x.1.2.map (mask S)), x.2)) = (groups (cellsOf keys') e'.late).zipIdx.map fun x => ((x.1.1, x.1.2.map (mask S)), x.2) :=
    idx_through (groups_through (fun _ _ e => hk.cells e) hs.late)
  have mem : ∀ {k : List CellFn} {f : Den} (_ : f.Typed ts), ∀ x ∈ (groups (cellsOf k) f.late).zipIdx, (∀ c ∈ x.1.2, CellsTyped c ts) ∧ x.1.1.length = k.length := fun {k f} tf x hx => by
    obtain ⟨⟨c, hc, e1⟩, e2⟩ := mem_groups (List.fst_mem_of_mem_zipIdx hx)
    exact ⟨fun c hc => tf.late c (List.mem_filter.1 (e2 ▸ hc)).1, by rw [← e1]; simp [cellsOf]⟩
  have E : ∀ x ∈ (groups (cellsOf keys) e.late).zipIdx, ∀ x' ∈ (groups (cellsOf keys') e'.late).zipIdx, ((x.1.1, x.1.2.map (mask S)), x.2) = ((x'.1.1, x'.1.2.map (mask S)), x'.2) →
      Early (fun j => R (keys.length + j)) (aggs.early (G.length + place x.2) x.1.2) (aggs'.early (G'.length + place x'.2) x'.1.2) := fun x hx x' hx' q => by
    rw [← (Prod.mk.inj q).2, len]; exact early _ _ _ (mem ty x hx).1 (mem ty' x' hx').1 (Prod.mk.inj (Prod.mk.inj q).1).2
  have lates : (((groups (cellsOf keys) e.late).zipIdx.map fun x => (x.1.1, aggs.early (G.length + place x.2) x.1.2)).map fun x => x.1 ++ x.2.map (·.cell)).map (mask R) =
      (((groups (cellsOf keys') e'.late).zipIdx.map fun x => (x.1.1, aggs'.early (G'.length + place x.2) x.1.2)).map fun x => x.1 ++ x.2.map (·.cell)).map (mask R) := by
    simp only [List.map_map]
    refine map_through gl fun x hx x' hx' q => ?_
    simp only [Function.comp_apply]
    rw [← (Prod.mk.inj (Prod.mk.inj q).1).1]
    exact mask_append rfl (by rw [(mem ty x hx).2]; exact (E x hx x' hx' q).cell)
  simp only [List.length_map, List.length_zipIdx]
  refine ⟨?_, ?_, app2 (app2 (app2 hs.errs err) ?_) ?_, lates, maps_app lates ?_⟩
  · simp only [List.map_map]
    refine map_through gk fun x hx x' hx' q => ?_
    simp only [Function.comp_apply]
    rw [← (Prod.mk.inj (Prod.mk.inj q).1).1]
    exact mask_append rfl (by rw [(gm x hx).2]; exact (V x hx x' hx' q).val)
  · simp only [List.all_map]
    exact congr (congrArg _ hs.ok) (all_through gk fun x hx x' hx' q => (V x hx x' hx' q).ok)
  · simp only [List.flatMap_map]; exact flat_through gk fun x hx x' hx' q => (V x hx x' hx' q).errs
  · simp only [List.flatMap_map]; exact flat_through gl fun x hx x' hx' q => (E x hx x' hx' q).errs
  · rw [List.map_map, List.map_map]
    exact map_through hs.reach fun c _ c' _ q => by simp only [Function.comp_apply, hk.cells q, hl]

/-- Partitions of rows that look the same, ordered and computed alike. -/
theorem windowOf_like {α β γ : Type} [DecidableEq β] {m : α → γ} {part part' : α → β} {order order' : α → Row} {dirs : List Dir} {f f' : Nat → List α → Nat → EDen} {n : Nat → Nat} {l l' : List α}
    (h : l.map m = l'.map m) (hp : ∀ a a', m a = m a' → part a = part' a') (ho : ∀ a a', m a = m a' → order a = order' a')
    (hf : ∀ j g g' i, g.map m = g'.map m → f j g i = f' j g' i) (sh : Nat → Shuffle α) :
    ∃ sh' : Nat → Shuffle α, (windowOf part order dirs sh f n l).map (fun x => (m x.1, x.2)) = (windowOf part' order' dirs sh' f' n l').map fun x => (m x.1, x.2) := by
  have gs := groups_through hp h
  obtain ⟨g, hg⟩ := choose_each (κ := Shuffle α) (P := fun j x x' s => (s.run x'.2).map m = ((sh j).run x.2).map m)
    fun j x x' e1 e2 => (sh j).like (.of_eq (Prod.mk.inj (at_through gs e1 e2)).2)
  refine ⟨g, ?_⟩
  unfold windowOf
  rw [List.map_flatMap, List.map_flatMap]
  refine flat_through (idx_through gs) fun x hx x' hx' q => ?_
  have at1 := List.mem_zipIdx_iff_getElem?.1 hx
  have at2 := List.mem_zipIdx_iff_getElem?.1 hx'
  rw [← (Prod.mk.inj q).2] at at2 ⊢
  have so : (sorted order dirs (sh x.2) x.1.2).map m = (sorted order' dirs (g x.2) x'.1.2).map m :=
    sort_through (fun a b a' b' ea eb => by rw [ho a a' ea, ho b b' eb]) (hg x.2 _ _ at1 at2).symm
  rw [List.map_map, List.map_map]
  refine map_through (idx_through so) fun y _ y' _ e => ?_
  simp only [Function.comp_apply]
  rw [hf _ _ _ _ so, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

include t t' in
theorem Alike.window (h : Alike S d d') (hR : ∀ i, R i = true → S i = true) {keys keys' order order' args args' : List CellFn} (hk : Reads S keys keys') (ho : Reads S order order') (ha : Reads S args args')
    (hf : Fits S ts (keys ++ order ++ args) (keys' ++ order' ++ args')) {dirs : List Dir} {run : Nat → List Row → Nat → EDen} (sh : Nat → Shuffle Row) (sh₂ : Nat → Shuffle Cells) {place : Nat → Nat} (part : Nat → Part) :
    ∃ g g₂ part', Alike R (d.window keys order dirs args run sh sh₂ part place) (d'.window keys' order' dirs args' run g g₂ part' place) := by
  obtain ⟨a, hs⟩ := h.settle (h.ready t t' hf) (part 1)
  have err := h.errsOn t t' hf
  unfold Den.window
  dsimp only
  generalize d.settle (d.ready (keys ++ order ++ args)) (part 1) = e at hs
  suffices H : ∀ e', Alike S e e' → d'.settle (d'.ready (keys' ++ order' ++ args')) a = e' → _ from H _ hs rfl
  intro e' hs he'
  obtain ⟨g, hg⟩ := windowOf_like (dirs := dirs) (n := id) (f := fun j g i => run j (g.map (rowOf args)) i) (f' := fun j g i => run j (g.map (rowOf args')) i) hs.rows (fun _ _ e => hk.row e) (fun _ _ e => ho.row e)
    (fun j x x' i q => by rw [map_through q fun a _ a' _ e => ha.row e]) sh
  have nk : (keysOf (rowOf keys) e.rows) = keysOf (rowOf keys') e'.rows := by unfold keysOf; rw [map_through hs.rows fun a _ a' _ e => hk.row e]
  obtain ⟨g₂, hg₂⟩ := windowOf_like (dirs := dirs) (n := fun j => (keysOf (rowOf keys) e.rows).length + place j) (f := fun j g i => onCellRows args (run j · i) g) (f' := fun j g i => onCellRows args' (run j · i) g)
    (order := orderCells order) (order' := orderCells order') hs.late
    (fun _ _ e => hk.cells e) (fun _ _ e => by unfold orderCells; rw [ho.cells e])
    (fun j x x' i q => by unfold onCellRows; rw [map_through q fun a _ a' _ e => ha.cells e]) sh₂
  refine ⟨g, g₂, fun _ => a, ?_⟩
  rw [he', ← nk]
  have cat : ∀ {α : Type} {x x' : List α} (v : α), mask S x = mask S x' → mask R (x ++ [v]) = mask R (x' ++ [v]) := fun v q => mask_append (mask_mono hR q) rfl
  have lates : ((windowOf (cellsOf keys) (orderCells order) dirs sh₂ (fun j g i => onCellRows args (run j · i) g) (fun j => (keysOf (rowOf keys) e.rows).length + place j) e.late).map fun x => x.1 ++ [x.2.cell]).map (mask R) =
      ((windowOf (cellsOf keys') (orderCells order') dirs g₂ (fun j g i => onCellRows args' (run j · i) g) (fun j => (keysOf (rowOf keys) e.rows).length + place j) e'.late).map fun x => x.1 ++ [x.2.cell]).map (mask R) := by
    rw [List.map_map, List.map_map]
    exact map_through hg₂ fun x _ x' _ q => by simp only [Function.comp_apply, (Prod.mk.inj q).2]; exact cat _ (Prod.mk.inj q).1
  refine ⟨?_, ?_, app2 (app2 (app2 hs.errs err) ?_) ?_, lates, maps_app lates ?_⟩
  · dsimp only; rw [List.map_map, List.map_map]
    exact map_through hg fun x _ x' _ q => by simp only [Function.comp_apply, (Prod.mk.inj q).2]; exact cat _ (Prod.mk.inj q).1
  · dsimp only; rw [hs.ok, all_through hg fun x _ x' _ q => by rw [(Prod.mk.inj q).2]]
  · exact flat_through hg fun x _ x' _ q => by rw [(Prod.mk.inj q).2]
  · exact flat_through hg₂ fun x _ x' _ q => by rw [(Prod.mk.inj q).2]
  · rw [List.map_map, List.map_map]
    exact map_through hs.reach fun c _ c' _ q => mask_append (mask_mono hR q) rfl

/-- The value of a subquery is fixed by the columns that `SubKind.reads` names. -/
theorem Alike.subVal {k : SubKind} (h : Alike k.reads d d') : subVal k d = subVal k d' := by
  have len : d.rows.length = d'.rows.length := by simpa using congrArg List.length h.rows
  unfold Den.subVal
  rw [h.ok, h.errs]
  split
  · rfl
  · cases k with
    | «exists» => simp only [show d.rows.isEmpty = d'.rows.isEmpty by simpa only [List.isEmpty_map] using congrArg List.isEmpty h.rows]
    | scalar =>
      have := h.rows
      match h1 : d.rows, h2 : d'.rows with
      | [], [] => rfl
      | [r], [r'] =>
        rw [h1, h2] at this
        have := (mask_eq.1 (List.cons.inj this).1).2 0 rfl
        simp only [List.headD_eq_head?_getD, List.head?_eq_getElem?, this]
      | [], _ :: _ | _ :: _, [] | [_], _ :: _ :: _ | _ :: _ :: _, [_] => simp [h1, h2] at len
      | _ :: _ :: _, _ :: _ :: _ => rfl

theorem Alike.subMore {k : SubKind} (h : Alike k.reads d d') : subMore k d = subMore k d' := by
  cases k with
  | «exists» => rfl
  | scalar =>
    refine map_through h.reach fun c _ c' _ e => ?_
    simp only [List.headD_eq_head?_getD, List.head?_eq_getElem?, (mask_eq.1 e).2 0 rfl]

end Den
end Flowtract.GoogleSql.Core
