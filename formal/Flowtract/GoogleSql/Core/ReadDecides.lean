import Flowtract.GoogleSql.Core.Places

/-!
# Flowtract.GoogleSql.Core.ReadDecides — the columns that `Rel.partsIn` calls read decide the result

`Rel.partsIn` walks a plan down and says of every operator which columns of its rows are read. `Rel.read_decides` is the reason to believe it: change the tables in every other
column as you like, and the result has the same values in the columns that are read of it. Said of every operator, also of those whose result is not fixed: whatever the engine
may give over the one content, it may give over the other.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Lists that agree place by place -/

section
variable {α α' β γ : Type} {m : α → β} {m' : α' → β}

private theorem flat_through {f : α → List γ} {f' : α' → List γ} : ∀ {l : List α} {l' : List α'}, l.map m = l'.map m' →
    (∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') → l.flatMap f = l'.flatMap f'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | a :: l, a' :: l', h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, hf a List.mem_cons_self a' List.mem_cons_self h.1,
      flat_through h.2 fun b hb b' hb' => hf b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb')]

private theorem map_through {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'} (h : l.map m = l'.map m')
    (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') : l.map f = l'.map f' := by
  rw [List.map_eq_flatMap, List.map_eq_flatMap]
  exact flat_through h fun a ha a' ha' e => by rw [hf a ha a' ha' e]

private theorem filter_through {p : α → Bool} {p' : α' → Bool} {f : α → γ} {f' : α' → γ} {l : List α} {l' : List α'} (h : l.map m = l'.map m')
    (hp : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → p a = p' a') (hf : ∀ a ∈ l, ∀ a' ∈ l', m a = m' a' → f a = f' a') : (l.filter p).map f = (l'.filter p').map f' := by
  have e : ∀ {δ : Type} {p : δ → Bool} {f : δ → γ} (l : List δ), (l.filter p).map f = l.flatMap fun a => if p a then [f a] else [] := fun {δ p f} l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filter_cons, List.flatMap_cons, ← ih]; split <;> rfl
  rw [e, e]
  exact flat_through h fun a ha a' ha' x => by rw [hp a ha a' ha' x, hf a ha a' ha' x]

private theorem idx_through {l : List α} {l' : List α'} (h : l.map m = l'.map m') : l.zipIdx.map (fun x => (m x.1, x.2)) = l'.zipIdx.map fun x => (m' x.1, x.2) := by
  have := congrArg (List.zipIdx · 0) h
  simp only [List.zipIdx_map] at this
  exact this

private theorem at_through {l : List α} {l' : List α'} (h : l.map m = l'.map m') {j : Nat} {a : α} {a' : α'} (ha : l[j]? = some a) (ha' : l'[j]? = some a') : m a = m' a' := by
  have h1 : (l.map m)[j]? = some (m a) := by rw [List.getElem?_map, ha]; rfl
  have h2 : (l'.map m')[j]? = some (m' a') := by rw [List.getElem?_map, ha']; rfl
  exact Option.some.inj (h1.symm.trans (h ▸ h2))

/-- One choice for every place of two lists. -/
private theorem choose_each {κ : Type} [Inhabited κ] {l : List α} {l' : List α'} {P : Nat → α → α' → κ → Prop} (h : ∀ j a a', l[j]? = some a → l'[j]? = some a' → ∃ k, P j a a' k) :
    ∃ g : Nat → κ, ∀ j a a', l[j]? = some a → l'[j]? = some a' → P j a a' (g j) := by
  suffices h : ∀ j, ∃ k, ∀ a a', l[j]? = some a → l'[j]? = some a' → P j a a' k from ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩
  intro j
  by_cases e : ∃ a a', l[j]? = some a ∧ l'[j]? = some a'
  · obtain ⟨a, a', e1, e2⟩ := e
    obtain ⟨k, hk⟩ := h j a a' e1 e2
    exact ⟨k, fun b b' h1 h2 => Option.some.inj (e1.symm.trans h1) ▸ Option.some.inj (e2.symm.trans h2) ▸ hk⟩
  · exact ⟨default, fun a a' h1 h2 => absurd ⟨a, a', h1, h2⟩ e⟩

private theorem insert_through {le : α → α → Bool} {le' : α' → α' → Bool} (hl : ∀ a b a' b', m a = m' a' → m b = m' b' → le a b = le' a' b') {a : α} {a' : α'} (ha : m a = m' a') :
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

private theorem sort_through {le : α → α → Bool} {le' : α' → α' → Bool} (hl : ∀ a b a' b', m a = m' a' → m b = m' b' → le a b = le' a' b') :
    ∀ {l : List α} {l' : List α'}, l.map m = l'.map m' → (sortBy le l).map m = (sortBy le' l').map m'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: l, b' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact insert_through hl h.1 (sort_through hl h.2)

/-- An order of the values is the order of some arrangement of the rows that have them. -/
private theorem perm_lift {k p : List β} (h : k.Perm p) : ∀ {l : List α}, l.map m = k → ∃ l' : List α, l'.Perm l ∧ l'.map m = p := by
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
private theorem Shuffle.like {β : Type} {m : Row → β} (sh : Shuffle Row) {l l' : List Row} (h : (l.map m).Perm (l'.map m)) :
    ∃ sh' : Shuffle Row, (sh'.run l').map m = (sh.run l).map m := by
  obtain ⟨k, hk, e⟩ := perm_lift (l := l') (h.symm.trans ((sh.perm l).symm.map m)) rfl
  obtain ⟨sh', hs, -⟩ := Shuffle.exists_like (α := Row) ⟨id, fun _ => .refl _, fun _ => none, fun _ => (⟨id, fun _ => .refl _⟩, fun _ => none)⟩ hk
  exact ⟨sh', by rw [hs]; exact e⟩

private theorem groups_through {β γ : Type} [DecidableEq β] {m : Row → γ} {key key' : Row → β} (hk : ∀ r r', m r = m r' → key r = key' r') {l l' : List Row} (h : l.map m = l'.map m) :
    (Den.groups key l).map (fun x => (x.1, x.2.map m)) = (Den.groups key' l').map fun x => (x.1, x.2.map m) := by
  unfold Den.groups Den.keysOf
  rw [map_through h fun a _ a' _ e => hk a a' e, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Den.groupOf]
  rw [filter_through (p' := fun r => decide (key' r = k)) h (fun a _ a' _ e => by rw [hk a a' e]) fun _ _ _ _ e => e]

private theorem kept_through {γ : Type} {m : Row → γ} {keys keys' : List CellFn} (hl : keys.length = keys'.length) (hk : ∀ r r', m r = m r' → rowOf keys r = rowOf keys' r')
    {l l' : List Row} (h : l.map m = l'.map m) :
    (Den.keptGroups keys l).map (fun x => (x.1, x.2.map m)) = (Den.keptGroups keys' l').map fun x => (x.1, x.2.map m) := by
  unfold Den.keptGroups
  have e : keys'.isEmpty = keys.isEmpty := by cases keys <;> cases keys' <;> simp_all
  rw [e]
  split
  · simp [h]
  · exact groups_through hk h

/-! ## A recursion whose iterations make choices of their own -/

private theorem rounds_from {d : Bool} {step step' : Nat → List Row → Den} : ∀ {f i : Nat} {seen new : List Row}, (∀ j t, i ≤ j → step j t = step' j t) →
    Den.rounds d step f i seen new = Den.rounds d step' f i seen new
  | 0, _, _, _, _ => rfl
  | f + 1, i, seen, new, h => by
    by_cases e : new = []
    · subst e; rw [Den.rounds_empty, Den.rounds_empty]
    · rw [Den.rounds_some e, Den.rounds_some e, h i new (Nat.le_refl _)]
      exact congrArg _ (funext fun n => rounds_from fun j t hj => h j t (Nat.le_of_succ_le hj))

private theorem rounds_choose {d : Bool} {step : Nat → List Row → Den} {step' : Choice → Nat → List Row → Den} {P : Row → Prop} (hg : ∀ i t, (step i t).errs = [] → (step i t).ok = true)
    (hg' : ∀ c i t, (step' c i t).errs = [] → (step' c i t).ok = true) (hP : ∀ i t, (∀ r ∈ t, P r) → ∀ r ∈ (step i t).rows, P r)
    (hs : ∀ i t, (∀ r ∈ t, P r) → (step i t).errs = [] → (∀ c, (step' c i t).errs = []) → ∃ c, (step i t).rows = (step' c i t).rows) :
    ∀ {f i : Nat} {seen new : List Row}, (∀ r ∈ new, P r) → (Den.rounds d step f i seen new).errs = [] →
      (∀ k : Nat → Choice, (Den.rounds d (fun i t => step' (k i) i t) f i seen new).errs = []) →
        ∃ k : Nat → Choice, (Den.rounds d step f i seen new).rows = (Den.rounds d (fun i t => step' (k i) i t) f i seen new).rows
  | 0, _, _, _, _, _, _ => ⟨fun _ => .plain, rfl⟩
  | f + 1, i, seen, new, hp, h, h' => by
    by_cases e : new = []
    · subst e; exact ⟨fun _ => .plain, by rw [Den.rounds_empty, Den.rounds_empty]⟩
    · rw [Den.rounds_some e] at h ⊢
      simp only [Den.rounds_some e] at h' ⊢
      rw [Den.turn_errs] at h
      simp only [Den.turn_errs, List.append_eq_nil_iff] at h h'
      have a := h.1.1
      have a' : ∀ c, (step' c i new).errs = [] := fun c => (h' fun _ => c).1.1
      have h2 := h.2
      rw [ite_eq_left (hg _ _ a)] at h2
      obtain ⟨c, hc⟩ := hs i new hp a a'
      have tail : ∀ (k : Nat → Choice) (n : List Row), Den.rounds d (fun j t => step' (if j = i then c else k j) j t) f (i + 1) (seen ++ n) n =
          Den.rounds d (fun j t => step' (k j) j t) f (i + 1) (seen ++ n) n := fun k n => rounds_from fun j t hj => by rw [ite_eq_right (by omega)]
      obtain ⟨k, hk⟩ := rounds_choose hg hg' hP hs (f := f) (i := i + 1) (seen := seen ++ Den.fresh d seen (step i new).rows) (new := Den.fresh d seen (step i new).rows)
        (fun r hr => hP i _ hp r (Den.mem_fresh hr)) h2 fun k => by
          have := (h' fun j => if j = i then c else k j).2
          simp only [↓reduceIte] at this
          rw [ite_eq_left (hg' _ _ _ (a' c)), tail, ← hc] at this
          exact this
      refine ⟨fun j => if j = i then c else k j, ?_⟩
      rw [Den.turn_rows, Den.turn_rows, ite_eq_left (hg _ _ a), hk]
      simp only [↓reduceIte]
      rw [ite_eq_left (hg' _ _ _ (a' c)), tail, ← hc]

/-! ## The plan -/

private instance : Inhabited Choice := ⟨.plain⟩

private theorem or_l {a b : Bool} (h : a = true) : (a || b) = true := by simp [h]
private theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private theorem Den.limit_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {order : List (Expr × Dir)} {n : Span} {q : Rel}
    (h : ((Rel.limit order n q).den w db ch s o.full).errs = []) : (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ((Rel.limit order n q).den w db ch s o.full).rows =
      n.cut (Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order 0) (q.den w db (ch.kid 0) (s.at 0) o.full).rows) := by
  simp only [Rel.den, Den.limit, Den.settle_errs, List.append_eq_nil_iff] at h ⊢
  have hr := Den.ready_of (q.den_good w db (ch.kid 0) (s.at 0) o) (exprsOf_good w.env o (order.map (·.1))) h.1 h.2
  exact ⟨h.1, by simp only [Den.settle_rows, hr, ↓reduceIte]⟩

/-- 題名: `Rel.partsIn` が読まれるとしない列は、結果のうち読まれる列の値を変えない

テーブルの 2 つの内容 `db` と `db'` が、計画の読むどのテーブルについても、読まれるとされる列だけを見れば、並べ替えると同じ行を持つとする。
このとき、`db` の上でエンジンがどう選んで（`ch`）得る結果にも、`db'` の上で得られうる結果で、列 `R` の値が、順序も含めて同じものがある。
値の決まらない演算（`LIMIT`、`ANY_VALUE` など）も含めて、演算の種類のすべてについて述べる。

述べていないこと: `db'` の上での計算が失敗しうるとき。結果のうち読まれない列の値。

変数:
* `q` — 計画。例: ビューを開き、条件を下の場所に置いた、文の計画
* `R` — その結果のうち、読まれる列
* `D`、`os`、`ts` — 型を決める宣言と、外側の行の型と、結果の行の型
* `w`、`s` — 外部の答えと、計画の中の場所
* `p` — 外側の行の列のうち、計画の読むもの
* `o`、`o'` — 外側の行。`p` の列の値は同じ
* `ch`、`ch'` — エンジンの選択 -/
theorem Rel.read_decides {w : World} : ∀ (q : Rel) {D : Decls} {db db' : Database} {R p : Columns} {os ts : List SqlType}, w.Conforms D.contracts → D.Given db → D.Given db' →
    q.type? D os = some ts → q.outersAll p = true →
      (∀ n S, (Rel.scan n, S) ∈ q.partsIn R → ∀ t t', db n = some t → db' n = some t' → (t.map (mask S)).Perm (t'.map (mask S))) →
        ∀ (s : Site) (o o' : Row), CellsTyped o.full os → CellsTyped o'.full os → (∀ i, p i = true → o.full[i]? = o'.full[i]?) →
          (∀ ch, (q.den w db' ch s o'.full).errs = []) → ∀ ch, (q.den w db ch s o.full).errs = [] →
            ∃ ch', (q.den w db ch s o.full).rows.map (mask R) = (q.den w db' ch' s o'.full).rows.map (mask R)
  | .scan n, _, db, db', R, _, _, _, _, _, _, _, _, hb, s, o, o', _, _, _, h', ch, h => by
    have h' := h' .plain
    simp only [Rel.den] at h h' ⊢
    cases e : db n with
    | none => rw [e] at h; cases h
    | some t =>
      cases e' : db' n with
      | none => rw [e'] at h'; cases h'
      | some t' =>
        obtain ⟨sh, hs⟩ := (ch.here.order 0).like (hb n R (List.mem_singleton.2 rfl) t t' e e')
        exact ⟨.node { order := fun _ => sh } fun _ => .plain, hs.symm⟩
  | .values _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ch, _ => ⟨ch, rfl⟩
  | .filter e q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Rel.filter_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Rel.filter_rows (h' (.node {} fun _ => c))).1) _ h1
      refine ⟨.node {} fun _ => c, ?_⟩
      rw [h2, (Rel.filter_rows (h' (.node {} fun _ => c))).2]
      refine filter_through hc (fun r _ r' _ x => ?_) fun r _ r' _ x => mask_mono (fun i => or_l) x
      rw [Expr.eval_mask hoo hp.1 (fun i => or_r) x]
    · cases ht
  | .project es q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Rel.project_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Rel.project_rows (h' (.node {} fun _ => c))).1) _ h1
      refine ⟨.node {} fun _ => c, ?_⟩
      rw [h2, (Rel.project_rows (h' (.node {} fun _ => c))).2, List.map_map, List.map_map]
      refine map_through hc fun r _ r' _ x => ?_
      refine mask_eq.2 ⟨by simp [rowOf, exprsOf], fun i hi => ?_⟩
      simp only [rowOf, exprsOf, List.map_map, List.getElem?_map]
      cases he : es[i]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Function.comp_apply]
        rw [Expr.eval_mask hoo (Expr.outersList_iff.1 hp.1 e (List.mem_of_getElem? he)) (fun j hj => ?_) x]
        exact List.any_eq_true.2 ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.2 he, by simp [hi, hj]⟩
    · cases ht
  | .distinct q, _, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' t hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) (s.at 0) o o' ho ho' hoo
        (fun c => h' (.node {} fun _ => c)) (ch.kid 0) h
      refine ⟨.node {} fun _ => c, ?_⟩
      show ((q.den w db (ch.kid 0) (s.at 0) o.full).rows.eraseDups).map _ = ((q.den w db' c (s.at 0) o'.full).rows.eraseDups).map _
      have : (q.den w db (ch.kid 0) (s.at 0) o.full).rows = (q.den w db' c (s.at 0) o'.full).rows := by
        simpa using map_through (f := id) (f' := id) hc fun _ _ _ _ e => mask_all_inj e
      rw [this]
    · cases ht
  | .unnest e outer q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Den.unnest_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' t hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Den.unnest_rows (h' (.node {} fun _ => c))).1) _ h1
      refine ⟨.node {} fun _ => c, ?_⟩
      rw [h2, (Den.unnest_rows (h' (.node {} fun _ => c))).2, List.map_flatMap, List.map_flatMap]
      refine flat_through hc fun r _ r' _ x => ?_
      have x' : mask R r = mask R r' := mask_mono (fun i => or_l) x
      simp only [Den.unnestRow, Den.leftRows, Expr.eval_mask (env := w.env) hoo hp.1 (fun i => or_r) x]
      split
      · simp only [List.map_cons, List.map_nil, mask_append x' rfl]
      · simp only [List.map_map]; exact List.map_congr_left fun b _ => mask_append x' rfl
    · cases ht
  | .union l r, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      obtain ⟨h1, h2, h3⟩ := Rel.union_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides l hw hd hd' el hp.1 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) _ o o' ho ho' hoo
        (fun c => (Rel.union_rows (h' (.node {} fun _ => c))).1) _ h1
      obtain ⟨c2, hc2⟩ := Rel.read_decides r hw hd hd' er hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) _ o o' ho ho' hoo
        (fun c => (Rel.union_rows (h' (.node {} fun _ => c))).2.1) _ h2
      refine ⟨.node {} fun i => if i = 0 then c else c2, ?_⟩
      rw [h3, (Rel.union_rows (h' (.node {} fun i => if i = 0 then c else c2))).2.2, List.map_append, List.map_append]
      exact congr (congrArg _ hc) hc2
    · cases ht
  | .join k wl wr on l r, D, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      split at ht
      · rename_i hwl
        have both : ∀ c : Choice, (l.den w db' (c.kid 0) (s.left k) o'.full).errs = [] ∧ (r.den w db' (c.kid 1) (s.right k) o'.full).errs = [] := fun c => by
          have := h' c
          simp only [Rel.den, Den.join, List.append_eq_nil_iff] at this
          exact this.1
        have hg := Rel.den_good w _ (.join k wl wr on l r) ch s o h
        have h0 := h
        simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h hg ⊢
        obtain ⟨c, hc⟩ := Rel.read_decides l hw hd hd' el hp.1.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) _ o o' ho ho' hoo
          (fun c => (both (.node {} fun _ => c)).1) _ h.1.1
        obtain ⟨c2, hc2⟩ := Rel.read_decides r hw hd hd' er hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) _ o o' ho ho' hoo
          (fun c => (both (.node {} fun _ => c)).2) _ h.1.2
        refine ⟨.node {} fun i => if i = 0 then c else c2, ?_⟩
        have hg' := Rel.den_good w _ (.join k wl wr on l r) (.node {} fun i => if i = 0 then c else c2) s o' (h' _)
        simp only [Rel.den, Den.join] at hg'
        have tl := (Den.typed_iff.1 (l.den_given hw hd el (ch.kid 0) (s.left k) ho)).1
        simp only [Den.settle_rows, hg, hg', ↓reduceIte, List.map_append]
        have e0 : (Choice.node {} fun i => if i = 0 then c else c2).kid 0 = c := rfl
        have e1 : (Choice.node {} fun i => if i = 0 then c else c2).kid 1 = c2 := rfl
        rw [e0, e1]
        have cond : ∀ a, a.length = wl → ∀ a' b b', mask (fun i => R i || on.sees i) a = mask (fun i => R i || on.sees i) a' →
            mask (fun i => R (wl + i) || on.sees (wl + i)) b = mask (fun i => R (wl + i) || on.sees (wl + i)) b' →
              mask (fun i => R i || on.sees i) (a ++ b) = mask (fun i => R i || on.sees i) (a' ++ b') := fun a ha a' b b' x y => mask_append x (by rw [ha]; exact y)
        refine congr (congrArg _ ?_) ?_
        · rw [List.map_flatMap, List.map_flatMap]
          refine flat_through hc fun a ha a' _ x => ?_
          have la : a.length = wl := (tl a ha).length.trans hwl.1.symm
          have inner := filter_through (f := fun b => mask R (a ++ b)) (f' := fun b => mask R (a' ++ b)) (p := fun b => (on.eval w.env o.full (Row.full (a ++ b))).val.isTrue)
            (p' := fun b => (on.eval w.env o'.full (Row.full (a' ++ b))).val.isTrue) hc2
            (fun b _ b' _ y => by rw [Expr.eval_mask hoo hp.1.1 (fun i => or_r) (cond a la a' b b' x y)]) fun b _ b' _ y => mask_mono (fun i => or_l) (cond a la a' b b' x y)
          have he : (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right k) o.full).rows).isEmpty =
              (Den.matched (on.eval w.env o'.full) a' (r.den w db' c2 (s.right k) o'.full).rows).isEmpty := by
            have := congrArg List.isEmpty inner
            simpa only [List.isEmpty_map, Den.matched] using this
          unfold Den.leftRows
          rw [he]
          split
          · simp only [List.map_cons, List.map_nil]
            exact congrArg (fun z => [z]) (mask_append (mask_mono (fun i => or_l) x) rfl)
          · simp only [List.map_map]; exact inner
        · split
          · simp only [List.map_map]
            refine filter_through hc2 (fun b _ b' _ y => ?_) fun b _ b' _ y => ?_
            · refine perm_through_all (.of_eq hc) fun a ha a' _ x => ?_
              have z := Expr.eval_mask (env := w.env) hoo hp.1.1 (fun i => or_r) (cond a ((tl a ha).length.trans hwl.1.symm) a' b b' x y)
              simp only [Row.full, List.map_append] at z
              rw [z]
            · exact mask_append rfl (mask_mono (fun i hi => or_l (by simpa [nulls] using hi)) y)
          · rfl
      · cases ht
    · cases ht
  | .agg keys aggs q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      obtain ⟨h1, -, h2⟩ := Rel.agg_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Rel.agg_rows (h' (.node {} fun _ => c))).1) _ h1
      refine ⟨.node ch.here fun _ => c, ?_⟩
      have key : ∀ r r', mask (readInGroups keys aggs R) r = mask (readInGroups keys aggs R) r' → rowOf (exprsOf w.env o.full keys) r = rowOf (exprsOf w.env o'.full keys) r' :=
        fun r r' x => rowOf_mask hoo hp.1.1 (fun i => or_l) x
      rw [h2, (Rel.agg_rows (h' (.node ch.here fun _ => c))).2.2, List.map_map, List.map_map]
      refine map_through (idx_through (kept_through (by simp [exprsOf]) key hc)) fun x hx x' _ ek => ?_
      simp only [Prod.mk.injEq] at ek
      obtain ⟨⟨ek, eg⟩, ei⟩ := ek
      have el : x.1.1.length = keys.length := by simpa [exprsOf] using (keptGroups_mem (List.fst_mem_of_mem_zipIdx hx)).2
      simp only [Function.comp_apply]
      rw [← ek, ← ei]
      refine mask_append rfl (mask_eq.2 ⟨by simp [Den.AggSpec.kept, aggSpec], fun j hj => ?_⟩)
      rw [el] at hj
      simp only [Den.AggSpec.kept, aggSpec, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
      cases hj' : aggs[j]? with
      | none => rfl
      | some a =>
        have hm := List.mk_mem_zipIdx_iff_getElem?.2 hj'
        have pg : x.1.2.map (rowOf (exprsOf w.env o.full a.args)) = x'.1.2.map (rowOf (exprsOf w.env o'.full a.args)) :=
          map_through eg fun r _ r' _ y => rowOf_mask hoo (hp.1.2 a (List.mem_of_getElem? hj')) (fun i hi => or_r (List.any_eq_true.2 ⟨(a, j), hm, by simp [hj, hi]⟩)) y
        simp only [Option.map_some, Function.comp_apply, pg]
        rfl
    · cases ht
  | .window part order f args q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      obtain ⟨h1, -, h2⟩ := Rel.window_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Rel.window_rows (h' (.node {} fun _ => c))).1) _ h1
      generalize hS : (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i (order.map (·.1)) || Expr.seesAny i args))) = S at hc
      have key : ∀ r r', mask S r = mask S r' → rowOf (exprsOf w.env o.full part) r = rowOf (exprsOf w.env o'.full part) r' :=
        fun r r' x => rowOf_mask hoo hp.1.1.1 (fun i hi => by rw [← hS]; exact or_r (or_l hi)) x
      have ord : ∀ r r', mask S r = mask S r' → rowOf (exprsOf w.env o.full (order.map (·.1))) r = rowOf (exprsOf w.env o'.full (order.map (·.1))) r' :=
        fun r r' x => rowOf_mask hoo hp.1.1.2 (fun i hi => by rw [← hS]; exact or_r (or_r (or_l hi))) x
      have arg : ∀ r r', mask S r = mask S r' → rowOf (exprsOf w.env o.full args) r = rowOf (exprsOf w.env o'.full args) r' :=
        fun r r' x => rowOf_mask hoo hp.1.2 (fun i hi => by rw [← hS]; exact or_r (or_r (or_r hi))) x
      have gs := groups_through key hc
      obtain ⟨g, hg⟩ := choose_each (κ := Shuffle Row) (P := fun j x x' sh => (sh.run x'.2).map (mask S) = ((ch.here.order (2 * j)).run x.2).map (mask S))
        fun j x x' e1 e2 => (ch.here.order (2 * j)).like (.of_eq (Prod.mk.inj (at_through gs e1 e2)).2)
      let c' : Choice := .node { ch.here with order := fun n => if n % 2 = 0 then g (n / 2) else ch.here.order n } fun _ => c
      refine ⟨c', ?_⟩
      have run : ∀ j, winRun w f c' s j = winRun w f ch s j := fun j => by
        funext rows i
        have : c'.here.order (2 * j + 1) = ch.here.order (2 * j + 1) := by show (if _ then _ else _) = _; rw [ite_eq_right (by omega)]
        unfold winRun; rw [this]
      have even : ∀ j, c'.here.order (2 * j) = g j := fun j => by show (if _ then _ else _) = _; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
      rw [h2, (Rel.window_rows (h' c')).2.2, List.map_map, List.map_map]
      unfold Den.windowOf
      rw [List.map_flatMap, List.map_flatMap]
      refine flat_through (idx_through gs) fun x hx x' hx' ek => ?_
      simp only [Prod.mk.injEq] at ek
      obtain ⟨-, ei⟩ := ek
      have at1 := List.mem_zipIdx_iff_getElem?.1 hx
      have at2 := List.mem_zipIdx_iff_getElem?.1 hx'
      rw [← ei] at at2 ⊢
      have sorted : (Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) x.1.2).map (mask S) =
          (Den.sorted (rowOf (exprsOf w.env o'.full (order.map (·.1)))) (order.map (·.2)) (c'.here.order (2 * x.2)) x'.1.2).map (mask S) :=
        sort_through (fun a b a' b' ea eb => by rw [ord a a' ea, ord b b' eb]) (by rw [even]; exact (hg x.2 _ _ at1 at2).symm)
      rw [List.map_map, List.map_map]
      refine map_through (idx_through sorted) fun y _ y' _ ey => ?_
      simp only [Prod.mk.injEq] at ey
      simp only [Function.comp_apply, run, id]
      rw [map_through sorted fun a _ a' _ e => arg a a' e, ey.2]
      exact mask_append (mask_mono (fun i hi => by rw [← hS]; exact or_l hi) ey.1) rfl
    · cases ht
  | .limit order n q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      obtain ⟨h1, h2⟩ := Den.limit_rows h
      obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
        (fun c => (Den.limit_rows (h' (.node {} fun _ => c))).1) _ h1
      obtain ⟨sh, hs⟩ := (ch.here.order 0).like (.of_eq hc)
      refine ⟨.node { order := fun _ => sh } fun _ => c, ?_⟩
      rw [h2, (Den.limit_rows (h' (.node { order := fun _ => sh } fun _ => c))).2]
      have sorted := sort_through (le := fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a) (rowOf (exprsOf w.env o.full (order.map (·.1))) b))
        (le' := fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o'.full (order.map (·.1))) a) (rowOf (exprsOf w.env o'.full (order.map (·.1))) b))
        (fun a b a' b' ea eb => by rw [rowOf_mask hoo hp.1 (fun i => or_r) ea, rowOf_mask hoo hp.1 (fun i => or_r) eb]) hs.symm
      have cut := congrArg n.cut sorted
      simp only [Span.cut, ← List.map_drop, ← List.map_take] at cut
      exact map_through cut fun _ _ _ _ x => mask_mono (fun i => or_l) x
    · cases ht
  | .apply k n sub q, D, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · have he : ∃ us, sub.type? D ts = some us := by
          split at ht
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases ht
        obtain ⟨us, he⟩ := he
        obtain ⟨h1, g1, h2⟩ := Rel.apply_rows h
        obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x))) _ o o' ho ho' hoo
          (fun c => (Rel.apply_rows (h' (.node {} fun _ => c))).1) _ h1
        have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
        have tq' := (Den.typed_iff.1 (q.den_given hw hd' e c (s.at 0) ho')).1
        obtain ⟨g, hg⟩ := choose_each (κ := Choice) (l := (q.den w _ (ch.kid 0) (s.at 0) o.full).rows) (l' := (q.den w _ c (s.at 0) o'.full).rows)
          (P := fun j x x' c2 => (Den.subVal k (sub.den w _ (ch.kid (j + 1 + 1)) ((s.at 1).at (j + 1)) x.full)).val = (Den.subVal k (sub.den w _ c2 ((s.at 1).at (j + 1)) x'.full)).val)
          fun j x x' e1 e2 => by
            have y := at_through hc e1 e2
            have f1 := subVal_errs (g1 (x, j) (List.mk_mem_zipIdx_iff_getElem?.2 e1))
            have f2 : ∀ c2, (sub.den w _ c2 ((s.at 1).at (j + 1)) x'.full).errs = [] := fun c2 =>
              subVal_errs ((Rel.apply_rows (h' (.node {} fun i => if i = 0 then c else c2))).2.1 (x', j) (List.mk_mem_zipIdx_iff_getElem?.2 e2))
            obtain ⟨c2, h3⟩ := Rel.read_decides sub (p := fun i => sub.looks i) hw hd hd' he Rel.outers_looks
              (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) _ x x' (cellsTyped_full.2 (tq _ (List.mem_of_getElem? e1)))
              (cellsTyped_full.2 (tq' _ (List.mem_of_getElem? e2))) (fun i hi => by simp only [Row.full, List.getElem?_map, (mask_eq.1 y).2 i (or_r hi)]) f2 _ f1
            exact ⟨c2, subVal_masks (sub.den_good w _ _ _ x f1) (sub.den_good w _ _ _ x' (f2 c2)) (.of_eq h3)⟩
        let c' : Choice := .node {} fun i => match i with | 0 => c | i + 1 => g (i - 1)
        refine ⟨c', ?_⟩
        rw [h2, (Rel.apply_rows (h' c')).2.2, List.map_map, List.map_map]
        refine map_through (idx_through hc) fun x hx x' hx' y => ?_
        simp only [Prod.mk.injEq] at y
        obtain ⟨y, ei⟩ := y
        have at1 := List.mem_zipIdx_iff_getElem?.1 hx
        have at2 := List.mem_zipIdx_iff_getElem?.1 hx'
        simp only [Function.comp_apply]
        rw [← ei] at at2 ⊢
        exact mask_append (mask_mono (fun i => or_l) y) (congrArg (fun v => mask _ [v]) (hg x.2 _ _ at1 at2))
      · cases ht
    · cases ht
  | .call f consts args q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨h1, v, g1, h2⟩ := Rel.call_rows h
    obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp.2 (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
      (fun c => (Rel.call_rows (h' (.node {} fun _ => c))).1) _ h1
    refine ⟨.node {} fun _ => c, ?_⟩
    obtain ⟨-, v', g1', h2'⟩ := Rel.call_rows (h' (.node {} fun _ => c))
    rw [h2, h2', List.map_map, List.map_map]
    refine map_through (idx_through hc) fun x hx x' hx' y => ?_
    simp only [Prod.mk.injEq] at y
    obtain ⟨y, ei⟩ := y
    simp only [Function.comp_apply]
    refine mask_append (mask_mono (fun i => or_l) y) (congrArg (fun v => mask _ [v]) ?_)
    have a1 := g1 x hx
    have a2 := g1' x' hx'
    rw [← rowOf_mask hoo hp.1 (fun i => or_r) y, ← ei, a1] at a2
    rw [← ei]
    simpa using a2
  | .rowwise f consts is n q, _, _, _, R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨h1, -, h2⟩ := Rel.rowwise_rows h
    obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
      (fun c => (Rel.rowwise_rows (h' (.node {} fun _ => c))).1) _ h1
    refine ⟨.node {} fun _ => c, ?_⟩
    rw [h2, (Rel.rowwise_rows (h' (.node {} fun _ => c))).2.2, List.map_flatMap, List.map_flatMap]
    refine flat_through (idx_through hc) fun x _ x' _ y => ?_
    simp only [Prod.mk.injEq] at y
    obtain ⟨y, ei⟩ := y
    have ea : Den.argRow is x.1 = Den.argRow is x'.1 := List.map_congr_left fun i hi => by
      simp only [List.getD_eq_getElem?_getD, (mask_eq.1 y).2 i (or_r (by simpa using hi))]
    rw [ea, ei, List.map_map, List.map_map]
    exact List.map_congr_left fun b _ => mask_append (mask_mono (fun i => or_l) y) rfl
  | .table f consts q, _, db, db', R, p, _, _, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    obtain ⟨ts, e⟩ : ∃ ts, q.type? _ _ = some ts := by
      simp only [Rel.type?] at ht
      split at ht
      · exact ⟨_, ‹_›⟩
      · cases ht
    obtain ⟨h1, a1⟩ := Rel.table_rows h
    obtain ⟨c, hc⟩ := Rel.read_decides q hw hd hd' e hp (fun n S x => hb n S (List.mem_cons_of_mem _ x)) _ o o' ho ho' hoo
      (fun c => (Rel.table_rows (h' (.node {} fun _ => c))).1) _ h1
    refine ⟨.node ch.here fun _ => c, ?_⟩
    have a2 := (Rel.table_rows (h' (.node ch.here fun _ => c))).2
    have : (q.den w db (ch.kid 0) (s.at 0) o.full).rows = (q.den w db' c (s.at 0) o'.full).rows := by
      simpa using map_through (f := id) (f' := id) hc fun _ _ _ _ e => mask_all_inj e
    rw [this] at a1
    exact congrArg _ (Except.ok.inj (a1.symm.trans a2))
  | .recur d b st, D, db, db', R, p, _, ts, hw, hd, hd', ht, hp, hb, s, o, o', ho, ho', hoo, h', ch, h => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    obtain ⟨tb, tst, -⟩ := Rel.type?_recur ht
    have same : ∀ {l l' : List Row}, l.map (mask .all) = l'.map (mask .all) → l = l' := fun e => by
      simpa using map_through (f := id) (f' := id) e fun _ _ _ _ e => mask_all_inj e
    simp only [Rel.den, Den.recur, Den.turn_errs, List.append_eq_nil_iff, and_true] at h h'
    have g1 := b.den_good w _ _ _ o h.1
    have h2 := h.2
    rw [ite_eq_left g1] at h2
    have b' : ∀ c, (b.den w db' c (s.at 0) o'.full).errs = [] := fun c => (h' (.node {} fun _ => c)).1
    obtain ⟨c, hc⟩ := Rel.read_decides b hw hd hd' tb hp.1 (fun n S x => hb n S (List.mem_cons_of_mem _ (List.mem_append_left _ x))) _ o o' ho ho' hoo b' _ h.1
    have hc := same hc
    obtain ⟨k, hk⟩ := rounds_choose (d := d) (P := fun r => r.Typed ts) (step' := fun c i t => st.den w (db'.set workName t) c ((s.at 1).at i) o'.full)
      (fun i t => st.den_good w _ _ _ o) (fun c i t => st.den_good w _ _ _ o')
      (fun i t ht' => (Den.typed_iff.1 (st.den_given (D := D.set workName ts) hw (hd.set ht') tst (ch.kid (i + 1)) ((s.at 1).at i) ho)).1)
      (fun i t ht' e e' => by
        obtain ⟨c, hc⟩ := Rel.read_decides st (D := D.set workName ts) (R := .all) hw (hd.set ht') (hd'.set ht') tst hp.2 (fun n S x u u' hu hu' => by
          by_cases hn : n = workName
          · subst hn
            simp only [Database.set, ↓reduceIte, Option.some.injEq] at hu hu'
            rw [← hu, ← hu']
          · simp only [Database.set, hn, ↓reduceIte] at hu hu'
            exact hb n S (List.mem_cons_of_mem _ (List.mem_append_right _ x)) u u' hu hu') _ o o' ho ho' hoo e' _ e
        exact ⟨c, same hc⟩)
      (fun r hr => (Den.typed_iff.1 (b.den_given hw hd tb (ch.kid 0) (s.at 0) ho)).1 r (Den.mem_fresh hr)) h2 fun k => by
        have := (h' (.node {} fun i => match i with | 0 => c | i + 1 => k i)).2
        rw [ite_eq_left (b.den_good w _ _ _ o' (b' _))] at this
        rw [hc]; exact this
    refine ⟨.node {} fun i => match i with | 0 => c | i + 1 => k i, congrArg _ ?_⟩
    simp only [Rel.den, Den.recur, Den.turn_rows]
    rw [ite_eq_left g1, ite_eq_left (b.den_good w _ _ _ o' (b' _)), hk, hc]
    rfl

end Flowtract.GoogleSql.Core
