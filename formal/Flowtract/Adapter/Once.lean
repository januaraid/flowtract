/-!
# Flowtract.Adapter.Once — a value for every entry of a graph, each made once

`graph` lists entries with the entries they need, and `make` makes the value of an entry from the values of those. Written as a recursion this makes an entry
anew on every path that leads to it, and the paths can double from one layer to the next. `table` keeps the values it made. It gives what the
recursion gives, for every graph (`table_level`); without a cycle every value is made exactly once (`table_once`). Used for the ephemeral models of dbt
and for the functions a project makes.
-/

namespace Flowtract.Adapter.Once

variable {κ ν : Type} [BEq κ]

/-- 意味: `graph` の要素 `k` の値を、必要とする要素の値から、多くとも `n` 段たどって作ったもの。一覧に無い要素と、`n` 段で届かない要素では「なし」。
経路ごとに作り直すので、意味を述べるためだけに使う。 -/
def level (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) : Nat → κ → Option ν
  | 0, _ => none
  | n + 1, k => (graph.lookup k).map fun ks => make (ks.map fun x => (x, level graph make n x))

/-- Depth first, with the list of what is left to do: every call does one step and `n` is the most steps, so the number the caller gives is a bound on
the work. What an entry needs is followed only while the table does not have the entry, and its value is made when all of that is done.

意味: 要素とその必要とするものを順に調べて、値の表を作ること。`n` は手順の数の上限で、足りなければ「なし」。
残りの仕事の一覧で、`(k, なし)` は要素 `k` を調べること、`(k, ks)` は、必要とする `ks` を調べ終えた後に、`k` の値を作って表に加えることである。
表 `done` にある要素は、もう調べない。 -/
def settle (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) : Nat → List (κ × Option (List κ)) → List (κ × ν) → Option (List (κ × ν))
  | _, [], done => some done
  | 0, _ :: _, _ => none
  | n + 1, (id, none) :: todo, done =>
    if (done.lookup id).isSome then settle graph make n todo done else
    match graph.lookup id with
    | none => settle graph make n todo done
    | some ds => settle graph make n (ds.map (·, none) ++ (id, some ds) :: todo) done
  | n + 1, (id, some ds) :: todo, done => settle graph make n todo ((id, make (ds.map fun d => (d, done.lookup d))) :: done)

/-- 意味: 表 `found` から、すべての要素の値を 1 段先まで作り直したもの。 -/
def next (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) (found : List (κ × ν)) : List (κ × ν) :=
  graph.map fun x => (x.1, make (x.2.map fun d => (d, found.lookup d)))

/-- 意味: `next` を、変わらなくなるまで、多くとも `n` 回くり返したもの。 -/
def rounds [BEq ν] (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) : Nat → List (κ × ν) → List (κ × ν)
  | 0, found => found
  | n + 1, found => if next graph make found == found then found else rounds graph make n (next graph make found)

/-- `rounds` alone gives the same values (`table_level`), but its work grows with the depth too: compiled, for 300 functions in 30 layers or more, over 7 s instead of
less than half a second (research/cost-model/ephemeral.md).

意味: すべての要素の値の表。循環が無ければ、どの値も 1 回だけ作る（`table_once`）。手順の数の上限は、必要とする要素の数の合計に、要素の数の 2 倍を加えたものである。
循環があって終わらなければ、すべての値を 1 段ずつ、多くとも `m` 回作り直す（`rounds`）。 -/
def table [BEq ν] (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) (m : Nat) : List (κ × ν) :=
  match settle graph make ((graph.map (·.2.length)).sum + 2 * graph.length) (graph.map (·.1, none)) [] with
  | some done => if done.length ≤ graph.length then done else rounds graph make m []
  | none => rounds graph make m []

variable [LawfulBEq κ] {make : List (κ × Option ν) → ν}

omit [LawfulBEq κ] in
private theorem lookup_values {α β : Type} (f : α → β) (k : κ) : ∀ l : List (κ × α), (l.map fun x => (x.1, f x.2)).lookup k = (l.lookup k).map f
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    cases k == a
    · exact lookup_values f k l
    · rfl

omit [LawfulBEq κ] in
private theorem next_level {graph : List (κ × List κ)} {found : List (κ × ν)} {n : Nat} (h : ∀ k, found.lookup k = level graph make n k) (k : κ) :
    (next graph make found).lookup k = level graph make (n + 1) k := by
  simp only [next, level, h]
  exact lookup_values (fun ks => make (ks.map fun d => (d, level graph make n d))) k graph

omit [LawfulBEq κ] in
private theorem level_stays {graph : List (κ × List κ)} {found : List (κ × ν)} {n : Nat} (h : ∀ k, found.lookup k = level graph make n k)
    (hs : next graph make found = found) : ∀ (m : Nat) (k : κ), found.lookup k = level graph make (n + m) k
  | 0, k => h k
  | m + 1, k => by
    have := next_level (level_stays h hs m) k
    rwa [hs] at this

private theorem rounds_level [BEq ν] [LawfulBEq ν] {graph : List (κ × List κ)} : ∀ (m : Nat) {found : List (κ × ν)} {n : Nat},
    (∀ k, found.lookup k = level graph make n k) → ∀ k, (rounds graph make m found).lookup k = level graph make (n + m) k
  | 0, _, _, h, k => h k
  | m + 1, found, n, h, k => by
    unfold rounds
    split
    · rename_i hs
      exact level_stays h (eq_of_beq hs) (m + 1) k
    · rw [rounds_level m (next_level h) k]
      congr 1
      omega

/-! `Known`: nothing is left to do for an entry. `Ready`: what is left to do has what an entry needs before the entry. `Final`: no further level changes a value. -/

private def Known (graph : List (κ × List κ)) (done : List (κ × ν)) (id : κ) : Prop := (done.lookup id).isSome = true ∨ graph.lookup id = none

private def Ready (graph : List (κ × List κ)) : (κ → Prop) → List (κ × Option (List κ)) → Prop
  | _, [] => True
  | K, (id, none) :: todo => Ready graph (fun x => K x ∨ x = id) todo
  | K, (id, some ds) :: todo => graph.lookup id = some ds ∧ (∀ d ∈ ds, K d) ∧ Ready graph (fun x => K x ∨ x = id) todo

omit [LawfulBEq κ] in
private theorem Ready.mono {graph : List (κ × List κ)} : ∀ {todo : List (κ × Option (List κ))} {K L : κ → Prop},
    (∀ x, K x → L x) → Ready graph K todo → Ready graph L todo
  | [], _, _, _, _ => trivial
  | (id, none) :: _, K, L, h, hr => Ready.mono (K := fun x => K x ∨ x = id) (L := fun x => L x ∨ x = id) (fun x hx => hx.imp_left (h x)) hr
  | (_, some _) :: _, _, _, h, hr => ⟨hr.1, fun d hd => h d (hr.2.1 d hd), Ready.mono (fun x hx => hx.imp_left (h x)) hr.2.2⟩

omit [LawfulBEq κ] in
private theorem Ready.looks {graph : List (κ × List κ)} {todo : List (κ × Option (List κ))} :
    ∀ {ds : List κ} {K : κ → Prop}, Ready graph (fun x => K x ∨ x ∈ ds) todo → Ready graph K (ds.map (·, none) ++ todo)
  | [], _, h => Ready.mono (fun _ hx => hx.elim (fun h => h) fun hx => absurd hx List.not_mem_nil) h
  | d :: _, K, h => show Ready graph (fun x => K x ∨ x = d) _ from
    Ready.looks (Ready.mono (fun _ hx => hx.elim (.inl ∘ .inl) fun hx => (List.mem_cons.1 hx).elim (.inl ∘ .inr) .inr) h)

private theorem known_cons {graph : List (κ × List κ)} {done : List (κ × ν)} {id x : κ} {v : ν} (h : Known graph done x ∨ x = id) :
    Known graph ((id, v) :: done) x := by
  unfold Known at *
  rw [List.lookup_cons]
  by_cases hx : x = id
  · subst hx; simp
  · simp only [beq_eq_false_iff_ne.2 hx]; exact h.resolve_right hx

/-- Every value is final once there were as many replacements as there are entries. -/
private def Final (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) (done : List (κ × ν)) : Prop :=
  ∀ id v, done.lookup id = some v → ∀ m, done.length ≤ m → level graph make m id = some v

private theorem final_cons {graph : List (κ × List κ)} {done : List (κ × ν)} {id : κ} {ds : List κ} (hf : Final graph make done)
    (hl : graph.lookup id = some ds) (hk : ∀ d ∈ ds, Known graph done d) : Final graph make ((id, make (ds.map fun d => (d, done.lookup d))) :: done) := by
  intro x v hx m hm
  rw [List.lookup_cons] at hx
  by_cases h : x = id
  · subst h
    simp only [beq_self_eq_true, Option.some.injEq] at hx
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [level, hl, Option.map_some, ← hx]
    congr 2
    refine List.map_congr_left fun d hd => congrArg (d, ·) ?_
    cases hd' : done.lookup d with
    | some w => exact hf d w hd' m (by simp at hm; omega)
    | none =>
      have := (hk d hd).resolve_left (by simp [hd'])
      cases m <;> simp [level, this]
  · simp only [beq_eq_false_iff_ne.2 h] at hx
    exact hf x v hx m (by simp at hm; omega)

private theorem settle_final {graph : List (κ × List κ)} : ∀ (n : Nat) {todo : List (κ × Option (List κ))} {done t : List (κ × ν)},
    settle graph make n todo done = some t → Final graph make done → Ready graph (Known graph done) todo →
      Final graph make t ∧ ∀ id, (Known graph done id ∨ ∃ o, (id, o) ∈ todo) → Known graph t id
  | n, [], done, t, h, hf, _ => by
    have : done = t := by cases n <;> simpa [settle] using h
    subst this
    exact ⟨hf, fun id hid => hid.elim (fun h => h) fun ⟨_, h⟩ => absurd h List.not_mem_nil⟩
  | 0, _ :: _, _, _, h, _, _ => by simp [settle] at h
  | n + 1, (id, none) :: todo, done, t, h, hf, hr => by
    have skip (hk : Known graph done id) (h : settle graph make n todo done = some t) := settle_final n h hf
      (Ready.mono (fun x hx => hx.elim (fun h => h) fun e => e ▸ hk) (show Ready graph (fun x => Known graph done x ∨ x = id) todo from hr))
    have fin (hk : Known graph done id) (h : settle graph make n todo done = some t) :
        Final graph make t ∧ ∀ x, (Known graph done x ∨ ∃ o, (x, o) ∈ (id, none) :: todo) → Known graph t x := by
      obtain ⟨h1, h2⟩ := skip hk h
      refine ⟨h1, fun x hx => h2 x ?_⟩
      rcases hx with hx | ⟨o, hx⟩
      · exact .inl hx
      · rcases List.mem_cons.1 hx with e | hx
        · cases e; exact .inl hk
        · exact .inr ⟨o, hx⟩
    unfold settle at h
    split at h
    · next hs => exact fin (.inl hs) h
    · split at h
      · next hl => exact fin (.inr hl) h
      · next ds hl =>
        obtain ⟨h1, h2⟩ := settle_final n h hf (Ready.looks ⟨hl, fun d hd => .inr hd,
          Ready.mono (fun x hx => hx.imp_left .inl) (show Ready graph (fun x => Known graph done x ∨ x = id) todo from hr)⟩)
        refine ⟨h1, fun x hx => h2 x (hx.imp_right fun ⟨o, hx⟩ => ?_)⟩
        rcases List.mem_cons.1 hx with e | hx
        · cases e; exact ⟨some ds, by simp⟩
        · exact ⟨o, by simp [hx]⟩
  | n + 1, (id, some ds) :: todo, done, t, h, hf, hr => by
    unfold settle at h
    obtain ⟨h1, h2⟩ := settle_final n h (final_cons hf hr.1 hr.2.1) (Ready.mono (fun x hx => known_cons hx) hr.2.2)
    refine ⟨h1, fun x hx => h2 x ?_⟩
    rcases hx with hx | ⟨o, hx⟩
    · exact .inl (known_cons (.inl hx))
    · rcases List.mem_cons.1 hx with e | hx
      · cases e; exact .inl (known_cons (.inr rfl))
      · exact .inr ⟨o, hx⟩

private theorem settle_all {graph : List (κ × List κ)} {t : List (κ × ν)} {n : Nat} (h : settle graph make n (graph.map (·.1, none)) [] = some t) :
    Final graph make t ∧ ∀ x ∈ graph, (t.lookup x.1).isSome = true := by
  obtain ⟨h1, h2⟩ := settle_final n h (fun _ _ h => by cases h) (by
    have := Ready.looks (graph := graph) (todo := []) (ds := graph.map (·.1)) (K := Known graph ([] : List (κ × ν))) trivial
    rwa [List.append_nil, List.map_map] at this)
  refine ⟨h1, fun x hx => (h2 x.1 (.inr ⟨none, List.mem_map.2 ⟨x, hx, rfl⟩⟩)).resolve_right fun hl => ?_⟩
  have := List.lookup_isSome_iff.2 ⟨x, hx, beq_self_eq_true x.1⟩
  rw [hl] at this
  cases this

/-- 題名: 表の値は、要素ごとに必要とするものを `m` 段までたどって作った値と同じである

No premise on the graph: cycles, entries listed twice and needs that are no entries are included.

変数:
* `graph` — 要素と、それが必要とする要素
* `make` — 必要とする要素の値から、要素の値を作る関数
* `m` — たどる段数。要素の数以上
* `k` — 要素 -/
theorem table_level [BEq ν] [LawfulBEq ν] (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) {m : Nat} (hm : graph.length ≤ m) (k : κ) :
    (table graph make m).lookup k = level graph make m k := by
  have hr : (rounds graph make m []).lookup k = level graph make m k := by
    rw [rounds_level (n := 0) m (fun _ => rfl) k, Nat.zero_add]
  unfold table
  split
  · next done h =>
    split
    · next hn =>
      obtain ⟨h1, h2⟩ := settle_all h
      cases hk : done.lookup k with
      | some v => exact (h1 k v hk m (Nat.le_trans hn hm)).symm
      | none =>
        have hg : graph.lookup k = none := by
          rw [← Option.not_isSome_iff_eq_none]
          intro hs
          obtain ⟨x, hx, he⟩ := List.lookup_isSome_iff.1 hs
          have := h2 x hx
          rw [← eq_of_beq he, hk] at this
          cases this
        cases m <;> simp [level, hg]
    · exact hr
  · exact hr

/-! ## Each value once

`settle` does one step per call, and the number of calls is at most its first argument. What is proved is that a number that grows with the entries and their
needs, not with the paths, is enough, and that the table then has every entry exactly once: a value is made by the one step that adds it, and no step removes one. -/

/-- 意味: 要素 `k` が `x` を、直接に、またはほかの要素を通して、必要とすること。 -/
inductive Below (graph : List (κ × List κ)) : κ → κ → Prop where
  | here {k d : κ} {ds : List κ} (h : graph.lookup k = some ds) (hd : d ∈ ds) : Below graph k d
  | step {k d x : κ} {ds : List κ} (h : graph.lookup k = some ds) (hd : d ∈ ds) (hx : Below graph d x) : Below graph k x

omit [LawfulBEq κ] in
private theorem Below.then {graph : List (κ × List κ)} {a b c : κ} (h : Below graph a b) (g : Below graph b c) : Below graph a c := by
  induction h with
  | here h hd => exact .step h hd g
  | step h hd _ ih => exact .step h hd (ih g)

/-- The steps the entries of a table cost. -/
private def spent (graph : List (κ × List κ)) (ids : List κ) : Nat := (ids.map fun x => ((graph.lookup x).getD []).length + 1).sum

private theorem spent_le : ∀ {graph : List (κ × List κ)} {ids : List κ}, ids.Nodup → (∀ x ∈ ids, x ∈ graph.map (·.1)) →
    spent graph ids ≤ (graph.map (·.2.length)).sum + graph.length
  | [], [], _, _ => Nat.le_refl _
  | [], x :: _, _, h => absurd (h x List.mem_cons_self) List.not_mem_nil
  | (a, ds) :: graph, ids, hn, h => by
    have rest : ∀ l : List κ, a ∉ l → spent ((a, ds) :: graph) l = spent graph l := fun l hl => by
      unfold spent
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have hne : (x == a) = false := beq_eq_false_iff_ne.2 fun e => hl (by rw [← e]; exact hx)
      simp only [List.lookup_cons, hne]
    have sub : ∀ l : List κ, a ∉ l → (∀ x ∈ l, x ∈ ids) → ∀ x ∈ l, x ∈ graph.map (·.1) := fun l hl hs x hx =>
      (List.mem_cons.1 (h x (hs x hx))).resolve_left fun e => hl (by have e : x = a := e; exact e ▸ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases ha : a ∈ ids
    · have hna := hn.not_mem_erase (a := a)
      have := spent_le (hn.erase a) (sub _ hna fun x hx => List.mem_of_mem_erase hx)
      have e : spent ((a, ds) :: graph) ids = (ds.length + 1) + spent ((a, ds) :: graph) (ids.erase a) := by
        unfold spent
        rw [((List.perm_cons_erase ha).map _).sum_nat]
        simp
      rw [e, rest _ hna]; omega
    · have := spent_le hn (sub ids ha fun _ hx => hx)
      rw [rest _ ha]; omega

private theorem settle_look {graph : List (κ × List κ)} (hc : ∀ id, ¬ Below graph id id) :
    ∀ (f : Nat) (path : List κ), path.length + f = graph.length + 1 → path.Nodup → (∀ p ∈ path, p ∈ graph.map (·.1)) →
    ∀ (ids : List κ), (∀ p ∈ path, ∀ id ∈ ids, Below graph p id) →
    ∀ (done : List (κ × ν)), (done.map (·.1)).Nodup → (∀ x ∈ done.map (·.1), x ∈ graph.map (·.1)) →
      ∃ (c : Nat) (t : List (κ × ν)), (∀ k todo, settle graph make (c + k) (ids.map (·, none) ++ todo) done = settle graph make k todo t) ∧
        c + spent graph (done.map (·.1)) ≤ ids.length + spent graph (t.map (·.1)) ∧ (t.map (·.1)).Nodup ∧ (∀ x ∈ t.map (·.1), x ∈ graph.map (·.1)) ∧
        ∀ x ∈ t.map (·.1), x ∈ done.map (·.1) ∨ ∃ id ∈ ids, x = id ∨ Below graph id x
  | 0, path, hl, hn, hp, _, _, _, _, _ => by
    have := hn.length_le_of_subset hp
    simp only [List.length_map] at this
    omega
  | _ + 1, _, _, _, _, [], _, done, h1, h2 => ⟨0, done, fun k _ => by simp, by simp, h1, h2, fun x hx => .inl hx⟩
  | f + 1, path, hl, hn, hp, id :: ids, hi, done, h1, h2 => by
    have hid : ∀ p ∈ path, Below graph p id := fun p hp' => hi p hp' id List.mem_cons_self
    have hids : ∀ p ∈ path, ∀ d ∈ ids, Below graph p d := fun p hp' d hd => hi p hp' d (List.mem_cons_of_mem _ hd)
    -- the first one
    have first : ∃ (c : Nat) (t : List (κ × ν)), (∀ k todo, settle graph make (c + k) ((id, none) :: todo) done = settle graph make k todo t) ∧
        c + spent graph (done.map (·.1)) ≤ 1 + spent graph (t.map (·.1)) ∧ (t.map (·.1)).Nodup ∧ (∀ x ∈ t.map (·.1), x ∈ graph.map (·.1)) ∧
        ∀ x ∈ t.map (·.1), x ∈ done.map (·.1) ∨ x = id ∨ Below graph id x := by
      by_cases hs : (done.lookup id).isSome = true
      · exact ⟨1, done, fun k _ => by rw [Nat.add_comm, settle, ite_eq_left hs], Nat.le_refl _, h1, h2, fun x hx => .inl hx⟩
      cases hlk : graph.lookup id with
      | none => exact ⟨1, done, fun k _ => by rw [Nat.add_comm, settle, ite_eq_right hs, hlk], Nat.le_refl _, h1, h2, fun x hx => .inl hx⟩
      | some ds =>
        have hm : id ∈ graph.map (·.1) := by
          obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.1 hlk
          simp
        have hnew : id ∉ path := fun h => hc id (hid id h)
        obtain ⟨c, t, e, hcost, hn', hsub, hfrom⟩ := settle_look hc f (id :: path) (by simp only [List.length_cons]; omega)
          (List.nodup_cons.2 ⟨hnew, hn⟩) (fun p hp' => (List.mem_cons.1 hp').elim (fun h => h ▸ hm) (hp p)) ds
          (fun p hp' d hd => (List.mem_cons.1 hp').elim (fun h => h ▸ .here hlk hd) fun h => (hid p h).then (.here hlk hd)) done h1 h2
        have hfresh : id ∉ t.map (·.1) := fun h => by
          rcases hfrom id h with h | ⟨d, hd, rfl | h⟩
          · exact hs (List.lookup_isSome_iff.2 (by
              obtain ⟨y, hy, he⟩ := List.mem_map.1 h
              exact ⟨y, hy, by simp [he]⟩))
          · exact hc _ (.here hlk hd)
          · exact hc _ (.step hlk hd h)
        refine ⟨c + 2, (id, make (ds.map fun d => (d, t.lookup d))) :: t, fun k todo => ?_, ?_, ?_, ?_, ?_⟩
        · rw [show c + 2 + k = (c + (k + 1)) + 1 by omega, settle, ite_eq_right hs, hlk]
          simp only []
          rw [e, settle]
        · simp only [spent, List.map_cons, List.sum_cons, hlk, Option.getD_some] at hcost ⊢
          omega
        · exact List.nodup_cons.2 ⟨hfresh, hn'⟩
        · exact fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hm) (hsub x)
        · intro x hx
          rcases List.mem_cons.1 hx with h | hx
          · exact .inr (.inl h)
          · rcases hfrom x hx with h | ⟨d, hd, rfl | h⟩
            · exact .inl h
            · exact .inr (.inr (.here hlk hd))
            · exact .inr (.inr (.step hlk hd h))
    obtain ⟨c1, t1, e1, hc1, hn1, hs1, hf1⟩ := first
    obtain ⟨c2, t2, e2, hc2, hn2, hs2, hf2⟩ := settle_look hc (f + 1) path hl hn hp ids hids t1 hn1 hs1
    refine ⟨c1 + c2, t2, fun k todo => ?_, by simp only [List.length_cons]; omega, hn2, hs2, fun x hx => ?_⟩
    · rw [List.map_cons, List.cons_append, Nat.add_assoc, e1, e2]
    · rcases hf2 x hx with h | ⟨d, hd, h⟩
      · exact (hf1 x h).imp_right fun h => ⟨id, List.mem_cons_self, h⟩
      · exact .inr ⟨d, List.mem_cons_of_mem _ hd, h⟩
  termination_by f _ _ _ _ ids => (f, ids.length)

/-- 題名: 循環が無ければ、どの要素の値もちょうど 1 回だけ作られ、手順の数は、必要とする要素の数の合計と要素の数の 2 倍の和を超えない

The first part is about the call `table` itself makes; its first argument is the bound on the steps. With a cycle that call ends within the same number
of steps and `rounds` follows: every value once per round, in at most `m` rounds.

A step is not a unit of time: it contains a `lookup` in the graph or in the table, or a call of `make`, and both grow with the input. That a caller uses the
table is not said here either.

変数:
* `graph` — 要素と、それが必要とする要素
* `make` — 必要とする要素の値から、要素の値を作る関数
* `m` — 循環があるときに作り直す回数の上限 -/
theorem table_once [BEq ν] (graph : List (κ × List κ)) (make : List (κ × Option ν) → ν) (m : Nat) (hc : ∀ k, ¬ Below graph k k) :
    settle graph make ((graph.map (·.2.length)).sum + 2 * graph.length) (graph.map (·.1, none)) [] = some (table graph make m) ∧
      ((table graph make m).map (·.1)).Nodup ∧ ∀ k, k ∈ (table graph make m).map (·.1) ↔ k ∈ graph.map (·.1) := by
  obtain ⟨c, t, e, hcost, hn, hs, -⟩ := settle_look (make := make) hc (graph.length + 1) [] (by simp) List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
    (graph.map (·.1)) (fun _ h => absurd h List.not_mem_nil) [] List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
  have hb := spent_le hn hs
  simp only [List.length_map, List.map_nil, spent, List.sum_nil] at hcost hb
  obtain ⟨k, hk⟩ : ∃ k, (graph.map (·.2.length)).sum + 2 * graph.length = c + k := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
  have run : settle graph make ((graph.map (·.2.length)).sum + 2 * graph.length) (graph.map (·.1, none)) [] = some t := by
    have := e k []
    rw [List.append_nil, List.map_map] at this
    rw [hk]
    exact this.trans (by cases k <;> rfl)
  have ht : table graph make m = t := by
    have hl := hn.length_le_of_subset hs
    simp only [List.length_map] at hl
    simp only [table, run, hl, ite_true]
  rw [ht]
  refine ⟨run, hn, fun id => ⟨hs id, fun hid => ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hid
  obtain ⟨y, hy, he⟩ := List.lookup_isSome_iff.1 ((settle_all run).2 x hx)
  exact List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 he).symm⟩

end Flowtract.Adapter.Once
