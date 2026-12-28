import Flowtract.Assess.PausedCost
import Flowtract.Assess.Run

/-!
# Flowtract.Assess.SessionCost — the bound of `Flowtract.Assess.PausedCost`, for the conversation the product holds

`Rounds.read_size` speaks of the rounds of one script. Here it is followed from the operations of a conversation (`Session.start`, `Session.next`) to the scripts that wait in it:
`Session.advance`, `round`, `advance`, `pausedAt`, `Paused.next`, `Stopped.next`. There is no premise about the project or the answers.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Scope)
open Flowtract.Translate

/-! ## The answers of a node, when there are more answers -/

/-- 意味: `pool'` が、`pool` の答えを、同じ名前で同じ答えとしてすべて持つこと。 -/
def Grown (pool pool' : Pool) : Prop := (∀ (id : String) (r : Reply), pool[id]? = some r → pool'[id]? = some r) ∧ pool.size ≤ pool'.size

theorem More.trans {a b c : List Response} (h : More a b) (h' : More b c) : More a c := fun id r hr => h' id r (h id r hr)

theorem answersFrom_pool {pool : Pool} {id : Nat → String} : ∀ {fuel k : Nat}, ∀ a ∈ answersFrom pool id fuel k, pool[a.id]? = some a.reply
  | 0, _, a, h => by simp [answersFrom] at h
  | fuel + 1, k, a, h => by
    unfold answersFrom at h
    split at h
    · rename_i hr
      rcases List.mem_cons.1 h with rfl | h
      · exact hr
      · exact answersFrom_pool a h
    · cases h

theorem answersFrom_grown {pool pool' : Pool} (h : ∀ (id : String) (r : Reply), pool[id]? = some r → pool'[id]? = some r) {id : Nat → String} :
    ∀ {fuel fuel' k : Nat}, fuel ≤ fuel' → ∃ l, answersFrom pool' id fuel' k = answersFrom pool id fuel k ++ l
  | 0, _, _, _ => ⟨_, rfl⟩
  | fuel + 1, 0, _, hf => absurd hf (by omega)
  | fuel + 1, fuel' + 1, k, hf => by
    unfold answersFrom
    cases hr : pool[id k]? with
    | none => exact ⟨_, rfl⟩
    | some reply =>
      obtain ⟨l, e⟩ := answersFrom_grown h (id := id) (fuel := fuel) (fuel' := fuel') (k := k + 1) (by omega)
      exact ⟨l, by simp only [h _ _ hr, e, List.cons_append]⟩

theorem scriptAnswers_pool {pool : Pool} {n : String} : ∀ a ∈ scriptAnswers pool n, pool[a.id]? = some a.reply := by
  intro a h
  obtain ⟨path, -, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · exact answersFrom_pool a h
  · obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
    exact answersFrom_pool a h

theorem scriptAnswers_grown {pool pool' : Pool} (h : Grown pool pool') {n : String} : ∀ a ∈ scriptAnswers pool n, a ∈ scriptAnswers pool' n := by
  intro a ha
  obtain ⟨path, hp, ha⟩ := List.mem_flatMap.1 ha
  refine List.mem_flatMap.2 ⟨path, hp, ?_⟩
  obtain ⟨l, e⟩ := answersFrom_grown h.1 (id := parseId n path) (k := 0) h.2
  rcases List.mem_append.1 ha with ha | ha
  · exact List.mem_append_left _ (e ▸ List.mem_append_left _ ha)
  · obtain ⟨j, hj, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨l', e'⟩ := answersFrom_grown h.1 (id := statementId n path j) (k := 0) h.2
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, ?_, e' ▸ List.mem_append_left _ ha⟩)
    have := List.mem_range.1 hj
    exact List.mem_range.2 (by rw [e, List.length_append]; omega)

theorem scriptAnswers_more {pool pool' : Pool} (h : Grown pool pool') {n : String} : More (scriptAnswers pool n) (scriptAnswers pool' n) := by
  intro id r hr
  have hm := scriptAnswers_grown h r (List.mem_of_find?_eq_some hr)
  have hi : r.id = id := by simpa using List.find?_some hr
  cases hf : (scriptAnswers pool' n).find? (·.id == id) with
  | none => exact absurd (List.find?_eq_none.1 hf r hm) (by simp [hi])
  | some r' =>
    have hi' : r'.id = id := by simpa using List.find?_some hf
    have h1 := scriptAnswers_pool _ (List.mem_of_find?_eq_some hf)
    have h2 := scriptAnswers_pool _ hm
    rw [hi'] at h1
    rw [hi, h1] at h2
    obtain ⟨i, q⟩ := r
    obtain ⟨i', q'⟩ := r'
    cases hi; cases hi'; cases h2
    rfl

/-! ## The scripts of a node -/

/-- 意味: ノード `n` の止まっているスクリプト `w` のどれもが、`pool` までの答えで段を重ねて読み、止まったものであること。 -/
structure Paused.Kept (w : Paused) (n : String) (pool : Pool) : Prop where
  desk : ∀ rs path, w.desk rs path = { w.desk [] path with responses := rs }
  rounds : ∀ x ∈ w.places, ∃ s texts rs l, Rounds (w.desk [] x.path) s texts rs x l ∧ More rs (scriptAnswers pool n)

theorem Paused.Kept.grown {w : Paused} {n : String} {pool pool' : Pool} (h : w.Kept n pool) (hp : Grown pool pool') : w.Kept n pool' :=
  ⟨h.desk, fun x hx => let ⟨s, texts, rs, l, h1, h2⟩ := h.rounds x hx; ⟨s, texts, rs, l, h1, h2.trans (scriptAnswers_more hp)⟩⟩

private theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → ∀ y ∈ m, ∃ x ∈ l, f x = some y
  | [], m, h, y, hy => by simp at h; subst h; cases hy
  | x :: l, m, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨z, hz, e⟩ := mapM_mem hc y hy
      exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

theorem Paused.Kept.next {w w' : Paused} {n : String} {pool : Pool} {l} (h : w.Kept n pool) (hn : w.next (scriptAnswers pool n) = some (w', l)) : w'.Kept n pool := by
  unfold Paused.next at hn
  split at hn
  · cases hn
  · obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 hn
    cases e
    refine ⟨h.desk, fun x' hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨x, hx, e⟩ := mapM_mem hm y hy
    obtain ⟨s, texts, rs, l, h1, h2⟩ := h.rounds x hx
    rw [h.desk] at e
    have hp : y.1.path = x.path := by
      unfold Stopped.next at e
      split at e
      · cases e; rfl
      · cases e
    exact ⟨s, texts, _, y.2, hp ▸ h1.next h2 e, fun _ _ h => h⟩

private theorem mem_ite {α : Type} {c : Prop} [Decidable c] {a b : List α} {y : α} (h : y ∈ if c then a else b) : y ∈ a ∨ y ∈ b := by
  split at h
  · exact .inl h
  · exact .inr h

theorem stopsOf_mem {n : RawNode} {tables : List Schema.Table} {desk : String → Desk} {y} (hy : y ∈ stopsOf n tables desk) :
    ∃ path s texts, y ∈ stopped (desk path) s texts := by
  unfold stopsOf at hy
  dsimp only at hy
  split at hy
  · split at hy
    · split at hy
      · cases hy
      · split at hy
        · split at hy
          · exact ⟨_, _, _, hy⟩
          · cases hy
        · rcases List.mem_append.1 hy with hy | hy
          · exact ⟨_, _, _, hy⟩
          · rcases mem_ite hy with hy | hy
            · cases hy
            · exact ⟨_, _, _, hy⟩
    · cases hy
  · exact ⟨_, _, _, hy⟩

theorem pausedAt_kept {p : Project} {pool : Pool} {done n requests w} (h : pausedAt p pool done n requests = some w) : w.Kept n.name pool := by
  unfold pausedAt at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
      refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨path, s, texts, hy⟩ := stopsOf_mem hy
      unfold stopped at hy
      split at hy
      · rename_i e
        cases List.mem_singleton.1 hy
        exact ⟨s, texts, _, _, .first e, fun _ _ h => h⟩
      · cases hy
    · cases h

/-! ## The conversation -/

/-- 意味: 診断の途中の状態 `s` で止まっているスクリプトのどれもが、`pool` までの答えで段を重ねて読み、止まったものであること。 -/
def State.Kept (s : State) (pool : Pool) : Prop := ∀ (n : String) (w : Paused), s.paused[n]? = some w → w.Kept n pool

theorem insert_kept {m : Std.HashMap String Paused} {pool : Pool} {n : String} {w : Paused} (h : ∀ (i : String) (v : Paused), m[i]? = some v → v.Kept i pool) (hw : w.Kept n pool) :
    ∀ (i : String) (v : Paused), (m.insert n w)[i]? = some v → v.Kept i pool := by
  intro i v hv
  rw [Std.HashMap.getElem?_insert] at hv
  split at hv
  · rename_i e
    cases hv
    exact (show n = i by simpa using e) ▸ hw
  · exact h i v hv

theorem erase_kept {m : Std.HashMap String Paused} {pool : Pool} {n : String} (h : ∀ (i : String) (v : Paused), m[i]? = some v → v.Kept i pool) :
    ∀ (i : String) (v : Paused), (m.erase n)[i]? = some v → v.Kept i pool := by
  intro i v hv
  rw [Std.HashMap.getElem?_erase] at hv
  split at hv
  · cases hv
  · exact h i v hv

theorem advance_kept {p : Project} {pool : Pool} : ∀ {l : List RawNode} {blocked : Std.HashSet String} {s : State} {rs : List Translate.Request},
    s.Kept pool → (advance p pool blocked l s rs).1.Kept pool
  | [], _, _, _, h => h
  | n :: rest, blocked, s, rs, h => by
    unfold advance
    split
    · exact advance_kept (l := rest) h
    · split
      · rename_i w more hw
        obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.1 hw
        exact advance_kept (l := rest) (insert_kept h ((h _ _ hv).next hn))
      · split
        · refine advance_kept (l := rest) ?_
          unfold State.Kept
          dsimp only
          split
          · rename_i hw; exact insert_kept h (pausedAt_kept hw)
          · exact erase_kept h
        · exact advance_kept (l := rest) (erase_kept h)

theorem Session.advance_kept {sha : ByteArray → String} {s : Session sha} (h : s.state.Kept s.pool) : (s.advance).1.state.Kept s.advance.1.pool := by
  have := Assess.advance_kept (p := s.base.project) (l := s.state.waiting) (blocked := ∅) (rs := []) (s := { s.state with waiting := [] }) h
  unfold Session.advance round
  dsimp only
  split
  · split <;> exact this
  · exact this

theorem foldl_grown {l : List Response} : ∀ {pool : Pool}, (∀ a ∈ l, pool[a.id]? = none) → Grown pool (l.foldl (fun h a => h.insert a.id a.reply) pool) := by
  intro pool0 h0
  have go : ∀ (l : List Response) (pool : Pool), Grown pool0 pool → (∀ a ∈ l, pool0[a.id]? = none) → Grown pool0 (l.foldl (fun h a => h.insert a.id a.reply) pool) := by
    intro l
    induction l with
    | nil => exact fun _ h _ => h
    | cons a l ih =>
      intro pool h hl
      refine ih _ ⟨fun id r hr => ?_, Nat.le_trans h.2 Std.HashMap.size_le_size_insert⟩ fun b hb => hl b (List.mem_cons_of_mem _ hb)
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        have := hl a List.mem_cons_self
        rw [show a.id = id by simpa using e, hr] at this
        cases this
      · exact h.1 id r hr
  exact go l pool0 ⟨fun _ _ h => h, Nat.le_refl _⟩ h0

theorem Session.reachable_kept {sha : ByteArray → String} {b : Base sha} {x : Session sha × Turn} (h : Reachable b x) : x.1.state.Kept x.1.pool := by
  induction h with
  | start =>
    unfold Session.start
    have : (State.start b.nodes b.defective).Kept ∅ := fun n w h => by simp [State.start] at h
    dsimp only
    split
    · exact Session.advance_kept this
    · exact this
  | next _ _ _ ih =>
    unfold Session.next
    split
    · exact ih
    · rename_i hf
      refine Session.advance_kept ?_
      intro n w hw
      refine (ih n w hw).grown (foldl_grown fun a ha => ?_)
      have := List.find?_eq_none.1 hf a ha
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at this
      exact this.2

/-- 題名: 解析器とのやりとりのどの時点でも、止まっているスクリプト 1 つについて、それまでのすべての段で読んだ答えの大きさの合計は、そのノードのスクリプトに届いた答えの大きさの合計を超えない

**In the conversation of the product, the rounds of a waiting script never read an answer twice**, whatever the project, the script and the answers are.

変数:
* `b` — 診断の始めに決まるもの
* `x` — やりとりの、ある時点の状態と、そこでの段の答え
* `n` — ノードの名前
* `w` — そのノードの、止まっているスクリプト
* `y` — そのうちの 1 つ

述べていないこと: スクリプトが終わるか断られたときに、ノードを全体として読む読み取り。最後の `Translate.step` の読み取り。時間と、要求の大きさ。 -/
theorem Session.read_size {sha : ByteArray → String} {b : Base sha} {x : Session sha × Turn} (h : Reachable b x) {n : String} {w : Paused}
    (hw : x.1.state.paused[n]? = some w) {y : Stopped} (hy : y ∈ w.places) : readBytes y.read ≤ givenBytes (scriptAnswers x.1.pool n) := by
  obtain ⟨s, texts, rs, l, h1, h2⟩ := (Session.reachable_kept h n w hw).rounds y hy
  exact ReadOnce.bytes ⟨fun z hz => h2 _ _ (h1.read_once.1 z hz), h1.read_once.2⟩

end Flowtract.Assess
