import Flowtract.GoogleSql.Tree.Script.PlannedTurns
import Flowtract.GoogleSql.Tree.Script.Enough

/-!
# Flowtract.GoogleSql.Tree.Script.Naming — the names of the written statements, given to the statements that were read

`staged_named`: the names of the list that is written belong to the statements that were read, and to the rows that go between them, each to one (`NamesOf`, `Grouped`). Which name belongs to which
does not depend on the moments, nor on what the tables hold: so whatever moments and contents one wants the statements to have, there is a world that gives them these.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

section
variable {W : String → World} {ws : List String}

theorem Block.at_on (b : Block) : (b.at W).On W := ⟨rfl, fun l hl => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; rfl⟩

theorem Block.at_timed (b : Block) (c : Option Target) (a : List String) : (b.at W).timed c a = b.timed c a := by
  simp only [Block.at, Block.timed, Timed.mk.injEq, true_and, and_true]
  funext n
  rw [List.find?_map, Option.map_map]
  rfl

theorem Turn.at_timed (t : Turn) : (t.at W).timed = t.timed := by
  unfold Turn.timed
  rw [Turn.at_parts, Block.at_nodes, List.map_map]
  exact List.map_congr_left fun b _ => b.at_timed _ _

theorem Turn.at_allTimed (ts : List Turn) (tail : List Block) : Turn.allTimed (ts.map (·.at W)) (tail.map (·.at W)) = Turn.allTimed ts tail := by
  unfold Turn.allTimed
  rw [List.flatMap_map, List.map_map]
  congr 1
  · simp only [Turn.at_timed]
  · exact List.map_congr_left fun b _ => b.at_timed _ _

/-! ## Every name is given once -/

theorem nodup_node {l : List Loss} (h : (l.map (·.node)).Nodup) {x y} (hx : x ∈ l) (hy : y ∈ l) (e : x.node = y.node) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy']
    · exact absurd (List.mem_map.2 ⟨y, hy', by rw [← e, hx']⟩) h1
    · exact absurd (List.mem_map.2 ⟨x, hx', by rw [e, hy']⟩) h1
    · exact ih h2 hx' hy'

theorem Block.timed_gap {b : Block} {c a n m} (h : (b.timed c a).gap n = some m) : ∃ l ∈ b.after, l.table.name = n ∧ l.node = m := by
  obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, h2⟩

theorem Block.timed_names {b : Block} {c a n m} (h : (b.timed c a).gap n = some m) : m ∈ b.names := by
  obtain ⟨l, h1, -, rfl⟩ := b.timed_gap h
  exact .tail _ (List.mem_map_of_mem h1)

theorem Block.apart {b b' : Block} {c c' a a'} (h : ∀ m ∈ b.names, m ∉ b'.names) : Timed.Apart (b.timed c a) (b'.timed c' a') :=
  ⟨fun e => h _ (.head _) (by rw [show b.node = b'.node from e]; exact .head _),
    fun _ => ⟨fun e => h _ (Block.timed_names e) (.head _), fun e => h _ (.head _) (Block.timed_names e)⟩,
    fun _ _ _ e e' => h _ (Block.timed_names e) (Block.timed_names e')⟩

theorem Block.own_names {b : Block} {c a} (h : b.names.Nodup) :
    (∀ n m, (b.timed c a).gap n = some m → m ≠ b.node) ∧ ∀ n n' m, (b.timed c a).gap n = some m → (b.timed c a).gap n' = some m → n = n' := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
  refine ⟨fun n m e e' => ?_, fun n n' m e e' => ?_⟩
  · obtain ⟨l, hl, -, rfl⟩ := b.timed_gap e
    exact h1 (e' ▸ List.mem_map_of_mem hl)
  · obtain ⟨l, hl, rfl, rfl⟩ := b.timed_gap e
    obtain ⟨l', hl', rfl, h3⟩ := b.timed_gap e'
    rw [nodup_node h2 hl' hl h3]

theorem Block.all_apart {c a} : ∀ {bs : List Block}, (bs.flatMap Block.names).Nodup → (bs.map (·.timed c a)).Pairwise Timed.Apart ∧ ∀ b ∈ bs, b.names.Nodup
  | [], _ => ⟨.nil, fun _ hb => by cases hb⟩
  | b :: bs, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
    obtain ⟨i1, i2⟩ := Block.all_apart (c := c) (a := a) h2
    refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, i1⟩, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h1) (i2 x)⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hy
    exact Block.apart fun m hm hm' => h3 m hm m (List.mem_flatMap.2 ⟨b', hb', hm'⟩) rfl

/-- 意味: 文 `x` に付いた名前が、どれも `ms` にあり、文の中では違うこと。 -/
def Timed.Uses (ms : List String) (x : Timed) : Prop :=
  x.node ∈ ms ∧ (∀ n m, x.gap n = some m → m ∈ ms ∧ m ≠ x.node) ∧ (∀ n n' m, x.gap n = some m → x.gap n' = some m → n = n') ∧ ∀ m ∈ x.also, m ∈ ms

theorem Turns.Written.names {ts : List Turn} {bs : List Block} (h : Turns.Written ws ts bs) {tail : List Block} (ht : ∀ b ∈ tail, b.read.isBeside = true) :
    ((bs ++ tail).flatMap Block.names).Nodup → (Turn.allTimed ts tail).Pairwise Timed.Apart ∧ Grouped (Turn.allTimed ts tail) ∧
      ∀ x ∈ Turn.allTimed ts tail, x.Uses ((bs ++ tail).flatMap Block.names) := by
  induction h with
  | nil =>
    intro h
    rw [List.nil_append] at h ⊢
    obtain ⟨h1, h2⟩ := Block.all_apart (c := none) (a := []) h
    refine ⟨h1, .rest fun x hx => ?_, fun x hx => ?_⟩
    all_goals
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show x ∈ tail.map _ from hx)
    · exact ⟨ht b hb, rfl⟩
    · obtain ⟨k1, k2⟩ := Block.own_names (c := none) (a := []) (h2 b hb)
      exact ⟨List.mem_flatMap.2 ⟨b, hb, .head _⟩, fun n m e => ⟨List.mem_flatMap.2 ⟨b, hb, Block.timed_names e⟩, k1 n m e⟩, k2, nofun⟩
  | @cons t ts bs cs h1 _ h3 _ _ ih =>
    intro h
    rw [List.append_assoc, List.flatMap_append] at h ⊢
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 h
    obtain ⟨i1, i2, i3⟩ := ih n2
    have hx : ∃ pre, bs.flatMap Block.names = pre ++ (t.parts ++ [t.main]).flatMap Block.names ∧ t.moment ∈ bs.flatMap Block.names := by
      cases h1 with
      | plain _ _ e => exact ⟨[], rfl, List.mem_flatMap.2 ⟨t.main, List.mem_append_right _ (.head _), e ▸ .head _⟩⟩
      | @copy u k _ _ _ _ _ _ _ e =>
        refine ⟨k.names, ?_, by rw [List.flatMap_cons, ← e]; exact List.mem_append_left _ (.head _)⟩
        rw [List.flatMap_cons, List.flatMap_map]; rfl
    obtain ⟨pre, e1, e2⟩ := hx
    have n4 : ((t.parts ++ [t.main]).flatMap Block.names).Nodup := by rw [e1] at n1; exact (List.nodup_append.1 n1).2.1
    obtain ⟨k1, k2⟩ := Block.all_apart (c := t.main.read.target?) (a := t.moment :: (t.parts ++ [t.main]).map (·.node)) n4
    have mem : ∀ {b m}, b ∈ t.parts ++ [t.main] → m ∈ b.names → m ∈ bs.flatMap Block.names := fun hb hm => by
      rw [e1]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hb, hm⟩)
    have hj : ∀ j ∈ t.moment :: (t.parts ++ [t.main]).map (·.node), j ∈ bs.flatMap Block.names := fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact e2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj; exact mem hb (.head _)
    have shape : Turn.allTimed (t :: ts) tail = t.timed ++ Turn.allTimed ts tail := by simp [Turn.allTimed]
    rw [shape]
    refine ⟨List.pairwise_append.2 ⟨k1, i1, fun x hx y hy => ?_⟩, ?_, fun x hx => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show x ∈ (t.parts ++ [t.main]).map _ from hx)
      obtain ⟨u1, u2, -, -⟩ := i3 y hy
      have no : ∀ {m}, m ∈ b.names → m ∉ (cs ++ tail).flatMap Block.names := fun hm hm' => n3 _ (mem hb hm) _ hm' rfl
      exact ⟨fun e => no (.head _) (by rw [show b.node = y.node from e]; exact u1), fun n => ⟨fun e => no (Block.timed_names e) u1, fun e => no (.head _) (u2 n _ e).1⟩,
        fun n n' m e e' => no (Block.timed_names e) (u2 n' _ e').1⟩
    · have e : t.timed ++ Turn.allTimed ts tail = t.parts.map (·.timed t.main.read.target? (t.moment :: (t.parts ++ [t.main]).map (·.node))) ++
          t.main.timed t.main.read.target? (t.moment :: (t.parts ++ [t.main]).map (·.node)) :: Turn.allTimed ts tail := by simp [Turn.timed]
      have e' : (t.parts.map (·.timed t.main.read.target? (t.moment :: (t.parts ++ [t.main]).map (·.node))) ++
          [t.main.timed t.main.read.target? (t.moment :: (t.parts ++ [t.main]).map (·.node))]).map (·.node) = (t.parts ++ [t.main]).map (·.node) := by
        rw [List.map_append, List.map_append, List.map_map]; rfl
      rw [e]
      refine .statement (k := t.moment) (fun x hx => ?_) (fun x hx => ?_) (fun y hy j h => ?_) i2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact (h3 b hb).1
      · rw [e']
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩
        · cases List.mem_singleton.1 hx; exact ⟨rfl, rfl⟩
      · rw [e'] at h
        obtain ⟨u1, -, -, u4⟩ := i3 y hy
        exact ⟨fun e => n3 _ (hj j h) _ (e ▸ u1) rfl, fun e => n3 _ (hj j h) _ (u4 j e) rfl⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show x ∈ (t.parts ++ [t.main]).map _ from hx)
        obtain ⟨o1, o2⟩ := Block.own_names (c := t.main.read.target?) (a := t.moment :: (t.parts ++ [t.main]).map (·.node)) (k2 b hb)
        exact ⟨List.mem_append_left _ (mem hb (.head _)), fun n m e => ⟨List.mem_append_left _ (mem hb (Block.timed_names e)), o1 n m e⟩, o2, fun j h => List.mem_append_left _ (hj j h)⟩
      · obtain ⟨u1, u2, u3, u4⟩ := i3 x hx
        exact ⟨List.mem_append_right _ u1, fun n m e => ⟨List.mem_append_right _ (u2 n m e).1, (u2 n m e).2⟩, u3, fun j h => List.mem_append_right _ (u4 j h)⟩
end

end Flowtract.GoogleSql.Tree
