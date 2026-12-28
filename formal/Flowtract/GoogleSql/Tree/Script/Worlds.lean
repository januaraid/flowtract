import Flowtract.GoogleSql.Tree.Script.Copied

/-!
# Flowtract.GoogleSql.Tree.Script.Worlds — the same names at other moments

The names of the written statements are given out once (`Frame.timed`). `Block.at`, `Turn.at` and `Loss.at` say at which moments a world lets them stand; nothing else of a statement changes by that.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: SQL の文 1 つを、時点が `W` のとおりであるとしたもの。 -/
def Turn.at (W : String → World) (t : Turn) : Turn := ⟨t.moment, t.before.map (·.at W), t.parts.map (·.at W), t.main.at W⟩

section
variable {W : String → World} {ws : List String}

theorem Block.at_frame (b : Block) : (b.at W).frame = b.frame := by simp [Block.at, Block.frame, Loss.at, Function.comp_def]

theorem Block.at_nodes (l : List Block) : (l.map (·.at W)).map (·.node) = l.map (·.node) := by rw [List.map_map]; rfl

theorem Turn.at_parts (t : Turn) : (t.at W).parts ++ [(t.at W).main] = (t.parts ++ [t.main]).map (·.at W) := by simp [Turn.at]

theorem Turn.at_reads (ts : List Turn) (tail : List Block) : Turn.reads (ts.map (·.at W)) (tail.map (·.at W)) = Turn.reads ts tail := by
  unfold Turn.reads
  rw [List.flatMap_map, List.map_flatMap, List.map_flatMap, List.map_map]
  congr 1
  simp only [Turn.at_parts, List.map_map]
  rfl

theorem Block.Plain.at {b : Block} (h : b.Plain ws) : (b.at W).Plain ws := ⟨h.reads, h.writes, h.makes, h.drops, fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.loses y hy⟩

theorem Turn.Written.at {t : Turn} {bs : List Block} (h : t.Written ws bs) : (t.at W).Written ws (bs.map (·.at W)) := by
  cases h with
  | plain h1 h2 h3 => rw [← Turn.at_parts]; exact .plain h1 (by simp [Turn.at, h2]) h3
  | @copy u k h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have e : ((t.parts ++ [t.main]).map (·.renamed (toCopy u.name))).map (·.at W) = ((t.at W).parts ++ [(t.at W).main]).map (·.renamed (toCopy u.name)) := by
      rw [Turn.at_parts, List.map_map, List.map_map]; rfl
    rw [List.map_cons, e]
    refine .copy h1 h2 h3 h4 (by simp only [Block.at, Turn.at, h5]) h6 (fun x hx => ?_) h8 fun b hb => ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h7 y hy
    · rw [Turn.at_parts] at hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb; exact h9 y hy

theorem Turns.Written.at {ts : List Turn} {bs : List Block} (h : Turns.Written ws ts bs) : Turns.Written ws (ts.map (·.at W)) (bs.map (·.at W)) := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 _ ih =>
    rw [List.map_cons, List.map_append]
    refine .cons h1.at (fun b hb => ?_) (fun b hb => ?_) (fun x hx => ?_) ih
    · rw [Turn.at_parts] at hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb; exact (h2 y hy).at
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact ⟨(h3 y hy).1, by simp only [Block.at, (h3 y hy).2, List.map_nil]⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h4 y hy
end

end Flowtract.GoogleSql.Tree
