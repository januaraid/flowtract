import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Script.Nodes

/-!
# Flowtract.GoogleSql.Tree.Script.Apart — the inside of a script stays inside

A script becomes several nodes, and only the last contents of the tables it leaves are meant for the nodes after it. `Stages.apart` is the
check that no statement reads what belongs to the inside of another node. The conversion knows no such name when it converts a
statement, and gives no node the name of the working table of a recursion, so the check refuses nothing it accepts; it is here because the comparison of a pipeline with its statements
(`Script.Runs`) needs it as a fact.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.GoogleSql.Core (Views)

/-- 意味: ノードの処理の、どの場合の文も並べたもの。 -/
def Stage.every (n : String) : Stage → List Node
  | .single v s => [⟨n, v, s, none⟩]
  | .cached s => [⟨Core.refreshOf n, false, s.saved, none⟩, ⟨n, true, s, none⟩]
  | .script s _ => s
  | .update c u r w => everyCase c u r w

/-- 意味: ノードの処理の、文の並び。場合ごとに 1 つで、`Stage.every` を場合で分けたもの。 -/
def Stage.sequences (n : String) : Stage → List (List Node)
  | .update c u r w => [c, u, r.getD [], w.getD []]
  | x => [x.every n]

/-- 意味: ノードの処理が残すテーブルかビューの、後のノードが読む名前。操作では、いくつもあることも、無いこともある。 -/
def Stage.left (n : String) : Stage → List String
  | .single .. | .cached _ => [n]
  | .script _ outs => outs.map (·.2)
  | .update .. => [Core.after n]

/-- 意味: 名前 `m` が、どれかのノードの処理の途中のものであること。 -/
def Stages.hides (es : Stages) (m : String) : Bool := es.any fun x => (x.2.made x.1).contains m && !(x.2.left x.1).contains m

/-- 意味: どの文も、ほかのノードの処理の途中のものを読まず、再帰の作業テーブルの名前を持つ途中のものが無いこと。 -/
def Stages.apart (es : Stages) : Bool :=
  !es.hides Core.workName && es.all fun x => (x.2.every x.1).all fun y => y.only fun m => !es.hides m || (x.2.names x.1).contains m

/-- The statements of a case are among all statements. -/
theorem Stage.nodes_every (n : String) (b : Core.Branch) (x : Stage) : ∀ y ∈ x.nodes n b, y ∈ x.every n := by
  cases x with
  | single => exact fun _ h => h
  | cached => exact fun _ h => h
  | script => exact fun _ h => h
  | update c u r w =>
    intro y hy
    simp only [Stage.nodes] at hy
    simp only [Stage.every, List.mem_append]
    cases r <;> cases w <;> cases h1 : b.present <;> cases h2 : b.refresh <;> simp_all

theorem pair_of_lookup {α : Type} {a : String} {b : α} : ∀ {l : List (String × α)}, l.lookup a = some b → (a, b) ∈ l
  | (c, d) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pair_of_lookup h)

/-- What a script leaves is made by one of its statements. -/
theorem stagesConv_left : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ x ∈ es, ∀ ns outs, x.2 = .script ns outs → ∀ m ∈ outs.map (·.2), ∃ y ∈ ns, y.name = m
  | [], _, _, _, _, _, _, hx, _, _, _, _, _ => by cases hx
  | (n, .single v s) :: rest, D, C, vs, cs, h, x, hx, ns, outs, he, m, hm => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases he
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', -⟩ := h
         exact stagesConv_left h' x hx ns outs he m hm)
      | cases h
  | (n, .cached s) :: rest, D, C, vs, cs, h, x, hx, ns, outs, he, m, hm => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases he
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', -⟩ := h
         exact stagesConv_left h' x hx ns outs he m hm)
      | cases h
  | (n, .script s o) :: rest, D, C, vs, cs, h, x, hx, ns, outs, he, m, hm => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases he
      obtain ⟨-, -, e, g⟩ := scriptConv_ok h1
      rw [← e, List.map_map] at hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      obtain ⟨k, y, -, hy, -, hn, -⟩ := g z hz
      exact ⟨y, List.mem_of_getElem? hy, hn⟩
    · exact stagesConv_left h' x hx ns outs he m hm
  | (n, .update c u r w) :: rest, D, C, vs, cs, h, x, hx, ns, outs, he, m, hm => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, -, _, -, _, -, cs', h', -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases he
    · exact stagesConv_left h' x hx ns outs he m hm

end Flowtract.GoogleSql.Tree
