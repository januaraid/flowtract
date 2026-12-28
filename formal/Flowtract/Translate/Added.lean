import Flowtract.GoogleSql.Tree.Script.Extended
import Flowtract.Translate.Sends

/-!
# Statements that Flowtract adds to a script, and the nodes for which the answer says so

The statements of a goal are those that were read of the script, and beside them there can be statements of Flowtract itself. `commands_extended` and `operationCommands_extended`: every statement that was
read is there, once and in its order, and everything beside them is of one of the kinds that `GoogleSql.Tree.Adds` lists. Where the answer does not name a node (`addedWarning`), nothing is added:
`script_added`, `operation_added`. The theorems about branches (`step_branches_run`, `Verify.verified_branches`) and about replaced partitions (`step_replaces`) say both of every node.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Adds Command Extended Scope)

theorem mayAdd_none {ages tables : List Schema.Table} {n : RawNode} {fading : List String} (h : mayAdd ages n tables fading = false) (hq : queryOnly n = false) :
    n.expires = .never ∧ expiring tables = [] ∧ n.shared = [] ∧ n.knownFirst = [] ∧ n.late = [] ∧ fading = [] ∧ (n.kind = .operation → ages = [] ∧ ∀ ws, n.lateOn ws = []) := by
  simp only [mayAdd, hq, Bool.not_false, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.or_eq_true, bne_iff_ne, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h9⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h9, fun hk => ?_⟩
  obtain ⟨h7, h8⟩ := h6.resolve_left (fun x => x hk)
  refine ⟨h7, fun ws => ?_⟩
  unfold RawNode.lateOn
  split
  · rfl
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [h8 x hx]]; rfl

/-- Without a key that can be there from before, nothing is asked before the first statement. -/
theorem first_none {n : RawNode} {moved : List String} {tables : List Schema.Table} (h : n.knownFirst = []) (own : Option GoogleSql.Tree.ScopeTable) :
    (startOf n moved tables).first n own = [] := by
  have h1 : (startOf n moved tables).there.known = [] := h
  unfold Start.first GoogleSql.Tree.Scope.firstChecks
  refine List.flatMap_eq_nil_iff.2 fun t _ => ?_
  have h2 : (GoogleSql.Tree.Scope.start n.name own (startOf n moved tables).there).known = [] := h1
  rw [h2]; rfl

/-! ## What is added -/

theorem firstChecks_kinds {s : Scope} {changed : List String} : ∀ c ∈ s.firstChecks changed, Adds c := by
  intro c hc
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, -, h⟩ := List.mem_filterMap.1 h
  split at h
  · exact .check h
  · cases h

theorem lastChecks_kinds {s : Scope} {late : List (String × GoogleSql.TableKey)} : ∀ c ∈ s.lastChecks late, Adds c := by
  intro c hc
  obtain ⟨x, -, h⟩ := List.mem_filterMap.1 hc
  split at h
  · cases h
  · obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact .check h

/-- 意味: スクリプト `w` の、最初の文の前に加える文が、どれも、加える文の種類（`GoogleSql.Tree.Adds`）のものであること。 -/
def Script.FirstAdds (w : Script) : Prop := ∀ c ∈ w.first, Adds c

/-- 題名: 検証の対象にする文の並びは、スクリプトから読んだ文のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える、決まった種類の文だけを含む

変数:
* `w` — スクリプト
* `t` — 読み取りに渡すもの
* `s` — 最後の文の後に見えるもの
* `cs` — 読んだ文の並び -/
theorem commands_extended {w : Script} (hf : w.FirstAdds) (t : Desk) (s : Scope) (cs : List Command) : Extended cs (w.commands t s cs) := by
  refine .before (fun c hc => .loss hc) (.withLoss (.onCopies (part := []) ?_) _)
  have h : Extended cs (w.first ++ (cs ++ s.lastChecks w.late)) := .before hf (.after lastChecks_kinds (.refl cs))
  exact h

/-- 題名: 操作についても、検証の対象にする文の並びは、読んだ文のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える、決まった種類の文だけを含む

変数:
* `ages` — 期限つきで宣言されたテーブル
* `n` — 操作
* `tables` — 依存先のテーブル
* `fading` — 文が分割の期限を設定したテーブル
* `s` — 最後の文の後に見えるもの
* `late` — ほかの要素が宣言するキー
* `cs` — 読んだ文の並び -/
theorem operationCommands_extended (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (s : Scope) (late : List (String × GoogleSql.TableKey))
    (cs : List Command) : Extended cs (operationCommands ages n tables fading (cs ++ s.lastChecks late)) := by
  have fold : ∀ (f : String → Schema.Expiry) (l : List String) {as : List Command}, Extended cs as →
      Extended cs (l.foldl (fun cs t => GoogleSql.Tree.withLoss [] (f t) t none cs) as) := by
    intro f l
    induction l with
    | nil => exact id
    | cons t l ih => exact fun h => ih (.withLoss h _)
  exact fold _ _ (fold (fun _ => .anyRow) _ (.withLoss (.after lastChecks_kinds (.refl cs)) _))

/-! ## Where nothing is added -/

/-- **A script of the node `n`**: of the kinds stated, everything that is added; and nothing, where the answer does not name the node (`mayAdd`). The four equations hold of every script that is chosen, by its definition. -/
theorem script_added {ages tables : List Schema.Table} {moved fades : List String} {n : RawNode} (hq : queryOnly n = false) {w : Script} {t : Desk} (ht : t.tables = tables)
    {own : Option GoogleSql.Tree.ScopeTable} (h1 : w.expires = n.expires ∨ w.expires = fadingExpiry fades n.name n.expires) (h2 : w.shared = n.shared) (h3 : w.late = n.late)
    (h4 : w.first = (startOf n moved tables).first n own) (s : Scope) (cs : List Command) :
    Extended cs (w.commands t s cs) ∧ (mayAdd ages n tables fades = false → w.commands t s cs = cs) := by
  refine ⟨commands_extended (by unfold Script.FirstAdds; rw [h4]; exact firstChecks_kinds) t s cs, fun hm => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, rfl, -⟩ := mayAdd_none hm hq
  exact Script.commands_same (h1.elim (·.trans a1) (·.trans a1)) (ht ▸ a2) (h2.trans a3) (h4.trans (first_none a4 _)) (h3.trans a5) cs

theorem operation_added {ages tables : List Schema.Table} {fades : List String} {n : RawNode} (hq : queryOnly n = false) (hk : n.kind = .operation) (s : Scope) (cs : List Command)
    (ws : List String) :
    Extended cs (operationCommands ages n tables fades (cs ++ s.lastChecks (n.lateOn ws))) ∧
      (mayAdd ages n tables fades = false → operationCommands ages n tables fades (cs ++ s.lastChecks (n.lateOn ws)) = cs) := by
  refine ⟨operationCommands_extended .., fun hm => ?_⟩
  obtain ⟨a1, a2, -, -, -, rfl, a6⟩ := mayAdd_none hm hq
  obtain ⟨rfl, a7⟩ := a6 hk
  rw [a7, show s.lastChecks [] = [] from rfl, List.append_nil]
  exact operationCommands_same a1 a2 cs

/-- The tree of a node with the tables that its statements give an expiration, chosen so that the check of the answer speaks about them. -/
theorem Origin.quiet {q : Prop} {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql source) (told : q → ∃ fades, OriginWith snap desk ages tables moved n sql fades source ∧ mayAdd ages n tables fades = false) :
    ∃ fades, OriginWith snap desk ages tables moved n sql fades source ∧ (q → mayAdd ages n tables fades = false) := by
  by_cases hq : q
  · obtain ⟨fades, h1, h2⟩ := told hq
    exact ⟨fades, h1, fun _ => h2⟩
  · obtain ⟨fades, h1⟩ := h
    exact ⟨fades, h1, fun h => absurd h hq⟩

theorem updates_scripted {n : RawNode} {inc : Adapter.RawIncremental} (h : n.incremental = some inc) : queryOnly n = false := by simp [queryOnly, h]

end Flowtract.Translate
