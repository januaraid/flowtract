import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# Flowtract.GoogleSql.Tree.Script.Copies — the source of a copied table stays known

CREATE TABLE … LIKE, COPY and CLONE take over what the source has. The name that the statement writes is added to `Scope.copied`, and reading the statements after it takes
nothing away, so that it is still there after the last one, where `Translate.copiedLimit` looks at every one of them.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

theorem relies_copied (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).copied = s.copied := by
  unfold Scope.relies; split <;> rfl

theorem fades_copied (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).copied = s.copied := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_copied (s : Scope) : s.unzoned.copied = s.copied := by unfold Scope.unzoned; split <;> rfl

theorem copied_of {a b : List String} (h : b = a) : a ⊆ b := h ▸ fun _ h => h

theorem passOver_copied {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    LeavesAll Scope.copied s.copied (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  retains

theorem setOptions_copied {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll Scope.copied s.copied (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact retains_notCovered
  · refine fun r h => retains_bind (fun _ _ => ?_) r (withReasons_ok.1 h).2
    intro r h
    exact fades_copied s name _ ▸ passOver_copied r h

theorem alterOf_copied {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll Scope.copied s.copied (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · retains
  · dsimp only
    retains

theorem setOf_copied {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : LeavesAll Scope.copied s.copied (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  retains

theorem functionOf_copied {s : Scope} {f : RawFunction} : LeavesAll Scope.copied s.copied (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem holdZone_copied {s : Scope} {q : Stmt} : LeavesAll Scope.copied s.copied (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact retains_notCovered
    · refine retains_ok ?_
      unfold Scope.inZone
      rw [unzoned_copied]
      exact fun _ h => h
  · exact retains_refuse

theorem made_copied {s s0 : Scope} {c : Prop} [Decidable c] {asks temp : Bool} {n : String} {w : Option SplitForm} {t : ScopeTable} (h : s0.copied ⊆ s.copied) :
    s0.copied ⊆ (if c then s else (s.replacing asks temp n w).withTable t).copied := by
  split
  · exact h
  · exact h

theorem inherited_copied {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : r.2.copied = s.copied ++ [source] := by
  unfold Scope.inherited Scope.relies at h
  repeat' first
    | (cases h; done)
    | (cases h; rfl)
    | split at h
    | dsimp only at h

theorem began_copied (s : Scope) (n : String) (os : List RawOption) : (s.began n os).copied = s.copied := by
  unfold Scope.began Scope.fades; dsimp only; split <;> split <;> rfl

/-- 意味: LIKE に書かれた、元のテーブルの名前。LIKE が無ければ「なし」。 -/
def likeWritten : Option RawLike → Option String
  | some (some a, _, _) => some a
  | _ => none

/-- 意味: LIKE、COPY、CLONE の元として、CREATE TABLE の文に書かれたテーブルの名前。どれも無ければ「なし」。 -/
def RawTable.source? (c : RawTable) : Option String :=
  match c.2.1.1.or c.2.1.2 with
  | some (.table _ n _ _) => some n
  | some _ => none
  | none => likeWritten c.1.2.2.2.2.1

theorem likeName_written {l : Option RawLike} {o : Option String} (h : likeName l = .ok o) : likeWritten l = o := by
  unfold likeName at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · rename_i a i b
    by_cases e : a = b ∧ i = 0
    · rw [ite_eq_left e] at h; cases h; rfl
    · rw [ite_eq_right e] at h; cases h
  · cases h

theorem copied_grown {s s1 s2 : Scope} {n : String} (h1 : s1.copied = s.copied) (h2 : s2.copied = s1.copied ++ [n]) : s.copied ++ [n] ⊆ s2.copied := by
  rw [h2, h1]; exact fun _ h => h

/-- What was copied before stays known, and the source that the statement writes is added. -/
theorem createOf_copied {s : Scope} {c : RawTable} : LeavesAll Scope.copied (s.copied ++ c.source?.toList) (s.createOf c) := by
  obtain ⟨⟨head, options, written, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf RawTable.source?
  dsimp only
  generalize RawTable.splitAfter _ = split
  refine retains_bind fun src hs => ?_
  have hl := likeName_written hs
  have h1 := began_copied s (pathName head.2.1) options
  generalize s.began (pathName head.2.1) options = s1 at *
  cases hc : clone.or copy with
  | some source =>
    cases source <;> dsimp only
    all_goals repeat' first
      | with_reducible exact retains_notCovered
      | with_reducible exact retains_refuse
      | with_reducible exact retains_uncovered
      | with_reducible exact retains_refused
      | exact copied_grown h1 (inherited_copied ‹_›)
      | with_reducible refine retains_ok ?_
      | with_reducible refine made_copied ?_
      | with_reducible refine retains_ite ?_ ?_
      | with_reducible refine retains_bind fun _ _ => ?_
      | split
  | none =>
    rw [hl]
    dsimp only
    refine retains_bind fun temp _ => retains_bind fun mode _ => ?_
    have base : s.copied ++ [] ⊆ s1.copied := by rw [h1, List.append_nil]; exact fun _ h => h
    repeat' first
      | exact fun r h => copied_grown h1 (inherited_copied h)
      | exact base
      | with_reducible exact retains_notCovered
      | with_reducible exact retains_refuse
      | with_reducible exact retains_uncovered
      | with_reducible exact retains_refused
      | with_reducible refine retains_ite ?_ ?_
      | with_reducible refine retains_next (p := Scope.copied) (l := s.copied ++ src.toList) ?_ fun _ _ => ?_
      | with_reducible refine retains_ok ?_
      | with_reducible refine made_copied ?_
      | with_reducible refine retains_bind fun _ _ => ?_
      | assumption
      | split

theorem commands_copied {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : LeavesAll Scope.copied s.copied (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact fun _ hx => createOf_copied b h1 (List.mem_append_left _ hx)
  case h_8 => exact functionOf_copied
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact passOver_copied
  case h_13 =>
    split
    · exact setOptions_copied
    · split
      · exact retains_notCovered
      · intro r h
        obtain ⟨b, h1, rfl⟩ := map_ok.1 h
        exact alterOf_copied b h1
  case h_14 => exact setOptions_copied
  all_goals
    retains
    all_goals first
      | exact copied_of (relies_copied s _ _)
      | (dsimp only; split <;> exact retains_ok (copied_of (relies_copied s _ _)))

theorem await_copied {s : Scope} {k n : Nat} {q : Stmt} {x : Scope} (h : s.await k n q = .ok x) : x.copied = s.copied := by
  unfold Scope.await at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h
      rfl

theorem steps_copied {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : LeavesAll Scope.copied s.copied (it.steps env s m read) := by
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_copied
    · exact retains_refuse
  · refine retains_ok ?_
    split <;> exact fun _ h => h
  · exact retains_ok fun _ h => h
  · refine retains_bind fun _ _ => retains_bind fun _ _ => retains_bind fun _ hx => retains_ok ?_
    rw [await_copied hx]; exact fun _ h => h
  · split <;> exact retains_bind fun _ _ => retains_ok fun _ h => h
  · refine retains_ok ?_
    unfold Scope.inZone
    rw [unzoned_copied]
    exact fun _ h => h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => holdZone_copied
  · exact retains_bind fun _ _ => retains_next commands_copied fun _ h => retains_gate h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_copied
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_copied
  · exact retains_bind fun _ _ => retains_bind fun _ _ => retains_bind fun _ _ => setOf_copied
  · exact retains_bind fun _ _ => retains_bind fun _ _ => retains_ite setOf_copied retains_notCovered

/-- What is seen after a statement is what its steps leave, as far as the sources of copies go. -/
theorem item_sources {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ r.2.copied = x.2.copied := by
  obtain ⟨os, ds, z, p, _, _, _, _, -, rfl⟩ := read_passed h
  exact ⟨z, p.steps, unzoned_copied z.2⟩

theorem item_copied {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : s.copied ⊆ r.2.copied := by
  obtain ⟨x, h1, h2⟩ := item_sources h
  rw [h2]; exact steps_copied x h1

/-- 題名: LIKE、COPY、CLONE で作る文を読み終えると、文に書かれた元のテーブルの名前が、引き継ぐものを調べるテーブルに入っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `c` — CREATE TABLE の文。例: `CREATE TABLE p.d.t LIKE p.d.s`
* `joined` — ソースに結合する変数のテーブル
* `n` — 元のテーブルの名前。例: `p.d.s` -/
theorem item_source {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    {ddl : Bool} (hk : it.kind = .statement ddl) {c : RawTable} {joined : List (Col × String)} (hr : it.raw env s m = .ok (.create c, joined)) {n : String}
    (hn : c.source? = some n) : n ∈ r.2.copied := by
  obtain ⟨x, h1, h2⟩ := item_sources h
  rw [h2]
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  rw [hr] at h1
  obtain ⟨a, h0, h1⟩ := bind_ok.1 h1
  cases h0
  obtain ⟨y, h4, h5⟩ := bind_ok.1 h1
  obtain ⟨z, h6, rfl⟩ := map_ok.1 h4
  have hz := createOf_copied z h6 (List.mem_append_right _ (by rw [hn]; exact List.mem_singleton.2 rfl))
  split at h5
  · obtain ⟨_, -, h7⟩ := bind_ok.1 h5
    cases h7; exact hz
  · cases h5; exact hz

end Flowtract.GoogleSql.Tree
