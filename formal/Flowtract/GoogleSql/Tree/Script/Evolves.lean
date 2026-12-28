import Flowtract.GoogleSql.Tree.Script.Models

/-!
# Flowtract.GoogleSql.Tree.Script.Evolves — what is there after a whole script

`object_followed` speaks of one statement. This file carries it over the reading of an item of a script, so that `Translate.Jobs` can carry it over all of them: `Script.Item.Leaves` says what BigQuery
does to the external tables, views, models and datasets when the statement of an item succeeds, by the documentation (`effect?`) and apart from the record `Scope.objects`, and `item_known` shows that
the record keeps up with it.
-/

namespace Flowtract.GoogleSql.Tree.Script

open Flowtract.Proto (Msg)

/-- 意味: 文 `st` が成功した後に、BigQuery に在るもの `w'`。`w` は文の前に在るもの、`s` は文の前に見えるもの。

* 外部テーブル、ビュー、モデル、データセットを作るか消す文では、公式文書の言う効果（`effect?`）のとおりに、その名前のものだけが替わる
* その名前のことを前のどの文も言っていなければ、後に在るのは、文の書いたとおりのものか、無いかである。IF NOT EXISTS の文が、前から在る別のものを残すことは無い、という前提である
* ほかの文では、何も替わらない -/
def Leaves (s : Scope) (st : RawStmt) (w w' : Things) : Prop :=
  match effect? st with
  | none => w' = w
  | some (kind, name, f) => ∃ v, f (w kind.apart name) = some v ∧ w' = put w kind.apart name v ∧ ((s.object? name kind.apart).isSome = true ∨ v = none ∨ v = some kind)

/-- 意味: スクリプトの文 `it` が成功した後に、BigQuery に在るもの `w'`。解析器の答え `m` から読んだ文（`Script.Item.raw`）の `Leaves` である。変数、トランザクション、タイムゾーンの文と、契約に
行を任せる文と、読み飛ばす文では、何も替わらない。 -/
def Item.Leaves (env : Env) (s : Scope) (it : Item) (m : Msg) (w w' : Things) : Prop :=
  match it.kind with
  | .statement _ => ∀ st joined, it.raw env s m = .ok (st, joined) → Script.Leaves s st w w'
  | _ => w' = w

/-- One element where the record is `O`, and none elsewhere: the lemmas about `LeavesAll` serve for an equation so. -/
private noncomputable def atObjects (O : List ScopeObject) (s : Scope) : List Unit := by
  classical exact if s.objects = O then [()] else []

private theorem at_iff {O : List ScopeObject} {s : Scope} : [()] ⊆ atObjects O s ↔ s.objects = O := by
  unfold atObjects
  split
  · exact ⟨fun _ => ‹_›, fun _ => List.Subset.refl _⟩
  · exact ⟨fun h => (nomatch h List.mem_cons_self), fun h => absurd h ‹_›⟩

private theorem relies_objects (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).objects = s.objects := by unfold Scope.relies; split <;> rfl

private theorem fades_objects (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).objects = s.objects := by unfold Scope.fades; split <;> rfl

private theorem passOver_objects {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {r : List Command × Scope}
    (h : s.passOver what name notes kind quiet = .ok r) : r.2.objects = s.objects := by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact rfl)
    | (cases h; done)
    | split at h

private theorem setOptions_objects {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {r : List Command × Scope}
    (h : s.setOptions place view name actions quiet = .ok r) : r.2.objects = s.objects := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    rw [passOver_objects h, fades_objects]
    rfl

private theorem alterOf_objects {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll (atObjects s.objects) [()] (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok (at_iff.2 rfl)
    · exact retains_notCovered
  · dsimp only
    retains
    all_goals exact at_iff.2 rfl

private theorem functionOf_objects {s : Scope} {f : RawFunction} : LeavesAll (atObjects s.objects) [()] (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals first | exact at_iff.2 rfl | exact retains_ok (at_iff.2 rfl)

/-- A statement that makes and drops none of these leaves the record as it is. -/
theorem commands_objects {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {r : List Command × Scope} (h : st.commands s place joined = .ok r)
    (he : effect? st = none) : r.2.objects = s.objects := by
  refine at_iff.1 ((?_ : LeavesAll (atObjects s.objects) [()] (st.commands s place joined)) r h)
  clear h r
  have relied (x : ScopeTable) (cols : List String) : [()] ⊆ atObjects s.objects (s.relies x cols) := at_iff.2 (relies_objects ..)
  cases st with
  | create c =>
    intro r h
    dsimp only [RawStmt.commands] at h
    split at h
    · exact at_iff.2 (passOver_objects (s := { s with copied := s.copied ++ c.source?.toList }) h)
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [e]; exact at_iff.2 rfl
    obtain ⟨b, -, rfl⟩ := map_ok.1 h
    unfold effect? at he
    dsimp only at he
    split at he
    · cases he
    · rename_i hv
      exact at_iff.2 (by dsimp only [Scope.shown]; exact ite_eq_right hv)
  | function f => exact functionOf_objects
  | drop object quiet path mode =>
    unfold effect? at he
    dsimp only at he
    have hl : rowless.lookup object = none := Option.map_eq_none_iff.1 he
    dsimp only [RawStmt.commands]
    rw [hl]
    dsimp only
    retains
    all_goals exact at_iff.2 rfl
  | access revoke g =>
    cases revoke
    · dsimp only [RawStmt.commands]
      retains
      all_goals exact fun r h => at_iff.2 (passOver_objects h)
    · exact retains_notCovered
  | alter view a =>
    obtain ⟨path, actions, quiet⟩ := a
    dsimp only [RawStmt.commands]
    split
    · exact fun r h => at_iff.2 (setOptions_objects h)
    split
    · exact retains_notCovered
    split
    · exact retains_notCovered
    · intro r h
      obtain ⟨b, h1, rfl⟩ := map_ok.1 h
      exact alterOf_objects b h1
  | options path os quiet => exact fun r h => at_iff.2 (setOptions_objects h)
  | index x =>
    dsimp only [RawStmt.commands]
    split
    · exact retains_notCovered
    · exact fun r h => at_iff.2 (passOver_objects h)
  | unstored x => cases x <;> cases he
  | aside x =>
    intro r h
    refine at_iff.2 ?_
    rw [asideOf_ok h]
    cases x with
    | schema => cases he
    | _ => rfl
  | insert | update =>
    dsimp only [RawStmt.commands]
    refine retains_bind fun _ _ => ?_
    try dsimp only
    retains
    all_goals first | exact relied _ _ | exact at_iff.2 (relies_objects ..)
  | _ =>
    dsimp only [RawStmt.commands]
    retains
    all_goals first | exact at_iff.2 rfl | exact relied _ _

theorem Knows.same {w : Things} {s r : Scope} (hk : Knows w s) (h : r.objects = s.objects) : Knows w r := fun d name o ho => hk d name o (by simpa only [Scope.object?, h] using ho)

/-- **One statement of a script.** What the record says after it is what is there, and where nothing contradicts the premise about names nothing is known of, there is such a state.

題名: スクリプトの文を 1 つ読むと、記録は、文が成功した後に在るもののとおりである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `w` — 文の前に、BigQuery に在るもの
* `w'` — 文が成功した後に、BigQuery に在るもの -/
theorem item_known {env : Env} {s : Scope} {it : Item} {m : Msg} {r : List Command × Scope} {w w' : Things} (h : it.read env s m = .ok r) (hk : Knows w s)
    (hl : it.Leaves env s m w w') : Knows w' r.2 := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  suffices hz : Knows w' z.2 by exact hz.same (unzoned_beside z.2).1.objects
  have h1 := p.steps
  unfold Item.Leaves at hl
  split at hl
  · rename_i ddl hi
    unfold Item.steps at h1
    simp only [hi] at h1
    obtain ⟨⟨st, joined⟩, hr, h1⟩ := bind_ok.1 h1
    obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
    obtain ⟨cs, e2, -⟩ := told_commands e2
    have e : z.2 = b.2 := by obtain ⟨_, -, h1⟩ := bind_ok.1 h1; exact (congrArg Prod.snd (Except.ok.inj h1)).symm
    rw [e]
    have hl := hl st joined hr
    unfold Script.Leaves at hl
    dsimp only at e2
    split at hl
    · rename_i he
      subst hl
      refine hk.same (commands_objects (r := (cs, b.2)) e2 ?_)
      cases st with
      | function f =>
        unfold RawStmt.coded
        dsimp only
        repeat' split
        all_goals rfl
      | _ => exact he
    · rename_i kind name f he
      obtain ⟨v, h2, rfl, h3⟩ := hl
      have hs : st.coded env s.target = st := coded_same fun f e => by subst e; cases he
      rw [hs] at e2
      exact (object_followed (r := (cs, b.2)) e2 he hk).2 v h2 h3
  · subst hl
    rename_i hi
    obtain ⟨_, _, _, _, -, ddl, hd⟩ | ⟨h, -⟩ := steps_from h1
    · exact absurd hd (hi ddl)
    · exact hk.same h.objects

end Flowtract.GoogleSql.Tree.Script
