import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.GoogleSql.Tree.Script.Moments
import Flowtract.GoogleSql.Tree.Script.Plan

/-!
# Flowtract.GoogleSql.Tree.Script.EndedTables — a temporary table that ended with an earlier job is never touched again

In the model the temporary tables of all jobs of a node lie in one state, and BigQuery drops them with their job. The two agree if no later job of the node uses the name again, so such a statement is
refused (`Scope.unended`), and `item_avoids` says that every statement that is read keeps away from it. What stays behind the end of a job is `Scope.lasts`.

Variables and functions need no refusal: the table of a variable has the number of its job in its name (`Scope.varTable`), and a call stands with the body of the function it calls, so a function
defined again changes no call that was read before.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: ジョブの後にも、名前 `n` のテーブルが残ること。パイプラインのテーブルと、`project.dataset.table` の形の名前のテーブルが残り、そのほかの一時的なテーブルは残らない。 -/
def Scope.lasts (s : Scope) (n : String) : Bool := n == s.target || (Analyzer.nameParts? n).isSome

/-- **What is seen after the end of a job**: a table is seen if it was seen before and its name lasts, and the names that ended are the ones that ended before, and those seen that do not last.

題名: ジョブの終わりの後に見えるテーブルは、終わりの前に見え、名前がジョブの後にも残るものだけであり、残らないものは、終わったテーブルの一覧に入る

変数:
* `s` — ジョブの最後の文の後に見えるもの
* `n` — テーブルの名前。例: 一時的な `picked`、残る `p.mart.daily` -/
theorem nextJob_lasts (s : Scope) (n : String) :
    s.nextJob.table? n = (if s.lasts n then s.table? n else none) ∧ (n ∈ s.nextJob.ended ↔ n ∈ s.ended ∨ (s.lasts n = false ∧ (s.table? n).isSome = true)) := by
  constructor
  · unfold Scope.table? Scope.nextJob
    dsimp only
    rw [List.find?_filter]
    split
    · rename_i hl
      congr 1; funext t
      by_cases h : t.name = n
      · subst h; simpa [Scope.lasts] using hl
      · simp [h]
    · rename_i hl
      refine List.find?_eq_none.2 fun t _ => ?_
      by_cases h : t.name = n
      · subst h; simpa [Scope.lasts] using hl
      · simp [h]
  · unfold Scope.nextJob
    dsimp only
    rw [List.mem_append]
    refine or_congr_right ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
      exact ⟨by simpa [Scope.lasts] using h2, List.find?_isSome.2 ⟨t, h1, by simp⟩⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h2
      have e : t.name = n := by simpa using List.find?_some ht
      exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨List.mem_of_find?_eq_some ht, by subst e; simpa [Scope.lasts] using h1⟩, e⟩

/-- The table of the node, and every table of the project, stays behind the end of a job, with its columns. -/
theorem nextJob_kept {s : Scope} {n : String} (hp : (Analyzer.nameParts? n).isSome = true) : s.nextJob.columnNames n = s.columnNames n := by
  unfold Scope.columnNames
  rw [(nextJob_lasts s n).1, ite_eq_left (by simp [Scope.lasts, hp])]

/-- 意味: テーブル `n` が、前のジョブとともに終わり、いまも無いこと。 -/
def Scope.Gone (s : Scope) (n : String) : Prop := n ∈ s.ended ∧ s.table? n = none

theorem nextJob_gone {s : Scope} {n : String} (h : s.Gone n ∨ (s.lasts n = false ∧ (s.table? n).isSome = true)) : s.nextJob.Gone n := by
  obtain ⟨h1, h2⟩ := nextJob_lasts s n
  refine ⟨h2.2 (h.imp And.left id), ?_⟩
  rw [h1]
  split
  · rename_i hl
    rcases h with h | h
    · exact h.2
    · rw [h.1] at hl; cases hl
  · rfl

private theorem none_of {s : Scope} {n : String} : s.columnNames n = none ↔ s.table? n = none := by unfold Scope.columnNames; exact Option.map_eq_none_iff

/-- 意味: 文の並び `cs` の、変数に値を入れる文のほかのどれも、テーブル `n` を書かず、作らず、消さないこと。 -/
def Avoids (n : String) (cs : List Command) : Prop := ∀ c ∈ cs, n ∈ c.touched → c.assigns n = true

private theorem idle_touched : ∀ {c : Command}, c.idle = true → c.touched = []
  | .assert _, _ | .query .., _ => rfl
  | .gated _ c, h => idle_touched (c := c) h

private theorem avoids_nil {n : String} : Avoids n [] := nofun

private theorem avoids_append {n : String} {a b : List Command} (ha : Avoids n a) (hb : Avoids n b) : Avoids n (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

private theorem avoids_idle {n : String} {cs : List Command} (h : ∀ c ∈ cs, c.idle = true) : Avoids n cs := fun c hc hn => by rw [idle_touched (h c hc)] at hn; cases hn

private theorem avoids_of {n : String} {c : Command} (h : n ∉ c.touched) : Avoids n [c] := fun _ hc hn => absurd (List.mem_singleton.1 hc ▸ hn) h

private theorem avoids_dml {s : Scope} {n : String} {r : RawTarget} {y : Target × ScopeTable} (hg : s.Gone n) (h : s.targetOf r = .ok y) (d : Dml) : Avoids n [.dml y.1 d] := by
  refine avoids_of fun hn => ?_
  have e : n = y.1.name := by simpa [Command.touched, Command.writes, Command.dropped] using hn
  have := targetOf_columns h
  rw [← e, none_of.2 hg.2] at this
  cases this

private theorem createOf_avoids {s : Scope} {c : RawTable} {n : String} (hg : s.Gone n) : Yields (fun y => Avoids n y.1) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun _ hu => ?_
  have hn : n ≠ pathName path := fun e => Scope.unended_ok hu (e ▸ hg.1)
  have one : ∀ {q : Stmt}, Avoids n [.create (pathName path) mode' temp q] := fun {q} => avoids_of (by simpa [Command.touched, Command.writes, Command.dropped] using hn)
  have two : ∀ {cs : List Col} {ls : List Limit} {d : Dml}, Avoids n [.empty (pathName path) mode' temp cs, .dml ⟨pathName path, cs, ls⟩ d] := fun {cs ls d} =>
    avoids_append (a := [_]) (avoids_of (by simpa [Command.touched, Command.writes, Command.dropped] using hn)) (avoids_of (by simpa [Command.touched, Command.writes, Command.dropped] using hn))
  have none' : ∀ {cs : List Col}, Avoids n [.empty (pathName path) mode' temp cs] := fun {cs} => avoids_of (by simpa [Command.touched, Command.writes, Command.dropped] using hn)
  refine yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · exact yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok one
    · nofun
  · refine yields_bind fun y hy => yields_bind fun u _ => ?_
    split
    · exact yields_ok none'
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok one) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok two

private theorem alterOf_avoids {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {n : String} (hg : s.Gone n) :
    Yields (fun y => Avoids n y.1) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact avoids_nil
    · cases h
  · rename_i t ht
    obtain ⟨keys, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    obtain ⟨⟨cs, moved⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    cases h
    dsimp only
    split
    · exact avoids_nil
    · refine avoids_of fun hn => ?_
      have e : n = name := by simpa [Command.touched, Command.writes, Command.dropped] using hn
      rw [← e, hg.2] at ht; cases ht

private theorem passOver_nil {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Yields (fun y => y.1 = []) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

/-- **What a written statement makes, changes or drops is never a table that ended with an earlier job.** -/
theorem commands_avoids {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {n : String} (hg : s.Gone n) :
    Yields (fun y => Avoids n y.1) (st.commands s place joined) := by
  intro r h
  unfold RawStmt.commands at h
  split at h
  · cases h; exact avoids_idle fun c hc => by cases List.mem_singleton.1 hc; rfl
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact avoids_dml hg h0 _
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h; exact avoids_dml hg h0 _
    · cases h
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact avoids_append (avoids_idle (beside_idle _ _)) (avoids_dml hg h0 _)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact avoids_dml hg h0 _
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h; exact avoids_append (avoids_idle (beside_idle _ _)) (avoids_dml hg h0 _)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    cases h; exact avoids_dml hg h0 _
  · split at h
    · rw [passOver_nil _ h]; exact avoids_nil
    split at h
    · rw [(Scope.beginOf_ok h).1]; exact avoids_nil
    · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact createOf_avoids hg y h1
  · rw [functionOf_nil r h]; exact avoids_nil
  · dsimp only at h
    split at h
    · have hu := dropObject_unended h
      obtain ⟨rfl, -⟩ := dropObject_ok h
      dsimp only [ObjectKind.freed]
      split
      · refine avoids_of fun hn => hu ?_
        simp only [Command.touched, Command.writes, Command.dropped, List.nil_append, List.mem_singleton] at hn
        exact hn ▸ hg.1
      · exact avoids_nil
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · obtain ⟨_, hu, h⟩ := bind_ok.1 h
      cases h
      refine avoids_of fun hn => Scope.unended_ok hu ?_
      simp only [Command.touched, Command.writes, Command.dropped, List.nil_append, List.mem_singleton] at hn
      exact hn ▸ hg.1
  · cases h; exact avoids_idle fun c hc => by cases List.mem_singleton.1 hc; rfl
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · rw [passOver_nil _ h]; exact avoids_nil
  · split at h
    · rw [setOptions_nil h]; exact avoids_nil
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact alterOf_avoids hg y h1
  · rw [setOptions_nil h]; exact avoids_nil
  · split at h
    · cases h
    · rw [passOver_nil _ h]; exact avoids_nil
  · rw [(filesOf_clear h).1]; exact avoids_nil
  · exact avoids_idle (modelOf_clear h).1
  · exact avoids_idle (asideOf_clear h).1

private theorem setOf_avoids {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {n : String} : Yields (fun x => Avoids n (x.1.map Original.command)) (s.setOf declared names q) := by
  intro x h
  unfold Scope.setOf at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  obtain ⟨types, -, h⟩ := bind_ok.1 h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  dsimp only
  split
  · intro c hc hn
    rw [List.map_map] at hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
    simpa [Command.touched, Command.writes, Command.dropped, Command.assigns, Original.command] using hn
  · intro c hc hn
    cases List.mem_singleton.1 hc
    simpa [Command.touched, Command.writes, Command.dropped, Command.assigns, Original.command] using hn

private theorem under_avoids {n : String} (f : String) (o : Original) : (n ∈ (o.under f).command.touched ↔ n ∈ o.command.touched) ∧ (o.under f).command.assigns n = o.command.assigns n := by
  cases o <;> exact ⟨.rfl, rfl⟩

private theorem steps_avoids {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {n : String} (hg : s.Gone n) (hk : NoSaved n) :
    Yields (fun x => Avoids n (x.1.map Original.command)) (it.steps env s m read) := by
  intro x h
  unfold Script.Item.steps at h
  dsimp only at h
  split at h
  · split at h
    · exact setOf_avoids x h
    · cases h
  · cases h; exact avoids_nil
  · cases h; exact avoids_nil
  · cases h; exact avoids_nil
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h; exact avoids_nil
  · split at h
    · cases h; exact avoids_nil
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h
      obtain ⟨ss, h2, rfl⟩ := map_ok.1 h1
      cases h
      dsimp only
      rw [List.map_map]
      intro c hc hn
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
      exact absurd (List.mem_singleton.1 hn).symm (toUndo_kept hk ss h2 z hz)
    · rename_i ss _
      obtain ⟨os, h1, h⟩ := bind_ok.1 h
      obtain ⟨bs, h2, e⟩ := map_ok.1 h1
      unfold Scope.backs at h2
      split at h2
      · rename_i ha
        cases h2
        cases h
        subst e
        dsimp only
        rw [List.map_append, List.map_map, List.map_map]
        refine avoids_append (fun c hc hn => ?_) (avoids_idle fun c hc => by obtain ⟨x, h3, rfl⟩ := List.mem_map.1 hc; exact keyChecks_idle x h3)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
        have e : n = z.target.name := List.mem_singleton.1 hn
        have := of_decide_eq_true (List.all_eq_true.1 ha z hz)
        rw [← e, none_of.2 hg.2] at this
        cases this
      · cases h2
    · cases h
  · cases h; exact avoids_nil
  · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨cs, h2, h⟩ := bind_ok.1 h
    cases h
    dsimp only
    rw [commandsOf_other]
    exact avoids_append (avoids_append (avoids_idle (checks_idle cs h2)) (commands_avoids hg y h1)) (avoids_idle keyChecks_idle)
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_avoids x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_avoids x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_avoids x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact setOf_avoids x h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    cases h
    dsimp only
    rw [commandsOf_other]
    refine avoids_append ?_ (avoids_idle keyChecks_idle)
    unfold Scope.refilled at h1
    split at h1
    · split at h1
      · cases h1
      obtain ⟨w, h2, h1⟩ := bind_ok.1 h1
      have hw : Avoids n w.1 := commands_avoids hg w h2
      split at h1
      · rename_i t ss hy
        split at h1
        · split at h1
          · cases h1
            rw [hy] at hw
            exact fun c hc hn => by
              rcases List.mem_cons.1 hc with rfl | hc
              · exact hw (.dml t (.insert ss)) List.mem_cons_self hn
              · exact hw c hc hn
          · cases h1
        · cases h1
      · cases h1
    · cases h1
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact avoids_nil
    · cases h

private theorem behind_avoids {s : Scope} {it : Script.Item} {os ws : List Original} {n : String} (h : it.behind s os = .ok ws) (ha : Avoids n (os.map Original.command)) :
    Avoids n (ws.map Original.command) := by
  have under : ∀ f : String, Avoids n ((os.map (·.under f)).map Original.command) := by
    intro f c hc hn
    rw [List.map_map] at hc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e1, e2⟩ := under_avoids (n := n) f o
    exact e2.trans (ha _ (List.mem_map_of_mem ho) (e1.1 hn))
  unfold Script.Item.behind at h
  split at h
  · cases h; exact ha
  split at h
  · cases h
  rename_i v _
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i valued _
    cases h
    intro c hc hn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
    obtain ⟨o, ho, hw⟩ := List.mem_flatMap.1 hw
    cases o with
    | set a =>
      dsimp only at hw
      have all : ∀ w' ∈ s.declaresUnder v.table valued a, n ∈ w'.command.touched → w'.command.assigns n = true := by
        intro w' h1 h2
        cases w' with
        | set b => simpa [Command.touched, Command.writes, Command.dropped, Command.assigns, Original.command] using h2
        | setIf f b => simpa [Command.touched, Command.writes, Command.dropped, Command.assigns, Original.command] using h2
        | other c => unfold Scope.declaresUnder at h1; repeat' split at h1
                     all_goals simp at h1
      exact all w hw hn
    | setIf f a =>
      cases List.mem_singleton.1 hw
      obtain ⟨e1, e2⟩ := under_avoids (n := n) v.table (.setIf f a)
      exact e2.trans (ha _ (List.mem_map_of_mem ho) (e1.1 hn))
    | other c =>
      cases List.mem_singleton.1 hw
      obtain ⟨e1, e2⟩ := under_avoids (n := n) v.table (.other c)
      exact e2.trans (ha _ (List.mem_map_of_mem ho) (e1.1 hn))
  · cases h; exact under _

private theorem avoids_columns {n : String} : ∀ {cs : List Command}, Avoids n cs → columnsAfter n none cs = none
  | [], _ => rfl
  | c :: cs, h => by
    have one : ∀ {c : Command}, (n ∈ c.touched → c.assigns n = true) → c.columns n none = none := by
      intro c hc
      induction c with
      | gated f c ih => exact ih hc
      | dml t d => exact ite_eq_right fun e => by simpa [Command.assigns] using hc (by simp [Command.touched, Command.writes, e])
      | create m _ _ _ => exact ite_eq_right fun e => by simpa [Command.assigns] using hc (by simp [Command.touched, Command.writes, e])
      | empty m _ _ _ => exact ite_eq_right fun e => by simpa [Command.assigns] using hc (by simp [Command.touched, Command.writes, e])
      | drop m _ => exact ite_eq_right fun e => by simpa [Command.assigns] using hc (by simp [Command.touched, Command.writes, Command.dropped, e])
      | set | assert | query => rfl
    rw [columnsAfter, List.foldl_cons, one (h c List.mem_cons_self)]
    exact avoids_columns fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- **No statement touches a temporary table that ended with an earlier job, and it stays gone.** It would be false if a later job could make, change or drop a table under the name of an earlier job's temporary table: the statements of the
model find the rows of the earlier one there, and BigQuery finds none.

題名: 前のジョブとともに終わった一時的なテーブルは、読めたどの文も、作らず、変えず、消さず、読めた文の後でも、終わったままである

変数に値を入れる文は除いて言う。その文が書くのは、変数の行だけである。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `CREATE TEMP TABLE picked AS SELECT …`
* `m` — 解析器の答え
* `x` — 読んだ結果
* `n` — 終わったテーブルの名前。例: `picked` -/
theorem item_avoids {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {n : String} (h : it.read env s m = .ok x) (hg : s.Gone n) (hk : NoSaved n) :
    x.2.Gone n ∧ ∀ c ∈ x.1, n ∈ c.touched → c.assigns n = true := by
  have hc := item_columns h hk
  have ha : Avoids n x.1 := by
    obtain ⟨os, ds, raw, ws, z, h3, within, undoing, notes, folded, templates, -, -, rfl⟩ := read_passed h
    exact behind_avoids h3.behind (steps_avoids hg hk _ h3.steps)
  exact ⟨⟨(item_ended h).symm ▸ hg.1, none_of.1 (by rw [hc, none_of.2 hg.2]; exact avoids_columns ha)⟩, ha⟩

end Flowtract.GoogleSql.Tree
