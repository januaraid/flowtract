import Flowtract.GoogleSql.Tree.Script.Inside
import Flowtract.GoogleSql.Tree.Script.Origin
import Flowtract.GoogleSql.Tree.Script.Shared

/-!
# Flowtract.GoogleSql.Tree.Script.Columns — the names of the columns that are known of a table are those that the commands make

What is known of a table while a script is read (`Scope.table?`) and what the commands do to it (`Command.columns`) are two results of the same reading. `item_columns`: they agree about the names of the
columns, for every statement that is read.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- No case for the rest, as in `Command.lossy`: a new kind of statement has to say here what it makes.

意味: 文の後の、テーブル `n` の列の名前。無ければ「なし」。`now` は、文の前のもの。IF NOT EXISTS の付いた CREATE TABLE は、前からあるテーブルを変えない。 -/
def Command.columns (n : String) (now : Option (List String)) : Command → Option (List String)
  | .dml t _ => if t.name = n then some (t.cols.map (·.name)) else now
  | .create m mode _ q => if m = n then (if mode = .keep && now.isSome then now else some (q.output.map (·.1))) else now
  | .empty m mode _ cs => if m = n then (if mode = .keep && now.isSome then now else some (cs.map (·.name))) else now
  | .drop m _ => if m = n then none else now
  | .set .. | .assert _ | .query .. => now
  | .gated _ c => c.columns n now

/-- 意味: 文の並び `cs` の後の、テーブル `n` の列の名前。無ければ「なし」。`now` は、最初の文の前のもの。 -/
def columnsAfter (n : String) (now : Option (List String)) (cs : List Command) : Option (List String) := cs.foldl (fun a c => c.columns n a) now

theorem columnsAfter_append (n : String) (now : Option (List String)) (a b : List Command) : columnsAfter n now (a ++ b) = columnsAfter n (columnsAfter n now a) b :=
  List.foldl_append

/-- 意味: 文が、どのテーブルも作らず、変えず、消さず、変数に値も入れないこと。 -/
def Command.idle : Command → Bool
  | .assert _ | .query .. => true
  | .gated _ c => c.idle
  | .dml .. | .create .. | .empty .. | .drop .. | .set .. => false

theorem idle_columns {n : String} {now : Option (List String)} : ∀ {c : Command}, c.idle = true → c.columns n now = now
  | .assert _, _ | .query .., _ => rfl
  | .gated _ c, h => idle_columns (c := c) h

theorem idle_after {n : String} {now : Option (List String)} : ∀ {cs : List Command}, (∀ c ∈ cs, c.idle = true) → columnsAfter n now cs = now
  | [], _ => rfl
  | c :: cs, h => by
    rw [columnsAfter, List.foldl_cons, idle_columns (h c List.mem_cons_self)]
    exact idle_after fun c hc => h c (List.mem_cons_of_mem _ hc)

/-! ## What is seen -/

theorem columnNames_of {a b : Scope} (h : b.tables = a.tables) (n : String) : b.columnNames n = a.columnNames n := by unfold Scope.columnNames; rw [Scope.table?_tables h]

theorem mapped_columnNames {s s' : Scope} (f : ScopeTable → ScopeTable) (h : s'.tables = s.tables.map f) (hf : ∀ t, (f t).name = t.name ∧ (f t).cols = t.cols) (n : String) :
    s'.columnNames n = s.columnNames n := by
  unfold Scope.columnNames Scope.table?
  rw [h, List.find?_map, show (fun t : ScopeTable => t.name == n) ∘ f = fun t => t.name == n from funext fun t => by simp only [Function.comp, (hf t).1], Option.map_map]
  exact congrArg (Option.map · _) (funext fun t => by simp only [Function.comp, (hf t).2])

theorem relies_columnNames (s : Scope) (x : ScopeTable) (cols : List String) (n : String) : (s.relies x cols).columnNames n = s.columnNames n :=
  columnNames_of (by unfold Scope.relies; split <;> rfl) n

theorem unzoned_columnNames (s : Scope) (n : String) : s.unzoned.columnNames n = s.columnNames n := by
  unfold Scope.unzoned
  split
  · rfl
  · exact mapped_columnNames (fun t => { t with defaults := t.defaults.map Default.unzoned }) rfl (fun _ => ⟨rfl, rfl⟩) n

theorem inZone_columnNames (s : Scope) (z : ZoneSet) (n : String) : (s.inZone z).columnNames n = s.columnNames n := by
  unfold Scope.inZone
  rw [unzoned_columnNames]
  exact mapped_columnNames (fun t => { t with defaults := t.defaults.map Default.beforeZone }) rfl (fun _ => ⟨rfl, rfl⟩) n

theorem find_filter_name {ts : List ScopeTable} {m n : String} : (ts.filter (·.name != m)).find? (·.name == n) = if n = m then none else ts.find? (·.name == n) := by
  rw [List.find?_filter]
  split
  · subst n
    exact List.find?_eq_none.2 fun x _ => by simp
  · rename_i h
    congr 1; funext x
    by_cases hx : x.name = n
    · subst hx; simp [h]
    · simp [hx]

theorem withTable_columnNames (s : Scope) (t : ScopeTable) (n : String) : (s.withTable t).columnNames n = if t.name = n then some (t.cols.map (·.1)) else s.columnNames n := by
  unfold Scope.columnNames Scope.table? Scope.withTable
  dsimp only
  rw [List.find?_cons]
  by_cases h : t.name = n
  · simp [h]
  · rw [beq_eq_false_iff_ne.2 h, find_filter_name, ite_eq_right (Ne.symm h), ite_eq_right h]

theorem without_columnNames (s : Scope) (m n : String) : (s.without m).columnNames n = if m = n then none else s.columnNames n := by
  unfold Scope.columnNames Scope.table? Scope.without
  dsimp only
  rw [find_filter_name]
  by_cases h : m = n
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-! ## The statements -/

/-- 意味: 文の並び `r.1` の後の、テーブル `n` の列の名前が、`r.2` に見えるものであること。`s` は、文の前に見えるもの。 -/
def Columned (s : Scope) (n : String) (r : List Command × Scope) : Prop := r.2.columnNames n = columnsAfter n (s.columnNames n) r.1

theorem columned_idle {s s' : Scope} {n : String} {cs : List Command} (h : s'.columnNames n = s.columnNames n) (hc : ∀ c ∈ cs, c.idle = true) : Columned s n (cs, s') := h.trans (idle_after hc).symm

theorem dropped_idle {b : Nat} {i : Scan} {es : List Expr} : ∀ c ∈ onDropped b i es, c.idle = true := by
  unfold onDropped
  dsimp only
  split
  · nofun
  · exact fun c h => by cases List.mem_singleton.1 h; rfl

theorem beside_idle (t : Target) (d : Dml) : ∀ c ∈ t.beside d, c.idle = true := by
  intro x hx
  unfold Target.beside at hx
  dsimp only at hx
  split at hx
  · exact dropped_idle x hx
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact dropped_idle x hx
    · exact dropped_idle x hx
    · exact dropped_idle x hx
    · split at hx
      · cases List.mem_singleton.1 hx; rfl
      · cases hx
  · cases hx

theorem targetOf_columns {s : Scope} {t : RawTarget} {y : Target × ScopeTable} (h : s.targetOf t = .ok y) : s.columnNames y.1.name = some (y.1.cols.map (·.name)) := by
  unfold Scope.targetOf at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · rename_i hc
      cases h
      have hn : x.name = t.2.1 := by simpa using List.find?_some hx
      unfold Scope.columnNames
      dsimp only
      rw [hn, hx, Option.map_some, ← hc.1, List.map_map]; rfl
    · cases h

/-- A statement that changes rows keeps the columns. -/
theorem columned_changed {s s' : Scope} {n : String} {t : Target} {d : Dml} {cs : List Command} (ht : s.columnNames t.name = some (t.cols.map (·.name))) (hs : s'.columnNames n = s.columnNames n)
    (hc : ∀ c ∈ cs, c.idle = true) : Columned s n (cs ++ [.dml t d], s') := by
  unfold Columned
  rw [columnsAfter_append, idle_after hc, hs]
  show _ = Command.columns n _ (.dml t d)
  unfold Command.columns
  split
  · rename_i h; rw [← h, ht]
  · rfl

theorem columned_dml {s s' : Scope} {n : String} {t : Target} {d : Dml} (ht : s.columnNames t.name = some (t.cols.map (·.name))) (hs : s'.columnNames n = s.columnNames n) :
    Columned s n ([.dml t d], s') := columned_changed (cs := []) ht hs nofun

theorem passOver_columned {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {n : String} : Yields (Columned s n) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem setOptions_columned {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {n : String} :
    Yields (Columned s n) (s.setOptions place view name actions quiet) := by
  intro r h
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    have := passOver_columned (n := n) r h
    unfold Columned at this ⊢
    rw [this]
    exact congrArg (columnsAfter n · r.1) (columnNames_of (by unfold Scope.fades Scope.needing; split <;> rfl) n)

theorem functionOf_columned {s : Scope} {f : RawFunction} {n : String} : Yields (Columned s n) (s.functionOf f) := by
  intro r h
  have h1 := functionOf_nil r h
  have h2 : LeavesAll (fun s => [s.tables]) [s.tables] (s.functionOf f) := by
    unfold Scope.functionOf
    dsimp only
    retains
    all_goals exact retains_ok fun _ h => h
  have h2 : r.2.columnNames n = s.columnNames n := columnNames_of (List.mem_singleton.1 (h2 r h List.mem_cons_self)).symm n
  unfold Columned; rw [h1, h2]; rfl

theorem created_columns {n m : String} {now : Option (List String)} {mode : CreateMode} {temp : Bool} {q : Stmt} : columnsAfter n now [.create m mode temp q] =
    if m = n then (if mode = .keep && now.isSome then now else some (q.output.map (·.1))) else now := rfl

theorem filled_columns {n m : String} {now : Option (List String)} {mode : CreateMode} {temp : Bool} {cs : List Col} {ls : List Limit} {d : Dml} (hm : mode ≠ .keep) :
    columnsAfter n now [.empty m mode temp cs, .dml ⟨m, cs, ls⟩ d] = if m = n then (if mode = .keep && now.isSome then now else some (cs.map (·.name))) else now := by
  show Command.columns n (Command.columns n now (.empty ..)) (.dml _ d) = _
  unfold Command.columns
  dsimp only
  split
  · rw [decide_eq_false hm]; rfl
  · rename_i h; show (if m = n then _ else now) = now; exact ite_eq_right h

theorem remake_names (t : ScopeTable) (cs : List AlteredColumn) : (t.remake cs).output.map (·.1) = cs.map (·.name) := by
  simp only [ScopeTable.remake, ScopeTable.parts, List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 cs, List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem alterOf_columned {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {n : String} :
    Yields (Columned s n) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; rfl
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
    have hn : t.name = name := by simpa using List.find?_some ht
    have key : ∀ s' : Scope, s'.tables = (s.withTable { t with cols := cs.map fun c => (c.name, c.type), limits := cs.map (·.limit), defaults := cs.map (·.initial) }).tables →
        s'.columnNames n = if name = n then some (cs.map (·.name)) else s.columnNames n := fun s' h' => by
      rw [columnNames_of h', withTable_columnNames]; dsimp only; rw [hn, List.map_map]; rfl
    refine (key _ rfl).trans ?_
    dsimp only
    by_cases hsame : (decide (cs.map (fun c => (c.name, c.type)) = t.cols) && decide (cs.map (·.source) = (List.range t.cols.length).map .kept)) = true
    · rw [ite_eq_left hsame]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
      show _ = s.columnNames n
      split
      · rename_i e; subst e
        have := congrArg (List.map (·.1)) hsame.1
        rw [List.map_map] at this
        unfold Scope.columnNames; rw [ht, Option.map_some, ← this]; rfl
      · rfl
    · rw [ite_eq_right hsame, created_columns, remake_names]
      rfl

/-! ## CREATE TABLE -/

/-- 意味: `n` が、もう無いと分かっている名前なら、`n` というテーブルの列は見えないこと。前のジョブとともに終わった一時テーブルと、DROP VIEW IF EXISTS の後の名前について言う。 -/
def Scope.Clear (s : Scope) (n : String) : Prop := n ∈ s.ended → s.columnNames n = none


theorem started_columns {s : Scope} {n name : String} (h : s.Clear n) :
    columnsAfter n (s.columnNames n) (if s.ended.contains name then [Command.drop name true] else []) = s.columnNames n := by
  split
  · rename_i hb
    show (if name = n then none else s.columnNames n) = _
    split
    · rename_i e; subst e; exact (h (List.contains_iff_mem.1 hb)).symm
    · rfl
  · rfl

theorem inherited_columns {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Yields (fun y => y.1.name = name ∧ y.1.cols = cols ∧ y.2.tables = s.tables) (s.inherited what name source cols os) := by
  intro r h
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · rename_i hc
      cases h
      exact ⟨rfl, hc, by unfold Scope.relies; split <;> rfl⟩
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩

theorem createOf_columned {s : Scope} {c : RawTable} {n : String} (hn : s.Clear n) : Yields (Columned s n) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  have before : columnsAfter n (s.columnNames n) (if s.ended.contains (pathName path) then [Command.drop (pathName path) true] else []) = s.columnNames n :=
    started_columns hn
  have h1 := (Scope.began_scope s (pathName path) options).1
  generalize s.began (pathName path) options = s1 at h1 ⊢
  -- a table that is ready, and the commands that make it with its columns
  have key : ∀ (cs : List Command) (y : ScopeTable × Scope) (a : Scope) (cols : List String), y.1.name = pathName path → y.1.cols.map (·.1) = cols → y.2.tables = s.tables →
      a.tables = y.2.tables →
      (∀ now, columnsAfter n now cs = if pathName path = n then (if mode' = .keep && now.isSome then now else some cols) else now) →
      Columned s n ((if s.ended.contains (pathName path) then [Command.drop (pathName path) true] else []) ++ cs,
        if mode' = .keep && (y.2.table? (pathName path)).isSome then y.2 else a.withTable (y.1.optioned options (laid y.1))) := by
    intro cs y a cols e1 e2 e3 e4 e5
    unfold Columned
    rw [columnsAfter_append, before, e5]
    have e6 := columnNames_of e3 n
    dsimp only
    by_cases hp : pathName path = n
    · subst hp
      rw [ite_eq_left rfl]
      have e7 : (y.2.table? (pathName path)).isSome = (s.columnNames (pathName path)).isSome := by rw [← e6]; unfold Scope.columnNames; rw [Option.isSome_map]
      rw [e7]
      split
      · exact e6
      · rw [withTable_columnNames, ite_eq_left (show (y.1.optioned options (laid y.1)).name = _ from e1)]
        exact congrArg some e2
    · rw [ite_eq_right hp]
      split
      · exact e6
      · rw [withTable_columnNames, ite_eq_right (show (y.1.optioned options (laid y.1)).name ≠ n from e1 ▸ hp), columnNames_of e4, e6]
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun hshape => ?_
  have hshape := Classical.not_not.1 hshape
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      obtain ⟨e1, e2, e3⟩ := inherited_columns y hy
      exact key _ y _ _ e1 (congrArg (List.map (·.1)) e2) (e3.trans h1) rfl fun now => by
        rw [created_columns, List.map_map, List.map_map]; rfl
    · nofun
  · refine yields_bind fun y hy => ?_
    have hy : y.1.name = pathName path ∧ y.1.cols.map (·.1) = (((if src.isSome then written.filter fun d => !Schema.reservedName d.1 else written).map fun d => d.2.2.2.2.1).map (·.name)) ∧ y.2.tables = s.tables := by
      have hs := congrArg (List.map (·.1)) hshape
      rw [show ∀ l : List Col, (l.map fun c => (c.name, c.type)).map (·.1) = l.map (·.name) from fun l => by rw [List.map_map]; rfl] at hs
      revert y
      cases src with
      | none => exact yields_ok ⟨rfl, hs, h1⟩
      | some source =>
        intro y hy
        dsimp only at hy
        by_cases a1 : (written1.any (· ≠ {}) || ((if (some source).isSome then written.filter fun d => !Schema.reservedName d.1 else written).any fun d => d.2.2.2.2.2.isSome)) = true
        · rw [ite_eq_left a1] at hy; cases hy
        rw [ite_eq_right a1] at hy
        by_cases a2 : (temp && (Analyzer.nameParts? source).isSome) = true
        · rw [ite_eq_left a2] at hy; cases hy
        rw [ite_eq_right a2] at hy
        obtain ⟨e1, e2, e3⟩ := inherited_columns y hy
        exact ⟨e1, (congrArg (List.map (·.1)) e2).trans hs, e3.trans h1⟩
    obtain ⟨e1, e2, e3⟩ := hy
    refine yields_bind fun u _ => ?_
    split
    · exact yields_ok (key _ y _ _ e1 e2 e3 rfl fun now => rfl)
    · refine yields_ite (fun _ => nofun) fun ho => ?_
      have ho := Classical.not_not.1 ho
      refine yields_ite (fun _ => yields_ok (key _ y _ _ e1 e2 e3 rfl fun now => ?_)) fun _ => ?_
      · rw [created_columns, List.map_fst_zip (by
          have := congrArg List.length ho
          simp only [List.length_map] at this ⊢
          omega)]
      exact yields_ite (fun _ => nofun) fun hk => yields_ite (fun _ => nofun) fun _ => yields_ok (key _ y _ _ e1 e2 e3 rfl fun now => filled_columns hk)

/-! ## A statement -/

/-- A DROP of what has no rows leaves no command, and the tables as they are; the name can be known to be free after it. -/
theorem dropObject_clear {s : Scope} {kind : ObjectKind} {name : String} {quiet : Bool} {notes : List String} {n : String} (hn : s.Clear n) {r : List Command × Scope}
    (h : s.dropObject kind name quiet notes = .ok r) : Columned s n r ∧ r.2.Clear n := by
  obtain ⟨rfl, -, -⟩ := dropObject_ok h
  refine ⟨rfl, fun he => ?_⟩
  show s.columnNames n = none
  dsimp only at he
  unfold Scope.endedBy at he
  split at he
  · rcases List.mem_cons.1 he with rfl | he
    · unfold Scope.dropObject at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hf
        unfold Scope.objectFault? at hf
        split at hf
        · cases hf
        split at hf
        · cases hf
        · rename_i ht
          unfold Scope.columnNames
          rw [Option.not_isSome_iff_eq_none.1 ht]; rfl
    · exact hn he
  · exact hn he

theorem filesOf_clear {s : Scope} {c : RawFiles} {r : List Command × Scope} (h : s.filesOf c = .ok r) : r.1 = [] ∧ r.2.tables = s.tables ∧ r.2.ended = s.ended := by
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  replace h := (withReasons_ok.1 h).2
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem modelOf_clear {s : Scope} {c : RawModel} {r : List Command × Scope} (h : s.modelOf c = .ok r) : (∀ x ∈ r.1, x.idle = true) ∧ r.2.tables = s.tables ∧ r.2.ended = s.ended := by
  unfold Scope.modelOf at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl

theorem asideOf_clear {s : Scope} {x : RawAside} {r : List Command × Scope} (h : s.asideOf x = .ok r) : (∀ c ∈ r.1, c.idle = true) ∧ r.2.tables = s.tables ∧ r.2.ended = s.ended := by
  rw [asideOf_ok h]
  refine ⟨fun c hc => ?_, rfl, rfl⟩
  revert hc
  unfold RawAside.queries
  split <;> simp <;> (try rintro rfl; rfl)

theorem commands_columned {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {n : String} (hn : s.Clear n) :
    Yields (Columned s n) (st.commands s place joined) := by
  intro r h
  unfold RawStmt.commands at h
  split at h
  · cases h; rfl
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    have ht := targetOf_columns h0
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact columned_dml ht (relies_columnNames ..)
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h; exact columned_dml ht (relies_columnNames ..)
    · cases h
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    have ht := targetOf_columns h0
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact columned_changed ht (relies_columnNames ..) (beside_idle _ _)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    have ht := targetOf_columns h0
    dsimp only at h
    split at h <;>
    · cases h; exact columned_dml ht rfl
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    have ht := targetOf_columns h0
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h
    exact columned_changed ht (relies_columnNames ..) (beside_idle _ _)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    have ht := targetOf_columns h0
    cases h; exact columned_dml ht rfl
  · split at h
    · have e := passOver_columned (n := n) r h
      exact e
    split at h
    · obtain ⟨h0, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [show r = (r.1, r.2) from rfl, h0, e]; exact columned_idle rfl nofun
    · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact createOf_columned hn y h1
  · exact functionOf_columned r h
  · rename_i object quiet path _
    dsimp only at h
    split at h
    · exact (dropObject_clear hn h).1
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h
      unfold Columned
      rw [columnsAfter_append, started_columns hn]
      exact without_columnNames s (pathName path) n
  · cases h; rfl
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · exact passOver_columned r h
  · split at h
    · exact setOptions_columned r h
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact alterOf_columned y h1
  · exact setOptions_columned r h
  · split at h
    · cases h
    · exact passOver_columned r h
  · obtain ⟨h1, h2, -⟩ := filesOf_clear h
    unfold Columned; rw [h1, columnNames_of h2]; rfl
  · obtain ⟨h1, h2, -⟩ := modelOf_clear h
    exact columned_idle (columnNames_of h2 n) h1
  · obtain ⟨h1, h2, -⟩ := asideOf_clear h
    exact columned_idle (columnNames_of h2 n) h1

theorem refilled_columned {s : Scope} {columns : List String} {r : RawStmt} {cs : V (List Command × Scope)} {n : String} (hc : Yields (Columned s n) cs) :
    Yields (Columned s n) (s.refilled columns r cs) := by
  intro z h
  unfold Scope.refilled at h
  split at h
  · split at h
    · cases h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    have := hc y h1
    unfold Columned at this ⊢
    split at h
    · rename_i t ss hy
      split at h
      · split at h
        · cases h
          rw [hy] at this
          refine Eq.trans (b := y.2.columnNames n) rfl (this.trans ?_)
          show Command.columns n _ (.dml t (.insert ss)) = Command.columns n (Command.columns n _ (.dml t .truncate)) (.dml t (.insert ss))
          simp only [Command.columns]
          split <;> rfl
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## What stands beside a statement -/

theorem defaultCheck_idle {name : String} {t : Ty} {l : Limit} {d : Default} : Yields (fun cs => ∀ c ∈ cs, c.idle = true) (checkDefault name t l d) := by
  intro cs h
  unfold checkDefault at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact fun c hc => by cases List.mem_singleton.1 hc; rfl)
    | (cases h; exact fun _ hc => by cases hc)

theorem checks_idle {before : Scope} {r : RawStmt} : Yields (fun cs => ∀ c ∈ cs, c.idle = true) (r.checks before) := by
  intro cs h
  unfold RawStmt.checks at h
  obtain ⟨ds, -, h⟩ := bind_ok.1 h
  obtain ⟨css, h1, h⟩ := bind_ok.1 h
  cases h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 hc
  obtain ⟨x, -, hx⟩ := mapV_from h1 l hl
  exact defaultCheck_idle l hx c hc

/-- The checks of keys are statements ASSERT. -/
theorem keyChecks_asks {s s' : Scope} {cs : List Command} {c : Command} (h : c ∈ s.keyChecks s' cs) : ∃ q, c = .assert q := by
  obtain ⟨t, _, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, _, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
  · unfold Scope.keyCheck Scope.checkOf at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩

theorem checkOf_idle {s : Scope} {n : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} (h : s.checkOf n cols k = some c) : c.idle = true := by
  unfold Scope.checkOf at h
  split at h
  · cases h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

theorem keyCheck_idle {s : Scope} {t : ScopeTable} {k : TableKey} {c : Command} (h : s.keyCheck t k = some c) : c.idle = true := by
  exact checkOf_idle h

theorem keyChecks_idle {s s' : Scope} {cs : List Command} : ∀ c ∈ s.keyChecks s' cs, c.idle = true := by
  intro c hc
  unfold Scope.keyChecks at hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, -, hc⟩ := List.mem_filterMap.1 hc
  split at hc
  · cases hc
  · exact keyCheck_idle hc

theorem columned_beside {s : Scope} {n : String} {a cs b : List Command} {s' : Scope} (h : Columned s n (cs, s')) (ha : ∀ c ∈ a, c.idle = true) (hb : ∀ c ∈ b, c.idle = true) :
    Columned s n (a ++ cs ++ b, s') := by
  unfold Columned at h ⊢
  rw [columnsAfter_append, columnsAfter_append, idle_after ha, idle_after hb]
  exact h

/-! ## ROLLBACK -/

theorem backs_columns {n : String} {now : Option (List String)} : ∀ {ss : List Saved}, (∀ x ∈ ss, x.target.name = n → now = some (x.target.cols.map (·.name))) →
    columnsAfter n now (ss.map (·.back)) = now
  | [], _ => rfl
  | x :: ss, h => by
    have h1 : Command.columns n now x.back = now := by
      show (if x.target.name = n then _ else now) = now
      split
      · rename_i e
        rw [h x List.mem_cons_self e]
        simp only [show (decide (CreateMode.replace = .keep)) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        congr 1
        show ((Target.all _).output.map (·.1)) = _
        simp only [Target.all, Saved.held, List.map_map]; rfl
      · rfl
    rw [List.map_cons, columnsAfter, List.foldl_cons, h1]
    exact backs_columns fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem saves_columns {n : String} {now : Option (List String)} : ∀ {ss : List Saved}, (∀ x ∈ ss, x.kept ≠ n) → columnsAfter n now (ss.map (·.save)) = now
  | [], _ => rfl
  | x :: ss, h => by
    have h1 : Command.columns n now x.save = now := by
      show (if x.kept = n then _ else now) = now
      exact ite_eq_right (h x List.mem_cons_self)
    rw [List.map_cons, columnsAfter, List.foldl_cons, h1]
    exact saves_columns fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- 意味: `n` が、`ROLLBACK` のために行を控えるテーブルの名前でないこと。 -/
def NoSaved (n : String) : Prop := ∀ k : Nat, "flowtract_saved_" ++ toString k ≠ n

theorem toUndo_kept {s : Scope} {ts : List String} {n : String} (hn : NoSaved n) : Yields (fun ss => ∀ x ∈ ss, x.kept ≠ n) (s.toUndo ts) := by
  intro ss h
  unfold Scope.toUndo at h
  obtain ⟨xs, h1, h⟩ := bind_ok.1 h
  split at h
  · cases h
    intro x hx
    obtain ⟨y, -, hy⟩ := mapV_from h1 x hx
    split at hy
    · cases hy
    · split at hy
      · cases hy
      · cases hy; exact hn _
  · cases h

/-! ## Every statement of a script -/

theorem commandsOf_other (cs : List Command) : (cs.map Original.other).map Original.command = cs := by rw [List.map_map]; exact List.map_id _

theorem sets_columns {α : Type} {f : α → List String} {g : α → Stmt} {n : String} {now : Option (List String)} : ∀ (l : List α), columnsAfter n now (l.map fun x => .set (f x) (g x)) = now
  | [] => rfl
  | _ :: l => sets_columns l

theorem setOf_columned {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {n : String} :
    Yields (fun x => Columned s n (x.1.map Original.command, x.2)) (s.setOf declared names q) := by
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
  refine (columnNames_of (a := s) (by split <;> rfl) n).trans ?_
  dsimp only
  split
  · rw [List.map_map]
    exact (sets_columns (f := fun x : ScopeVar × String × Col => (assignOf [x.1.table] [x.1.name] [x.1.type] (q.only x.2)).tables)
      (g := fun x => (assignOf [x.1.table] [x.1.name] [x.1.type] (q.only x.2)).held) _).symm
  · rfl

theorem steps_columned {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {n : String} (hn : s.Clear n) (hk : NoSaved n) :
    Yields (fun x => Columned s n (x.1.map Original.command, x.2)) (it.steps env s m read) := by
  intro x h
  unfold Script.Item.steps at h
  dsimp only at h
  split at h
  · split at h
    · exact setOf_columned x h
    · cases h
  · cases h
    exact columned_idle (columnNames_of (by split <;> rfl) n) nofun
  · cases h; exact columned_idle rfl nofun
  · cases h; exact columned_idle rfl nofun
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact columned_idle rfl nofun
  · split at h
    · cases h; rfl
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h
      obtain ⟨ss, h2, rfl⟩ := map_ok.1 h1
      cases h
      dsimp only
      rw [List.map_map]
      exact (saves_columns (toUndo_kept hk ss h2)).symm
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
        unfold Columned
        rw [List.map_append, columnsAfter_append, List.map_map, List.map_map]
        rw [idle_after (cs := List.map _ (Scope.keyChecks ..)) (fun c hc => by obtain ⟨x, h3, rfl⟩ := List.mem_map.1 hc; exact keyChecks_idle x h3)]
        refine (backs_columns fun x hx e => ?_).symm
        rw [← e]; exact of_decide_eq_true (List.all_eq_true.1 ha x hx)
      · cases h2
    · cases h
  · cases h; exact columned_idle (inZone_columnNames ..) nofun
  · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨cs, h2, h⟩ := bind_ok.1 h
    cases h
    dsimp only
    rw [commandsOf_other]
    exact columned_beside (commands_columned hn y h1) (checks_idle cs h2) keyChecks_idle
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_columned x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_columned x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_columned x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact setOf_columned x h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    cases h
    dsimp only
    rw [commandsOf_other]
    exact columned_beside (a := []) (refilled_columned (commands_columned hn) y h1) nofun keyChecks_idle
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact columned_idle rfl nofun
    · cases h

theorem under_columns {n : String} {now : Option (List String)} {f : String} (o : Original) : (o.under f).command.columns n now = o.command.columns n now := by
  cases o <;> rfl

theorem behind_columns {s : Scope} {it : Script.Item} {os ws : List Original} {n : String} (h : it.behind s os = .ok ws) (now : Option (List String)) :
    columnsAfter n now (ws.map Original.command) = columnsAfter n now (os.map Original.command) := by
  have under : ∀ (f : String) (os : List Original) now, columnsAfter n now ((os.map (·.under f)).map Original.command) = columnsAfter n now (os.map Original.command) := by
    intro f os
    induction os with
    | nil => exact fun _ => rfl
    | cons o os ih =>
      intro now
      simp only [List.map_cons, columnsAfter, List.foldl_cons, under_columns] at ih ⊢
      exact ih _
  unfold Script.Item.behind at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  rename_i v _
  split at h
  · cases h
  split at h
  · cases h
  rename_i hg
  clear hg
  split at h
  · rename_i valued _
    cases h
    induction os generalizing now with
    | nil => rfl
    | cons o os ih =>
      rw [List.flatMap_cons, List.map_append, columnsAfter_append]
      have : ∀ now, columnsAfter n now ((match o with | .set a => s.declaresUnder v.table valued a | o => [o.under v.table]).map Original.command) = o.command.columns n now := by
        intro now
        cases o with
        | set a =>
          dsimp only
          unfold Scope.declaresUnder
          repeat' split
          all_goals rfl
        | setIf f a => rfl
        | other c => rfl
      exact (congrArg (columnsAfter n · _) (this now)).trans (ih _)
  · cases h; exact under _ _ _

/-- **What is known of the columns of a table is what the commands make.** `Scope.Clear`: a temporary table of an earlier job is not there any more, while the tables of the project stay (`Scope.nextJob`).

意味: 文を読んだ後の、テーブル `n` の列の名前は、読む前のものから、読んだ文がする。 -/
theorem item_columns {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {n : String} (h : it.read env s m = .ok x) (hn : s.Clear n) (hk : NoSaved n) :
    x.2.columnNames n = columnsAfter n (s.columnNames n) x.1 := by
  obtain ⟨os, ds, raw, ws, z, h3, within, undoing, notes, folded, templates, -, -, rfl⟩ := read_passed h
  have h1 := steps_columned hn hk _ h3.steps
  dsimp only
  rw [behind_columns h3.behind]
  refine Eq.trans ?_ h1
  exact (columnNames_of rfl n).trans (unzoned_columnNames z.2 n)

/-! ## The names that are known to be free

The end of a job adds to them (`Scope.nextJob`), and DROP VIEW IF EXISTS (`Scope.endedBy`). -/

private theorem clear_of {n : String} {s s' : Scope} (hn : s.Clear n) (h1 : s'.ended ⊆ s.ended) (h2 : s'.columnNames n = s.columnNames n) : s'.Clear n := fun h => h2.trans (hn (h1 h))

private theorem relies_ended (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).ended = s.ended := by unfold Scope.relies; split <;> rfl

private theorem inherited_ended {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Yields (fun y => y.2.ended = s.ended) (s.inherited what name source cols os) := by
  intro r h
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact relies_ended ..
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h; rfl

private theorem passOver_ended {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Yields (fun y => y.2.ended = s.ended ∧ y.2.tables = s.tables) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)

private theorem setOptions_ended {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Yields (fun y => y.2.ended = s.ended ∧ y.2.tables = s.tables) (s.setOptions place view name actions quiet) := by
  intro r h
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact ⟨(passOver_ended r h).1.trans (by unfold Scope.fades; split <;> rfl), (passOver_ended r h).2.trans (by unfold Scope.fades; split <;> rfl)⟩

private theorem alterOf_clear {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {n : String} (hn : s.Clear n) :
    Yields (fun y => y.2.Clear n) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact hn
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
    intro he
    have h1 := hn he
    have h2 : t.name = name := by simpa using List.find?_some ht
    have h3 : name ≠ n := fun e => by
      unfold Scope.columnNames at h1; rw [← e, ht] at h1; cases h1
    exact (columnNames_of rfl n).trans ((withTable_columnNames s _ n).trans ((ite_eq_right (by dsimp only; rw [h2]; exact h3)).trans h1))

private theorem createOf_clear {s : Scope} {c : RawTable} {n : String} : Yields (fun y => n ∈ y.2.ended → n ∈ s.ended ∧ y.2.columnNames n = s.columnNames n) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  have h1 : ∀ m ∈ (s.began (pathName path) options).ended, m ∈ s.ended ∧ m ≠ pathName path := by
    unfold Scope.began Scope.fades; dsimp only
    split <;> split <;> exact fun _ h => ⟨(List.mem_filter.1 h).1, by simpa using (List.mem_filter.1 h).2⟩
  have h2 := (Scope.began_scope s (pathName path) options).1
  generalize s.began (pathName path) options = s1 at h1 h2 ⊢
  have key : ∀ (cs : List Command) (y : ScopeTable × Scope) (a : Scope) (t : ScopeTable) (b : Prop) [Decidable b], (y.2.ended = s1.ended ∧ y.2.tables = s1.tables ∧ y.1.name = pathName path) → a.ended = y.2.ended →
      a.tables = y.2.tables → t.name = y.1.name → n ∈ ((cs, if b then y.2 else a.withTable t) : List Command × Scope).2.ended → n ∈ s.ended ∧
        ((cs, if b then y.2 else a.withTable t) : List Command × Scope).2.columnNames n = s.columnNames n := by
    intro cs y a t b _ ⟨e1, e2, e3⟩ e4 e5 e6
    dsimp only
    split
    · exact fun h => ⟨(h1 _ (e1 ▸ h)).1, columnNames_of (e2.trans h2) n⟩
    · intro h
      obtain ⟨a1, a2⟩ := h1 _ (e1 ▸ e4 ▸ (show n ∈ a.ended from h))
      exact ⟨a1, by rw [withTable_columnNames, ite_eq_right (by rw [e6, e3]; exact Ne.symm a2), columnNames_of (e5.trans (e2.trans h2))]⟩
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      exact key _ y _ _ _ ⟨inherited_ended y hy, (inherited_columns y hy).2.2, (inherited_columns y hy).1⟩ rfl rfl rfl
    · nofun
  · refine yields_bind fun y hy => ?_
    have hy : y.2.ended = s1.ended ∧ y.2.tables = s1.tables ∧ y.1.name = pathName path := by
      revert y
      cases src with
      | none => exact yields_ok ⟨rfl, rfl, rfl⟩
      | some source =>
        intro y hy
        dsimp only at hy
        by_cases a1 : (written1.any (· ≠ {}) || ((if (some source).isSome then written.filter fun d => !Schema.reservedName d.1 else written).any fun d => d.2.2.2.2.2.isSome)) = true
        · rw [ite_eq_left a1] at hy; cases hy
        rw [ite_eq_right a1] at hy
        by_cases a2 : (temp && (Analyzer.nameParts? source).isSome) = true
        · rw [ite_eq_left a2] at hy; cases hy
        rw [ite_eq_right a2] at hy
        exact ⟨inherited_ended y hy, (inherited_columns y hy).2.2, (inherited_columns y hy).1⟩
    refine yields_bind fun u _ => ?_
    split
    · exact yields_ok (key _ y _ _ _ hy rfl rfl rfl)
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok (key _ y _ _ _ hy rfl rfl rfl)) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (key _ y _ _ _ hy rfl rfl rfl)

private theorem functionOf_ended {s : Scope} {f : RawFunction} : LeavesAll (fun s => [s.ended]) [s.ended] (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

private theorem commands_ended {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {n : String} (hn : s.Clear n) :
    Yields (fun y => y.2.Clear n) (st.commands s place joined) := by
  intro r h
  have same : ∀ {s' : Scope}, s'.ended = s.ended → s'.columnNames n = s.columnNames n → s'.Clear n := fun h h' => clear_of hn (h ▸ List.Subset.refl _) h'
  unfold RawStmt.commands at h
  split at h
  · cases h; exact hn
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact same (relies_ended ..) (relies_columnNames ..)
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h; exact same (relies_ended ..) (relies_columnNames ..)
    · cases h
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact same (relies_ended ..) (relies_columnNames ..)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact hn
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h; exact same (relies_ended ..) (relies_columnNames ..)
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    cases h; exact hn
  · split at h
    · exact same (passOver_ended r h).1 (columnNames_of (passOver_ended r h).2 n)
    split at h
    · obtain ⟨h0, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [e]; exact hn
    · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      intro h2
      obtain ⟨a, b⟩ := createOf_clear y h1 h2
      exact b.trans (hn a)
  · have h1 := functionOf_columned (n := n) r h
    unfold Columned at h1
    rw [functionOf_nil r h] at h1
    exact same (List.mem_singleton.1 (functionOf_ended r h List.mem_cons_self)).symm h1
  · rename_i object quiet path _
    dsimp only at h
    split at h
    · exact (dropObject_clear hn h).2
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h
      intro h2
      have h3 := List.mem_filter.1 h2
      refine (without_columnNames s (pathName path) n).trans ?_
      show (if pathName path = n then none else s.columnNames n) = none
      split
      · rfl
      · exact hn h3.1
  · cases h; exact hn
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · exact same (passOver_ended r h).1 (columnNames_of (passOver_ended r h).2 n)
  · split at h
    · exact same (setOptions_ended r h).1 (columnNames_of (setOptions_ended r h).2 n)
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact alterOf_clear hn y h1
  · exact same (setOptions_ended r h).1 (columnNames_of (setOptions_ended r h).2 n)
  · split at h
    · cases h
    · exact same (passOver_ended r h).1 (columnNames_of (passOver_ended r h).2 n)
  · obtain ⟨-, h2, h3⟩ := filesOf_clear h
    exact same h3 (columnNames_of h2 n)
  · obtain ⟨-, h2, h3⟩ := modelOf_clear h
    exact same h3 (columnNames_of h2 n)
  · obtain ⟨-, h2, h3⟩ := asideOf_clear h
    exact same h3 (columnNames_of h2 n)

theorem unzoned_ended (s : Scope) : s.unzoned.ended = s.ended := by unfold Scope.unzoned; split <;> rfl

theorem inZone_ended (s : Scope) (z : ZoneSet) : (s.inZone z).ended = s.ended := by unfold Scope.inZone; exact unzoned_ended _

private theorem inZone_clear {s s' : Scope} {z : ZoneSet} {n : String} (hn : s.Clear n) (h1 : s'.ended = s.ended := by rfl) (h2 : s'.tables = s.tables := by rfl) : (s'.inZone z).Clear n :=
  clear_of hn (((inZone_ended s' z).trans h1) ▸ List.Subset.refl _) ((inZone_columnNames s' z n).trans (columnNames_of h2 n))

private theorem steps_ended {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {n : String} (hn : s.Clear n) :
    Yields (fun x => x.2.Clear n) (it.steps env s m read) := by
  intro x h
  unfold Script.Item.steps at h
  have set : ∀ {declared names q x}, s.setOf declared names q = .ok x → x.2.Clear n := by
    intro declared names q x h
    unfold Scope.setOf at h
    dsimp only at h
    split at h
    · cases h
    obtain ⟨types, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    split <;> exact hn
  dsimp only at h
  split at h
  · split at h
    · exact set h
    · cases h
  · cases h; dsimp only; split <;> exact hn
  · cases h; exact hn
  · cases h; exact hn
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact hn
  · split at h
    · cases h; exact hn
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h; cases h; exact hn
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h; cases h; exact hn
    · cases h
  · cases h; exact inZone_clear hn
  · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨cs, h2, h⟩ := bind_ok.1 h
    cases h
    exact commands_ended hn y h1
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact set h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact set h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    cases h
    unfold Scope.refilled at h1
    split at h1
    · split at h1
      · cases h1
      obtain ⟨w, h2, h1⟩ := bind_ok.1 h1
      have := commands_ended hn w h2
      split at h1
      · split at h1
        · split at h1
          · cases h1; exact this
          · cases h1
        · cases h1
      · cases h1
    · cases h1
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact hn
    · cases h

/-- A table that has not ended with an earlier job has not ended behind the statement either. -/
theorem item_ended {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {n : String} (h : it.read env s m = .ok x) (hn : s.Clear n) : x.2.Clear n := by
  obtain ⟨os, ds, raw, ws, z, h3, within, undoing, notes, folded, templates, -, -, rfl⟩ := read_passed h
  have h1 : z.2.unzoned.Clear n := clear_of (steps_ended hn (raw, z.2) h3.steps) (by rw [unzoned_ended]; exact List.Subset.refl _) (unzoned_columnNames ..)
  exact h1

/-- The table of the node, and every table of the project, stays behind the end of a job, with its columns. -/
theorem nextJob_kept {s : Scope} {n : String} (hp : (Analyzer.nameParts? n).isSome = true) (hn : s.Clear n) : s.nextJob.columnNames n = s.columnNames n ∧ s.nextJob.Clear n := by
  have h1 : s.nextJob.columnNames n = s.columnNames n := by
    unfold Scope.columnNames Scope.table? Scope.nextJob
    dsimp only
    rw [List.find?_filter]
    congr 2; funext t
    by_cases h : t.name = n
    · simp [h, hp]
    · simp [h]
  refine ⟨h1, fun h => h1.trans ?_⟩
  · unfold Scope.nextJob at h
    rcases List.mem_append.1 h with h | h
    · exact hn h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      have := (List.mem_filter.1 ht).2
      simp [hp] at this

end Flowtract.GoogleSql.Tree
