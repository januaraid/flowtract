import Flowtract.GoogleSql.Tree.Script.NodeColumns
import Flowtract.GoogleSql.Tree.Script.VariableNames
import Flowtract.Translate.ColumnsRead
import Flowtract.Translate.Added
import Flowtract.Translate.Meanwhile

/-!
# Flowtract.Translate.NamesColumns — the check of the column names holds for what Flowtract wrote
-/

namespace Flowtract.GoogleSql.Tree

variable {n : String}

private theorem lossy_out {es : List Fading} (q : Stmt) : (q.lossy es).output = q.output := by
  unfold Stmt.lossy; split <;> rfl

theorem lossy_columns {es : List Fading} {now : Option (List String)} : ∀ (c : Command), (c.lossy es).columns n now = c.columns n now
  | .create _ _ _ q => by unfold Command.lossy Command.columns; rw [lossy_out]
  | .dml .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => rfl
  | .gated _ c => lossy_columns c

theorem lossy_sets {es : List Fading} : ∀ (c : Command), (c.lossy es).valued = c.valued
  | .dml .. | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => rfl
  | .gated _ c => lossy_sets c

/-- 意味: テーブル `t` が、列の名前が `now` である `n` のこと。どちらも「なし」のこともある。 -/
def KnownAs (n : String) (t : Option Target) (now : Option (List String)) : Prop := (∀ x, t = some x → x.name = n) ∧ t.map (·.cols.map (·.name)) = now

theorem names_fresh {b : ColId} {cs : List Col} : (fresh b cs).map (·.name) = cs.map (·.name) := by
  unfold fresh
  rw [List.map_map, show (Col.name ∘ fun c : Col × Nat => Build.new (b + c.2) c.1.name c.1.type) = (·.name) ∘ (·.1) from rfl, ← List.map_map]
  congr 1
  exact List.zipIdx_map_fst ..

theorem KnownAs.leaves {t : Option Target} {now : Option (List String)} (h : KnownAs n t now) : ∀ (c : Command), KnownAs n (c.leaves n t) (c.columns n now)
  | .dml u _ => by
    unfold Command.leaves Command.columns
    split
    · rename_i e; exact ⟨fun x hx => by cases hx; exact e, rfl⟩
    · exact h
  | .create m mode _ q => by
    have e : now.isSome = t.isSome := by rw [← h.2]; exact Option.isSome_map
    unfold Command.leaves Command.columns
    rw [e]
    split
    · split
      · exact h
      · refine ⟨fun x hx => by cases hx; rfl, congrArg some ?_⟩
        exact names_fresh.trans (by rw [List.map_map]; rfl)
    · exact h
  | .empty m mode _ cs => by
    have e : now.isSome = t.isSome := by rw [← h.2]; exact Option.isSome_map
    unfold Command.leaves Command.columns
    rw [e]
    split
    · split
      · exact h
      · exact ⟨fun x hx => by cases hx; rfl, congrArg some names_fresh⟩
    · exact h
  | .drop m _ => by
    unfold Command.leaves Command.columns
    split
    · exact ⟨nofun, rfl⟩
    · exact h
  | .set .. | .assert _ | .query .. => h
  | .gated _ c => h.leaves c

theorem lossyAll_columns {now : Option (List String)} : ∀ (ess : List (List Fading)) (c : Command), (c.lossyAll ess).columns n now = c.columns n now
  | [], _ => rfl
  | es :: ess, c => (lossyAll_columns ess (c.lossy es)).trans (lossy_columns c)

theorem lossyAll_sets : ∀ (ess : List (List Fading)) (c : Command), (c.lossyAll ess).valued = c.valued
  | [], _ => rfl
  | es :: ess, c => (lossyAll_sets ess (c.lossy es)).trans (lossy_sets c)

/-- Taking rows from tables that are known as they are changes no column. -/
theorem losses_columns {now : Option (List String)} : ∀ {l : List (Target × Fading)}, (∀ x ∈ l, x.1.name = n → some (x.1.cols.map (·.name)) = now) →
    columnsAfter n now (l.map fun x => x.1.loseRows x.2) = now ∧ ∀ c ∈ l.map (fun x => x.1.loseRows x.2), n ∉ c.valued
  | [], _ => ⟨rfl, nofun⟩
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := losses_columns (l := l) fun y hy => h y (.tail _ hy)
    refine ⟨?_, fun c hc => ?_⟩
    · show columnsAfter n (if x.1.name = n then some (x.1.cols.map (·.name)) else now) _ = now
      split
      · rename_i e; rw [h x (.head _) e]; exact h1
      · exact h1
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact List.not_mem_nil
      · exact h2 c hc

/-- 意味: 分かっているテーブル `f` のどれもが、その名前のもので、`n` のものの列の名前が `now` であること。 -/
def AllKnown (n : String) (f : String → Option Target) (now : Option (List String)) : Prop := (∀ m x, f m = some x → x.name = m) ∧ (f n).map (·.cols.map (·.name)) = now

theorem goes_known {f : String → Option Target} {now : Option (List String)} (h : AllKnown n f now) {names : List String} {age : String → Schema.Expiry} :
    ∀ x ∈ names.flatMap (fun m => goes (age m) (f m)), x.1.name = n → some (x.1.cols.map (·.name)) = now := by
  intro x hx e
  obtain ⟨m, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hx)
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h2
  have : m = n := (h.1 m t h1).symm.trans e
  subst this
  rw [← h.2, h1]; rfl

theorem AllKnown.after {k : Known} {now : Option (List String)} (h : AllKnown n k.table now) (ws : List String) (c : Command) : AllKnown n (k.after ws c).table (c.columns n now) := by
  refine ⟨fun m x hx => ?_, ?_⟩
  · exact (KnownAs.leaves (now := (k.table m).map (·.cols.map (·.name))) ⟨fun y hy => h.1 m y hy, rfl⟩ c).1 x hx
  · exact (KnownAs.leaves ⟨fun y hy => h.1 n y hy, h.2⟩ c).2

/-- The rows that an expiration takes away change no column. -/
theorem planOf_columns {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ {cs : List Command} {k : Known} {now : Option (List String)}, AllKnown n k.table now →
    (∀ c ∈ cs, n ∉ c.valued) → columnsAfter n now ((planOf ws names age outs k cs).flatMap Frame.written) = columnsAfter n now cs ∧
      ∀ c ∈ (planOf ws names age outs k cs).flatMap Frame.written, n ∉ c.valued
  | [], _, _, _, _ => ⟨rfl, nofun⟩
  | c :: cs, k, now, h, hs => by
    have h' := h.after ws c
    obtain ⟨h1, h2⟩ := planOf_columns (ws := ws) (names := names) (age := age) (outs := outs) (cs := cs) h' fun c hc => hs c (.tail _ hc)
    obtain ⟨h3, h4⟩ := losses_columns (n := n) (now := c.columns n now) (l := addedAfter names age k c) (by
      unfold addedAfter
      split
      · exact nofun
      · exact goes_known h')
    unfold planOf
    rw [List.flatMap_cons]
    refine ⟨?_, fun d hd => ?_⟩
    · show columnsAfter n ((c.lossyAll _).columns n now) (_ ++ _) = columnsAfter n (c.columns n now) cs
      rw [lossyAll_columns, columnsAfter_append, h3, h1]
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · rw [lossyAll_sets]; exact hs c (.head _)
        · exact h4 d hd
      · exact h2 d hd

theorem rename_sets {w : String} (hw : copyName w ≠ n) : ∀ (c : Command), n ∉ c.valued → n ∉ (c.rename (toCopy w)).valued
  | .dml .., h | .create .., h | .empty .., h | .drop .., h | .assert _, h | .query .., h => h
  | .set ns q, h => fun hm => by
    obtain ⟨m, h1, h2⟩ := List.mem_map.1 hm
    unfold toCopy at h2
    split at h2
    · exact hw h2
    · exact h (h2 ▸ h1)
  | .gated _ c, h => rename_sets hw c h

/-- A change of a copy of another table is no change of the table. -/
theorem rename_columns {w : String} (hw : w ≠ n) (hc : copyName w ≠ n) {now : Option (List String)} : ∀ (c : Command), (c.rename (toCopy w)).columns n now = c.columns n now
  | .dml t _ => by
    show (if toCopy w t.name = n then some (t.cols.map (·.name)) else now) = if t.name = n then some (t.cols.map (·.name)) else now
    have : toCopy w t.name = n ↔ t.name = n := by
      unfold toCopy
      split
      · rename_i e; exact ⟨fun h => absurd h hc, fun h => absurd (e.symm.trans h) hw⟩
      · exact Iff.rfl
    simp only [this]
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => rfl
  | .gated _ c => rename_columns hw hc c

private theorem renamed_after {w : String} (hw : w ≠ n) (hc : copyName w ≠ n) : ∀ (cs : List Command) (now : Option (List String)), columnsAfter n now (cs.map (·.rename (toCopy w))) = columnsAfter n now cs
  | [], _ => rfl
  | c :: cs, now => by
    show columnsAfter n ((c.rename _).columns n now) _ = columnsAfter n (c.columns n now) cs
    rw [rename_columns hw hc]; exact renamed_after hw hc cs _

/-- The copies of tables that others write change no column of another table. -/
theorem onCopies_columns {ws : List String} (hw : ∀ w ∈ ws, w ≠ n ∧ copyName w ≠ n) : ∀ {cs part : List Command} {now : Option (List String)}, (∀ c ∈ part ++ cs, n ∉ c.valued) →
    columnsAfter n now (onCopies ws part cs) = columnsAfter n now (part ++ cs) ∧ ∀ c ∈ onCopies ws part cs, n ∉ c.valued
  | [], part, now, hs => by rw [List.append_nil] at hs ⊢; exact ⟨rfl, hs⟩
  | c :: cs, part, now, hs => by
    have e : part ++ c :: cs = (part ++ [c]) ++ cs := by simp
    unfold onCopies
    split
    · rw [e] at hs ⊢; exact onCopies_columns hw hs
    · have hs' := e ▸ hs
      split
      · rename_i t ht
        obtain ⟨-, h1⟩ := Option.filter_eq_some_iff.1 ht
        obtain ⟨h1, h2⟩ := hw t.name (List.contains_iff_mem.1 h1)
        obtain ⟨h3, h4⟩ := onCopies_columns hw (part := []) (cs := cs) (now := columnsAfter n now (part ++ [c])) fun d hd => hs' d (List.mem_append_right _ hd)
        refine ⟨?_, fun d hd => ?_⟩
        · show columnsAfter n (if copyName t.name = n then _ else now) _ = _
          rw [ite_eq_right h2, columnsAfter_append, renamed_after h1 h2, h3, e, columnsAfter_append n now (part ++ [c]) cs]; rfl
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact List.not_mem_nil
          rcases List.mem_append.1 hd with hd | hd
          · obtain ⟨d', hm, rfl⟩ := List.mem_map.1 hd
            exact rename_sets h2 d' (hs' d' (List.mem_append_left _ hm))
          · exact h4 d hd
      · obtain ⟨h3, h4⟩ := onCopies_columns hw (part := []) (cs := cs) (now := columnsAfter n now (part ++ [c])) fun d hd => hs' d (List.mem_append_right _ hd)
        rw [show part ++ c :: onCopies ws [] cs = (part ++ [c]) ++ onCopies ws [] cs by simp, e]
        refine ⟨?_, fun d hd => ?_⟩
        · rw [columnsAfter_append, h3, columnsAfter_append n now (part ++ [c]) cs]; rfl
        · rcases List.mem_append.1 hd with hd | hd
          · exact hs' d (List.mem_append_left _ hd)
          · exact h4 d hd

theorem firstChecks_idle {s : Scope} {changed : List String} {read : List (String × TableKey)} : ∀ c ∈ s.firstChecks changed read, c.idle = true := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  case inr =>
    obtain ⟨x, -, h⟩ := List.mem_filterMap.1 hc
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact checkOf_idle h
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, -, h⟩ := List.mem_filterMap.1 h
  split at h
  · exact keyCheck_idle h
  · cases h

theorem lastChecks_idle {s : Scope} {late : List (String × TableKey)} : ∀ c ∈ s.lastChecks late, c.idle = true := by
  intro c hc
  obtain ⟨x, -, h⟩ := List.mem_filterMap.1 hc
  split at h
  · cases h
  · obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact keyCheck_idle h

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Scope Command NoSaved Node columnsAfter columnsAfter_append idle_after KnownAs copyName AllKnown)

/-- **What Flowtract adds to a script changes no column of its table.** -/
theorem commands_columns {w : Script} {t : Desk} {s : Scope} {cs : List Command} {now : Option (List String)} (hf : ∀ c ∈ w.first, c.idle = true)
    (hw : w.copiesApart t (w.all s cs) = true) (ht : KnownAs w.before.target w.there now) (hs : ∀ c ∈ cs, w.before.target ∉ c.valued) :
    columnsAfter w.before.target now (w.commands t s cs) = columnsAfter w.before.target now cs ∧ ∀ c ∈ w.commands t s cs, w.before.target ∉ c.valued := by
  have hl := GoogleSql.Tree.lastChecks_idle (s := s) (late := w.late)
  have h1 : ∀ c ∈ [] ++ w.all s cs, w.before.target ∉ c.valued := by
    intro c hc
    rw [List.nil_append] at hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [GoogleSql.Tree.idle_sets (hf c hc)]; exact List.not_mem_nil
    rcases List.mem_append.1 hc with hc | hc
    · exact hs c hc
    · rw [GoogleSql.Tree.idle_sets (hl c hc)]; exact List.not_mem_nil
  have hall : columnsAfter w.before.target now (w.all s cs) = columnsAfter w.before.target now cs := by
    unfold Script.all
    rw [columnsAfter_append, idle_after hf, columnsAfter_append, idle_after hl]
  unfold Script.commands
  generalize w.all s cs = al at hw h1 hall
  obtain ⟨⟨a1, a2⟩, -⟩ := copiesApart_iff.1 hw
  have apart : ∀ x ∈ w.loose t al, x ≠ w.before.target ∧ copyName x ≠ w.before.target := fun x hx =>
    ⟨fun e => a2 (e ▸ hx), fun e => by simpa [e] using List.all_eq_true.1 (a1 _ (.head _)).2 x hx⟩
  obtain ⟨h2, h3⟩ := GoogleSql.Tree.onCopies_columns apart (now := now) h1
  have known : AllKnown w.before.target (w.table t al) now := by
    refine ⟨fun n x hx => ?_, ?_⟩
    · unfold Script.table at hx
      split at hx
      · rename_i e; exact (ht.1 x hx).trans e.symm
      · split at hx
        · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
        · cases hx
    · unfold Script.table; rw [ite_eq_left rfl]; exact ht.2
  obtain ⟨h4, h5⟩ := GoogleSql.Tree.planOf_columns (ws := GoogleSql.Tree.aside (w.loose t al)) (names := w.names t al) (age := w.age t) (outs := expiringCopies (w.loose t al) t.tables)
    (k := .first (w.table t al) (w.start.has.lookup ·)) known h3
  obtain ⟨h6, h7⟩ := GoogleSql.Tree.losses_columns (n := w.before.target) (l := GoogleSql.Tree.addedFirst (w.names t al) (w.age t) (w.table t al)) (GoogleSql.Tree.goes_known known)
  refine ⟨?_, fun c hc => ?_⟩
  · show columnsAfter _ _ (_ ++ _) = _
    rw [columnsAfter_append]
    exact (congrArg (columnsAfter _ · _) h6).trans (h4.trans (h2.trans hall))
  · rcases List.mem_append.1 hc with hc | hc
    · exact h7 c hc
    · exact h5 c hc

theorem Items.sets {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : s.Held → s'.Held ∧ GoogleSql.Tree.SetsVariables cs := by
  induction h with
  | nil => exact fun hs => ⟨hs, nofun⟩
  | cons _ _ h3 _ ih =>
    intro hs
    obtain ⟨h4, h5⟩ := GoogleSql.Tree.item_sets (Desk.reads_ok h3) hs
    obtain ⟨h6, h7⟩ := ih h4
    exact ⟨h6, fun c hc => (List.mem_append.1 hc).elim (h5 c) (h7 c)⟩

theorem Jobs.sets {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : s.Held → GoogleSql.Tree.SetsVariables cs := by
  induction h with
  | nil => exact fun _ => nofun
  | cons _ _ _ h4 _ ih => exact fun hs c hc => (List.mem_append.1 hc).elim ((h4.sets hs).2 c) (ih nofun c)

/-- 意味: スクリプト `w` の始まりに知られていることが、対象のテーブルについて食い違わないこと。
* `parts` — 対象の名前は `project.dataset.table` の形で、ROLLBACK のために行を控えるテーブルの名前でも、変数の値を持つテーブルの名前でもない
* `vars` — 前のジョブから残る変数は無い
* `ended` — 前のジョブとともに終わったテーブルは無い
* `known` — 期限で消える行を書き加えるときの対象の列は、最初の文の前に見えるものである
* `there` — 対象が在ると分かっているのは、その列が見えるときである
* `first` — 最初の文の前に加えるものは、確認だけである -/
structure Script.Begins (w : Script) : Prop where
  parts : (GoogleSql.Analyzer.nameParts? w.before.target).isSome = true ∧ NoSaved w.before.target ∧ GoogleSql.Tree.ofVariable w.before.target = false
  vars : w.before.vars = []
  ended : w.before.ended = []
  known : KnownAs w.before.target w.there (w.before.columnNames w.before.target)
  there : w.start.has.lookup w.before.target = some true ↔ (w.before.columnNames w.before.target).isSome = true
  first : ∀ c ∈ w.first, c.idle = true

/-- **The names of the columns that are known of the table are those of its last version.**

題名: ノードのテーブルの最後の版の列の名前が、最後の文の後に見えるテーブルの列の名前であるという検査は、スクリプトが始まりの条件を満たせば、必ず通る

変数:
* `w` — スクリプト
* `t` — 読み取りに渡すもの
* `cs` — 読んだ文の並び
* `s` — 最後の文の後に見えるもの
* `x` — 作ったノードと、文ごとの、式を計算するノードの名前 -/
theorem namesColumns_holds {w : Script} {t t' : Desk} {cs : List Command} {s : Scope} {x : List Node × List String} (hb : w.Begins) (hj : Jobs t 0 w.before w.texts cs s)
    (hw : w.copiesApart t' (w.all s cs) = true) (hx : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands t' s cs) = .ok x) : w.namesColumns x.1 s = true := by
  have hs : ∀ c ∈ cs, w.before.target ∉ c.valued := fun c hc hn => by
    have := hj.sets (fun v hv => by rw [hb.vars] at hv; cases hv) c hc _ hn
    rw [hb.parts.2.2] at this; cases this
  unfold Script.namesColumns
  cases ht : s.table? w.before.target with
  | none => rfl
  | some u =>
    have h1 := hj.columns hb.parts.2.1 hb.parts.1 (fun he => by rw [hb.ended] at he; cases he)
    have h2 : s.columnNames w.before.target = some (u.cols.map (·.1)) := by unfold Scope.columnNames; rw [ht]; rfl
    obtain ⟨h3, h4⟩ := commands_columns (t := t') (s := s) hb.first hw hb.known hs
    refine List.all_eq_true.2 fun y hy => ?_
    by_cases e : y.name = w.final
    · have := GoogleSql.Tree.nodes_columns hx h4 hb.there (h3.trans (h1.symm.trans h2)) y hy e
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact .inr this
    · simp [e]

private theorem lookup_mapped {n : String} {b : Bool} : ∀ {ts : List GoogleSql.Tree.ScopeTable}, (ts.map fun t => (t.name, b)).lookup n = if (ts.find? (·.name == n)).isSome then some b else none
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases e : t.name = n
    · subst e; simp
    · rw [show (n == t.name) = false from beq_eq_false_iff_ne.2 (Ne.symm e), show (t.name == n) = false from beq_eq_false_iff_ne.2 e]
      exact lookup_mapped

/-- 題名: ノードの送るどのスクリプトの始まりも、ノードの名前が 3 つの部分からなり、Flowtract の使う名前でも、前後の文が書くほかのテーブルの名前でもなければ、対象のテーブルについて食い違わない

変数:
* `n` — ノード
* `moved` — 更新した後の内容を読むノードの名前
* `tables` — 宣言された依存先
* `own` — 作成の後の、ノードのテーブル
* `texts`、`created` — ジョブの文字列の並びと、作成のもの -/
theorem begins_of {n : RawNode} {moved : List String} {tables : List Schema.Table} (hp : (GoogleSql.Analyzer.nameParts? n.name).isSome = true) (hk : NoSaved n.name) (hv : GoogleSql.Tree.ofVariable n.name = false)
    (hb : n.name ∉ n.beside) (own : GoogleSql.Tree.ScopeTable) (texts created : List String) :
    (tableScript n (startOf n moved tables) texts).Begins ∧ (createScript n (startOf n moved tables) texts).Begins ∧ (updateScript n (startOf n moved tables) own texts).Begins ∧
      (refreshScript n (startOf n moved tables) own created texts).Begins := by
  have hb : ∀ x ∈ besideTables n tables, x.name ≠ n.name := fun x hx e => hb (e ▸ (besideTables_form hx).1)
  have none_there : (besideTables n tables).find? (fun t : GoogleSql.Tree.ScopeTable => t.name == n.name) = none := List.find?_eq_none.2 fun x hx => by simpa using hb x hx
  have h1 : (Scope.start n.name none (startOf n moved tables).there).columnNames n.name = none := by
    show Option.map (fun t : GoogleSql.Tree.ScopeTable => t.cols.map (·.1)) (([] ++ besideTables n tables).find? (fun t : GoogleSql.Tree.ScopeTable => t.name == n.name)) = none
    rw [List.nil_append, none_there]; rfl
  have h2 : (startOf n moved tables).names.has.lookup n.name = none := by
    show ((besideTables n tables).map (fun t : GoogleSql.Tree.ScopeTable => (t.name, true)) ++ []).lookup n.name = none
    rw [List.append_nil, lookup_mapped, none_there]; rfl
  have first : ∀ o, ∀ c ∈ (startOf n moved tables).first n o, c.idle = true := fun _ => GoogleSql.Tree.firstChecks_idle
  have h3 : (Scope.start n.name (some own) (startOf n moved tables).there).columnNames n.name = some (own.cols.map (·.1)) := by
    show Option.map (fun t : GoogleSql.Tree.ScopeTable => t.cols.map (·.1)) ((({ own with name := n.name, made := false } : GoogleSql.Tree.ScopeTable) :: besideTables n tables).find? (fun t : GoogleSql.Tree.ScopeTable => t.name == n.name)) = _
    rw [List.find?_cons, show (n.name == n.name) = true from beq_self_eq_true _]; rfl
  refine ⟨⟨⟨hp, hk, hv⟩, rfl, rfl, ⟨nofun, h1.symm⟩, ?_, first _⟩, ⟨⟨hp, hk, hv⟩, rfl, rfl, ⟨nofun, h1.symm⟩, ?_, first _⟩, ⟨⟨hp, hk, hv⟩, rfl, rfl, ⟨fun x hx => by cases hx; rfl, ?_⟩, ?_, first _⟩,
    ⟨⟨hp, hk, hv⟩, rfl, rfl, ⟨nofun, h1.symm⟩, ?_, first _⟩⟩
  · show (startOf n moved tables).names.has.lookup n.name = some true ↔ ((Scope.start n.name none (startOf n moved tables).there).columnNames n.name).isSome = true
    rw [h1, h2]; exact ⟨nofun, nofun⟩
  · show ((n.name, false) :: (startOf n moved tables).names.has).lookup n.name = some true ↔ ((Scope.start n.name none (startOf n moved tables).there).columnNames n.name).isSome = true
    rw [h1, List.lookup_cons, beq_self_eq_true]; exact ⟨nofun, nofun⟩
  · refine Eq.trans ?_ h3.symm
    refine congrArg some ?_
    exact GoogleSql.Tree.names_fresh.trans (by rw [List.map_map]; rfl)
  · show (((Scope.start n.name (some own) (startOf n moved tables).there).names n.name).has ++ (startOf n moved tables).names.has).lookup n.name = some true ↔
      ((Scope.start n.name (some own) (startOf n moved tables).there).columnNames n.name).isSome = true
    have : ((Scope.start n.name (some own) (startOf n moved tables).there).names n.name).has = [(n.name, true)] := by
      unfold Scope.names
      cases e : (Scope.start n.name (some own) (startOf n moved tables).there).table? (Scope.start n.name (some own) (startOf n moved tables).there).target with
      | some => rfl
      | none =>
        have := h3
        unfold Scope.columnNames at this
        rw [show (Scope.start n.name (some own) (startOf n moved tables).there).table? n.name = none from e] at this
        cases this
    rw [h3, this, List.singleton_append, List.lookup_cons, beq_self_eq_true]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · show (startOf n moved tables).names.has.lookup n.name = some true ↔ ((Scope.start n.name none (startOf n moved tables).there).columnNames n.name).isSome = true
    rw [h1, h2]; exact ⟨nofun, nofun⟩

/-- **The check of the names of the columns never fails.**

題名: Flowtract の書くどのスクリプトでも、ノードのテーブルの最後の版の列の名前は、最後の文の後に見えるテーブルの列の名前と、順序まで同じである

変換は、2 つの名前が違えば、Flowtract 自身の失敗（終了コード 5）として止まる（`Script.namesColumns`）。この定理は、その失敗が、利用者のどんな SQL でも起きないことを述べる。
作成、テーブルの作り直し、更新、全件更新のどのスクリプトでも、期限で消える行、写し、キーの確認の文が加わっても、同じである。写しの名前をほかが使っていないこと（`Script.copiesApart`）は、変換が先に確かめ、そうでなければ断る。

述べていないこと: ノードと、前後の文が書くほかのテーブルの名前についての 4 つの条件が、読んだ成果物でいつも成り立つこと。成果物の読み取りは、ノードの名前を、前後の文が書くテーブルから除く。

変数:
* `n` — ノード
* `moved` — 更新した後の内容を読むノードの名前
* `tables` — 宣言された依存先
* `own` — 作成の後の、ノードのテーブル
* `texts`、`created` — ジョブの文字列の並びと、作成のもの
* `w` — スクリプト
* `t`、`t'` — 読み取りに渡すもの
* `cs` — 読んだ文の並び
* `s` — 最後の文の後に見えるもの
* `x` — 作ったノードと、文ごとの、式を計算するノードの名前 -/
theorem script_names_columns {n : RawNode} {moved : List String} {tables : List Schema.Table} {own : GoogleSql.Tree.ScopeTable} {texts created : List String} {w : Script}
    (hw : w = tableScript n (startOf n moved tables) texts ∨ w = createScript n (startOf n moved tables) texts ∨ w = updateScript n (startOf n moved tables) own texts ∨
      w = refreshScript n (startOf n moved tables) own created texts)
    (hp : (GoogleSql.Analyzer.nameParts? n.name).isSome = true) (hk : NoSaved n.name) (hv : GoogleSql.Tree.ofVariable n.name = false) (hb : n.name ∉ n.beside)
    {t t' : Desk} {cs : List Command} {s : Scope} {x : List Node × List String} (hj : Jobs t 0 w.before w.texts cs s)
    (ha : w.copiesApart t' (w.all s cs) = true) (hx : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands t' s cs) = .ok x) : w.namesColumns x.1 s = true := by
  obtain ⟨h1, h2, h3, h4⟩ := begins_of (moved := moved) (tables := tables) hp hk hv hb own texts created
  exact namesColumns_holds (by rcases hw with rfl | rfl | rfl | rfl <;> assumption) hj ha hx

end Flowtract.Translate
