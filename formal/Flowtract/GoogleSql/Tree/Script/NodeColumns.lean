import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.GoogleSql.Tree.Script.Steps
import Flowtract.GoogleSql.Tree.Script.Rights

/-!
# Flowtract.GoogleSql.Tree.Script.NodeColumns — the nodes of a script give a table the names of the columns that its statements make

`Command.columns` says what a statement makes of a table. `nodes_columns`: the node that holds the last version of the table of a script (`Script.nodes`) has output columns of exactly these names, in this
order. So a statement that a tool writes with the names known of the table finds each of them in the version it reads.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文が値を入れるスクリプトの変数の、テーブルの名前。変数に値を入れない文では空。 -/
def Command.sets : Command → List String
  | .set ns _ => ns
  | .gated _ c => c.sets
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query .. => []

theorem idle_sets : ∀ {c : Command}, c.idle = true → c.sets = []
  | .assert _, _ | .query .., _ => rfl
  | .gated _ c, h => idle_sets (c := c) h

/-- 意味: ノードの出力の列の名前。 -/
abbrev Node.outNames (x : Node) : List String := x.stmt.output.map (·.1)

private theorem fresh_names {b : ColId} {cs : List Col} : (fresh b cs).map (·.name) = cs.map (·.name) := by
  unfold fresh
  rw [List.map_map, show (Col.name ∘ fun c : Col × Nat => Build.new (b + c.2) c.1.name c.1.type) = (·.name) ∘ (·.1) from rfl, ← List.map_map]
  congr 1
  exact List.zipIdx_map_fst ..

private theorem stmtOf_names {cs : List Col} {s : Scan} : (stmtOf cs s).output.map (·.1) = cs.map (·.name) := by simp [stmtOf]

/-- The node with the name of the new version of the table has the columns of the table. -/
private theorem dml_names {next : String} {t : Target} {d : Dml} : ∃ x ∈ d.nodes next t, x.name = next ∧ x.outNames = t.cols.map (·.name) := by
  cases d with
  | insert src => exact ⟨_, List.mem_cons_self, rfl, stmtOf_names⟩
  | update c sets =>
    refine ⟨_, List.mem_cons_self, rfl, ?_⟩
    show ((t.cols.zip (fresh _ t.cols)).map fun c => (c.1.name, c.2)).map (·.1) = _
    rw [List.map_map, show ((·.1) ∘ fun c : Col × Col => (c.1.name, c.2)) = (·.name) ∘ (·.1) from rfl, ← List.map_map, List.map_fst_zip (by rw [fresh_length]; exact Nat.le_refl _)]
  | delete c => exact ⟨_, List.mem_cons_self, rfl, stmtOf_names⟩
  | truncate => exact ⟨_, List.mem_cons_self, rfl, stmtOf_names⟩
  | merge s on cs => exact ⟨_, .tail _ (.tail _ (.head _)), rfl, stmtOf_names⟩

/-- A statement that writes the table, and that makes it where it is known not to be there, has a node with the name of the new version and the columns it makes. -/
private theorem written_names {target : String} {σ version : String → String} {h : String} {now : Option (List String)} : ∀ {c : Command}, target ∈ c.writes → target ∉ c.sets →
    (∀ n p, c.creates = some (n, .keep, p) → now = none) → ((c.rename σ).sound = true) →
    ∃ x ∈ ((c.rename σ).nodes (c.writes.map version) h).1, x.name = version target ∧ c.columns target now = some x.outNames := by
  intro c
  induction c with
  | dml t d =>
    intro hw _ _ _
    cases List.mem_singleton.1 hw
    obtain ⟨x, h1, h2, h3⟩ := dml_names (next := version t.name) (t := t.rename σ) (d := d.rename σ)
    exact ⟨x, h1, h2, by unfold Command.columns; rw [ite_eq_left rfl, h3]; rfl⟩
  | create n m p q =>
    intro hw _ hk _
    cases List.mem_singleton.1 hw
    refine ⟨_, List.mem_cons_self, rfl, ?_⟩
    unfold Command.columns
    rw [ite_eq_left rfl, ite_eq_right]; · rfl
    intro hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rw [hk target p (by rw [← hm.1]; rfl)] at hm
    cases hm.2
  | empty n m p cs =>
    intro hw _ hk _
    cases List.mem_singleton.1 hw
    refine ⟨_, List.mem_cons_self, rfl, ?_⟩
    unfold Command.columns
    rw [ite_eq_left rfl, ite_eq_right]; · exact congrArg some stmtOf_names.symm
    intro hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rw [hk target p (by rw [← hm.1]; rfl)] at hm
    cases hm.2
  | drop => exact fun hw => nomatch hw
  | set ns q => exact fun hw hs => absurd hw hs
  | assert => exact fun hw => nomatch hw
  | query => exact fun hw => nomatch hw
  | gated f c ih =>
    intro hw hs _ hsound
    have hsound : (c.rename σ).sound = true ∧ (c.rename σ).kept.isSome = true := Bool.and_eq_true_iff.1 hsound
    obtain ⟨x, h1, h2, h3⟩ := ih hw hs (fun n p hc => by
      cases c with
      | create | empty => cases hsound.2
      | _ => cases hc) hsound.1
    exact ⟨_, List.mem_map_of_mem h1, h2, h3⟩

/-- A statement that does not write the table, and does not drop it, leaves its columns. -/
private theorem unwritten_columns {target : String} {σ : String → String} {now : Option (List String)} : ∀ {c : Command}, target ∉ c.writes → (c.rename σ).sound = true →
    (∀ m b, c ≠ .drop m b) → c.columns target now = now := by
  intro c
  induction c with
  | dml t d => exact fun hw _ _ => ite_eq_right fun h => hw (List.mem_singleton.2 h.symm)
  | create n => exact fun hw _ _ => ite_eq_right fun h => hw (List.mem_singleton.2 h.symm)
  | empty n => exact fun hw _ _ => ite_eq_right fun h => hw (List.mem_singleton.2 h.symm)
  | drop m b => exact fun _ _ h => absurd rfl (h m b)
  | set | assert | query => exact fun _ _ _ => rfl
  | gated f c ih =>
    intro hw hsound _
    have hsound : (c.rename σ).sound = true ∧ (c.rename σ).kept.isSome = true := Bool.and_eq_true_iff.1 hsound
    refine ih hw hsound.1 fun m b hc => ?_
    subst hc
    cases hsound.2

/-- 意味: 途中までのノードの並び `acc` と、翻訳が知っていること `s` が、テーブル `target` の列の名前 `now` と合うこと。いまの版を作るノードが並びにあれば、その出力の列の名前は `now` で、
テーブルが在ると分かっているのは、`now` があるときである。 -/
structure Tracks (target : String) (acc : List Node) (s : Names) (now : Option (List String)) : Prop where
  names : ∀ l v, now = some l → s.cur.lookup target = some v → ∀ y ∈ acc, y.name = v → y.outNames = l
  used : (∀ v, s.cur.lookup target = some v → v ∈ s.used) ∧ ∀ y ∈ acc, y.name ∈ s.used
  there : s.has.lookup target = some true ↔ now.isSome = true

private theorem lookup_versions {n : String} {version : String → String} : ∀ {ws : List String} {l : List (String × String)}, n ∈ ws → ((ws.zip (ws.map version)) ++ l).lookup n = some (version n)
  | w :: ws, l, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append, List.lookup_cons]
    by_cases e : n = w
    · subst e; simp
    · rw [show (n == w) = false from beq_eq_false_iff_ne.2 e]
      exact lookup_versions ((List.mem_cons.1 h).resolve_left e)

private theorem lookup_others {β : Type} {n : String} {f : String → β} : ∀ {ws : List String} {l : List (String × β)}, n ∉ ws → ((ws.map fun w => (w, f w)) ++ l).lookup n = l.lookup n
  | [], _, _ => rfl
  | w :: ws, l, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    rw [show (n == w) = false from beq_eq_false_iff_ne.2 fun e => h (e ▸ List.mem_cons_self)]
    exact lookup_others fun h' => h (List.mem_cons_of_mem _ h')

private theorem lookup_there {n : String} : ∀ {ws : List String} {l : List (String × Bool)}, n ∈ ws → ((ws.map fun w => (w, true)) ++ l).lookup n = some true
  | w :: ws, l, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases e : n = w
    · subst e; simp
    · rw [show (n == w) = false from beq_eq_false_iff_ne.2 e]
      exact lookup_there ((List.mem_cons.1 h).resolve_left e)

private theorem zip_versions {version : String → String} : ∀ (ws : List String), ws.zip (ws.map version) = ws.map fun w => (w, version w)
  | [] => rfl
  | w :: ws => by rw [List.map_cons, List.zip_cons_cons, zip_versions ws, List.map_cons]

private theorem one_node : ∀ {l : List Node} {x y : Node}, (l.map (·.name)).Nodup → x ∈ l → y ∈ l → x.name = y.name → x = y
  | a :: l, x, y, h, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with e1 | h1 <;> rcases List.mem_cons.1 hy with e2 | h2
    · exact e1.trans e2.symm
    · exact absurd (e1 ▸ e ▸ List.mem_map_of_mem h2) h.1
    · exact absurd (e2 ▸ e ▸ List.mem_map_of_mem h1) h.1
    · exact one_node h.2 h1 h2 e

theorem Tracks.write {may : List String} {target h : String} {s : Names} {version : String → String} {c : Command} {acc : List Node} {now : Option (List String)} {x : List Node × String × Names}
    (hx : c.write may s version h = .ok x) (ht : Tracks target acc s now) (hs : target ∉ c.sets) (hd : ∀ m b, c ≠ .drop m b)
    (hk : ∀ p, c.creates = some (target, .keep, p) → now = none) : Tracks target (acc ++ x.1) x.2.2 (c.columns target now) := by
  unfold Command.write at hx
  dsimp only at hx
  split at hx
  · obtain ⟨_, hx, -⟩ := bind_ok.1 hx; cases hx
  split at hx
  · obtain ⟨_, hx, -⟩ := bind_ok.1 hx; cases hx
  split at hx
  · obtain ⟨_, hx, -⟩ := bind_ok.1 hx; cases hx
  rename_i hsound
  split at hx
  · obtain ⟨_, hx, -⟩ := bind_ok.1 hx; cases hx
  split at hx
  · obtain ⟨_, hx, -⟩ := bind_ok.1 hx; cases hx
  rename_i hnew
  cases hx
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hsound hnew
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnew
  have unused : ∀ v ∈ (((c.rename s.now).nodes (c.writes.map version) h).1.map (·.name)), v ∉ s.used := fun v hv h => by
    have := h4 v hv
    rw [List.contains_iff_mem.2 h] at this; cases this
  by_cases hw : target ∈ c.writes
  · have e : (s.after c (c.writes.map version) (((c.rename s.now).nodes (c.writes.map version) h).1.map (·.name))).cur.lookup target = some (version target) := lookup_versions hw
    have hv := h5 _ (List.mem_map_of_mem hw)
    obtain ⟨z, z1, z2, z3⟩ := written_names (version := version) (h := h) (now := now) hw hs (fun n p hc => hk p (by
      have : n = target := by
        cases c with
        | create | empty => cases hc; exact (List.mem_singleton.1 hw).symm
        | _ => cases hc
      rw [← this]; exact hc)) hsound
    refine ⟨fun l v hl hcur y hy hyv => ?_, ⟨fun v hcur => ?_, fun y hy => ?_⟩, ?_⟩
    · cases e.symm.trans hcur
      rcases List.mem_append.1 hy with hy | hy
      · exact absurd (hyv ▸ ht.used.2 y hy) (unused _ hv)
      · rw [one_node h1 hy z1 (hyv.trans z2.symm)]
        exact Option.some.inj (z3.symm.trans hl)
    · cases e.symm.trans hcur
      exact List.mem_append_left _ hv
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_right _ (ht.used.2 y hy)
      · exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · rw [z3]; exact ⟨fun _ => rfl, fun _ => lookup_there hw⟩
  · have e : (s.after c (c.writes.map version) (((c.rename s.now).nodes (c.writes.map version) h).1.map (·.name))).cur.lookup target = s.cur.lookup target := by
      show ((c.writes.zip (c.writes.map version)) ++ s.cur).lookup target = _
      rw [zip_versions]; exact lookup_others hw
    rw [unwritten_columns hw hsound hd]
    refine ⟨fun l v hl hcur y hy hyv => ?_, ⟨fun v hcur => ?_, fun y hy => ?_⟩, ?_⟩
    · rw [e] at hcur
      rcases List.mem_append.1 hy with hy | hy
      · exact ht.names l v hl hcur y hy hyv
      · exact absurd (hyv ▸ ht.used.1 v hcur) (unused _ (List.mem_map_of_mem hy))
    · rw [e] at hcur; exact List.mem_append_right _ (ht.used.1 v hcur)
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_right _ (ht.used.2 y hy)
      · exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · show ((c.writes.map (·, true)) ++ s.has).lookup target = some true ↔ _
      rw [lookup_others hw]; exact ht.there

theorem Tracks.step {may : List String} {target h : String} {s : Names} {version : String → String} {c : Command} {acc : List Node} {now : Option (List String)} {x : List Node × String × Names}
    (hx : c.step may s version h = .ok x) (ht : Tracks target acc s now) (hs : target ∉ c.sets) : Tracks target (acc ++ x.1) x.2.2 (c.columns target now) := by
  have made : ∀ {n m p}, c.creates = some (n, m, p) → (∀ m b, c ≠ .drop m b) →
      (if m = .replace || s.there n p == some false then c.write may s version h
      else if m = .keep && s.there n p == some true then .ok ([], h, s)
      else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist") = .ok x → Tracks target (acc ++ x.1) x.2.2 (c.columns target now) := by
    intro n m p hc hd hx
    split at hx
    · rename_i h1
      refine ht.write hx hs hd fun p' hp => ?_
      cases hc.symm.trans hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have h1 := h1.resolve_left nofun
      cases e : now with
      | none => rfl
      | some =>
        have := ht.there.2 (by rw [e]; rfl)
        unfold Names.there at h1
        rw [this] at h1; cases h1
    split at hx
    · rename_i h1
      cases hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rw [List.append_nil]
      have : c.columns target now = now := by
        have key : n = target → now.isSome = true := by
          rintro rfl
          have h1 := h1.2
          unfold Names.there at h1
          split at h1
          · rename_i b hb; cases h1; exact ht.there.1 hb
          · split at h1 <;> cases h1
        obtain ⟨rfl, -⟩ := h1
        cases c with
        | create n' _ _ _ | empty n' _ _ _ =>
          cases hc
          unfold Command.columns
          split
          · rename_i e; rw [key e]; rfl
          · rfl
        | _ => cases hc
      rw [this]; exact ht
    · cases hx
  cases c with
  | drop n quiet =>
    unfold Command.step at hx
    dsimp only at hx
    split at hx
    · cases hx
    split at hx
    · cases hx
      rw [List.append_nil]
      by_cases e : n = target
      · subst e
        have e' : (Command.drop n quiet).columns n now = none := ite_eq_left rfl
        rw [e']
        refine ⟨nofun, ht.used, ?_⟩
        show ((n, false) :: s.has).lookup n = some true ↔ _
        simp
      · rw [show (Command.drop n quiet).columns target now = now from ite_eq_right e]
        refine ⟨ht.names, ht.used, ?_⟩
        show ((n, false) :: s.has).lookup target = some true ↔ _
        rw [List.lookup_cons, show (target == n) = false from beq_eq_false_iff_ne.2 (Ne.symm e)]
        exact ht.there
    · cases hx
  | create | empty => exact made rfl nofun hx
  | dml | set | assert | query | gated => exact ht.write hx hs nofun nofun

theorem Tracks.steps {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s : Names} {acc : List Node} {now : Option (List String)}
    {x : List Node × List String × Names}, Script.steps may others target final i s cs = .ok x → Tracks target acc s now → (∀ c ∈ cs, target ∉ c.sets) →
    Tracks target (acc ++ x.1) x.2.2 (columnsAfter target now cs)
  | [], _, _, _, _, _, h, ht, _ => by cases h; rw [List.append_nil]; exact ht
  | c :: cs, i, s, acc, now, x, h, ht, hs => by
    unfold Script.steps at h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨z, h2, h⟩ := bind_ok.1 h
    cases h
    have := Tracks.steps h2 (ht.step h1 (hs c List.mem_cons_self)) fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rw [List.append_assoc] at this
    exact this

/-- **The last version of the table of a script has the columns that its statements make.**

題名: スクリプトのテーブルの最後の版を作るノードの列の名前は、文の並びがそのテーブルに作る列の名前であり、順序も同じである

変数:
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target` — 対象のテーブル
* `final` — その最後の版の名前
* `cs` — 文の並び
* `now` — 最初の文の前の、対象の列の名前。テーブルが無いか、在るか分からなければ「なし」
* `x` — 作ったノードと、文ごとの、式を計算するノードの名前
* `l` — 文の並びの後の、対象の列の名前
* `y` — ノード -/
theorem nodes_columns {helpers : List String} {start : Names} {target final : String} {cs : List Command} {now : Option (List String)} {x : List Node × List String}
    (h : Script.nodes helpers start target final cs = .ok x) (hs : ∀ c ∈ cs, target ∉ c.sets) (ht : start.has.lookup target = some true ↔ now.isSome = true) {l : List String}
    (hl : columnsAfter target now cs = some l) : ∀ y ∈ x.1, y.name = final → y.outNames = l := by
  unfold Script.nodes at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i h0
  obtain ⟨z, h1, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i h2
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  cases h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h0
  have := Tracks.steps (acc := []) h1 ⟨nofun, ⟨fun v hv => (h0.1.1.2 _ (mem_of_lookup hv)).1, nofun⟩, ht⟩ hs
  exact this.names l final hl (Decidable.not_not.1 h2)

end Flowtract.GoogleSql.Tree
