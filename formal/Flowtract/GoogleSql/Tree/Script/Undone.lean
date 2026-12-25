import Flowtract.GoogleSql.Tree.Script.VariablesScript
import Flowtract.GoogleSql.Tree.Script.Number

/-!
# Flowtract.GoogleSql.Tree.Script.Undone — what ROLLBACK puts back

At the BEGIN of a transaction that ends with ROLLBACK, every table that a statement between them changes is copied to a table of Flowtract (`Saved.save`); at the ROLLBACK
the copy is written back (`Saved.back`). The analyzer has no part in these two: they are made from what is known of the table. `rolled_back` says what this gives: behind the
ROLLBACK, every one of these tables has the rows it had at the BEGIN, and what no statement between them writes is as before. That this is what ROLLBACK does is the
meaning the documents give it: "all changes made since BEGIN are discarded".
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each)

/-- 意味: テーブル `t` のすべての行を、テーブル `n` の内容にする文。 -/
def Target.copy (t : Target) (n : String) (temp : Bool) : Command := .create n .replace temp t.all

/-- 意味: `ROLLBACK` で元に戻すテーブル 1 つ。`target` は、そのテーブルと列。`temp` は、スクリプトの間だけのテーブルかどうか。`kept` は、始まりの時の行を控えるテーブルの名前。 -/
structure Saved where
  target : Target
  temp : Bool
  kept : String

/-- 意味: テーブルの行を控える文。 -/
def Saved.save (s : Saved) : Command := s.target.copy s.kept true

/-- 意味: 行を控えるテーブル。列は、元のテーブルと同じ。 -/
def Saved.held (s : Saved) : Target := { s.target with name := s.kept }

/-- 意味: 控えた行を、テーブルに戻す文。 -/
def Saved.back (s : Saved) : Command := s.held.copy s.target.name s.temp

/-- 意味: `n` が、変数の値を持つテーブルの名前であること。`@` で始まる。条件の値も、このようなテーブルに持つ。 -/
def ofVariable (n : String) : Bool := n.toList.head? == some '@'

/-- 意味: 元に戻すテーブルの並びとして使えること。名前と控えの名前はどれも違い、どの列の型にも値の意味がある。 -/
structure Saved.Fine (ss : List Saved) : Prop where
  names : (ss.map (·.target.name)).Nodup
  kepts : (ss.map (·.kept)).Nodup
  apart : ∀ s ∈ ss, ∀ u ∈ ss, s.kept ≠ u.target.name
  others : ∀ s ∈ ss, ofVariable s.kept = false
  typed : ∀ s ∈ ss, AllKept s.target.cols
  ids : ∀ s ∈ ss, s.target.ids.Nodup

/-- 意味: `Saved.Fine` の検査。 -/
def Saved.fineB (ss : List Saved) : Bool :=
  decide (ss.map (·.target.name)).Nodup && decide (ss.map (·.kept)).Nodup && (ss.all fun s => ss.all fun u => s.kept != u.target.name) &&
    ss.all fun s => !ofVariable s.kept && s.target.cols.all (·.type.sql?.isSome) && decide s.target.ids.Nodup

theorem Saved.fineB_ok {ss : List Saved} (h : Saved.fineB ss = true) : Saved.Fine ss := by
  simp only [Saved.fineB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun s hs => (h4 s hs).1.1, fun s hs => (h4 s hs).1.2, fun s hs => (h4 s hs).2⟩

/-- 意味: 文が書くか消すテーブル。変数に値を入れる文では、変数のテーブル。 -/
def Original.touches : Original → List String
  | .set a => a.tables
  | .other c => c.writes ++ c.dropped

/-- 意味: `ss` を元に戻すトランザクションの中で、受け入れる文であること。書くか消すのは、元に戻すテーブルか、変数のテーブルだけである。 -/
def Original.undoable (ss : List Saved) (w : Original) : Bool := w.touches.all fun n => (ss.map (·.target.name)).contains n || ofVariable n

/-- 意味: 内容が `T` であるとき、テーブル `t` を読むと、行の並び `K` になりうること。 -/
def Target.Holds (T : Tables) (t : Target) (K : List (List Value)) : Prop := ∃ M : Meaning, Put t.types (Stmt.Ev M T t.all) (.ok K)

variable {M : Meaning} {T : Tables} {t : Target}

theorem all_types : t.all.types = t.types := by
  unfold Stmt.types Target.all Target.types; simp [List.filterMap_map, Function.comp_def]

/-- Reading a whole table looks at nothing but this table, and asks for no function. -/
theorem all_same {M' : Meaning} {T' : Tables} (h : ∀ r, T t.name r ↔ T' t.name r) {res} (he : Stmt.Ev M T t.all res) : Stmt.Ev M' T' t.all res := by
  have key : ∀ {res}, Scan.Ev M (.mk T []) .empty t.scan res → Scan.Ev M' (.mk T' []) .empty t.scan res := by
    intro res h1
    cases h1 with
    | table h2 h3 h4 => exact .table ((h _).1 h2) h3 h4
    | tableErr h2 => exact .tableErr ((h _).1 h2)
    | input hm _ => simp [Target.scan, Scan.inputs] at hm
  cases he with
  | rows h1 h2 h3 => exact .rows (key h1) h2 h3
  | err h1 => exact .err (key h1)

/-- Rows that were written are read as they are. -/
theorem all_of {K : List (List Value)} (ha : AllKept t.cols) (hi : t.ids.Nodup) (hT : ∀ r, T t.name r ↔ r = .ok (K.map store))
    (hK : ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r) : Put t.types (Stmt.Ev M T t.all) (.ok K) := by
  have h1 : ∀ r ∈ K, (Head.at ⟨t.cols, false, []⟩ (List.range t.cols.length)).mapM (store r) = some (id r) := fun r hr => by
    rw [at_all ha, ← (hK r hr).1]; exact store_range
  have h2 : (⟨t.cols, false, []⟩ : Head).ids = t.ids := by
    unfold Head.ids Head.cols kept Target.ids; rw [List.filter_eq_self.2 ha]
  refine ⟨.ok K, .rows (l := K.map fun r => .of t.ids r) ?_ ?_ (.refl _), ?_⟩
  · have := (stored_ok (M := M) (x := .mk T []) (o := .empty) (h := ⟨t.cols, false, []⟩) (a := "") (is := List.range t.cols.length) hT h1
      (l := K.map fun r => .of t.ids r)).2 (by rw [h2]; exact .refl _)
    exact this
  · rw [List.mapM_map]
    refine mapM_id fun r hr => ?_
    simp only [Function.comp, Target.all, List.map_map]
    exact vals_of hi (by simpa [Target.ids] using (hK r hr).1.symm)
  · show _ = stored _ _
    unfold stored writeAll
    rw [mapM_id fun r hr => (hK r hr).2]

/-- What was read of a table can be read again. -/
theorem holds_written {K : List (List Value)} (h : t.Holds T K) :
    ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r := by
  obtain ⟨M, res, h1, h2⟩ := h
  cases h1 with
  | err => cases h2
  | rows h3 h4 h5 =>
    rename_i l vs u
    change _ = stored _ _ at h2
    unfold stored writeAll at h2
    split at h2 <;> cases h2
    rename_i h6
    intro r hr
    obtain ⟨a, ha', h7⟩ := Tree.Each.of_mem (each_mapM.1 h6) _ hr
    obtain ⟨q, _, h8⟩ := Tree.Each.of_mem (each_mapM.1 h4) _ (h5.mem_iff.1 ha')
    exact ⟨by rw [written_len h7, vals_length h8]; simp [Target.all], Core.Row.write_again h7⟩

theorem Target.Holds.same {T' : Tables} {K : List (List Value)} (h : t.Holds T K) (hT : ∀ r, T t.name r ↔ T' t.name r) : t.Holds T' K := by
  obtain ⟨M, res, h1, h2⟩ := h
  exact ⟨M, res, all_same hT h1, h2⟩

theorem each_flip {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → Each (fun b a => R a b) l' l
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, each_flip h.2⟩

theorem Target.Holds.perm {K K' : List (List Value)} (h : t.Holds T K) (hp : K.Perm K') : t.Holds T K' := by
  obtain ⟨M, res, h1, h2⟩ := h
  cases h1 with
  | err => cases h2
  | rows h3 h4 h5 =>
    rename_i l vs u
    change _ = stored _ _ at h2
    unfold stored writeAll at h2
    split at h2 <;> cases h2
    rename_i h6
    obtain ⟨u', h7, h8⟩ := Core.Each.perm hp (each_flip (each_mapM.1 h6))
    refine ⟨M, .ok u', .rows h3 h4 (h7.symm.trans h5), ?_⟩
    show _ = stored _ _
    unfold stored writeAll
    rw [each_mapM.2 (each_flip h8)]

/-- What reading a table with the rows `K` gives, is `K` in some order. -/
theorem holds_known {K K' : List (List Value)} (ha : AllKept t.cols) (hi : t.ids.Nodup) (hT : ∀ r, T t.name r ↔ r = .ok (K.map store))
    (hK : ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r) (h : t.Holds T K') : K.Perm K' := by
  obtain ⟨M, res, h1, h2⟩ := h
  cases h1 with
  | err => cases h2
  | rows h3 h4 h5 =>
    rename_i l vs u
    have e2 : (⟨t.cols, false, []⟩ : Head).ids = t.ids := by
      unfold Head.ids Head.cols kept Target.ids; rw [List.filter_eq_self.2 ha]
    have h6 := (stored_ok (M := M) (x := .mk T []) (o := .empty) (h := ⟨t.cols, false, []⟩) (a := "") (is := List.range t.cols.length) hT (g := id)
      (fun r hr => by rw [at_all ha, ← (hK r hr).1]; exact store_range) (l := l)).1 h3
    rw [e2] at h6
    have h7 : (K.map fun r => Asn.of t.ids (id r)).mapM (Asn.vals · (t.all.output.map (·.2.id))) = some K := by
      rw [List.mapM_map]
      refine mapM_id fun r hr => ?_
      simp only [Function.comp, Target.all, List.map_map]
      exact vals_of hi (by simpa [Target.ids] using (hK r hr).1.symm)
    obtain ⟨vs', h8, h9⟩ := Core.Each.perm h6.symm (each_mapM.1 h7)
    rw [each_mapM.2 h9] at h4; cases h4
    have hp : K.Perm u := h8.trans h5.symm
    change _ = stored _ _ at h2
    unfold stored writeAll at h2
    rw [mapM_id fun r hr => (hK r (hp.mem_iff.2 hr)).2] at h2
    cases h2; exact hp

/-! ## One statement and the tables it does not touch -/

theorem step_untouched {E : String → Option Bool} {τ : VarTypes} {st st' : State} {w : Original} {n : String}
    (h : Original.Step M τ E T st w (.ok st')) (hn : n ∉ w.touches) : st'.lookup n = st.lookup n := by
  have key : ∀ {ns : List String} {us : List (Option (List (List Value)))}, n ∉ ns → (ns.zip us ++ st).lookup n = st.lookup n := fun h => by
    refine lookup_past fun e he hx => h ?_
    rw [← hx]; exact (List.of_mem_zip he).1
  cases h with
  | set => exact key hn
  | other h =>
    simp only [Original.touches, List.mem_append, not_or] at hn
    cases h with
    | run => exact key hn.1
    | keep => rfl
    | drop =>
      have h := hn.2
      simp only [Command.dropped, List.mem_singleton] at h
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 h]

variable {E : String → Option Bool} {S : Meaning → Tables}

theorem ev_untouched {n : String} : ∀ {ws us : List (Meaning × VarTypes × Original)} {st st' : State}, Original.Ev E S st (ws ++ us) (st', none) →
    (∀ w ∈ ws, n ∉ w.2.2.touches) → ∃ st1, Original.Ev E S st1 us (st', none) ∧ st1.lookup n = st.lookup n
  | [], _, st, _, h, _ => ⟨st, h, rfl⟩
  | w :: ws, us, st, st', h, hn => by
    cases h with
    | next h1 h2 =>
      obtain ⟨st1, h3, h4⟩ := ev_untouched h2 fun w hw => hn w (List.mem_cons_of_mem _ hw)
      exact ⟨st1, h3, h4.trans (step_untouched h1 (hn _ List.mem_cons_self))⟩

/-- A run over two parts goes through one state between them. -/
theorem ev_append : ∀ {ws us : List (Meaning × VarTypes × Original)} {st st' : State}, Original.Ev E S st (ws ++ us) (st', none) →
    ∃ st1, Original.Ev E S st ws (st1, none) ∧ Original.Ev E S st1 us (st', none)
  | [], _, st, _, h => ⟨st, .done, h⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | next h1 h2 => obtain ⟨st1, h3, h4⟩ := ev_append h2; exact ⟨st1, .next h1 h3, h4⟩

theorem ev_same {ws : List (Meaning × VarTypes × Original)} {st st' : State} {n : String} (h : Original.Ev E S st ws (st', none))
    (hn : ∀ w ∈ ws, n ∉ w.2.2.touches) : st'.lookup n = st.lookup n := by
  obtain ⟨st1, h1, h2⟩ := ev_untouched (us := []) (by simpa using h) hn
  cases h1; exact h2

/-- The tables that a list of copies fills hold what was read before the first of them. -/
theorem copies {α : Type} {src : α → Target} {dst : α → String} {temp : α → Bool} : ∀ {ss : List α} {ws : List (Meaning × VarTypes × Original)} {st st' : State},
    Original.Ev E S st ws (st', none) → ws.map (·.2.2) = ss.map (fun s => .other ((src s).copy (dst s) (temp s))) → (ss.map dst).Nodup →
    (∀ s ∈ ss, ∀ u ∈ ss, dst s ≠ (src u).name) → ∀ s ∈ ss, ∃ w ∈ ws, ∃ K, (src s).Holds (st.tables (S w.1)) K ∧ st'.lookup (dst s) = some (some K)
  | [], _, _, _, _, _, _, _, s, hs => by cases hs
  | a :: ss, [], _, _, _, e, _, _, _, _ => by cases e
  | a :: ss, (M, τ, w) :: ws, st, st', h, e, hd, ha, s, hs => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [List.map_cons, List.nodup_cons] at hd
    cases h with
    | @next _ _ _ _ st1 _ _ h1 h2 =>
      rcases List.mem_cons.1 hs with rfl | hs
      · have h3 : ∃ K, (src s).Holds (st.tables (S M)) K ∧ st1.lookup (dst s) = some (some K) := by
          cases h1 with
          | other h1 =>
            cases h1 with
            | run _ h4 => cases h4 with
              | create h4 =>
                refine ⟨_, ⟨_, by rw [← all_types]; exact h4⟩, ?_⟩
                simp [Command.writes, Target.copy]
            | keep h4 => simp [Target.copy, Command.creates] at h4
        obtain ⟨K, h3, h4⟩ := h3
        refine ⟨_, List.mem_cons_self, K, h3, (ev_same h2 fun w hw => ?_).trans h4⟩
        obtain ⟨u, hu, h5⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := fun w : Meaning × VarTypes × Original => w.2.2) hw)
        rw [← h5]
        simpa [Original.touches, Target.copy, Command.writes, Command.dropped] using fun h : dst s = dst u => hd.1 (h ▸ List.mem_map_of_mem hu)
      · obtain ⟨w, hw, K, h3, h4⟩ := copies h2 e hd.2 (fun s hs u hu => ha s (List.mem_cons_of_mem _ hs) u (List.mem_cons_of_mem _ hu)) s hs
        refine ⟨w, List.mem_cons_of_mem _ hw, K, h3.same fun r => ?_, h4⟩
        have : st1.lookup (src s).name = st.lookup (src s).name := step_untouched h1 (by
          simpa [Original.touches, Target.copy, Command.writes, Command.dropped] using fun h : (src s).name = dst a => ha a List.mem_cons_self s (List.mem_cons_of_mem _ hs) h.symm)
        unfold State.tables; rw [this]

/-! ## The whole transaction -/

theorem saves_touch {ss : List Saved} {ws : List (Meaning × VarTypes × Original)} {f : Saved → Command} {g : Saved → String}
    (e : ws.map (·.2.2) = ss.map fun s => .other (f s)) (hf : ∀ s, (Original.other (f s)).touches = [g s]) {n : String} (hn : n ∉ ss.map g) :
    ∀ w ∈ ws, n ∉ w.2.2.touches := fun w hw h => by
  obtain ⟨u, hu, h5⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := fun w : Meaning × VarTypes × Original => w.2.2) hw)
  rw [← h5, hf, List.mem_singleton] at h
  exact hn (h ▸ List.mem_map_of_mem hu)

/-- **Behind ROLLBACK the tables are as they were at BEGIN.**

題名: `ROLLBACK` で終わるトランザクションを、始まりで行を控え、終わりで控えた行を戻す文として読むと、正常に終わった実行の後では、控えたどのテーブルの行も、始まりの時に読める行であり、変数のテーブルと
控えを除き、残りのテーブルも始まりの時のままである

変数:
* `E` — スクリプトの前にテーブルがあるか
* `S` — スクリプトの前のテーブルの内容
* `ss` — 元に戻すテーブル
* `begins` — 始まりで行を控える文
* `mid` — 間の文
* `ends` — 終わりで行を戻す文
* `st` — 始まりの時の状態
* `st'` — 終わりの後の状態 -/
theorem rolled_back {ss : List Saved} (hf : Saved.Fine ss) {begins mid ends : List (Meaning × VarTypes × Original)}
    (hb : begins.map (·.2.2) = ss.map fun s => .other s.save) (he : ends.map (·.2.2) = ss.map fun s => .other s.back)
    (hm : ∀ w ∈ mid, w.2.2.undoable ss = true) {st st' : State}
    (h : Original.Ev E S st (begins ++ (mid ++ ends)) (st', none)) :
    (∀ s ∈ ss, ∃ w ∈ begins, ∃ K, s.target.Holds (st.tables (S w.1)) K ∧ st'.lookup s.target.name = some (some K)) ∧
      ∀ n, n ∉ ss.map (·.target.name) → n ∉ ss.map (·.kept) → ofVariable n = false → st'.lookup n = st.lookup n := by
  replace hm : ∀ w ∈ mid, ∀ n ∈ w.2.2.touches, n ∈ ss.map (·.target.name) ∨ ofVariable n = true := fun w hw n hn => by
    have := List.all_eq_true.1 (hm w hw) n hn
    rwa [Bool.or_eq_true, List.contains_iff_mem] at this
  obtain ⟨st1, h1, h⟩ := ev_append h
  obtain ⟨st2, h2, h3⟩ := ev_append h
  have ts : ∀ s : Saved, (Original.other s.save).touches = [s.kept] := fun s => rfl
  have tb : ∀ s : Saved, (Original.other s.back).touches = [s.target.name] := fun s => rfl
  constructor
  · intro s hs
    obtain ⟨w, hw, K, h4, h5⟩ := copies (src := Saved.target) (dst := Saved.kept) (temp := fun _ => true) h1 hb hf.kepts hf.apart s hs
    obtain ⟨w', _, K', h6, h7⟩ := copies (ss := ss) (src := Saved.held) (dst := fun s => s.target.name) (temp := Saved.temp) h3 he hf.names
      (fun a ha b hb => (hf.apart b hb a ha).symm) s hs
    have h8 : st2.lookup s.kept = some (some K) := (ev_same h2 fun w hw hn => by
      rcases hm w hw _ hn with h | h
      · obtain ⟨u, hu, e⟩ := List.mem_map.1 h; exact hf.apart s hs u hu e.symm
      · rw [hf.others s hs] at h; cases h).trans h5
    have hp : K.Perm K' := holds_known (t := s.held) (hf.typed s hs) (hf.ids s hs)
      (fun r => by simp [Saved.held, State.tables, h8]) (holds_written (t := s.target) h4) h6
    exact ⟨w, hw, K', h4.perm hp, h7⟩
  · intro n h4 h5 h6
    have e1 := ev_same h1 (saves_touch hb ts h5)
    have e2 := ev_same h2 fun w hw hn => (hm w hw n hn).elim h4 (by simp [h6])
    have e3 := ev_same h3 (saves_touch he tb h4)
    exact e3.trans (e2.trans e1)

end Flowtract.GoogleSql.Tree
