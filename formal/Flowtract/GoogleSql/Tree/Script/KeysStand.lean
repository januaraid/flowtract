import Flowtract.GoogleSql.Core.Nodes
import Flowtract.GoogleSql.Tree.Script.KeysAsked

/-!
# Flowtract.GoogleSql.Tree.Script.KeysStand — every known key holds at every boundary between two statements

`Scope.keyChecks` places the checks, and `Scope.keysFollow` refuses what was made of a statement if a key could be broken without one. Here is what follows for every run: if every key known
before a statement holds of the rows there, and the commands of the statement end without an error, every key known after it holds (`keys_follow`). The rows are those of the tables between two
statements; that rows can go away by age between two readings is a matter of `Command.lossy` and not of this file.

意味: 文と文の間のどこでも、そのとき在ると分かっているどのキーも、行が守っていること。
-/

namespace Flowtract.GoogleSql.Tree

open Core Build Asked

/-! ## Rows that keep what the rows before kept -/

theorem each_meets {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _ :: _, _ :: _, ⟨h, hs⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := each_meets hs a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- **Part of the rows, with the same values in the columns of a key.**

意味: 行の並び `rows` から、並べ替えと、列 `is` の値を変えない書き直しと、`lose` なら行をいくつか除くことだけで、もう 1 つの並びになること。 -/
inductive Fewer (lose : Bool) (is : List Nat) : List Stored → List Stored → Prop
  | perm {a b} : a.Perm b → Fewer lose is a b
  | sub {a b} : lose = true → b.Sublist a → Fewer lose is a b
  | each {a b} : Each (fun r u => ∀ i ∈ is, u i = r i) a b → Fewer lose is a b
  | trans {a b c} : Fewer lose is a b → Fewer lose is b c → Fewer lose is a c

theorem Fewer.back {lose : Bool} {is : List Nat} {a b : List Stored} (h : Fewer lose is a b) : ∀ u ∈ b, ∃ r ∈ a, ∀ i ∈ is, u i = r i := by
  induction h with
  | perm h => exact fun u hu => ⟨u, h.mem_iff.2 hu, fun _ _ => rfl⟩
  | sub _ h => exact fun u hu => ⟨u, h.subset hu, fun _ _ => rfl⟩
  | each h => exact fun u hu => each_meets (each_flip h) u hu
  | trans _ _ h1 h2 =>
    intro u hu
    obtain ⟨v, hv, e⟩ := h2 u hu
    obtain ⟨r, hr, e'⟩ := h1 v hv
    exact ⟨r, hr, fun i hi => (e i hi).trans (e' i hi)⟩

theorem Fewer.forth {is : List Nat} {a b : List Stored} (h : Fewer false is a b) : ∀ r ∈ a, ∃ u ∈ b, ∀ i ∈ is, u i = r i := by
  generalize hl : false = lose at h
  induction h with
  | perm h => exact fun u hu => ⟨u, h.mem_iff.1 hu, fun _ _ => rfl⟩
  | sub h => rw [← hl] at h; cases h
  | each h => exact fun u hu => each_meets h u hu
  | trans _ _ h1 h2 =>
    intro u hu
    obtain ⟨v, hv, e⟩ := h1 u hu
    obtain ⟨r, hr, e'⟩ := h2 v hv
    exact ⟨r, hr, fun i hi => (e' i hi).trans (e i hi)⟩

theorem Fewer.empty {lose : Bool} {is : List Nat} {b : List Stored} (h : Fewer lose is [] b) : b = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun u hu => by obtain ⟨_, h, _⟩ := h.back u hu; cases h

theorem Fewer.keys {lose : Bool} {ks : List Nat} {a b : List Stored} (h : Fewer lose ks a b) (hk : KeyStands ks a) : KeyStands ks b := by
  refine ⟨fun u hu k hk' => ?_, ?_⟩
  · obtain ⟨r, hr, e⟩ := h.back u hu
    obtain ⟨d, hd⟩ := hk.1 r hr k hk'
    exact ⟨d, (e k hk').trans hd⟩
  · replace hk := hk.2
    induction h with
    | perm h => exact (h.pairwise_iff fun h h' => h fun k hk => keyEqual_symm (h' k hk)).1 hk
    | sub _ h => exact hk.sublist h
    | each h =>
      rename_i a b
      induction a generalizing b with
      | nil => cases b with
        | nil => exact .nil
        | cons => exact h.elim
      | cons r a ih =>
        cases b with | nil => exact h.elim | cons v b => ?_
        obtain ⟨e, t⟩ := h
        rw [List.pairwise_cons] at hk ⊢
        refine ⟨fun u hu hq => ?_, ih t hk.2⟩
        obtain ⟨r, hr, e'⟩ := each_meets (each_flip t) u hu
        exact hk.1 r hr fun k hk' => by rw [← e k hk', ← e' k hk']; exact hq k hk'
    | trans _ _ h1 h2 => exact h2 (h1 hk)

theorem Fewer.refs {lose : Bool} {ks ps : List Nat} {a b c d : List Stored} (h : Fewer lose ks a b) (h' : Fewer false ps c d) (hk : RefStands ks ps a c) : RefStands ks ps b d := by
  intro u hu
  obtain ⟨r, hr, e⟩ := h.back u hu
  rcases hk r hr with ⟨k, h1, h2⟩ | ⟨p, hp, h1⟩
  · exact .inl ⟨k, h1, (e k h1).trans h2⟩
  · obtain ⟨q, hq, e'⟩ := h'.forth p hp
    exact .inr ⟨q, hq, fun k hk => by rw [e _ (List.of_mem_zip hk).1, e' _ (List.of_mem_zip hk).2]; exact h1 k hk⟩

/-- Rows that keep a declared key go on keeping it where rows went away, and the rows of the table it refers to stay. -/
theorem KeyKept.fewer {lose : Bool} {k : TableKey} {cols : List (String × Option Ty)} {a b : List Stored} {C D : String → List Stored} {seen : String → Option (List (String × Option Ty))}
    (h : KeyKept k cols a fun p pcols prows => seen p = some pcols ∧ prows = C p) (ha : Fewer lose ((keyPlaces cols k.columns).getD []) a b)
    (hp : ∀ r, k.refers = some r → ∀ pcols, seen r.1 = some pcols → Fewer false ((keyPlaces pcols r.2).getD []) (C r.1) (D r.1)) :
    KeyKept k cols b fun p pcols prows => seen p = some pcols ∧ prows = D p := by
  unfold KeyKept at h ⊢
  rcases h with rfl | ⟨ks, h1, h2⟩
  · exact .inl ha.empty
  · rw [h1] at ha
    refine .inr ⟨ks, h1, ?_⟩
    cases hr : k.refers with
    | none => rw [hr] at h2; exact ha.keys h2
    | some r =>
      rw [hr] at h2
      obtain ⟨pcols, prows, ps, ⟨h3, rfl⟩, h4, h5⟩ := h2
      have := hp r hr pcols h3
      rw [h4] at this
      exact ⟨pcols, _, ps, ⟨h3, rfl⟩, h4, ha.refs this h5⟩

/-! ## What a statement writes of the rows it does not change -/

/-- 意味: 走査の行の、番号 `i` の列の値。`ids` は、列の識別子。 -/
def shownAt (ids : List ColId) (a : Asn) : Stored := fun i => (a.vals ids).bind (·[i]?)

variable {M : Meaning} {T : Tables} {u : Target} {is : List Nat}

theorem table_fewer {lose : Bool} (hk : AllKept u.cols) (hn : u.ids.Nodup) (hi : ∀ i ∈ is, i < u.cols.length) {rows : List Stored} (hT : ∀ rows', T u.name (.ok rows') → rows' = rows)
    {ts : List Asn} (h : Scan.Ev M (.mk T []) .empty u.scan (.ok ts)) : Fewer lose is rows (ts.map (shownAt u.ids)) := by
  cases h with
  | table h1 h2 h3 =>
    cases hT _ h1
    have e2 : (⟨u.cols, false, []⟩ : Head).ids = u.ids := by
      unfold Head.ids Head.cols Target.ids; rw [hk.kept]
    rw [e2] at h3
    refine .trans (.each ?_) (.perm (h3.map _).symm)
    rw [List.map_map, each_map_right]
    refine each_imp (fun r _ v _ hv i hi' => ?_) (each_mapM.1 h2)
    rw [at_all hk] at hv
    have hv := each_mapM.1 hv
    have hl : u.ids.length = v.length := by rw [← hv.length]; simp [Target.ids]
    obtain ⟨b, h4, h5⟩ := hv.get (i := i) (a := i) (by rw [List.getElem?_range (hi i hi')])
    show ((Asn.of u.ids v).vals u.ids).bind _ = _
    rw [vals_of hn hl, h5]; exact h4

theorem vals_fewer {lose : Bool} {ts : List Asn} {vs : List (List Value)} (h : Each (fun r v => r.vals u.ids = some v) ts vs) : Fewer lose is (ts.map (shownAt u.ids)) (vs.map store) := by
  refine .each ((each_map_left _).2 ((each_map_right _).2 (each_imp (fun r _ v _ hv i _ => ?_) h)))
  show _ = (r.vals u.ids).bind _
  rw [hv]; rfl

theorem stored_fewer {lose : Bool} {ts : List SqlType} (hi : ∀ i ∈ is, (ts[i]?).any (·.storedAsIs) = true) {vs ws : List (List Value)} (h : stored ts vs = .ok ws) :
    Fewer lose is (vs.map store) (ws.map store) := by
  unfold stored writeAll at h
  split at h <;> cases h
  rename_i h
  refine .each ((each_map_left _).2 ((each_map_right _).2 (each_imp (fun r _ w _ hw i hi' => ?_) (each_mapM.1 h))))
  obtain ⟨t, h1, h2⟩ := (Option.any_eq_true _ _).1 (hi i hi')
  exact Row.write_get h1 h2 hw

/-- 意味: `Target.holdsKey` の述べること。 -/
theorem holdsKey_ok {cols : List (String × Option Ty)} {ks : List String} (h : u.holdsKey cols ks = true) :
    AllKept u.cols ∧ u.ids.Nodup ∧ (∀ i ∈ (keyPlaces cols ks).getD [], (u.types[i]?).any (·.storedAsIs) = true) ∧ ∀ i ∈ (keyPlaces cols ks).getD [], i < u.cols.length := by
  simp only [Target.holdsKey, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.2, h.1.2, h.2, fun i hi => ?_⟩
  have h1 := h.2 i hi
  have h2 : i < u.types.length := by
    refine Classical.byContradiction fun hn => ?_
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at h1; cases h1
  exact Nat.lt_of_lt_of_le h2 (List.length_filterMap_le ..)

theorem deleted_fewer {cols : List (String × Option Ty)} {ks : List String} (hu : u.holdsKey cols ks = true) {rows : List Stored} (hT : ∀ rows', T u.name (.ok rows') → rows' = rows)
    {c : Expr} {ws : List (List Value)} (h : Dml.Put M (.mk T []) u (.delete c) (.ok ws)) : Fewer true ((keyPlaces cols ks).getD []) rows (ws.map store) := by
  obtain ⟨hk, hn, h1, h2⟩ := holdsKey_ok hu
  obtain ⟨res, h3, h4⟩ := h
  cases h3 with
  | delete a b c d =>
    refine .trans (table_fewer hk hn h2 hT a) (.trans (.sub rfl (List.Sublist.map _ ?_)) (.trans (vals_fewer c) (.trans (.perm (d.map _).symm) (stored_fewer h1 h4.symm))))
    refine (List.Sublist.map _ List.filter_sublist).trans ?_
    rw [List.map_fst_zip (Nat.le_of_eq b.length)]
    exact .refl _
  | deleteCond => cases h4
  | deleteBad => cases h4
  | scanErr => cases h4

theorem unmoved_fewer {lose : Bool} {cols : List (String × Option Ty)} {ks : List String} (hu : u.holdsKey cols ks = true) {rows : List Stored}
    (hT : ∀ rows', T u.name (.ok rows') → rows' = rows) {ws : List (List Value)} (h : Put u.types (Stmt.Ev M T u.all) (.ok ws)) :
    Fewer lose ((keyPlaces cols ks).getD []) rows (ws.map store) := by
  obtain ⟨hk, hn, h1, h2⟩ := holdsKey_ok hu
  obtain ⟨res, h3, h4⟩ := h
  cases h3 with
  | err => cases h4
  | rows a b c =>
    refine .trans (table_fewer hk hn h2 hT a) (.trans (vals_fewer (each_mapM.1 ?_)) (.trans (.perm (c.map _).symm) (stored_fewer h1 h4.symm)))
    simpa [Target.all, Target.ids, Function.comp_def] using b

/-! ## The state between two statements -/

/-- 意味: スクリプトの途中の、名前 `n` のテーブルの行。書いていないテーブルでは、スクリプトの前の行 `T0`。消したテーブルでは、空。 -/
def State.content (T0 : String → List Stored) (st : State) (n : String) : List Stored := match st.lookup n with
  | some (some rows) => rows.map store
  | some none => []
  | none => T0 n

/-- 意味: スクリプトの前のテーブル `n` を、どの文が読んでも、行が `T0` であること。 -/
def Steady (S : Meaning → Tables) (T0 : String → List Stored) (n : String) : Prop := ∀ M rows, S M n (.ok rows) → rows = T0 n

variable {S : Meaning → Tables} {T0 : String → List Stored} {E : String → Option Bool} {st st' : State} {s s' : Scope} {t : ScopeTable} {k : TableKey}

theorem content_read {n : String} (h : Steady S T0 n) {rows : List Stored} (hr : st.tables (S M) n (.ok rows)) : rows = st.content T0 n := by
  unfold State.tables at hr
  unfold State.content
  split at hr
  · rename_i e; rw [e]; exact Except.ok.inj hr
  · cases hr
  · rename_i e; rw [e]; exact h _ _ hr

theorem content_same {n : String} (h : st'.lookup n = st.lookup n) : st'.content T0 n = st.content T0 n := by unfold State.content; rw [h]

/-- 意味: 文 `c` を、条件を除いて行った後の状態。 -/
inductive Did (M : Meaning) (T : Tables) (st : State) (c : Command) : State → Prop
  | wrote {rs} : Command.Ev M (st.tables T) c (.ok rs) → Did M T st c (c.writes.zip (rs.map some) ++ st)
  | same : c.creates.isSome = true → Did M T st c st
  | dropped {n q} : c = .drop n q → Did M T st c ((n, none) :: st)

/-- 意味: 条件の成り立たない文 `c` を書かれた所で、いまの内容を書き戻した後の状態。条件の無い文なら、それを行った後の状態。 -/
def Shut (M : Meaning) (T : Tables) (st : State) (c : Command) (st' : State) : Prop := match c with
  | .gated _ b => ∃ us rs, b.kept = some us ∧ Unmoved M (st.tables T) us (.ok rs) ∧ st' = b.writes.zip (rs.map some) ++ st
  | c => Did M T st c st'

theorem step_did {c : Command} (h : Step.Ev M E T st c (.ok st')) (hc : c.flag? = none) : Did M T st c st' := by
  cases h with
  | run _ h => exact .wrote h
  | keep h => exact .same (by rw [h]; rfl)
  | drop => exact .dropped rfl

theorem step_gated {f : String} {c : Command} (h : Step.Ev M E T st (.gated f c) (.ok st')) :
    ∃ l, st.tables T f (.ok l) ∧ ((Opened l ∧ Did M T st c st') ∨ (¬ Opened l ∧ Shut M T st (.gated f c) st')) := by
  cases h with
  | keep h => cases h
  | run _ h =>
    cases h with
    | taken h1 h2 h3 => exact ⟨_, h1, .inl ⟨h2, .wrote h3⟩⟩
    | shut h1 h2 h3 h4 => exact ⟨_, h1, .inr ⟨h2, _, _, h3, h4, rfl⟩⟩

theorem zip_untouched {ns : List String} {us : List (Option (List (List Value)))} {n : String} (h : n ∉ ns) : (ns.zip us ++ st).lookup n = st.lookup n :=
  lookup_past fun _ he hx => h (hx ▸ (List.of_mem_zip he).1)

theorem Did.untouched {c : Command} (h : Did M T st c st') {n : String} (h1 : n ∉ c.writes) (h2 : n ∉ c.dropped) : st'.lookup n = st.lookup n := by
  cases h with
  | wrote => exact zip_untouched h1
  | same => rfl
  | dropped h =>
    subst h
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun h => h2 (List.mem_singleton.2 h)]

theorem Shut.untouched {c : Command} (h : Shut M T st c st') {n : String} (h1 : n ∉ c.writes) (h2 : n ∉ c.dropped) : st'.lookup n = st.lookup n := by
  unfold Shut at h
  split at h
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact zip_untouched h1
  · exact h.untouched h1 h2

/-- 意味: `st` から `st'` へ、テーブル `t` の行が減るだけで、キー `k` の指すテーブルの行が、並べ替えと、指される列を変えない書き直しのほかには変わらないこと。 -/
def Spared (T0 : String → List Stored) (s : Scope) (t : ScopeTable) (k : TableKey) (st st' : State) : Prop :=
  Fewer true ((keyPlaces (t.cols.map fun c => (c.1, some c.2)) k.columns).getD []) (st.content T0 t.name) (st'.content T0 t.name) ∧
    ∀ r, k.refers = some r → ∀ pcols, s.columns? r.1 = some pcols → Fewer false ((keyPlaces pcols r.2).getD []) (st.content T0 r.1) (st'.content T0 r.1)

theorem Spared.refl : Spared T0 s t k st st := ⟨.perm (.refl _), fun _ _ _ _ => .perm (.refl _)⟩

theorem Spared.trans {st1 : State} (h : Spared T0 s t k st st1) (h' : Spared T0 s t k st1 st') : Spared T0 s t k st st' :=
  ⟨.trans h.1 h'.1, fun r hr p hp => .trans (h.2 r hr p hp) (h'.2 r hr p hp)⟩

/-- 意味: 状態 `st` で、テーブル `t` の行がキー `k` を守ること。列は `s` で見えるもの。 -/
def KeepsKey (T0 : String → List Stored) (s : Scope) (t : ScopeTable) (k : TableKey) (st : State) : Prop :=
  KeyKept k (t.cols.map fun c => (c.1, some c.2)) (st.content T0 t.name) fun p pcols prows => s.columns? p = some pcols ∧ prows = st.content T0 p

theorem Spared.holds (h : Spared T0 s t k st st') (hk : KeepsKey T0 s t k st) : KeepsKey T0 s t k st' := KeyKept.fewer hk h.1 h.2

theorem spared_same (h1 : st'.lookup t.name = st.lookup t.name) (h2 : ∀ r, k.refers = some r → st'.lookup r.1 = st.lookup r.1) : Spared T0 s t k st st' :=
  ⟨by rw [content_same h1]; exact .perm (.refl _), fun r hr _ _ => by rw [content_same (h2 r hr)]; exact .perm (.refl _)⟩

theorem spares_did (ht : Steady S T0 t.name) {c : Command} (hc : c.sparesKey t k = true) (h : Did M (S M) st c st') : Spared T0 s t k st st' := by
  have quiet (h1 : t.name ∉ c.writes) (h2 : t.name ∉ c.dropped) (h3 : ∀ r, k.refers = some r → r.1 ∉ c.writes ∧ r.1 ∉ c.dropped) : Spared T0 s t k st st' :=
    spared_same (h.untouched h1 h2) fun r hr => h.untouched (h3 r hr).1 (h3 r hr).2
  have refs {p : String × List String → Bool} (h : k.refers.all p = true) : ∀ r, k.refers = some r → p r = true := fun r hr => by rw [hr] at h; exact h
  cases c with
  | dml u d =>
    simp only [Command.sparesKey, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hc
    have h3 : ∀ r, k.refers = some r → r.1 ≠ u.name := fun r hr => by simpa using refs hc.2 r hr
    by_cases e : u.name = t.name
    · have hd := hc.1.resolve_left (fun h => h e)
      refine ⟨?_, fun r hr _ _ => by rw [content_same (h.untouched (by simpa [Command.writes] using h3 r hr) (by simp [Command.dropped]))]; exact .perm (.refl _)⟩
      cases h with
      | same h => cases h
      | dropped h => cases h
      | wrote h =>
        cases h with
        | dml h =>
          rename_i ws
          have e2 : State.content T0 ((u.name, some ws) :: st) t.name = ws.map store := by
            unfold State.content
            rw [e, List.lookup_cons_self]
          show Fewer _ _ _ (State.content T0 ((u.name, some ws) :: st) t.name)
          rw [e2]
          split at hd
          · obtain ⟨res, h1, h2⟩ := h
            cases h1 with
            | truncate => cases h2; exact .sub rfl (List.nil_sublist _)
            | scanErr => cases h2
          · exact deleted_fewer hd (fun _ hr => by rw [e] at hr; exact content_read ht hr) h
          · cases hd
    · exact quiet (by simpa [Command.writes] using Ne.symm e) (by simp [Command.dropped]) fun r hr => ⟨by simpa [Command.writes] using h3 r hr, by simp [Command.dropped]⟩
  | empty n m p cs =>
    simp only [Command.sparesKey] at hc
    have h3 : ∀ r, k.refers = some r → r.1 ≠ n := fun r hr => by simpa using refs hc r hr
    refine ⟨?_, fun r hr _ _ => by rw [content_same (h.untouched (by simpa [Command.writes] using h3 r hr) (by simp [Command.dropped]))]; exact .perm (.refl _)⟩
    cases h with
    | same => exact .perm (.refl _)
    | dropped h => cases h
    | wrote h =>
      cases h
      by_cases e : n = t.name
      · have e2 : State.content T0 ((Command.empty n m p cs).writes.zip ([[]].map some) ++ st) t.name = [] := by
          unfold State.content
          simp only [Command.writes, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append, e, List.lookup_cons_self]
        rw [e2]; exact .sub rfl (List.nil_sublist _)
      · rw [content_same (zip_untouched (by simpa [Command.writes] using Ne.symm e))]; exact .perm (.refl _)
  | create n m p q =>
    simp only [Command.sparesKey, Bool.and_eq_true, bne_iff_ne] at hc
    exact quiet (by simpa [Command.writes] using Ne.symm hc.1) (by simp [Command.dropped]) fun r hr => ⟨by simpa [Command.writes] using refs hc.2 r hr, by simp [Command.dropped]⟩
  | drop n q =>
    simp only [Command.sparesKey, Bool.and_eq_true, bne_iff_ne] at hc
    exact quiet (by simp [Command.writes]) (by simpa [Command.dropped] using Ne.symm hc.1) fun r hr => ⟨by simp [Command.writes], by simpa [Command.dropped] using refs hc.2 r hr⟩
  | set ns q =>
    simp only [Command.sparesKey, Bool.and_eq_true] at hc
    exact quiet (by simpa [Command.writes] using hc.1) (by simp [Command.dropped]) fun r hr => ⟨by simpa [Command.writes] using refs hc.2 r hr, by simp [Command.dropped]⟩
  | assert q => exact quiet (by simp [Command.writes]) (by simp [Command.dropped]) fun r hr => ⟨by simp [Command.writes], by simp [Command.dropped]⟩
  | query b q => exact quiet (by simp [Command.writes]) (by simp [Command.dropped]) fun r hr => ⟨by simp [Command.writes], by simp [Command.dropped]⟩
  | gated f c =>
    simp only [Command.sparesKey, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at hc
    exact quiet hc.1.1 hc.1.2 fun r hr => by simpa [Command.writes, Command.dropped] using refs hc.2 r hr

theorem stays_shut (ht : Steady S T0 t.name) (hr' : ∀ r, k.refers = some r → Steady S T0 r.1) {c : Command} (hc : c.staysKey s t k = true) (h : Shut M (S M) st c st') : Spared T0 s t k st st' := by
  have refs {p : String × List String → Bool} (h : k.refers.all p = true) : ∀ r, k.refers = some r → p r = true := fun r hr => by rw [hr] at h; exact h
  unfold Command.staysKey at hc
  split at hc
  · rename_i f u d
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hc
    obtain ⟨us, rs, h1, h2, rfl⟩ := h
    cases h1
    cases h2 with
    | cons h2 h3 =>
      cases h3
      rename_i ws
      have e2 : State.content T0 ((u.name, some ws) :: st) u.name = ws.map store := by
        unfold State.content
        rw [List.lookup_cons_self]
      have other {n : String} (h : n ≠ u.name) : State.content T0 ((u.name, some ws) :: st) n = st.content T0 n :=
        content_same (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 h])
      show Spared T0 s t k st ((u.name, some ws) :: st)
      constructor
      · by_cases e : u.name = t.name
        · rw [← e, e2]
          exact unmoved_fewer (hc.1.resolve_left fun h => h e) (fun _ hr => by rw [e] at hr ⊢; exact content_read ht hr) h2
        · rw [other (Ne.symm e)]; exact .perm (.refl _)
      · intro r hr pcols hp
        by_cases e : r.1 = u.name
        · have h4 := refs hc.2 r hr
          rw [hp] at h4
          simp only [e, bne_self_eq_false, Bool.false_or, Option.any_some] at h4
          rw [e, e2]
          exact unmoved_fewer h4 (fun _ h => by rw [← e] at h ⊢; exact content_read (hr' r hr) h) h2
        · rw [other e]; exact .perm (.refl _)
  · simp only [Bool.and_eq_true] at hc
    exact spared_same (h.untouched (by simpa [Command.writes] using hc.1) (by simp [Command.dropped])) fun r hr =>
      h.untouched (by simpa [Command.writes] using refs hc.2 r hr) (by simp [Command.dropped])
  · rename_i f c h1 h2
    obtain ⟨us, rs, h3, h4, rfl⟩ := h
    have : c.writes = [] := by
      cases c with
      | dml u d => exact absurd rfl (h1 u d)
      | set ns q => exact absurd rfl (h2 ns q)
      | assert | query => rfl
      | _ => cases h3
    rw [this]; exact .refl
  · rename_i h0
    unfold Shut at h
    split at h
    · exact absurd rfl (h0 _ _)
    · exact spares_did ht hc h

/-! ## The commands of one statement -/

/-- 意味: 文の並びを順に行った後の状態。1 つの文の働きは `R`。 -/
inductive Chain (R : Meaning → State → Command → State → Prop) : State → List (Meaning × Command) → State → Prop
  | nil {st : State} : Chain R st [] st
  | cons {st st1 st' : State} {M : Meaning} {c : Command} {xs : List (Meaning × Command)} : R M st c st1 → Chain R st1 xs st' → Chain R st ((M, c) :: xs) st'

theorem chain_spared {R : Meaning → State → Command → State → Prop} {ok : Command → Bool} (hR : ∀ {M st c st'}, ok c = true → R M st c st' → Spared T0 s t k st st')
    {xs : List (Meaning × Command)} (h : Chain R st xs st') (hx : ∀ x ∈ xs, ok x.2 = true) : Spared T0 s t k st st' := by
  induction h with
  | nil => exact .refl
  | cons h _ ih => exact (hR (hx _ List.mem_cons_self) h).trans (ih fun x hx' => hx x (List.mem_cons_of_mem _ hx'))

/-- What the commands do where no condition holds them back, by themselves. -/
theorem chain_asked {Ms : List Meaning} (hM : ∀ M ∈ Ms, CheckMeant M) (ht : Steady S T0 t.name) (hr : ∀ r, k.refers = some r → Steady S T0 r.1) {ask : Command} (ha : s.keyCheck t k = some ask)
    {xs : List (Meaning × Command)} (h : Chain (fun M st c st' => Did M (S M) st c.bare st') st xs st') (hm : ∀ x ∈ xs, x.1 ∈ Ms)
    (hx : endsAsked ask t k (xs.map (·.2.bare)) = true) : KeepsKey T0 s t k st' := by
  induction h with
  | nil => cases hx
  | @cons st st1 st' M c xs h1 h2 ih =>
    simp only [List.map_cons, endsAsked, Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨h3, h4⟩
    · exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hx
    · have e := Command.sameAsk_eq h3
      rw [e] at h1
      have hq : ∃ q, ask = .assert q := by
        unfold Command.sameAsk at h3; split at h3
        · exact ⟨_, rfl⟩
        · cases h3
      obtain ⟨q, rfl⟩ := hq
      have hs : Spared T0 s t k st1 st' := chain_spared (ok := fun c => c.bare.sparesKey t k) (fun h h' => spares_did ht h h') h2 fun x hx => by
        have := List.all_eq_true.1 h4 _ (List.mem_map_of_mem hx); exact this
      refine hs.holds ?_
      cases h1 with
      | same h => cases h
      | dropped h => cases h
      | wrote h =>
        exact declared_key_asked (hM M (hm _ List.mem_cons_self)) ha (content := State.content T0 st) (fun n hn rows h' => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact content_read ht h'
          · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hn
            exact content_read (hr r (Option.mem_toList.1 hr')) h') h

/-- Every command under a condition stands under the same one, which none of them changes: they are all run or none is. -/
theorem run_modes {f : String} (hf : Steady S T0 f) : ∀ {xs : List (Meaning × Command)} {st st' : State}, Script.Ev E S st xs (st', none) →
    (∀ x ∈ xs, (∀ g, x.2.flag? = some g → g = f) ∧ f ∉ x.2.writes ∧ f ∉ x.2.dropped) →
    (Opened (st.content T0 f) → Chain (fun M st c st' => Did M (S M) st c.bare st') st xs st') ∧
      (¬ Opened (st.content T0 f) → Chain (fun M st c st' => Shut M (S M) st c st') st xs st')
  | [], _, _, h, _ => by cases h; exact ⟨fun _ => .nil, fun _ => .nil⟩
  | (M, c) :: xs, st, st', h, hx => by
    cases h with
    | next h1 h2 =>
      rename_i st1
      obtain ⟨hg, hw, hd⟩ := hx _ List.mem_cons_self
      have ih := run_modes hf h2 fun x hx' => hx x (List.mem_cons_of_mem _ hx')
      by_cases e : c.flag? = none
      · have h3 := step_did h1 e
        have hb : c.bare = c := by cases c <;> first | rfl | cases e
        rw [content_same (h3.untouched hw hd)] at ih
        refine ⟨fun ho => .cons (by rw [hb]; exact h3) (ih.1 ho), fun ho => .cons ?_ (ih.2 ho)⟩
        cases c <;> first | exact h3 | cases e
      · cases c with
        | gated g c =>
          cases hg g rfl
          obtain ⟨l, h3, h4⟩ := step_gated h1
          have hl := content_read hf h3
          subst hl
          rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [content_same (h5.untouched hw hd)] at ih
            exact ⟨fun ho => .cons h5 (ih.1 ho), fun ho => absurd h4 ho⟩
          · rw [content_same (h5.untouched hw hd)] at ih
            exact ⟨fun ho => absurd ho h4, fun ho => .cons h5 (ih.2 ho)⟩
        | _ => exact absurd rfl e

theorem run_plain : ∀ {xs : List (Meaning × Command)} {st st' : State}, Script.Ev E S st xs (st', none) → (∀ x ∈ xs, x.2.flag? = none) →
    Chain (fun M st c st' => Did M (S M) st c.bare st') st xs st'
  | [], _, _, h, _ => by cases h; exact .nil
  | (M, c) :: xs, st, st', h, hx => by
    cases h with
    | next h1 h2 =>
      have e := hx _ List.mem_cons_self
      have hb : c.bare = c := by cases c <;> first | rfl | cases e
      exact .cons (by rw [hb]; exact step_did h1 e) (run_plain h2 fun x hx' => hx x (List.mem_cons_of_mem _ hx'))

/-! ## Every known key -/

/-- 意味: キー `k` の指すテーブルについての、`KeysStand` の条件。名前が 3 つの部分から成り、スクリプトの前の行が、どの文が読んでも同じで、期限で行が消えない（`gone` に無い）こと。 -/
def Firm (S : Meaning → Tables) (T0 : String → List Stored) (gone : List String) (k : TableKey) : Prop :=
  ∀ r, k.refers = some r → (Analyzer.nameParts? r.1).isSome = true ∧ Steady S T0 r.1 ∧ r.1 ∉ gone

/-- **Every key that is known here holds of the rows that are here.**

意味: スクリプトの途中で、`s` に見えるどのテーブルについても、そこに在るかもしれないどのキーも、いまの行が守ること。除くのは、次のもの。

* 指すテーブルの列が見えない外部キー。確認が作れない。文を読んだ後には無い（`item_seen`）
* 契約の述べる 1 つの処理の途中にあるキー（`Scope.pending`）
* 指すテーブルの行が期限で消えうる外部キー（`gone`）。確認の後に消えた行を、指す行が残りうる
* スクリプトの前の行が、読む時によって違いうるテーブルのもの（`Steady`） -/
def KeysStand (S : Meaning → Tables) (T0 : String → List Stored) (gone : List String) (s : Scope) (st : State) : Prop :=
  ∀ t ∈ s.tables, ∀ k ∈ keysOf s.known true t.name [] [] s.keys, s.pending t k = false → (s.keyCheck t k).isSome = true → Steady S T0 t.name → Firm S T0 gone k → KeepsKey T0 s t k st

variable {gone : List String}

theorem check_seen : (s.keyCheck t k).isSome = true ↔ ∀ r, k.refers = some r → (s.columns? r.1).isSome = true := by
  unfold Scope.keyCheck
  cases k.refers with
  | none => simp
  | some r => simp

/-- The same key of the same table, seen from another place of the script. -/
theorem KeepsKey.seen {u : ScopeTable} (h : KeepsKey T0 s u k st) (e1 : u.name = t.name) (e2 : u.cols = t.cols) (hs : ∀ r, k.refers = some r → s.columns? r.1 = s'.columns? r.1) : KeepsKey T0 s' t k st := by
  unfold KeepsKey KeyKept at h ⊢
  rw [e1, e2] at h
  refine h.imp id fun ⟨ks, h6, h7⟩ => ⟨ks, h6, ?_⟩
  cases e : k.refers with
  | none => rw [e] at h7; exact h7
  | some r =>
    rw [e] at h7
    obtain ⟨a, b, c, ⟨h8, h9⟩, h10⟩ := h7
    exact ⟨a, b, c, ⟨(hs r e).symm.trans h8, h9⟩, h10⟩

theorem carried (h : KeysStand S T0 gone s st) (hc : s.carriesKey s' t k = true) (hq : (s'.keyCheck t k).isSome = true) (ht : Steady S T0 t.name)
    (hr : Firm S T0 gone k) : KeepsKey T0 s' t k st := by
  simp only [Scope.carriesKey, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨u, hu, e1, e2⟩, h2⟩, h3⟩, h4⟩ := hc
  have hs : ∀ r, k.refers = some r → s.columns? r.1 = s'.columns? r.1 := fun r e => by rw [e] at h4; simpa using h4
  have hp : s.pending u k = false := by unfold Scope.pending at h3 ⊢; rw [e1]; exact h3
  exact (h u hu k (by rw [e1]; exact h2) hp (check_seen.2 fun r e => by rw [hs r e]; exact check_seen.1 hq r e) (by rw [e1]; exact ht) hr).seen e1 e2 hs

/-- 題名: 文の前で、在ると分かっているどのキーも行が守っていて、文がすることがエラーなく終わるなら、文の後でも、在ると分かっているどのキーも行が守る

文がすることが、確認を含めて `Scope.keysFollow` の検査を通ることだけを使う。行を加える文、変える文、消す文、テーブルを作る文、契約の結果を入れる文、ROLLBACK、条件の付いた文のどれにも当てはまる。除くものは
`KeysStand` に挙げてある。

変数:
* `s` — 文の前に見えるもの
* `s'` — 文の後に見えるもの
* `xs` — 文がすることと、そこで使う関数の意味
* `st` — 文の前の状態
* `st'` — 文の後の状態
* `S` — スクリプトの前のテーブルの内容
* `T0` — その行
* `gone` — 期限で行が消えうるテーブル
* `E` — テーブルが在るかどうか -/
theorem keys_follow {xs : List (Meaning × Command)} (hM : ∀ x ∈ xs, CheckMeant x.1) (hv : ∀ n, ofVariable n = true → Steady S T0 n) (h : s.keysFollow s' (xs.map (·.2)) = true)
    (hk : KeysStand S T0 gone s st) (hr : Script.Ev E S st xs (st', none)) : KeysStand S T0 gone s' st' := by
  intro t ht k hk' hp hq st1 st3
  have st2 : ∀ r, k.refers = some r → Steady S T0 r.1 := fun r e => (st3 r e).2.1
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h t ht) k (List.mem_eraseDups.2 hk')
  obtain ⟨ask, ha⟩ := Option.isSome_iff_exists.1 hq
  simp only [hp, ha, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.map_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp] at h1
  obtain ⟨⟨-, h3⟩, h4⟩ := h1
  have run (hc : Chain (fun M st c st' => Did M (S M) st c.bare st') st xs st') : KeepsKey T0 s' t k st' := by
    rcases h3 with ⟨h3, h5⟩ | h3
    · exact (chain_spared (ok := fun c => c.bare.sparesKey t k) (fun h h' => spares_did st1 h h') hc h5).holds (carried hk h3 hq st1 st3)
    · exact chain_asked (Ms := xs.map (·.1)) (fun M hm => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact hM x hx) st1 st2 ha hc (fun x hx => List.mem_map_of_mem hx) h3
  split at h4
  · rename_i e
    rw [List.findSome?_eq_none_iff] at e
    exact run (run_plain hr fun x hx => e _ (List.mem_map_of_mem hx))
  · rename_i f _
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h4
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h4
    obtain ⟨m1, m2⟩ := run_modes (hv f h5) hr fun x hx => by
      have := h6 x hx
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at this
      exact ⟨fun g hg => by have := this.1; rw [hg] at this; simpa using this, this.2⟩
    by_cases ho : Opened (st.content T0 f)
    · exact run (m1 ho)
    · exact (chain_spared (ok := fun c => c.staysKey s' t k) (fun h h' => stays_shut st1 st2 h h') (m2 ho) h8).holds (carried hk h7 hq st1 st3)

/-- 題名: 期限で行が消えても、行の残ったテーブルは、指すテーブルの行が消えない限り、どのキーも守り続ける

変数:
* `gone` — 行が消えうるテーブル
* `st` — 消える前の状態
* `st'` — 消えた後の状態
* `s` — そのとき見えるもの -/
theorem keys_lost (hk : KeysStand S T0 gone s st) (h1 : ∀ n, ∃ left : List Stored, left.Sublist (st.content T0 n) ∧ left.Perm (st'.content T0 n))
    (h2 : ∀ n, n ∉ gone → (st.content T0 n).Perm (st'.content T0 n)) : KeysStand S T0 gone s st' := by
  intro t ht k hk' hp hq st1 st3
  obtain ⟨left, a, b⟩ := h1 t.name
  exact Spared.holds ⟨.trans (.sub rfl a) (.perm b), fun r hr _ _ => .perm (h2 _ (st3 r hr).2.2)⟩ (hk t ht k hk' hp hq st1 st3)

/-! ## From one statement to the next -/

/-- What is seen of tables, columns and keys is all that `KeysStand` speaks of. -/
theorem KeysStand.sees (hk : KeysStand S T0 gone s st) (h1 : ∀ t ∈ s'.tables, ∃ u ∈ s.tables, u.name = t.name ∧ u.cols = t.cols) (h2 : s'.known = s.known) (h3 : s'.keys = s.keys)
    (h4 : s'.given = s.given) (h5 : s'.wrote = s.wrote) (h6 : ∀ n, (Analyzer.nameParts? n).isSome = true → s'.columns? n = s.columns? n) : KeysStand S T0 gone s' st := by
  intro t ht k hk' hp hq st1 st3
  obtain ⟨u, hu, e1, e2⟩ := h1 t ht
  have hs : ∀ r, k.refers = some r → s.columns? r.1 = s'.columns? r.1 := fun r e => (h6 _ (st3 r e).1).symm
  refine (hk u hu k (by rw [e1, ← h2, ← h3]; exact hk') ?_ (check_seen.2 fun r e => by rw [hs r e]; exact check_seen.1 hq r e) (by rw [e1]; exact st1) st3).seen e1 e2 hs
  unfold Scope.pending at hp ⊢
  rw [e1, ← h4, ← h5]; exact hp

theorem find_named {p : ScopeTable → Bool} {n : String} (hp : ∀ t : ScopeTable, t.name = n → p t = true) : ∀ ts : List ScopeTable, (ts.filter p).find? (·.name == n) = ts.find? (·.name == n)
  | [] => rfl
  | t :: ts => by
    by_cases e : t.name = n
    · rw [List.filter_cons_of_pos (hp t e), List.find?_cons_of_pos (by simpa using e), List.find?_cons_of_pos (by simpa using e)]
    · rw [List.filter_cons, List.find?_cons_of_neg (by simpa using e)]
      split
      · rw [List.find?_cons_of_neg (by simpa using e)]; exact find_named hp ts
      · exact find_named hp ts

theorem KeysStand.nextJob (hk : KeysStand S T0 gone s st) : KeysStand S T0 gone s.nextJob st :=
  hk.sees (fun t ht => ⟨t, (List.mem_filter.1 ht).1, rfl, rfl⟩) rfl rfl rfl rfl fun n hn => by
    unfold Scope.columns? Scope.table? Scope.nextJob
    dsimp only
    rw [find_named fun t e => by simp [e, hn]]

theorem KeysStand.unzoned (hk : KeysStand S T0 gone s st) : KeysStand S T0 gone s.unzoned st := by
  unfold Scope.unzoned
  split
  · exact hk
  · refine hk.sees (fun t ht => ?_) rfl rfl rfl rfl fun n _ => ?_
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ⟨u, hu, rfl, rfl⟩
    · unfold Scope.columns? Scope.table?
      dsimp only
      rw [List.find?_map]
      show (Option.map _ (Option.map _ (s.tables.find? (·.name == n)))).or _ = _
      cases s.tables.find? (·.name == n) <;> rfl

/-- 題名: 読めたどの文も、在ると分かっているキーを、行が守ったままにする

文の後に、破りうるどのキーも確かめる ASSERT が続くからである。確かめていないキーを破りうる文は、読み取りが断る。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `xs` — 文がすることと、そこで使う関数の意味
* `S` — スクリプトの前のテーブルの内容
* `T0` — その行
* `gone` — 期限で行が消えうるテーブル
* `E` — テーブルが在るかどうか
* `st` — 文の前の状態
* `st'` — 文の後の状態 -/
theorem item_keys {env : Env} {it : Script.Item} {m : Proto.Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) {xs : List (Meaning × Command)} (hx : xs.map (·.2) = x.1)
    (hM : ∀ x ∈ xs, CheckMeant x.1) (hv : ∀ n, ofVariable n = true → Steady S T0 n) (hk : KeysStand S T0 gone s st) (hr : Script.Ev E S st xs (st', none)) : KeysStand S T0 gone x.2 st' := by
  obtain ⟨_, _, _, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  exact (keys_follow hM hv (by rw [hx]; exact p.keyed) hk hr).unzoned.sees (fun t ht => ⟨t, ht, rfl, rfl⟩) rfl rfl rfl rfl fun _ _ => rfl

/-- 題名: 読めた文の後で見えるテーブルの、在るかもしれないどのキーも、確かめる問い合わせを作れる。契約の述べる処理の途中にあるキーは除く

外部キーなら、指すテーブルの列が見えるということである。見えなければ、文を断る（`Scope.unseenRefs`）。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `t` — 見えるテーブル。例: `p.mart.orders`
* `k` — そのキー -/
theorem item_seen {env : Env} {it : Script.Item} {m : Proto.Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) {t : ScopeTable} (ht : t ∈ x.2.tables) {k : TableKey}
    (hk : k ∈ keysOf x.2.known true t.name [] [] x.2.keys) (hp : x.2.pending t k = false) : ∀ r, k.refers = some r → (x.2.columns? r.1).isSome = true := by
  obtain ⟨_, _, _, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have key : ∀ t ∈ z.2.tables, ∀ k ∈ keysOf z.2.known true t.name [] [] z.2.keys, z.2.pending t k = false → (z.2.keyCheck t k).isSome = true := by
    intro t ht k hk hp
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 p.keyed t ht) k (List.mem_eraseDups.2 hk)
    rw [hp, Bool.false_or] at h1
    cases e : z.2.keyCheck t k with
    | none => rw [e] at h1; cases h1
    | some _ => rfl
  replace ht : t ∈ z.2.unzoned.tables := ht
  intro r hr
  show (z.2.unzoned.columns? r.1).isSome = true
  unfold Scope.unzoned at ht ⊢
  split at ht
  · rename_i hz
    rw [ite_eq_left hz]
    exact check_seen.1 (key t ht k (by unfold Scope.unzoned at hk; rw [ite_eq_left hz] at hk; exact hk) (by unfold Scope.unzoned at hp; rw [ite_eq_left hz] at hp; exact hp)) r hr
  · rename_i hz
    rw [ite_eq_right hz]
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have h2 := check_seen.1 (key u hu k (by unfold Scope.unzoned at hk; rw [ite_eq_right hz] at hk; exact hk) (by unfold Scope.unzoned at hp; rw [ite_eq_right hz] at hp; exact hp)) r hr
    revert h2
    unfold Scope.columns? Scope.table?
    dsimp only
    rw [List.find?_map]
    simp only [Option.isSome_or, Option.isSome_map]
    exact id

/-! ## Before the first statement and after the last -/

theorem asks_quiet {xs : List (Meaning × Command)} (hq : ∀ x ∈ xs, ∃ q, x.2 = .assert q) (hr : Script.Ev E S st xs (st', none)) : st' = st := by
  induction xs with
  | nil => cases hr; rfl
  | cons x xs ih =>
    obtain ⟨M, c⟩ := x
    obtain ⟨q, rfl⟩ := hq _ List.mem_cons_self
    cases hr with
    | next h1 h2 =>
      cases step_did h1 rfl with
      | wrote => exact ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h2
      | same h => cases h
      | dropped h => cases h

theorem asks_hold (ht : Steady S T0 t.name) (hr' : ∀ r, k.refers = some r → Steady S T0 r.1) {ask : Command} (ha : s.keyCheck t k = some ask) {xs : List (Meaning × Command)}
    (hM : ∀ x ∈ xs, CheckMeant x.1) (hq : ∀ x ∈ xs, ∃ q, x.2 = .assert q) (hr : Script.Ev E S st xs (st', none)) (hx : ask ∈ xs.map (·.2)) : KeepsKey T0 s t k st := by
  induction xs with
  | nil => cases hx
  | cons x xs ih =>
    obtain ⟨M, c⟩ := x
    obtain ⟨q, rfl⟩ := hq _ List.mem_cons_self
    cases hr with
    | next h1 h2 =>
      cases step_did h1 rfl with
      | same h => cases h
      | dropped h => cases h
      | wrote h =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact declared_key_asked (hM _ List.mem_cons_self) ha (content := State.content T0 st) (fun n hn rows h' => by
            rcases List.mem_cons.1 hn with rfl | hn
            · exact content_read ht h'
            · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
              exact content_read (hr' r (Option.mem_toList.1 hr)) h') h
        · exact ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)) (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h2 hx

theorem keyCheck_assert {ask : Command} (h : s.keyCheck t k = some ask) : ∃ q, ask = .assert q := by
  unfold Scope.keyCheck at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩

/-- 題名: 最初の文の前の確認を通れば、実行の前に在ったどのキーも、行が守っている。ただし、パイプラインが変えたテーブルを指さないキーは、実行の前の行が守っていたとする

パイプラインが変えたテーブルを指すキーについては、何も仮定しない。

変数:
* `s` — 最初の文の前に見えるもの
* `changed` — パイプラインが変えたテーブルと、行が期限で消えうる、自分のテーブル
* `xs` — 最初の文の前の確認と、そこで使う関数の意味
* `S` — スクリプトの前のテーブルの内容
* `T0` — その行
* `gone` — 期限で行が消えうるテーブル
* `E` — テーブルが在るかどうか
* `st` — 確認の前の状態
* `st'` — 確認の後の状態 -/
theorem first_keys {changed : List String} {xs : List (Meaning × Command)} (hx : xs.map (·.2) = s.firstChecks changed) (hM : ∀ x ∈ xs, CheckMeant x.1)
    (hb : ∀ t ∈ s.tables, ∀ k ∈ keysOf s.known true t.name [] [] s.keys, k.refers.any (changed.contains ·.1) = false → KeepsKey T0 s t k st)
    (hr : Script.Ev E S st xs (st', none)) : KeysStand S T0 gone s st' := by
  have quiet : ∀ x ∈ xs, ∃ q, x.2 = .assert q := fun x hx' => by
    have := List.mem_map_of_mem (f := (·.2)) hx'
    rw [hx] at this
    obtain ⟨t, _, h⟩ := List.mem_flatMap.1 this
    obtain ⟨k, _, h⟩ := List.mem_filterMap.1 h
    split at h
    · exact keyCheck_assert h
    · cases h
  intro t ht k hk _ hq st1 st3
  cases asks_quiet quiet hr
  by_cases hc : k.refers.any (changed.contains ·.1) = true
  · obtain ⟨ask, ha⟩ := Option.isSome_iff_exists.1 hq
    refine asks_hold st1 (fun r e => (st3 r e).2.1) ha hM quiet hr ?_
    rw [hx]
    exact List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨k, List.mem_eraseDups.2 hk, by rw [hc]; exact ha⟩⟩
  · exact hb t ht k hk (Bool.eq_false_iff.2 hc)

/-- 題名: 最後の文の後の確認を通れば、プロジェクトのほかの要素が、残るテーブルに宣言するキーも、行が守っている

キーの列がテーブルに無いものと、指すテーブルの列が見えないものは除く。どちらも、外で確かめる前提として挙げる（`Translate.keyPremises`）。

変数:
* `s` — 最後の文の後に見えるもの
* `late` — ほかの要素が宣言するキーと、そのテーブル
* `n` — テーブルの名前
* `t` — そのテーブル
* `k` — そのキー
* `xs` — 最後の文の後の確認と、そこで使う関数の意味
* `S` — スクリプトの前のテーブルの内容
* `T0` — その行
* `gone` — 期限で行が消えうるテーブル
* `E` — テーブルが在るかどうか
* `st` — 確認の前の状態
* `st'` — 確認の後の状態 -/
theorem last_keys {late : List (String × TableKey)} {xs : List (Meaning × Command)} (hx : xs.map (·.2) = s.lastChecks late) (hM : ∀ x ∈ xs, CheckMeant x.1)
    (hk : KeysStand S T0 gone s st) (hg : s.given = []) (hr : Script.Ev E S st xs (st', none)) :
    KeysStand S T0 gone s st' ∧ ∀ n k, (n, k) ∈ late → ∀ t, s.table? n = some t → t.hasColumns k.columns = true → (s.keyCheck t k).isSome = true → Steady S T0 t.name → Firm S T0 gone k → KeepsKey T0 s t k st' := by
  have quiet : ∀ x ∈ xs, ∃ q, x.2 = .assert q := fun x hx' => by
    have := List.mem_map_of_mem (f := (·.2)) hx'
    rw [hx] at this
    obtain ⟨y, _, h⟩ := List.mem_filterMap.1 this
    split at h
    · cases h
    · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.1 h; exact keyCheck_assert h
  cases asks_quiet quiet hr
  refine ⟨hk, fun n k hl t ht hc hq st1 st3 => ?_⟩
  have hn : t.name = n := by simpa using List.find?_some ht
  by_cases h : (keysOf s.known true n [] [] s.keys).contains k = true
  · exact hk t (List.mem_of_find?_eq_some ht) k (by rw [hn]; simpa using h) (by unfold Scope.pending; rw [hg]; rfl) hq st1 st3
  · obtain ⟨ask, ha⟩ := Option.isSome_iff_exists.1 hq
    refine asks_hold st1 (fun r e => (st3 r e).2.1) ha hM quiet hr ?_
    rw [hx]
    refine List.mem_filterMap.2 ⟨(n, k), hl, ?_⟩
    rw [Bool.eq_false_iff.2 h, ht]
    simp [Option.filter, hc, ha]

end Flowtract.GoogleSql.Tree
