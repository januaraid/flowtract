import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceAssign — the statements that give variables their values

One read assignment gives a list of variables their values, whatever its query looks like (`sim_assign`). What is asked of the query is that it computes certain expressions (`Computes`).

* `sim_sets` — `SET x = e`.
* `sim_fields` — `SET (a, b) = e`.
* `sim_declares` — `DECLARE a, b T DEFAULT e`. The reference computes `e` once for each variable and lets each of them have a time of its own; one statement is read for each name (`GivesOne`), so that the values may differ
  (`RAND()`) and the times too (`CURRENT_TIMESTAMP()`). No page says that the two values are equal; on 2026-12-28 they were, once each.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : Writes} {Γ : Scene} {m : Memory} {s : State} {R : Parts α}
  {Can : α → Nat → Meaning → Prop}

/-! ## The state after an assignment -/

/-- The table row of several variables takes the values as they are, or refuses them. -/
theorem write_held : ∀ {cs : List Col} {vs ws : List Value}, (∀ c ∈ cs, c.type.sql?.isSome = true ∧ Steady c.type) → vs.length = cs.length →
    Core.Row.write (List.zipWith heldAs (cs.map (·.type)) vs) (cs.filterMap fun c => (heldIn c.type).sql?) = some ws → ws = List.zipWith heldAs (cs.map (·.type)) vs
  | [], [], ws, _, _, h => by simpa [Core.Row.write, Core.Datum.writeFields] using h.symm
  | c :: cs, v :: vs, ws, hc, hl, h => by
    obtain ⟨h1, h2⟩ := hc c List.mem_cons_self
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql h1)
    simp only [List.map_cons, List.zipWith_cons_cons, List.filterMap_cons, hu, Core.Row.write] at h
    obtain ⟨y, zs, rfl, h3, h4⟩ := writeFields_cons h
    have e := h2 v u [y] hu h3
    cases e
    have := write_held (fun c hm => hc c (List.mem_cons_of_mem _ hm)) (by simpa using hl) h4
    simp [this]

theorem put_scope : ∀ (l : List (String × Value)) (vs : List Var), (l.foldl (fun vs x => assign x.1 x.2 vs) vs).map (fun x => (x.name, x.type, x.limit)) = vs.map fun x => (x.name, x.type, x.limit)
  | [], _ => rfl
  | _ :: l, vs => (put_scope l _).trans (assign_scope vs)

theorem scope_names {l l' : List Var} (h : l.map (fun x => (x.name, x.type, x.limit)) = l'.map fun x => (x.name, x.type, x.limit)) : l.map (·.name) = l'.map (·.name) := by
  have := congrArg (List.map (·.1)) h
  simpa [List.map_map, Function.comp_def] using this

/-- Names that are given once each get the value at their place, the others keep theirs. -/
theorem put_mem : ∀ {l : List (String × Value)} {vs : List Var}, (l.map (·.1)).Nodup → (vs.map (·.name)).Nodup → ∀ y ∈ l.foldl (fun vs x => assign x.1 x.2 vs) vs,
    ∃ x ∈ vs, y.name = x.name ∧ y.type = x.type ∧ y.value = (l.lookup x.name).getD x.value
  | [], _, _, _, y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: l, vs, hd, hv, y, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    obtain ⟨x, h1, h2, h3, h4⟩ := put_mem (vs := assign a.1 a.2 vs) hd.2 (by rw [scope_names (assign_scope vs)]; exact hv) y h
    obtain ⟨z, h5, h6, h7, h8⟩ := assign_mem hv x h1
    refine ⟨z, h5, h2.trans h6, h3.trans h7, ?_⟩
    rw [h4, h6, h8, List.lookup_cons]
    by_cases hk : z.name = a.1
    · have : l.lookup z.name = none := lookup_none.2 (by rw [hk]; exact hd.1)
      rw [this, hk, beq_self_eq_true, ite_eq_left rfl]; rfl
    · rw [beq_eq_false_iff_ne.2 hk, ite_eq_right hk]
where
  lookup_none {l : List (String × Value)} {n : String} : l.lookup n = none ↔ n ∉ l.map (·.1) := by
    rw [List.lookup_eq_none_iff]
    exact ⟨fun h hm => by obtain ⟨p, h1, h2⟩ := List.mem_map.1 hm; exact absurd (h p h1) (by simp [h2]),
      fun h p h1 => by simpa using fun e : n = p.1 => h (e ▸ List.mem_map_of_mem h1)⟩

/-- 意味: 変数 `ns` に、型 `ts` の値 `vs` を入れたときの、変数のテーブルの内容。 -/
def cells (ns : List String) (ts : List Ty) (vs : List Value) : State := ns.zip ((List.zipWith heldAs ts vs).map fun v => some [[v]])

theorem More.overAll {st st' : State} {E : String → Option Bool} (hc : ∀ n, P n = true → st.lookup n = none) (h : st.More P E S st') : ∀ {l : State}, (∀ x ∈ l, P x.1 = true) → st.More P E S (l ++ st')
  | [], _ => h
  | (n, _) :: _, hl => More.over (More.overAll hc h fun x hx => hl x (List.mem_cons_of_mem _ hx)) (hl _ List.mem_cons_self) (hc n (hl _ List.mem_cons_self))

theorem cells_lookup : ∀ {ns : List String} {ts : List Ty} {vs : List Value} {n : String} {v : Value} {t : Ty}, (ns.zip vs).lookup n = some v → (ns.zip ts).lookup n = some t →
    (cells ns ts vs).lookup n = some (some [[heldAs t v]])
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _ :: _, _, _, _, _, h => by simp at h
  | k :: ns, u :: ts, w :: vs, n, v, t, h, h' => by
    simp only [List.zip_cons_cons, List.lookup_cons, cells, List.zipWith_cons_cons, List.map_cons] at h h' ⊢
    split at h
    · rename_i e
      simp only [e] at h' ⊢
      cases h; cases h'; rfl
    · rename_i e
      simp only [e] at h' ⊢
      exact cells_lookup h h'

theorem lookup_zip_none {β : Type} : ∀ {ns : List String} {vs : List β} {n : String}, vs.length = ns.length → (ns.zip vs).lookup n = none → n ∉ ns
  | [], _, _, _, _ => List.not_mem_nil
  | _ :: _, [], _, h, _ => by simp at h
  | k :: ns, v :: vs, n, hl, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h
    · rename_i e
      have := lookup_zip_none (by simpa using hl) h
      simpa [beq_eq_false_iff_ne.1 e] using this

/-- 意味: 変数 `ns` が、どれも見えて、列 `cs` の型であること。 -/
def Typed? (V : Scope) (ns : List String) (cs : List Col) : Prop := cs.length = ns.length ∧ ∀ n t, (ns.zip (cs.map (·.type))).lookup n = some t → ∃ l, (n, t, l) ∈ V

theorem Like.puts (h : Like W S P wr Γ m s) {ns : List String} {cs : List Col} {vs : List Value} (hd : ns.Nodup) (hs : Typed? Γ.vars ns cs) (hp : ∀ n ∈ ns, P n = true) (hl : vs.length = cs.length) :
    Like W S P wr Γ (m.put (ns.zip vs)) (cells ns (cs.map (·.type)) vs ++ s) := by
  have hln : vs.length = ns.length := hl.trans hs.1
  refine ⟨More.overAll h.clean h.tables fun x hx => hp _ (List.of_mem_zip hx).1, h.clean, (put_scope _ m.vars).trans h.scope, h.names, fun y hy => ?_, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := put_mem (by rw [List.map_fst_zip (by omega)]; exact hd) h.nodup y hy
  obtain ⟨h5, h6⟩ := h.vars x h1
  refine ⟨by rw [h2]; exact h5, ?_⟩
  rw [h2, h3, h4, lookup_app]
  cases hv : (ns.zip vs).lookup x.name with
  | some v =>
    obtain ⟨t, ht⟩ : ∃ t, (ns.zip (cs.map (·.type))).lookup x.name = some t := by
      cases ht : (ns.zip (cs.map (·.type))).lookup x.name with
      | some t => exact ⟨t, rfl⟩
      | none =>
        have h7 := lookup_zip_none (by simpa using hs.1) ht
        have h8 : (x.name, v) ∈ ns.zip vs := by
          have := List.lookup_eq_some_iff.1 hv
          obtain ⟨_, _, e, _⟩ := this; rw [e]; simp
        exact absurd (List.of_mem_zip h8).1 h7
    obtain ⟨l, h7⟩ := hs.2 _ _ ht
    have e : x.type = t := (Prod.mk.inj (one_type h.names (by rw [← h.scope]; exact List.mem_map_of_mem h1) h7)).1
    rw [cells_lookup hv ht, e]; rfl
  | none =>
    have h7 : (cells ns (cs.map (·.type)) vs).lookup x.name = none := List.lookup_eq_none_iff.2 fun p hp' => by
      have h8 := (List.of_mem_zip hp').1
      have h9 := lookup_zip_none hln hv
      simpa using fun e : x.name = p.1 => h9 (e ▸ h8)
    rw [h7]; exact h6

/-! ## What the read statement does -/

/-- 意味: 書かれた代入の値かエラーが `r` のとき、読んだ代入 `a` が、同じ値を持たせうるか、失敗しうること。 -/
def Gives (N : Meaning) (T : Tables) (a : Assign) (r : Except Err (List Value)) : Prop :=
  (∃ vs us, r = .ok vs ∧ vs.length = a.cols.length ∧ Stmt.Ev N T a.query (.ok [us]) ∧ RestAll (a.cols.map (·.type)) us vs) ∨ (∃ x, Stmt.Ev N T a.query (.error x)) ∨
    ∃ vs, Stmt.Ev N T a.query (.ok [vs]) ∧ Core.Row.write (List.zipWith heldAs (a.cols.map (·.type)) vs) a.held.types = none

/-- **What the query of a read assignment has to do**, whatever it looks like: it computes the expressions `es`, one for each variable. An error of one of them has to be seen only where the others have a result, since
a query that computes one after the other permits nothing where one of them permits nothing. -/
def Computes (a : Assign) (es : List Expr) : Prop := ∀ (N : Meaning) (T : Tables),
  (∀ vs, Exprs.Ev N (.mk T []) .empty .empty es (.ok vs) → Stmt.Ev N T a.query (.ok [vs])) ∧
    ((∀ e ∈ es, ∃ r, Expr.Ev N (.mk T []) .empty .empty e r) → ∀ x, Exprs.Ev N (.mk T []) .empty .empty es (.error x) → ∃ y, Stmt.Ev N T a.query (.error y))

/-- 題名: 1 行だけの走査から、書かれた式を並べて返す問い合わせは、その式を計算する

変数:
* `ns` — 変数の名前
* `cs` — 列
* `es` — 式
* `g` — 走査の列 -/
theorem Computes.plain {ns : List String} {cs : List Col} {es : List Expr} {g : Head} (hi : (cs.map (·.id)).Nodup) (hl : es.length = cs.length) (ht : ∀ c ∈ cs, c.type.sql?.isSome = true) :
    Computes ⟨ns, cs, es, .singleRow g⟩ es := fun N T =>
  ⟨fun _ h => (Assign.query_iff hi hl ht).2 ⟨.empty, .singleRow, h⟩, fun _ x h => ⟨x, .err (.projectErr .singleRow (.err List.mem_cons_self (by rw [List.map_snd_zip (Nat.le_of_eq hl)]; exact h)))⟩⟩

theorem held_types (a : Assign) : a.held.types = a.cols.filterMap fun c => (heldIn c.type).sql? := by
  simp [Assign.held, Stmt.types, heldCol, List.filterMap_map, Function.comp_def]

/-- A statement that gives what is written ends as the written one does, or fails. -/
theorem gives_ends {a : α} {b : Assign} (hs : R.stmt a = .set b) (hc : ∀ c ∈ b.cols, c.type.sql?.isSome = true ∧ Steady c.type) {r : Except Err (List Value)}
    (h : Gives ((R.meaning a).reading (s.values (R.vars a))) (s.tables (S (R.meaning a))) b r) :
    (∃ vs, r = .ok vs ∧ vs.length = b.cols.length ∧ (Flow.stmt a .done).Ends (reads R W.there S) s (.on (cells b.tables (b.cols.map (·.type)) vs ++ s))) ∨
      ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u) := by
  have fail : ∀ {x}, Original.Step (R.meaning a) (R.vars a) W.there (S (R.meaning a)) s (.set b) (.error x) → ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u) :=
    fun h => ⟨s, ends_stmt.2 ⟨rfl, .inl ⟨_, by rw [hs]; exact h⟩⟩⟩
  rcases h with ⟨vs, us, rfl, hl, h1, h0⟩ | ⟨x, h1⟩ | ⟨vs, h1, h2⟩
  · cases hw : Core.Row.write (List.zipWith heldAs (b.cols.map (·.type)) vs) b.held.types with
    | none => exact .inr (fail (.unfit h1 h0 hw))
    | some ws =>
      have e := write_held hc hl (held_types b ▸ hw)
      subst e
      exact .inl ⟨vs, rfl, hl, ends_stmt.2 (show Original.Step _ _ _ _ _ _ _ by rw [hs]; exact .set h1 h0 hw)⟩
  · exact .inr (fail (.setErr h1))
  · exact .inr (fail (.unfit h1 (restAll_same _ _) h2))

/-- **The leaf of every assignment.** The written statement takes a time, gets values or an error (`Q`), and puts the values in (`f`); the read statement gives the same (`Gives`).

題名: 書かれた文が、ある時刻に、値を得て変数に入れるか失敗するだけのもので、読んだ代入が、選べる意味の下で同じ値を入れるか失敗しうるなら、読んだ文は、書かれた文のすることを許す

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `b` — 読んだ代入
* `c` — 書かれた文
* `Q` — 時刻と状態ごとの、書かれた値かエラー
* `f` — 値を入れた後の状態 -/
theorem sim_assign {Γ' : Scene} {a : α} {b : Assign} {c : Code} {Q : Nat → Memory → Except Err (List Value) → Prop} {f : Memory → List Value → Memory} (hs : R.stmt a = .set b)
    (hc : ∀ c ∈ b.cols, c.type.sql?.isSome = true ∧ Steady c.type)
    (run : ∀ {m s}, Like W S P wr Γ m s → ∀ n o, ((∀ t, o ≠ .on t) ∧ ¬ o.halts) ∨ (c.Run W n m o → ∃ k, m.now ≤ k ∧ ∃ r, Q k m r ∧
      ((∃ vs, r = .ok vs ∧ o = .on (f (m.at k) vs)) ∨ ∃ x t, r = .error x ∧ t.now = k ∧ o = .failed t)))
    (gives : ∀ {m s}, Like W S P wr Γ m s → ∀ k r, Q k m r → ∃ M, Can a (m.at k).clock M ∧ Gives (M.reading (s.values (R.vars a))) (s.tables (S M)) b r)
    (keep : ∀ {m s}, Like W S P wr Γ m s → ∀ k vs, vs.length = b.cols.length → Like W S P wr Γ' (f (m.at k) vs) (cells b.tables (b.cols.map (·.type)) vs ++ s) ∧ (f (m.at k) vs).now = k ∧ (f (m.at k) vs).saved = m.saved) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ') (readsAny Can R W.there S) c (.stmt a .done) := by
  rintro n m s ⟨h, hl⟩
  have ends : ∀ k r, m.now ≤ k → Q k m r → (∃ vs, r = .ok vs ∧ vs.length = b.cols.length ∧
      (readsAny Can R W.there S).Ends (.stmt a .done) s (.on (cells b.tables (b.cols.map (·.type)) vs ++ s.1, (m.at k).clock))) ∨ ∃ u, (readsAny Can R W.there S).Ends (.stmt a .done) s (.fail u) := by
    intro k r hk hq
    obtain ⟨M, hM, h1⟩ := gives h k r hq
    rcases gives_ends (W := W) (R := Parts.under R fun _ => M) hs hc h1 with ⟨vs, h2, h3, h4⟩ | ⟨u, h4⟩
    · exact .inl ⟨vs, h2, h3, ends_any hM (Memory.later hl hk).1 h4⟩
    · exact .inr ⟨(u, (m.at k).clock), ends_any hM (Memory.later hl hk).1 h4⟩
  constructor
  · intro t ht
    rcases run h n (.on t) with h1 | h1
    · exact absurd rfl (h1.1 t)
    · obtain ⟨k, hk, r, hq, ⟨vs, rfl, e⟩ | ⟨_, _, _, _, e⟩⟩ := h1 ht
      · cases e
        rcases ends k _ hk hq with ⟨_, e, h2, h3⟩ | h3
        · cases e
          obtain ⟨h4, h5, h6⟩ := keep h k vs h2
          have e : (f (m.at k) vs).clock = (m.at k).clock := by unfold Memory.clock; rw [h5, h6]; rfl
          exact .inl ⟨_, h3, h4, Nat.le_of_eq e.symm, by rw [e, h5]; exact (Memory.later hl hk).2⟩
        · exact .inr h3
      · cases e
  · intro o ht ho
    rcases run h n o with h1 | h1
    · exact absurd ho h1.2
    · obtain ⟨k, hk, r, hq, ⟨vs, rfl, e⟩ | ⟨x, _, rfl, _, _⟩⟩ := h1 ht
      · subst e; exact ho.elim
      · rcases ends k _ hk hq with ⟨_, e, _, _⟩ | h3
        · cases e
        · exact h3

/-! ### From the expressions to the statement -/

theorem write_none : ∀ {cs : List Col} {vs : List Value} {c : Col} {v : Value}, (∀ c ∈ cs, c.type.sql?.isSome = true) → (c, v) ∈ cs.zip vs → Unfit c.type v →
    Core.Row.write (List.zipWith heldAs (cs.map (·.type)) vs) (cs.filterMap fun c => (heldIn c.type).sql?) = none
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | k :: cs, w :: vs, c, v, hc, h, ⟨u, hu, hn⟩ => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (heldIn_sql (hc k List.mem_cons_self))
    simp only [List.map_cons, List.zipWith_cons_cons, List.filterMap_cons, ht]
    cases hw : Core.Row.write (heldAs k.type w :: List.zipWith heldAs (cs.map (·.type)) vs) (t :: cs.filterMap fun c => (heldIn c.type).sql?) with
    | none => rfl
    | some ys =>
      obtain ⟨y, zs, _, h1, h2⟩ := writeFields_cons hw
      rcases List.mem_cons.1 h with e | h
      · cases e; cases ht.symm.trans hu
        exact absurd (hn.symm.trans h1) nofun
      · have := write_none (fun c hm => hc c (List.mem_cons_of_mem _ hm)) h ⟨u, hu, hn⟩
        exact absurd (this.symm.trans h2) nofun

/-- Where every expression has a result, there is a row, or an error of one of them. -/
theorem row_or_error {N : Meaning} {T : Tables} {c : Col} {e : Expr} {v : Value} : ∀ {es : List Expr} {cs : List Col}, (∀ e ∈ es, ∃ r, Expr.Ev N (.mk T []) .empty .empty e r) → es.length = cs.length →
    (c, e) ∈ cs.zip es → Expr.Ev N (.mk T []) .empty .empty e (.ok v) →
    (∃ vs, Exprs.Ev N (.mk T []) .empty .empty es (.ok vs) ∧ vs.length = cs.length ∧ (c, v) ∈ cs.zip vs) ∨ ∃ x, Exprs.Ev N (.mk T []) .empty .empty es (.error x)
  | [], [], _, _, h, _ => by simp at h
  | a :: es, k :: cs, hr, hl, h, hv => by
    have rest : ∀ {es : List Expr}, (∀ e ∈ es, ∃ r, Expr.Ev N (.mk T []) .empty .empty e r) → (∃ vs, Exprs.Ev N (.mk T []) .empty .empty es (.ok vs) ∧ vs.length = es.length) ∨ ∃ x, Exprs.Ev N (.mk T []) .empty .empty es (.error x) := by
      intro es
      induction es with
      | nil => exact fun _ => .inl ⟨[], .nil, rfl⟩
      | cons a es ih =>
        intro h
        obtain ⟨r, hr⟩ := h a List.mem_cons_self
        match r, hr, ih fun e he => h e (List.mem_cons_of_mem _ he) with
        | .error x, hr, _ => exact .inr ⟨x, .err List.mem_cons_self hr⟩
        | .ok v, hr, .inl ⟨vs, h1, h2⟩ => exact .inl ⟨v :: vs, .cons hr h1, by simp [h2]⟩
        | .ok _, _, .inr ⟨x, h1⟩ => cases h1 with | err hm h1 => exact .inr ⟨x, .err (List.mem_cons_of_mem _ hm) h1⟩
    have hr' : ∀ e ∈ es, ∃ r, Expr.Ev N (.mk T []) .empty .empty e r := fun e he => hr e (List.mem_cons_of_mem _ he)
    have hl' : es.length = cs.length := by simpa using hl
    rcases List.mem_cons.1 h with e | h
    · cases e
      rcases rest hr' with ⟨vs, h1, h2⟩ | ⟨x, h1⟩
      · exact .inl ⟨v :: vs, .cons hv h1, by simp [h2, hl'], List.mem_cons_self⟩
      · cases h1 with | err hm h1 => exact .inr ⟨x, .err (List.mem_cons_of_mem _ hm) h1⟩
    · obtain ⟨r, h0⟩ := hr a List.mem_cons_self
      cases r with
      | error x => exact .inr ⟨x, .err List.mem_cons_self h0⟩
      | ok w =>
        rcases row_or_error hr' hl' h hv with ⟨vs, h1, h2, h3⟩ | ⟨x, h1⟩
        · exact .inl ⟨w :: vs, .cons h0 h1, by simp [h2], List.mem_cons_of_mem _ h3⟩
        · cases h1 with | err hm h1 => exact .inr ⟨x, .err (List.mem_cons_of_mem _ hm) h1⟩

/-- One refused value refuses the whole statement, whatever was written. -/
theorem gives_refused {N : Meaning} {T : Tables} {b : Assign} {es : List Expr} (hb : Computes b es) (ht : ∀ c ∈ b.cols, c.type.sql?.isSome = true) (hl : es.length = b.cols.length)
    (hr : ∀ e ∈ es, ∃ r, Expr.Ev N (.mk T []) .empty .empty e r) {c : Col} {e : Expr} (hm : (c, e) ∈ b.cols.zip es) (h : Refused N T c.type e) (r : Except Err (List Value)) : Gives N T b r := by
  rcases h with ⟨x, h⟩ | ⟨v, h1, h2⟩
  · exact .inr (.inl ((hb N T).2 hr x (.err (List.of_mem_zip hm).2 h)))
  · rcases row_or_error hr hl hm h1 with ⟨vs, h3, _, h5⟩ | ⟨x, h3⟩
    · exact .inr (.inr ⟨vs, (hb N T).1 vs h3, by rw [held_types]; exact write_none ht h5 h2⟩)
    · exact .inr (.inl ((hb N T).2 hr x h3))

/-! ## DECLARE -/

/-- 意味: DECLARE の値の式。DEFAULT が無ければ、NULL。 -/
def startValue (t : Ty) (value : Option Expr) : Expr := value.getD (.lit t .null false 0)

theorem Rises.le : ∀ {l : List Nat} {n k : Nat}, Rises n l k → n ≤ k
  | [], _, _, h => Nat.le_of_eq h.symm
  | _ :: _, _, _, h => Nat.le_trans h.1 h.2.le

/-- A value that is declared is one of the DEFAULT, or NULL. -/
theorem declared_given {u : Ty} {type : Option Ty} {l : Core.Conv} {value : Option Expr} {k : Nat} {x : Option (Except Err Value)}
    (h : match value with
      | none => ∃ x', Stored (type.getD default) none x' ∧ x = some x'
      | some e => ∃ M, W.At (m.at k) M ∧ W.Given M (m.at k) (type.getD e.type) l e x) (hc : type.or (value.map (·.type)) = some u) : ∃ N, W.At (m.at k) N ∧ W.Given N (m.at k) u l (startValue u value) x := by
  cases value with
  | none =>
    obtain ⟨z, h4, rfl⟩ := h
    have hty : type.getD default = u := by cases type <;> simp_all
    rw [hty] at h4
    exact (at_some W (m.at k)).imp fun N hN => ⟨hN, some (.ok none), .lit rfl, some (.ok none), rfl, z, h4, rfl⟩
  | some e =>
    have hty : type.getD e.type = u := by cases type <;> simpa using hc
    rw [← hty]; exact h

/-- **One read statement gives one variable the value of an expression.** The time of the statement, and so the meaning of its functions, is its own.

意味: 場所 `a` の文が、変数 `n` 1 つに、書かれた式 `e` の値を、型 `u` と制限 `l` に合わせて入れるものであること。読む変数と関数は書かれたもので、`e` の値が時刻によるときも、その時刻の意味を選べる。 -/
structure GivesOne (W : World) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (u : Ty) (l : Core.Conv) (e : Expr) (n : String) (a : α) : Prop where
  timely : W.Timely Γ (Can a) fun N m r => W.Given N m u l e (some r)
  sees : VarTypes.Sees (R.vars a) Γ
  reads : ∃ b e', R.stmt a = .set b ∧ b.tables = [n] ∧ b.cols.map (·.type) = [u] ∧ Computes b [e'] ∧ ∀ k M, Can a k M → Takes M u l e e'

/-- The statement gives its variable the value that the expression has at the time `j`, or it fails; whatever the variables that the scene does not name hold. -/
theorem GivesOne.ends {u : Ty} {l : Core.Conv} {e : Expr} {n : String} {a : α} (h : GivesOne W Can R Γ u l e n a) (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) (hq : u.sql?.isSome = true) (hy : Steady u)
    {s : State × Nat} (hL : Like W S P wr Γ m s.1) {j : Nat} (hk : s.2 ≤ (m.at j).clock) {x : Except Err Value} (hx : ∃ N, W.At (m.at j) N ∧ W.Given N (m.at j) u l e (some x)) :
    (∃ w, x = .ok w ∧ (readsAny Can R W.there S).Ends (.stmt a .done) s (.on (cells [n] [u] [w] ++ s.1, (m.at j).clock))) ∨ ∃ v, (readsAny Can R W.there S).Ends (.stmt a .done) s (.fail v) := by
  obtain ⟨N, hN, h1⟩ := hx
  obtain ⟨b, e', hs, hbt, hbc, hb, hT⟩ := h.reads
  obtain ⟨M, hM, hW⟩ := h.timely (m.at j) N hL.zone hL.saved hL.funs hN
  have hbl : b.cols.length = 1 := by simpa using congrArg List.length hbc
  have hbu : ∀ c ∈ b.cols, c.type = u := fun c hm => by simpa using (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ [u])
  have key : Gives (M.reading (s.1.values (R.vars a))) (s.1.tables (S M)) b (x.map fun v => [v]) := by
    rcases takes_ok (hL.at j) hS h.sees hP (hT _ M hM) (hW x h1) with ⟨w, y, rfl, h2, h0⟩ | h2
    · exact .inl ⟨[w], [y], rfl, hbl.symm, (hb _ _).1 _ (.cons h2 .nil), hbc ▸ restAll_one h0⟩
    · match hbs : b.cols, hbl with
      | [c], _ =>
        refine gives_refused hb (fun c hm => by rw [hbu c hm]; exact hq) (by simp [hbl]) (fun e he => ?_) (c := c) (e := e') (by simp [hbs]) (by rw [hbu c (by simp [hbs])]; exact h2) _
        cases List.mem_singleton.1 he
        rcases h2 with ⟨x, h2⟩ | ⟨v, h2, _⟩ <;> exact ⟨_, h2⟩
  rcases gives_ends (W := W) (R := Parts.under R fun _ => M) hs (fun c hm => by rw [hbu c hm]; exact ⟨hq, hy⟩) key with ⟨vs, h2, _, h4⟩ | ⟨u, h4⟩
  · match x, h2 with
    | .ok w, h2 =>
      cases h2
      refine .inl ⟨w, rfl, ?_⟩
      have := ends_any (Can := Can) hM hk h4
      rw [hbt, hbc] at this
      exact this
  · exact .inr ⟨_, ends_any hM hk h4⟩

/-- A new variable in its table, and the variable declared. -/
theorem Like.declared (h : Like W S P wr Γ m s) {n : String} {u : Ty} {l : Core.Conv} (v : Value) (hn : n ∉ Γ.vars.map (·.1)) (hPn : P n = true) :
    Like W S P wr { Γ with vars := (n, u, l) :: Γ.vars } (m.declare u l [(n, v)]) (cells [n] [u] [v] ++ s) where
  tables := More.overAll h.clean h.tables fun x hx => by cases List.mem_singleton.1 hx; exact hPn
  clean := h.clean
  scope := by simpa [Memory.declare] using h.scope
  names := List.nodup_cons.2 ⟨hn, h.names⟩
  vars := fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hPn, by simp [cells]⟩
    · obtain ⟨h1, h2⟩ := h.vars z hz
      have h3 : z.name ∉ [n] := fun hm => hn (by rw [← List.mem_singleton.1 hm, ← h.scope, List.map_map]; exact List.mem_map_of_mem (f := fun x : Var => x.name) hz)
      exact ⟨h1, by rw [lookup_app, cells, lookup_miss h3]; exact h2⟩
  funs := h.funs
  rest := h.rest
  saved := h.saved
  zone := h.zone
  wrote := h.wrote
  holds := h.holds

/-- The table of a variable that the scene does not name changes nothing for the scene. -/
theorem Like.aside (h : Like W S P wr Γ m s) {n : String} (u : Ty) (v : Value) (hn : n ∉ Γ.vars.map (·.1)) (hPn : P n = true) : Like W S P wr Γ m (cells [n] [u] [v] ++ s) :=
  { h with
    tables := More.overAll h.clean h.tables fun x hx => by cases List.mem_singleton.1 hx; exact hPn
    vars := fun z hz => by
      obtain ⟨h1, h2⟩ := h.vars z hz
      have h3 : z.name ∉ [n] := fun hm => hn (by rw [← List.mem_singleton.1 hm, ← h.scope, List.map_map]; exact List.mem_map_of_mem (f := fun x : Var => x.name) hz)
      exact ⟨h1, by rw [lookup_app, cells, lookup_miss h3]; exact h2⟩ }

theorem Rises.each : ∀ {l : List Nat} {n k : Nat}, Rises n l k → ∀ j ∈ l, n ≤ j ∧ j ≤ k
  | _ :: _, _, _, h, j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨h.1, h.2.le⟩
    · exact ⟨Nat.le_trans h.1 (h.2.each j hj).1, (h.2.each j hj).2⟩

/-- 題名: DECLARE は、変数の名前 1 つにつき、値を入れる文を 1 つ、名前の順に読むなら、変数がいくつあっても、値が時刻によっても、書かれた文のすることを許すか、失敗しうる。後では、その変数も見える

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `as` — 読んだ文の場所。名前 1 つに 1 つ
* `ns` — 変数の名前
* `u` — 変数の型
* `type` — 書かれた型
* `l` — 型に書かれた制限
* `value` — DEFAULT の式 -/
theorem sim_declares (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {as : List α} {ns : List String} {u : Ty} {type : Option Ty} {l : Core.Conv} {value : Option Expr}
    (hg : Each (GivesOne W Can R Γ u l (startValue u value)) ns as) (hc : type.or (value.map (·.type)) = some u) (hd : ns.Nodup) (hn : ∀ n ∈ ns, n ∉ Γ.vars.map (·.1)) (hPn : ∀ n ∈ ns, P n = true)
    (hq : u.sql?.isSome = true) (hy : Steady u) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ with vars := (ns.map fun n => (n, u, l)).reverse ++ Γ.vars }) (readsAny Can R W.there S) (.declare ns type l value) (as.foldr .stmt .done) := by
  rintro n m s ⟨h, hl⟩
  have hx : ∀ n ∈ ns, m.var? n = none := fun n hm => List.find?_eq_none.2 fun y hy1 => by
    have : y.name ∈ Γ.vars.map (·.1) := by rw [← h.scope, List.map_map]; exact List.mem_map_of_mem (f := fun x : Var => x.name) hy1
    simpa using fun e : y.name = n => hn n hm (e ▸ this)
  have key : ∀ o, (Code.declare ns type l value).Run W n m o → o = .unknown ∨ ∃ ss k, ss.length = ns.length ∧ Rises m.now ss k ∧ answered (W.Declared m ns ss type l value) (fun r o => match r with
      | .ok vs => o = .on ((m.at k).declare u l (ns.zip vs))
      | .error _ => o = .failed (m.at k)) o := by
    have key : ∀ below o, (Code.declare ns type l value).Step W below m o → o = .unknown ∨ ∃ ss k, ss.length = ns.length ∧ Rises m.now ss k ∧ answered (W.Declared m ns ss type l value) (fun r o => match r with
        | .ok vs => o = .on ((m.at k).declare u l (ns.zip vs))
        | .error _ => o = .failed (m.at k)) o := fun below o h1 => by
      have hd' : ¬ (ns.any (fun n => (m.var? n).isSome) = true ∨ ¬ ns.Nodup) := by simpa [hd] using fun n hm => by simp [hx n hm]
      simp only [Code.Step] at h1
      split at h1
      · exact .inl h1
      obtain ⟨ss, k, h2, h3, h4⟩ := h1
      refine .inr ⟨ss, k, h2, h3, h4.imp_left fun ⟨r, h5, h6⟩ => ⟨r, h5, ?_⟩⟩
      rw [hc] at h6
      cases r <;> exact h6
    cases n <;> exact key _
  -- the first statement can fail where one of the values is an error
  have fails : ∀ {ns : List String} {as : List α} {ss : List Nat} {xs : List (Option (Except Err Value))} {k : Nat} {x : Err}, Each (GivesOne W Can R Γ u l (startValue u value)) ns as → Rises m.now ss k →
      Each (fun (a : String × Nat) r => match value with
        | none => ∃ x, Stored (type.getD default) none x ∧ r = some x
        | some e => ∃ M, W.At (m.at a.2) M ∧ W.Given M (m.at a.2) (type.getD e.type) l e r) (ns.zip ss) xs → some (.error x) ∈ xs → ∃ v, (readsAny Can R W.there S).Ends (as.foldr .stmt .done) s (.fail v) := by
    intro ns as ss xs k x h1 h2 h3 h4
    obtain ⟨⟨n', j⟩, hj, h5⟩ : ∃ a ∈ ns.zip ss, ∃ N, W.At (m.at a.2) N ∧ W.Given N (m.at a.2) u l (startValue u value) (some (.error x)) := by
      generalize ns.zip ss = zs at h3
      clear h1 h2
      induction zs generalizing xs with
      | nil => match xs, h3 with | [], _ => cases h4
      | cons z zs ih =>
        match xs, h3 with
        | y :: xs, ⟨h5, h6⟩ =>
          rcases List.mem_cons.1 h4 with rfl | h4
          · exact ⟨z, List.mem_cons_self, declared_given h5 hc⟩
          · obtain ⟨a, h7, h8⟩ := ih h4 h6
            exact ⟨a, List.mem_cons_of_mem _ h7, h8⟩
    match ns, as, h1, hj with
    | n :: ns, a :: as, ⟨h1, _⟩, hj =>
      rcases h1.ends hS hP hq hy h (Memory.later hl (h2.each j (List.of_mem_zip hj).2).1).1 h5 with ⟨_, e, _⟩ | ⟨v, h6⟩
      · cases e
      · exact ⟨v, (Walk.ends_append (f := .stmt a .done)).2 (.inl ⟨v, rfl, h6⟩)⟩
  -- the names one after the other: `m'` has the variables of the names before
  have all : ∀ {ns : List String} {as : List α} {ss : List Nat} {vs : List Value} {i k : Nat} {Γ' : Scene} {m' : Memory} {t : State × Nat}, Each (GivesOne W Can R Γ u l (startValue u value)) ns as → ss.length = ns.length → Rises i ss k → m.now ≤ i →
      ns.Nodup → (∀ n ∈ ns, P n = true ∧ n ∉ Γ.vars.map (·.1) ∧ n ∉ Γ'.vars.map (·.1)) →
      Each (fun (a : String × Nat) r => match value with
        | none => ∃ x, Stored (type.getD default) none x ∧ r = some x
        | some e => ∃ M, W.At (m.at a.2) M ∧ W.Given M (m.at a.2) (type.getD e.type) l e r) (ns.zip ss) (vs.map fun v => some (.ok v)) →
      Like W S P wr Γ m t.1 → t.2 ≤ (m.at i).clock → Like W S P wr Γ' m' t.1 →
      (∃ t' : State × Nat, (readsAny Can R W.there S).Ends (as.foldr .stmt .done) t (.on t') ∧ t'.2 ≤ (m.at k).clock ∧
        Like W S P wr { Γ' with vars := (ns.map fun n => (n, u, l)).reverse ++ Γ'.vars } (m'.declare u l (ns.zip vs)) t'.1) ∨ ∃ v, (readsAny Can R W.there S).Ends (as.foldr .stmt .done) t (.fail v) := by
    intro ns
    induction ns with
    | nil =>
      intro as ss vs i k Γ' m' t h1 h2 h3 hi _ _ _ _ h5 h6
      match as, ss, h1, h2 with
      | [], [], _, _ => cases h3; exact .inl ⟨t, rfl, h5, h6⟩
    | cons n ns ih =>
      intro as ss vs i k Γ' m' t h1 h2 h3 hi hd hn h4 h5 h6 h7
      match as, ss, vs, h1, h2, h4 with
      | a :: as, j :: ss, v :: vs, ⟨h1, h1'⟩, h2, ⟨h4, h4'⟩ =>
        have clocks : (m.at i).clock ≤ (m.at j).clock := by unfold Memory.clock Memory.at; cases m.saved with | none => exact h3.1 | some _ => exact Nat.le_refl _
        rcases h1.ends hS hP hq hy h5 (Nat.le_trans h6 clocks) (declared_given h4 hc) with ⟨w, e, h8⟩ | ⟨v, h8⟩
        · cases e
          obtain ⟨hn1, hn2, hn3⟩ := hn n List.mem_cons_self
          obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
          rcases ih (Γ' := { Γ' with vars := (n, u, l) :: Γ'.vars }) (m' := m'.declare u l [(n, v)]) (t := (cells [n] [u] [v] ++ t.1, (m.at j).clock)) h1' (by simpa using h2) h3.2 (Nat.le_trans hi h3.1) hd2
            (fun x hx => ⟨(hn x (List.mem_cons_of_mem _ hx)).1, (hn x (List.mem_cons_of_mem _ hx)).2.1, fun hm => by
              rcases List.mem_cons.1 hm with e | hm
              · exact hd1 ((show x = n from e) ▸ hx)
              · exact (hn x (List.mem_cons_of_mem _ hx)).2.2 hm⟩) h4' (h5.aside u v hn2 hn1) (Nat.le_refl _) (h7.declared v hn3 hn1) with ⟨t', h9, h10, h11⟩ | ⟨v', h9⟩
          · refine .inl ⟨t', (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h8, h9⟩), h10, ?_⟩
            have e1 : (((n :: ns).map fun n => (n, u, l)).reverse ++ Γ'.vars) = (ns.map fun n => (n, u, l)).reverse ++ (n, u, l) :: Γ'.vars := by simp
            have e2 : m'.declare u l ((n :: ns).zip (v :: vs)) = (m'.declare u l [(n, v)]).declare u l (ns.zip vs) := by simp [Memory.declare]
            rw [e1, e2]; exact h11
          · exact .inr ⟨v', (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h8, h9⟩)⟩
        · exact .inr ⟨v, (Walk.ends_append (f := .stmt a .done)).2 (.inl ⟨v, rfl, h8⟩)⟩
  constructor
  · intro t ht
    rcases key _ ht with e | ⟨ss, k, h1, h2, ⟨r, ⟨xs, h3, h4⟩, h5⟩ | ⟨_, h5⟩⟩
    · cases e
    · cases r with
      | error _ => cases h5
      | ok vs =>
        cases h5
        rcases h4 with ⟨vs', rfl, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
        · cases e
          rcases all hg h1 h2 (Nat.le_refl _) hd (fun n hm => ⟨hPn n hm, hn n hm, hn n hm⟩) h3 h (by exact hl.1) (h.at k) with ⟨t', h6, h7, h8⟩ | h6
          · exact .inl ⟨t', h6, h8, h7, (Memory.later hl h2.le).2⟩
          · exact .inr h6
        · cases e
        · cases e
    · cases h5
  · intro o ht ho
    rcases key _ ht with e | ⟨ss, k, h1, h2, ⟨r, ⟨xs, h3, h4⟩, h5⟩ | ⟨_, h5⟩⟩
    · subst e; exact ho.elim
    · cases r with
      | ok _ => subst h5; exact ho.elim
      | error x =>
        rcases h4 with ⟨_, _, e⟩ | ⟨x', h4, e⟩ | ⟨_, e⟩
        · cases e
        · exact fails hg h2 h3 h4
        · cases e
    · subst h5; exact ho.elim

/-! ## SET -/

/-- 意味: 変数 `ns` が、どれも見えて、順に `us` の型と制限を持つこと。 -/
def Holds (V : Scope) (ns : List String) (us : List (Ty × Core.Conv)) : Prop := Each (fun n u => (n, u.1, u.2) ∈ V) ns us

theorem Holds.typed : ∀ {ns : List String} {us : List (Ty × Core.Conv)} {cs : List Col}, Holds Γ.vars ns us → cs.map (·.type) = us.map (·.1) → Typed? Γ.vars ns cs
  | ns, us, cs, h, hc => by
    refine ⟨by rw [Each.length h]; simpa using congrArg List.length hc, ?_⟩
    rw [hc]
    clear hc cs
    induction ns generalizing us with
    | nil => intro n t h1; simp at h1
    | cons k ns ih =>
      match us, h with
      | u :: us, ⟨h1, h2⟩ =>
        intro n t h3
        simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h3
        split at h3
        · rename_i e
          cases h3; rw [beq_iff_eq.1 e]; exact ⟨_, h1⟩
        · exact ih us h2 n t h3

/-- What is found under names that are visible has their types. -/
theorem Like.found (h : Like W S P wr Γ m s) : ∀ {ns : List String} {us : List (Ty × Core.Conv)}, Holds Γ.vars ns us → ∃ xs, m.found ns = some xs ∧ xs.map (fun x => (x.type, x.limit)) = us
  | [], [], _ => ⟨[], rfl, rfl⟩
  | n :: ns, u :: us, ⟨h1, h2⟩ => by
    obtain ⟨xs, h3, h4⟩ := h.found h2
    obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ m.vars, (y.name, y.type, y.limit) = (n, u.1, u.2) := by rw [← h.scope] at h1; exact List.mem_map.1 h1
    cases hx : m.var? n with
    | none => exact absurd (List.find?_eq_none.1 hx y hy1) (by simp [(Prod.mk.inj hy2).1])
    | some x =>
      obtain ⟨hx1, hx2⟩ := var_name hx
      have e := one_type h.names (by rw [← h.scope, ← hx2]; exact List.mem_map_of_mem hx1) h1
      refine ⟨x :: xs, ?_, by simp [h4, e]⟩
      simp only [Memory.found] at h3 ⊢
      simp [List.mapM_cons, hx, h3]

/-- 題名: 変数 1 つの SET は、読んだ代入の問い合わせが、変換と制限を当てはめた値を計算するものなら、どんな形でも、書かれた文のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `n` — 変数の名前
* `b` — 読んだ代入
* `u` — 変数の型
* `l` — 変数の制限
* `e` — 書かれた式
* `e'` — 読んだ式 -/
theorem sim_sets (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {n : String} {b : Assign} {u : Ty} {l : Core.Conv} {e e' : Expr}
    (hW : W.Timely Γ (Can a) fun N m r => W.Given N m u l e (some r)) (hv : VarTypes.Sees (R.vars a) Γ) (hs : R.stmt a = .set b) (hbt : b.tables = [n]) (hbc : b.cols.map (·.type) = [u])
    (hb : Computes b [e']) (hT : ∀ k M, Can a k M → Takes M u l e e') (hn : (n, u, l) ∈ Γ.vars) (hPn : P n = true) (hq : u.sql?.isSome = true) (hy : Steady u) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can R W.there S) (.set n e) (.stmt a .done) := by
  have hbl : b.cols.length = 1 := by simpa using congrArg List.length hbc
  have hbu : ∀ c ∈ b.cols, c.type = u := fun c hm => by simpa using (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ [u])
  have hh : Holds Γ.vars [n] [(u, l)] := ⟨hn, trivial⟩
  refine sim_assign (Q := fun k m r => ∃ x, r = x.map (fun v => [v]) ∧ ∃ N, W.At (m.at k) N ∧ W.Given N (m.at k) u l e (some x)) (f := fun m vs => m.put ([n].zip vs)) hs
    (fun c hm => by rw [hbu c hm]; exact ⟨hq, hy⟩) ?_ ?_ ?_
  · intro m s h n' o
    by_cases ho : o = .unknown
    · exact .inl (by subst ho; exact ⟨nofun, id⟩)
    refine .inr fun hr => ?_
    obtain ⟨xs, h1, h2⟩ := h.found hh
    match hx : m.var? n, xs, h1, h2 with
    | none, _, h1, _ => simp [Memory.found, List.mapM_cons, hx] at h1
    | some x, _, h1, h2 =>
      simp [Memory.found, List.mapM_cons, hx] at h1
      subst h1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at h2
      have key : W.During m (fun m M => answered (W.Given M m x.type x.limit e) fun r => Assigned m [n] (r.map fun v => [v])) o := by
        cases n' <;> simpa only [Code.Run, Code.Step, hx] using hr
      rw [h2.1, h2.2] at key
      obtain ⟨k, N, hk, hN, ⟨r, h3, h4⟩ | ⟨_, h4⟩⟩ := key
      · refine ⟨k, hk, _, ⟨r, rfl, N, hN, h3⟩, ?_⟩
        cases r with
        | ok v => exact .inl ⟨[v], rfl, h4⟩
        | error x => obtain ⟨t, ⟨vs, rfl, _⟩, h4⟩ := h4; exact .inr ⟨x, _, rfl, rfl, h4⟩
      · exact absurd h4 ho
  · rintro m s h k _ ⟨x, rfl, N, hN, h1⟩
    obtain ⟨M, hM, hW⟩ := hW (m.at k) N h.zone h.saved h.funs hN
    refine ⟨M, hM, ?_⟩
    rcases takes_ok (h.at k) hS hv hP (hT _ M hM) (hW x h1) with ⟨w, y, rfl, h2, h0⟩ | h2
    · exact .inl ⟨[w], [y], rfl, hbl.symm, (hb _ _).1 _ (.cons h2 .nil), hbc ▸ restAll_one h0⟩
    · match hbs : b.cols, hbl with
      | [c], _ =>
        refine gives_refused hb (fun c hm => by rw [hbu c hm]; exact hq) (by simp [hbl]) (fun e he => ?_) (c := c) (e := e') (by simp [hbs]) (by rw [hbu c (by simp [hbs])]; exact h2) _
        cases List.mem_singleton.1 he
        rcases h2 with ⟨x, h2⟩ | ⟨v, h2, _⟩ <;> exact ⟨_, h2⟩
  · intro m s h k vs hl
    rw [hbt]
    exact ⟨(h.at k).puts (by simp) (hh.typed (by simpa using hbc)) (by simpa using hPn) hl, rfl, rfl⟩

/-- **What the statement read for `SET (a, b) = e` has to do.** The written expression is computed once, and its fields are converted to the types of the variables.

It is asked for given values `V` and tables `T`, not for all: where `x` has no value, `(x, 1 / 0)` still has the error of its second field, and a query that computes `x` first has no outcome at all.

意味: 変数の値が `V`、テーブルの内容が `T` であるとき、書かれた式 `e` の STRUCT のフィールドを、型と制限が `us` の変数に入れるときに許される値かエラーを、読んだ代入 `b` がどれも許すか、失敗しうること。 -/
def Splits (M : Meaning) (V : Values) (T : Tables) (us : List (Ty × Core.Conv)) (e : Expr) (b : Assign) : Prop :=
  (∀ v, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.ok v) → ∀ r, (v = none ∧ r = .error .argument) ∨ (∃ vs xs, fieldValues us.length v = some vs ∧ xs.map (fun x : Var => (x.type, x.limit)) = us ∧
      AllConvert M (fieldKinds e) vs xs (some r)) → Gives (M.reading V) T b r) ∧
    ∀ x, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.error x) → Gives (M.reading V) T b (.error x)

/-- 題名: `SET (a, b) = e` は、読んだ代入が、`e` のフィールドを変換して入れるなら、書かれた文のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `ns` — 変数の名前
* `b` — 読んだ代入
* `us` — 変数の型と制限
* `e` — 書かれた式 -/
theorem sim_fields (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {ns : List String} {b : Assign} {us : List (Ty × Core.Conv)} {e : Expr}
    (hW : W.Timely Γ (Can a) fun N m r => W.Fields N m ns e (some r)) (hv : VarTypes.Sees (R.vars a) Γ) (hs : R.stmt a = .set b) (hbt : b.tables = ns) (hbc : b.cols.map (·.type) = us.map (·.1))
    (hT : ∀ {m s} k M, Like W S P wr Γ m s → Can a k M → Splits M (s.values (R.vars a)) (s.tables (S M)) us e b) (hd : ns.Nodup) (hn : Holds Γ.vars ns us) (hPn : ∀ n ∈ ns, P n = true) (hq : ∀ u ∈ us, u.1.sql?.isSome = true ∧ Steady u.1) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can R W.there S) (.fields ns e) (.stmt a .done) := by
  refine sim_assign (Q := fun k m r => ∃ N, W.At (m.at k) N ∧ W.Fields N (m.at k) ns e (some r)) (f := fun m vs => m.put (ns.zip vs)) hs (fun c hm => ?_) ?_ ?_ ?_
  · obtain ⟨u, h1, h2⟩ := List.mem_map.1 (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ us.map (·.1))
    rw [← h2]; exact hq u h1
  · intro m s h n' o
    by_cases ho : o = .unknown
    · exact .inl (by subst ho; exact ⟨nofun, id⟩)
    refine .inr fun hr => ?_
    have key : W.During m (fun m M => answered (W.Fields M m ns e) (Assigned m ns)) o := by
      cases n' <;> simpa only [Code.Run, Code.Step, ite_eq_left hd] using hr
    obtain ⟨k, N, hk, hN, ⟨r, h3, h4⟩ | ⟨_, h4⟩⟩ := key
    · refine ⟨k, hk, r, ⟨N, hN, h3⟩, ?_⟩
      cases r with
      | ok vs => exact .inl ⟨vs, rfl, h4⟩
      | error x => obtain ⟨t, ⟨vs, rfl, _⟩, h4⟩ := h4; exact .inr ⟨x, _, rfl, rfl, h4⟩
    · exact absurd h4 ho
  · rintro m s h k r ⟨N, hN, h1⟩
    obtain ⟨M, hM, hW⟩ := hW (m.at k) N h.zone h.saved h.funs hN
    refine ⟨M, hM, ?_⟩
    obtain ⟨x, h2, h3⟩ := hW r h1
    obtain ⟨h4, h5⟩ := hT _ M (h.at k) hM
    match x, h2, h3 with
    | none, _, h3 => cases h3
    | some (.error x), h2, h3 => cases h3; exact h5 x ((h.at k).eval hS hv hP h2)
    | some (.ok v), h2, h3 =>
      refine h4 v ((h.at k).eval hS hv hP h2) r ?_
      rcases h3 with ⟨h6, h7⟩ | h3
      · cases h7; exact .inl ⟨h6, rfl⟩
      · obtain ⟨xs, h6, h7⟩ := (h.at k).found hn
        rw [h6, Each.length hn] at h3
        cases h8 : fieldValues us.length v with
        | none => rw [h8] at h3; cases h3
        | some vs => rw [h8] at h3; exact .inr ⟨vs, xs, rfl, h7, h3⟩
  · intro m s h k vs hl
    rw [hbt]
    exact ⟨(h.at k).puts hd (hn.typed hbc) hPn hl, rfl, rfl⟩

end Flowtract.GoogleSql.Tree.Reference
