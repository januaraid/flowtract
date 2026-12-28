import Flowtract.GoogleSql.Tree.Script.ReferenceHold
import Flowtract.GoogleSql.Tree.Script.ReferenceLag

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceEnter — statements that run in a scope of their own

A computed text and the body of a procedure see none of the variables around them. In what was read these variables stay where they are, in their tables.

* `ends_keeps` — what was read changes no table that none of its statements names and that loses no rows with the time.
* `held_ends`, `hands_ends` — the values that are handed over (USING), each put into a table of its own.
* `sim_execute` — `EXECUTE IMMEDIATE` of a text whose value the read script asserts.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {m : Memory} {s : State} {E : String → Option Bool}

/-! ## What is not named stays -/

/-- 意味: 読んだ文 `o` が、テーブル `n` に書かず、`n` を消さないこと。 -/
def _root_.Flowtract.GoogleSql.Tree.Original.Spares (n : String) : Original → Prop
  | .set b | .setIf _ b => n ∉ b.tables
  | .other c => n ∉ c.writes ++ c.dropped

theorem step_spares {M : Meaning} {τ : VarTypes} {T : Tables} {st u : State} {o : Original} {n : String} (hn : o.Spares n) (h : Original.Step M τ E T st o (.ok u)) : u.lookup n = st.lookup n := by
  generalize hr : (Except.ok u : Except Err State) = r at h
  have over : ∀ {l : List String} {vs : List (Option (List (List Value)))} {st : State}, n ∉ l → (l.zip vs ++ st).lookup n = st.lookup n := fun hl => by rw [lookup_app, lookup_miss hl]; rfl
  induction h with
  | set _ _ => cases hr; exact over hn
  | setOpen _ _ _ ih => exact ih hn hr
  | setShut _ _ _ => cases hr; exact over hn
  | other h =>
    subst hr
    obtain ⟨l, rfl, -, h2⟩ := (step_wider (P := fun _ => false) (S := fun _ => T) ⟨fun _ _ _ _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩ (fun _ => .inl rfl) nofun M fun _ _ => rfl).1 u h
    rw [lookup_app, Classical.byContradiction fun hc => hn (h2 n hc)]; rfl
  | _ => cases hr

/-- 意味: 読んだスクリプト `f` のどの文も、テーブル `n` に書かず、`n` を消さないこと。 -/
def Spares (R : Parts α) (n : String) : Flow α → Prop
  | .done | .raise .. => True
  | .stmt a r => (R.stmt a).Spares n ∧ Spares R n r
  | .ifs _ _ _ yes no r => Spares R n yes ∧ Spares R n no ∧ Spares R n r
  | .guarded b _ h r => Spares R n b ∧ Spares R n h ∧ Spares R n r

/-- What every statement keeps that spares `n`, and every loss of rows, the whole script keeps. -/
theorem ends_carry {n : String} {ρ : State → State → Prop} (h0 : ∀ s, ρ s s) (h1 : ∀ {s t u}, ρ s t → ρ t u → ρ s u) {g : Nat → String → List Value → Prop} (hw : ∀ {k s t}, s.Worn (g k) t → ρ s t)
    (ho : ∀ {s t : State}, t.lookup n = s.lookup n → ρ s t) : ∀ {f : Flow α} {s : State × Nat} {o : Out (State × Nat)}, Spares R n f → (readsAny Can g R E S).Ends f s o → match o with | .on u | .fail u => ρ s.1 u.1
  | .done, _, _, _, h | .raise .., _, _, _, h => by cases h; exact h0 _
  | .stmt a r, s, o, hn, h => by
    have one : ∀ {x}, (readsAny Can g R E S).step a s x → match x with | .on u | .fail u => ρ s.1 u.1 := by
      rintro _ ⟨k, M, st, x, _, _, hs, h, rfl⟩
      cases x with
      | on t => exact h1 (hw hs) (ho (step_spares hn.1 h))
      | fail t => obtain ⟨rfl, _⟩ := h; exact hw hs
    rcases h with ⟨t, rfl, h2⟩ | ⟨t, h2, h3⟩
    · exact one h2
    · have := ends_carry h0 h1 hw ho hn.2 h3
      cases o <;> exact h1 (one h2) this
  | .ifs c _ _ yes no r, s, o, hn, h => by
    have test : ∀ {b t}, (readsAny Can g R E S).test c s b t → ρ s.1 t.1 := by
      rintro _ _ ⟨k, _, _, _, _, hs, _, rfl⟩; exact hw hs
    have go : ∀ {x}, (readsAny Can g R E S).choice c ((readsAny Can g R E S).Ends yes) ((readsAny Can g R E S).Ends no) s x → match x with | .on u | .fail u => ρ s.1 u.1 := by
      rintro x (⟨t, h2, rfl⟩ | ⟨t, h2, h3⟩ | ⟨t, h2, h3⟩)
      · exact test h2
      · have := ends_carry h0 h1 hw ho hn.1 h3; cases x <;> exact h1 (test h2) this
      · have := ends_carry h0 h1 hw ho hn.2.1 h3; cases x <;> exact h1 (test h2) this
    rcases h with ⟨t, rfl, h2⟩ | ⟨t, h2, h3⟩
    · exact go h2
    · have := ends_carry h0 h1 hw ho hn.2.2 h3
      cases o <;> exact h1 (go h2) this
  | .guarded b _ q r, s, o, hn, h => by
    have go : ∀ {x}, Control.caught ((readsAny Can g R E S).Ends b s) ((readsAny Can g R E S).Ends q) x → match x with | .on u | .fail u => ρ s.1 u.1 := by
      rintro x (⟨t, h2, rfl⟩ | ⟨t, h2, h3⟩)
      · exact ends_carry h0 h1 hw ho hn.1 h2
      · have := ends_carry h0 h1 hw ho hn.2.1 h3; cases x <;> exact h1 (ends_carry h0 h1 hw ho (o := .fail t) hn.1 h2) this
    rcases h with ⟨t, rfl, h2⟩ | ⟨t, h2, h3⟩
    · exact go h2
    · have := ends_carry h0 h1 hw ho hn.2.2 h3
      cases o <;> exact h1 (go h2) this

/-- 題名: 読んだスクリプトが普通に終わっても失敗しても、どの文も書かず、期限で行も消えないテーブルの内容は、変わらない

変数:
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `n` — テーブルの名前
* `g` — 時刻ごとの、消えていてよい行
* `f` — 読んだスクリプト
* `s` — 始まりの状態
* `o` — 終わり方 -/
theorem ends_keeps {n : String} {g : Nat → String → List Value → Prop} (hg : ∀ k r, ¬ g k n r) {f : Flow α} {s : State × Nat} {o : Out (State × Nat)} (hn : Spares R n f) (h : (readsAny Can g R E S).Ends f s o) :
    match o with | .on u | .fail u => u.1.lookup n = s.1.lookup n := by
  have := ends_carry (ρ := fun s t => t.lookup n = s.lookup n) (fun _ => rfl) (fun h h' => h'.trans h) (fun {k _ _} h => h.same (hg k)) id hn h
  cases o <;> exact this

theorem worn_none {g : String → List Value → Prop} {s t : State} (h : s.Worn g t) {n : String} : t.lookup n = none ↔ s.lookup n = none := by
  rcases h n with e | ⟨_, _, h1, h2, _⟩
  · rw [e]
  · rw [h1, h2]; exact ⟨nofun, nofun⟩

/-- 題名: 読んだスクリプトの持たないテーブルは、どの文も書かなければ、普通に終わった後にも無い。期限で行が消えても、テーブルは現れない

変数:
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `n` — テーブルの名前
* `g` — 時刻ごとの、消えていてよい行
* `f` — 読んだスクリプト
* `s`、`u` — 始まりと終わりの状態 -/
theorem ends_none {n : String} {g : Nat → String → List Value → Prop} {f : Flow α} {s u : State × Nat} (hn : Spares R n f) (h : (readsAny Can g R E S).Ends f s (.on u)) (hs : s.1.lookup n = none) : u.1.lookup n = none :=
  ends_carry (ρ := fun s t => s.lookup n = none → t.lookup n = none) (fun _ h => h) (fun h h' => h' ∘ h) (fun h => (worn_none h).2) (fun e h => e.trans h) hn h hs

theorem World.Off.own {n : String} (h : P n = true) (k : Nat) (r : List Value) : ¬ W.Off P k n r := fun h' => by rw [h'.1] at h; cases h

/-! ## Values that are handed over -/

/-- 意味: 引き渡す値 1 つ。値を入れる変数のテーブル、型と、引き渡す側の状態で許される値かエラー。 -/
structure Handed where
  table : String
  type : Ty
  value : Meaning → Memory → Answer Value

/-- 意味: 場所 `a` の文が、引き渡す値 `h` のどれをも、そのテーブルに入れうるか、失敗しうること。どの対応する状態でも、値かエラーがある。 -/
structure Hands (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (a : α) (h : Handed) : Prop where
  own : P h.table = true
  type : h.type.sql?.isSome = true ∧ Ty.steady h.type = true
  total : ∀ m s k M, Like W S P wr Γ m s → Can a k M → ¬ h.value M m none
  reads : ∃ b, R.stmt a = .set b ∧ b.tables = [h.table] ∧ b.cols.map (·.type) = [h.type] ∧
    ∀ m s k M r, Like W S P wr Γ m s → Can a k M → h.value M m (some r) → Gives (M.reading (s.values (R.vars a))) (s.tables (S M)) b (r.map fun v => [v])

/-- 意味: 式 `e` の値を、テーブル `n` に引き渡すもの。型は、式の型。 -/
def Handed.of (W : World) (n : String) (e : Expr) : Handed := ⟨n, e.type, fun M m => W.Given M m e.type .keep e⟩

/-- 題名: 読んだ文の問い合わせが、書かれた式の値を変数に入れる式を計算するなら、その文は、式の値を引き渡す

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `n` — テーブルの名前
* `t` — 変数の型
* `b` — 読んだ代入
* `e` — 書かれた式
* `e'` — 読んだ式 -/
theorem hands_given (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {n : String} {t : Ty} {b : Assign} {e e' : Expr} (hv : VarTypes.Sees (R.vars a) Γ) (hn : P n = true) (hq : t.sql?.isSome = true) (hy : Ty.steady t = true)
    (ht : ∀ m s k M, Like W S P wr Γ m s → Can a k M → ¬ W.Given M m t .keep e none) (hs : R.stmt a = .set b) (hbt : b.tables = [n]) (hbc : b.cols.map (·.type) = [t]) (hb : Computes b [e']) (hT : ∀ k M, Can a k M → Takes M t .keep e e') :
    Hands W S P wr Can R Γ a ⟨n, t, fun M m => W.Given M m t .keep e⟩ := by
  refine ⟨hn, ⟨hq, hy⟩, ht, b, hs, hbt, hbc, fun m s k M r hm hM hr => ?_⟩
  have hbl : b.cols.length = 1 := by simpa using congrArg List.length hbc
  have hbu : ∀ c ∈ b.cols, c.type = t := fun c hm => by simpa using (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ [t])
  rcases takes_ok hm hS hv hP (hT k M hM) hr with ⟨w, y, rfl, h2, h0⟩ | h2
  · exact .inl ⟨[w], [y], rfl, hbl.symm, (hb _ _).1 _ (.cons h2 .nil), hbc ▸ restAll_one h0⟩
  · match hbs : b.cols, hbl with
    | [c], _ =>
      refine gives_refused hb (fun c hm => by rw [hbu c hm]; exact hq) (by simp [hbl]) (fun e he => ?_) (c := c) (e := e') (by simp [hbs]) (by rw [hbu c (by simp [hbs])]; exact h2) _
      cases List.mem_singleton.1 he
      rcases h2 with ⟨x, h2⟩ | ⟨v, h2, _⟩ <;> exact ⟨_, h2⟩

theorem held_ends {a : α} {h : Handed} (ha : Hands W S P wr Can R Γ a h) (hm : Like W S P wr Γ m s) {j k : Nat} (hj : j ≤ k) {M : Meaning} (hM : Can a k M) {r : Except Err Value} (hr : h.value M m (some r)) :
    (∃ w, r = .ok w ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt a .done) (s, j) (.on ((h.table, some [[heldAs h.type w]]) :: s, k))) ∨ ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt a .done) (s, j) (.fail u) := by
  obtain ⟨-, ⟨hq, hy⟩, -, b, hs, hbt, hbc, hb⟩ := ha
  have hbu : ∀ c ∈ b.cols, c.type = h.type := fun c hm => by simpa using (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ [h.type])
  rcases gives_ends (W := W) (R := Parts.under R fun _ => M) (s := s) hs (fun c hc => by rw [hbu c hc]; exact ⟨hq, steady_ok hy⟩) (hb m s k M r hm hM hr) with ⟨vs, h1, _, h2⟩ | ⟨u, h2⟩
  · cases r <;> cases h1
    rw [hbt, hbc] at h2
    exact .inl ⟨_, rfl, ends_any (s := (s, j)) hM hj h2⟩
  · exact .inr ⟨_, ends_any (s := (s, j)) hM hj h2⟩

/-- A table of a variable that does not belong to one that is visible may be there. -/
theorem Like.beside (h : Like W S P wr Γ m s) {n : String} {c : Option (List (List Value))} (hn : P n = true) (hx : n ∉ Γ.vars.map (·.1)) : Like W S P wr Γ m ((n, c) :: s) :=
  ⟨More.over h.tables hn (h.clean n hn), h.clean, h.scope, h.names, fun x hm => ⟨(h.vars x hm).1, by
    have : x.name ≠ n := fun e => hx (by rw [← h.scope, List.map_map]; exact e ▸ List.mem_map_of_mem (f := fun x : Var => x.name) hm)
    rw [List.lookup_cons, beq_false_of_ne this]; exact (h.vars x hm).2⟩, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩

/-- 題名: 値を引き渡す式について、式の値を、変えないか、テーブルに書くときと同じに扱ったものは、その式の型の変数に入れるときに許される値である

変数:
* `M` — 関数の意味
* `m` — 状態
* `e` — 式
* `r` — 値かエラー -/
theorem given_own {M : Meaning} {e : Expr} {r : Option (Except Err Value)} (h : Answer.next (told (W.Eval M m e)) (fun v r => ∃ x, Stored e.type v x ∧ r = some x) r) : W.Given M m e.type .keep e r := by
  obtain ⟨x, h1, h2⟩ := h
  refine ⟨x, h1, ?_⟩
  match x, h2 with
  | some (.ok v), ⟨y, h2, h3⟩ => exact ⟨some (.ok v), by rw [coercion_own]; rfl, y, by simp only [Kept, fitted, Core.strict1]; cases v <;> exact h2, h3⟩
  | some (.error _), h2 => exact h2
  | none, h2 => exact h2

/-- 題名: 引き渡す値を順に変数に入れると読んだものは、値がどれもあれば、どの値も変数のテーブルに持って終わりうるか、失敗しうる

変数:
* `Γ` — 引き渡す側に見えるもの
* `m` — 引き渡す側の状態
* `M` — 値を計算する意味
* `k` — 値を計算する時刻
* `us` — 引き渡す値
* `as` — 読んだ文の場所
* `rs` — 値かエラー -/
theorem hands_ends {M : Meaning} {k : Nat} : ∀ {us : List Handed} {as : List α} {rs : List (Option (Except Err Value))} {s : State} {j : Nat},
    Each (Hands W S P wr Can R Γ) as us → (∀ a ∈ as, Can a k M) → (us.map (·.table)).Nodup → (∀ n ∈ us.map (·.table), n ∉ Γ.vars.map (·.1)) → Like W S P wr Γ m s → j ≤ k →
    Each (fun (u : Handed) r => u.value M m r) us rs → none ∉ rs →
    (∃ vs u, rs = vs.map (fun v => some (.ok v)) ∧ vs.length = us.length ∧ (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) (s, j) (.on u) ∧ u.2 ≤ k ∧ Like W S P wr Γ m u.1 ∧
        (∀ x ∈ us.zip vs, u.1.lookup x.1.table = some (some [[heldAs x.1.type x.2]])) ∧ ∀ n, n ∉ us.map (·.table) → u.1.lookup n = s.lookup n) ∨
      ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) (s, j) (.fail u)
  | [], [], [], s, j, _, _, _, _, hm, hj, _, _ => .inl ⟨[], (s, j), rfl, rfl, rfl, hj, hm, nofun, fun _ _ => rfl⟩
  | h :: us, a :: as, r :: rs, s, j, ⟨h1, h2⟩, hM, hd, hx, hm, hj, ⟨h3, h4⟩, hn => by
    obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    match r, h3 with
    | none, _ => exact absurd List.mem_cons_self hn
    | some r, h3 =>
      rcases held_ends h1 hm hj (hM a List.mem_cons_self) h3 with ⟨w, rfl, h5⟩ | ⟨u, h5⟩
      · have hm' := hm.beside (c := some [[heldAs h.type w]]) h1.own (hx h.table List.mem_cons_self)
        rcases hands_ends h2 (fun a h => hM a (List.mem_cons_of_mem _ h)) hd2 (fun n h => hx n (List.mem_cons_of_mem _ h)) hm' (Nat.le_refl k) h4 (fun h => hn (List.mem_cons_of_mem _ h)) with
          ⟨vs, u, rfl, hl, h6, h7, h8, h9, h10⟩ | ⟨u, h6⟩
        · refine .inl ⟨w :: vs, u, rfl, by simp [hl], (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h5, h6⟩), h7, h8, fun x hx => ?_, fun n hn => ?_⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact (h10 h.table hd1).trans (by simp)
            · exact h9 x hx
          · have hn : n ≠ h.table ∧ n ∉ us.map (·.table) := by simpa using hn
            exact (h10 n hn.2).trans (by rw [List.lookup_cons, beq_false_of_ne hn.1])
        · exact .inr ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h5, h6⟩)⟩
      · exact .inr ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inl ⟨u, rfl, h5⟩)⟩

/-! ## The body -/

/-- 意味: 場所 `a` の文が、式 `e` の値が文字列 `t` であることを確かめ、そうでなければ失敗するものであること。どの対応する状態でも、その場所で選べる意味の下で、`e` には、値かエラーがある。 -/
structure Tells (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (a : α) (e : Expr) (t : String) : Prop where
  sees : VarTypes.Sees (R.vars a) Γ
  type : ∃ q, e.type.sql? = some q ∧ q.storedAsIs = true
  total : ∀ m s k M, Like W S P wr Γ m s → Can a k M → ∃ r, W.Eval M m e r
  reads : ∃ c, R.stmt a = .other c ∧ ∀ k M E (st : State) T r, Can a k M → Expr.Ev (M.reading (st.values (R.vars a))) (.mk (st.tables T) []) .empty .empty e r →
    (r = .ok (some (.str t)) → Step.Ev (M.reading (st.values (R.vars a))) E T st c (.ok st)) ∧ (r ≠ .ok (some (.str t)) → ∃ x, Step.Ev (M.reading (st.values (R.vars a))) E T st c (.error x))

/-- 意味: `Γ` から引き渡した変数 `us` だけが見える所で、見えるもの。`C` は、呼び出した側の変数。 -/
def Scene.inside (Γ : Scene) (us : List (String × Ty)) (C : List (List Var)) : Scene := { Γ with vars := us.map fun u => (u.1, u.2, .keep), callers := C }

/-- Tables of variables may differ. -/
theorem _root_.Flowtract.GoogleSql.Tree.State.More.turn {st u u' : State} (h : st.More P E S u) (hc : ∀ n, P n = true → st.lookup n = none) (hu : ∀ n, P n = false → u'.lookup n = u.lookup n) : st.More P E S u' := fun n => by
  cases hn : P n with
  | true => exact .inr (.inl ⟨hc n hn, rfl⟩)
  | false => have := h n; rw [hn] at this; rw [hu n hn]; exact this

/-- **The end of a body**: the variables of the outside are there again, with the values they had.

題名: 自分だけの変数の下で行った部分の後で、呼び出した側の変数のテーブルが変わっていなければ、戻った状態は、読んだものの状態に対応する

変数:
* `Γ` — 呼び出した側に見えるもの
* `Γ'` — 中の終わりに見えるもの
* `m` — 呼び出した側の状態
* `t` — 中の終わりの状態
* `s` — 始まりの、読んだものの状態
* `u` — 中の終わりの、読んだものの状態
* `u'` — 変数のテーブルのほかは `u` と同じ状態 -/
theorem Like.back {Γ' : Scene} {t : Memory} {u u' : State} {k z : Bool} (h : Like W S P wr Γ m s) (h' : Like W S P wr { Γ' with callers := m.vars :: Γ.callers } t u) (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved) (hz : z = true ∨ Γ'.zone = Γ.zone)
    (hu : ∀ n, P n = false → u'.lookup n = u.lookup n) (hk : ∀ x ∈ Γ.vars, u'.lookup x.1 = s.lookup x.1) : Like W S P wr { Γ with procs := Γ'.procs, zone := Γ'.zone, holds := Γ'.holds } (m.back k z t) u' := by
  have h1 : t.callers = m.vars :: Γ.callers := congrArg (·.2.2) h'.rest
  refine ⟨h'.tables.turn h'.clean hu, h'.clean, ?_, h.names, ?_, ?_, ?_, h'.saved.trans hg, ?_, h'.wrote, h'.holds⟩
  · simp only [Memory.back, h1, List.headD_cons]; exact h.scope
  · simp only [Memory.back, h1, List.headD_cons]
    intro x hx
    obtain ⟨h2, h3⟩ := h.vars x hx
    exact ⟨h2, (hk _ (h.scope ▸ List.mem_map_of_mem (f := fun x : Var => (x.name, x.type, x.limit)) hx)).trans h3⟩
  · cases k
    · exact h.funs
    · exact h'.funs.trans hf
  · have h2 : t.procs = Γ'.procs := congrArg (·.1) h'.rest
    have h3 : m.depth = Γ.depth := congrArg (·.2.1) h.rest
    simp only [Memory.back, h1, List.tail_cons, h2, h3]
  · cases z
    · exact h.zone.trans (hz.resolve_left nofun).symm
    · exact h'.zone

theorem flow_append_done : ∀ f : Flow α, f.append .done = f
  | .done => rfl
  | .raise _ r => by simp only [Flow.append, flow_append_done r]
  | .stmt _ r => by simp only [Flow.append, flow_append_done r]
  | .ifs _ _ _ _ _ r => by simp only [Flow.append, flow_append_done r]
  | .guarded _ _ _ r => by simp only [Flow.append, flow_append_done r]

/-- 題名: 自分の変数の下で行う本体を読んだものの後で、値を返す所を読んだものが、値を返すことを許すなら、本体と合わせたものは、本体を終えて呼び出した側に戻ることを許すか、失敗しうる

変数:
* `L` — 戻った後の対応
* `L1` — 本体の終わりの対応
* `f` — 本体を読んだもの
* `g` — 値を返す所を読んだもの
* `v` — 本体の始まりの、読んだものの状態
* `m` — 呼び出した側の状態
* `l` — 値を返す引数と、受け取る変数
* `B` — 本体のすること
* `o` — 終わり方 -/
theorem returns_meets {own : Bool} {L L1 : Memory → State × Nat → Prop} {f g : Flow α} {v : State × Nat} {l : List (String × String)} {B : Outcome → Prop} {o : Outcome}
    (body : ∀ y, B y → Meets L1 (readsAny Can (W.Off P) R W.there S) f v y) (shut : ∀ t w, L1 t w → t.saved = m.saved)
    (last : ∀ k z t w, (own = true ∨ z = true) → (readsAny Can (W.Off P) R W.there S).Ends f v (.on w) → L1 t w → ∀ o, W.During t (fun t' M => answered (Outs M (m.back k z t') t' l) (Assigned (m.back k z t') (l.map (·.2)))) o → Meets L (readsAny Can (W.Off P) R W.there S) g w o)
    (h : W.Returns own m l B o) : Meets L (readsAny Can (W.Off P) R W.there S) (f.append g) v o := by
  have halt : ∀ {y}, B y → y.halts → Meets L (readsAny Can (W.Off P) R W.there S) (f.append g) v o := fun hy h => .fail (by
    obtain ⟨u, h1⟩ := (body _ hy).2 h; exact ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h1⟩)⟩)
  obtain ⟨k, z, hz, h10⟩ := h
  rcases h10 with ⟨t1, t2, h10 | h10, h11, h12⟩ | ⟨t1, t2, h10 | h10, h11, _⟩ | ⟨t1, h10, _⟩ | ⟨t1, _, h10, _⟩ | ⟨t1, h10 | h10, _⟩ | ⟨h10, h11⟩
  · rcases (body _ h10).1 t1 rfl with ⟨w, h13, h14⟩ | ⟨u, h13⟩
    · obtain rfl : t2 = t1 := h11.resolve_right fun h => h.1.2 (shut _ _ h14)
      have h15 := last k z _ w hz h13 h14 o h12
      refine ⟨fun t e => ?_, fun h => ?_⟩
      · rcases h15.1 t e with ⟨x, h16, h17⟩ | ⟨x, h16⟩
        · exact .inl ⟨x, Walk.ends_append.2 (.inr ⟨w, h13, h16⟩), h17⟩
        · exact .inr ⟨x, Walk.ends_append.2 (.inr ⟨w, h13, h16⟩)⟩
      · obtain ⟨x, h16⟩ := h15.2 h; exact ⟨x, Walk.ends_append.2 (.inr ⟨w, h13, h16⟩)⟩
    · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h13⟩)⟩
  · exact halt h10 trivial
  · rcases (body _ h10).1 t1 rfl with ⟨w, _, h14⟩ | ⟨u, h13⟩
    · exact absurd (shut _ _ h14) h11.2
    · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h13⟩)⟩
  · exact halt h10 trivial
  · exact halt h10 trivial
  · exact halt h10 trivial
  · exact halt h10 trivial
  · exact halt h10 trivial
  · exact .quiet (fun t e => by subst e; exact h11) (by cases o <;> first | exact id | exact h11.elim)

/-- 意味: `EXECUTE IMMEDIATE` の文字列と、USING の値と、読んだ文が合っていること。

* `tell` — 文字列の値を確かめる文
* `hand` — 値を変数に入れる文
* `now` — どの文も、書かれた文と同じ時刻に、同じ意味の下で行えること
* `names`、`fresh` — 値の変数の名前が、互いに違い、見える変数とも違うこと -/
structure Texts (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (a : α) (as : List α) (e : Expr) (us : List (String × Expr)) (t : String) : Prop where
  tell : Tells W S P wr Can R Γ a e t
  hand : Each (fun a (u : String × Expr) => Hands W S P wr Can R Γ a (.of W u.1 u.2)) as us
  now : W.Timely Γ (fun k M => ∀ b ∈ a :: as, Can b k M) (fun N m (r : Option (Except Err (Option String × List Var))) => W.Text N m e us r)
  names : (us.map (·.1)).Nodup
  fresh : ∀ n ∈ us.map (·.1), n ∉ Γ.vars.map (·.1)

theorem map_ok_inj : ∀ {ws vs : List Value}, ws.map (fun v => some (Except.ok (ε := Err) v)) = vs.map (fun v => some (.ok v)) → vs = ws
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | w :: ws, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq, Option.some.injEq, Except.ok.injEq] at h
    rw [h.1, map_ok_inj h.2]

/-- The prologue: what the read statements do where the written statement computes the text and the values. -/
theorem texts_ends (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String} (ht : Texts W S P wr Can R Γ a as e us t)
    {s : State × Nat} (hm : Like W S P wr Γ m s.1 ∧ m.Past s.2) {N : Meaning} (hN : W.At m N) {r : Option (Except Err (Option String × List Var))} (hr : W.Text N m e us r) :
    (∃ vs u, r = some (.ok (some t, usingVars us vs)) ∧ vs.length = us.length ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s (.on u) ∧ m.Past u.2 ∧ Like W S P wr Γ m u.1 ∧
        (∀ x ∈ us.zip vs, u.1.lookup x.1.1 = some (some [[heldAs x.1.2.type x.2]])) ∧ ∀ n, n ∉ us.map (·.1) → u.1.lookup n = s.1.lookup n) ∨
      ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s (.fail u) := by
  obtain ⟨M, hM, h1⟩ := ht.now m N hm.1.zone hm.1.saved hm.1.funs hN
  obtain ⟨x, ⟨xs, h2, h3⟩, h4⟩ := h1 r hr
  match xs, h2 with
  | r0 :: rs, ⟨h5, h6⟩ =>
    obtain ⟨y, h7, h8⟩ := h5
    obtain ⟨c, hc, tells⟩ := ht.tell.reads
    have step : ∀ {o : Out State}, (reads (Parts.under R fun _ => M) W.there S).step a s.1 o → (readsAny Can (W.Off P) R W.there S).step a s (o.at m.clock) := fun h => ⟨_, M, _, _, hm.2.1, hM a List.mem_cons_self, .refl, h, rfl⟩
    have bad : ∀ {y}, W.Eval M m e y → y ≠ .ok (some (.str t)) → ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s (.fail u) := fun h9 h10 => by
      obtain ⟨x, h11⟩ := (tells _ _ W.there s.1 _ _ (hM a List.mem_cons_self) (hm.1.eval hS ht.tell.sees hP h9)).2 h10
      exact ⟨_, .inl ⟨_, rfl, step (o := .fail s.1) ⟨rfl, .inl ⟨x, by show Original.Step _ _ _ _ _ (R.stmt a) _; rw [hc]; exact .other h11⟩⟩⟩⟩
    rcases y with _ | x | v
    · exact absurd (ht.tell.total m s.1 _ M hm.1 (hM a List.mem_cons_self)) h7
    · exact .inr (bad h7 nofun)
    · obtain ⟨w, h8, h9⟩ := h8
      by_cases hv : v = some (.str t)
      · subst hv h9
        obtain ⟨q, hq, hy⟩ := ht.tell.type
        have hw : w = .ok (some (.str t)) := h8.elim id fun h => h.trans (by simp only [writtenAs, hq, write_same hy]; rfl)
        subst hw
        have first : (readsAny Can (W.Off P) R W.there S).step a s (.on (s.1, m.clock)) :=
          step (o := .on s.1) (by show Original.Step _ _ _ _ _ (R.stmt a) _; rw [hc]; exact .other ((tells _ _ W.there s.1 _ _ (hM a List.mem_cons_self) (hm.1.eval hS ht.tell.sees hP h7)).1 rfl))
        have h6 : Each (fun (u : String × Expr) r => W.Given M m u.2.type .keep u.2 r) us rs := Each.mono (fun _ _ h => given_own h) (Each.map_left.2 h6)
        have hn : none ∉ rs := fun hn => by
          obtain ⟨u, hu, h9⟩ := each_partner (Each.flip h6) _ hn
          obtain ⟨b, hbm, hb⟩ := each_partner (Each.flip ht.hand) u hu
          exact hb.total m s.1 _ M hm.1 (hM b (List.mem_cons_of_mem _ hbm)) h9
        rcases hands_ends (us := us.map fun u => .of W u.1 u.2) (Each.map_right.1 ht.hand) (fun b hb => hM b (List.mem_cons_of_mem _ hb)) (by simpa only [List.map_map, Function.comp_def, Handed.of] using ht.names) (by simpa only [List.map_map, Function.comp_def, Handed.of] using ht.fresh) hm.1 (Nat.le_refl _) (Each.map_left (R := fun (u : Handed) r => u.value M m r) (f := fun u : String × Expr => Handed.of W u.1 u.2) |>.1 h6) hn with ⟨vs, u, rfl, hl, h9, h10, h11, h12, h13⟩ | ⟨u, h9⟩
        · refine .inl ⟨vs, u, ?_, by simpa using hl, .inr ⟨_, first, h9⟩, ⟨h10, hm.2.2⟩, h11, fun x hx => ?_, by simpa only [List.map_map, Function.comp_def, Handed.of] using h13⟩
          case refine_2 => exact h12 (.of W x.1.1 x.1.2, x.2) (by rw [List.zip_map_left]; exact List.mem_map_of_mem (f := Prod.map (fun u : String × Expr => Handed.of W u.1 u.2) id) hx)
          rcases h3 with ⟨ws, h14, rfl⟩ | ⟨x, h14, _⟩ | ⟨h14, _⟩
          · match ws, h14 with
            | w :: ws, h14 =>
              simp only [List.map_cons, List.cons.injEq, Option.some.injEq, Except.ok.injEq] at h14
              obtain ⟨rfl, h14⟩ := h14
              have : ws = vs := map_ok_inj h14
              subst this; exact h4
          · simp at h14
          · simp at h14
        · exact .inr ⟨u, .inr ⟨_, first, h9⟩⟩
      · exact .inr (bad h7 fun e => hv (by cases e; rfl))

/-- What is read for the text and the values of USING: it fails, or it ends where the text sees the values of USING only, and the variables of the outside are untouched.

題名: 文字列の値を確かめ、USING の値を変数に入れると読んだものは、失敗しうるか、文字列が USING の値だけを見る所に対応する状態で終わり、呼び出した側の変数のテーブルを変えない

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `ns` — INTO の変数
* `below` — 文字列の文のすること
* `o` — 終わり方 -/
theorem execute_texts {rd : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String}
    (ht : Texts (W.frozen S) S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit) {ns : List String} (hn : ns.Nodup)
    {s : State × Nat} (hm : Level W S P wr Γ m s) {below : Code → Memory → Outcome → Prop} {o : Outcome} (ho : W.Executes below m e ns us o) :
    o = .unknown ∨ (∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s (.fail u)) ∨ ∃ m' s0 vs u, W.Ages m m' ∧ Lags (W.Off P) s s0 ∧ Like W S P wr Γ m' s0.1 ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s0 (.on u) ∧ m'.Past u.2 ∧ (∃ N, W.At m' N) ∧
      Like W S P wr Γ m' u.1 ∧ Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) (m'.vars :: Γ.callers)) (m'.enter (usingVars us vs)) u.1 ∧
      (∀ n, n ∉ us.map (·.1) → u.1.lookup n = s0.1.lookup n) ∧ match W.read (m'.enter (usingVars us vs)) t with
        | .refused => o = .failed m'
        | .unknown => o = .unknown
        | .query q => W.During m' (fun m' N => if ns.length = 0 then answered (told (W.Query N (m'.enter (usingVars us vs)) q)) fun r o => o = match r with
              | .ok _ => .on m'
              | .error _ => .failed m'
            else if ns.length = q.output.length then answered (W.Into N m' (m'.enter (usingVars us vs)) q ns) (Assigned m' ns)
            else fun o => o = .failed m') o
        | .other p => if ns.length = 0 then W.Returns false m' [] (below p (m'.enter (usingVars us vs))) o else o = .failed m' := by
  rcases ho with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨m', M, ha, hM, h1⟩
  · have : m.depth = Γ.depth := congrArg (·.2.1) hm.1.choose_spec.2.rest
    omega
  · exact absurd hn h1
  obtain ⟨st, hl0, hm', hk, _⟩ := hm.even ha
  rcases h1 with ⟨r, h1, h2⟩ | ⟨h1, h2⟩
  · rw [text_same hS hm'.wrote he hu] at h1
    rcases texts_ends (W := W.frozen S) (fun _ => rfl) hP ht (s := (st, m'.clock)) ⟨Like.frozen.1 hm', hk⟩ hM h1 with ⟨vs, u, h3, hl, h4, h5, h6, h7, h8⟩ | ⟨u, h3⟩
    · cases h3
      -- inside
      have h9 : Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) (m'.vars :: Γ.callers)) (m'.enter (usingVars us vs)) u.1 := by
        refine ⟨h6.tables, h6.clean, ?_, ?_, ?_, h6.funs, ?_, h6.saved, h6.zone, h6.wrote, h6.holds⟩
        · simp only [Memory.enter, usingVars, Scene.inside, List.map_map]
          have : ∀ {us : List (String × Expr)} {vs : List Value}, vs.length = us.length → (us.zip vs).map (fun u => (u.1.1, u.1.2.type, Core.Conv.keep)) = us.map fun u => (u.1, u.2.type, .keep) := by
            intro us
            induction us with
            | nil => intro vs _; rfl
            | cons u us ih => intro vs hl; cases vs with
              | nil => cases hl
              | cons v vs => simp only [List.zip_cons_cons, List.map_cons, ih (by simpa using hl)]
          exact this hl
        · simpa [Scene.inside, List.map_map, Function.comp_def, Handed.of] using ht.names
        · intro x hx
          obtain ⟨⟨⟨h, e⟩, v⟩, h10, rfl⟩ := List.mem_map.1 hx
          obtain ⟨b, _, hb⟩ := each_partner (Each.flip ht.hand) (h, e) (List.of_mem_zip h10).1
          exact ⟨hb.own, h7 _ h10⟩
        · have h10 : m'.procs = Γ.procs := congrArg (·.1) hm'.rest
          have h11 : m'.depth = Γ.depth := congrArg (·.2.1) hm'.rest
          have h12 : m'.callers = Γ.callers := congrArg (·.2.2) hm'.rest
          simp only [Memory.enter, Scene.inside, h10, h11, h12]
      exact .inr (.inr ⟨m', _, vs, u, ha, hl0, hm', h4, h5, ⟨M, hM⟩, Like.frozen.2 h6, h9, h8, h2⟩)
    · exact .inr (.inl (ends_lag_fail World.Off.grows hl0 h3))
  · exact .inl h2

/-- **A check that the reader adds** (the ASSERT on a value of USING behind LIMIT). It changes nothing. That its condition has an outcome is a premise (`total`).

意味: 場所 `c` の文が、何も変えないか、失敗するもので、`Γ` に対応するどの状態でも、そのどちらかが許されること。 -/
structure Tests (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (c : α) : Prop where
  total : ∀ m s k N, Like W S P wr Γ m s → Can c k N → ∃ d r, R.stmt c = .other d ∧ Step.Ev (N.reading (s.values (R.vars c))) W.there (S N) s d r ∧ (r = .ok s ∨ ∃ x, r = .error x)
  now : W.Timely Γ (Can c) (fun _ _ (_ : Unit) => False)

/-- 意味: `EXECUTE IMMEDIATE` の文字列の文の前に置く文が、文字列の値を確かめ、USING の値を変数に入れ、その後で、変数を読む検査だけを行うものであること。 -/
def Prologue (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (a : α) (as : List α) (e : Expr) (us : List (String × Expr)) (t : String) : Prop :=
  ∃ bs cs, as = bs ++ cs ∧ Texts (W.frozen S) S P wr Can R Γ a bs e us t ∧ ∀ c ∈ cs, ∀ C, Tests W S P wr Can R (Γ.inside (us.map fun u => (u.1, u.2.type)) C) c

theorem Prologue.fresh {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t n : String} (h : Prologue W S P wr Can R Γ a as e us t) (hn : n ∈ us.map (·.1)) : n ∉ Γ.vars.map (·.1) := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h.fresh n hn

theorem foldr_append : ∀ (bs cs : List α), ((bs ++ cs).foldr Flow.stmt .done : Flow α) = (bs.foldr Flow.stmt .done).append (cs.foldr Flow.stmt .done)
  | [], _ => rfl
  | b :: bs, cs => congrArg (Flow.stmt b) (foldr_append bs cs)

/-- 題名: 検査の並びは、何も変えずに終わるか、失敗しうる

変数:
* `cs` — 検査の場所
* `Γ` — 見えるもの
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態
* `k` — 前の文の時刻
* `N` — 関数の意味 -/
theorem checks_end : ∀ {cs : List α}, (∀ c ∈ cs, Tests W S P wr Can R Γ c) → ∀ {m : Memory} {s : State} {k : Nat} {N : Meaning}, Like W S P wr Γ m s → W.At m N → m.Past k →
    (∃ k', m.Past k' ∧ (readsAny Can (W.Off P) R W.there S).Ends (cs.foldr .stmt .done) (s, k) (.on (s, k'))) ∨ ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (cs.foldr .stmt .done) (s, k) (.fail u)
  | [], _, _, s, k, _, _, _, hk => .inl ⟨k, hk, rfl⟩
  | c :: cs, h, m, s, k, N, hl, hN, hk => by
    have cat : ((c :: cs).foldr Flow.stmt .done : Flow α) = (Flow.stmt c .done).append (cs.foldr .stmt .done) := rfl
    rw [cat]
    have hc := h c List.mem_cons_self
    obtain ⟨M, hM, _⟩ := hc.now m N hl.zone hl.saved hl.funs hN
    obtain ⟨d, r, h1, h2, h3⟩ := hc.total m s _ M hl hM
    rcases h3 with rfl | ⟨x, rfl⟩
    · have h4 : (readsAny Can (W.Off P) R W.there S).Ends (.stmt c .done) (s, k) (.on (s, m.clock)) := ends_any (o := .on s) hM hk.1 (ends_stmt.2 (by show Original.Step _ _ _ _ _ (R.stmt c) _; rw [h1]; exact .other h2))
      rcases checks_end (fun c hm => h c (List.mem_cons_of_mem _ hm)) hl hN ⟨Nat.le_refl _, hk.2⟩ with ⟨k', h5, h6⟩ | ⟨u, h5⟩
      · exact .inl ⟨k', h5, Walk.ends_append.2 (.inr ⟨_, h4, h6⟩)⟩
      · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, h4, h5⟩)⟩
    · exact .inr ⟨(s, m.clock), Walk.ends_append.2 (.inl ⟨_, rfl, ends_any (o := .fail s) hM hk.1 (ends_stmt.2 ⟨rfl, .inl ⟨x, by show Original.Step _ _ _ _ _ (R.stmt c) _; rw [h1]; exact .other h2⟩⟩)⟩)⟩

/-- **What is read before the text is run**, for every kind of text: it fails, or it ends where the text sees the values of USING only, and the variables of the outside are untouched.

題名: 文字列の値を確かめ、USING の値を変数に入れ、読み取りの加えた検査を行うと読んだものは、失敗しうるか、文字列が USING の値だけを見る所に対応する状態で終わり、呼び出した側の変数のテーブルを変えない

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `ns` — INTO の変数
* `below` — 文字列の文のすること
* `o` — 終わり方 -/
theorem execute_enters {rd : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String}
    (ht : Prologue W S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit) {ns : List String} (hn : ns.Nodup)
    {s : State × Nat} (hm : Level W S P wr Γ m s) {below : Code → Memory → Outcome → Prop} {o : Outcome} (ho : W.Executes below m e ns us o) :
    o = .unknown ∨ (∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s (.fail u)) ∨ ∃ m' s0 vs u, W.Ages m m' ∧ Lags (W.Off P) s s0 ∧ Like W S P wr Γ m' s0.1 ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt a (as.foldr .stmt .done)) s0 (.on u) ∧ m'.Past u.2 ∧
      Like W S P wr Γ m' u.1 ∧ Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) (m'.vars :: Γ.callers)) (m'.enter (usingVars us vs)) u.1 ∧
      (∀ n, n ∉ us.map (·.1) → u.1.lookup n = s0.1.lookup n) ∧ match W.read (m'.enter (usingVars us vs)) t with
        | .refused => o = .failed m'
        | .unknown => o = .unknown
        | .query q => W.During m' (fun m' N => if ns.length = 0 then answered (told (W.Query N (m'.enter (usingVars us vs)) q)) fun r o => o = match r with
              | .ok _ => .on m'
              | .error _ => .failed m'
            else if ns.length = q.output.length then answered (W.Into N m' (m'.enter (usingVars us vs)) q ns) (Assigned m' ns)
            else fun o => o = .failed m') o
        | .other p => if ns.length = 0 then W.Returns false m' [] (below p (m'.enter (usingVars us vs))) o else o = .failed m' := by
  obtain ⟨bs, cs, rfl, ht, hc⟩ := ht
  have cat : (Flow.stmt a ((bs ++ cs).foldr .stmt .done) : Flow α) = (Flow.stmt a (bs.foldr .stmt .done)).append (cs.foldr .stmt .done) := congrArg _ (foldr_append bs cs)
  rw [cat]
  rcases execute_texts hS hP ht he hu hd hn hm ho with h | ⟨u, h3⟩ | ⟨m', s0, vs, u, ha, hl0, hm', h4, h5, ⟨N, hN⟩, h6, h9, h8, h2⟩
  · exact .inl h
  · exact .inr (.inl ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩)
  · rcases checks_end (fun c hm => hc c hm _) h9 (N := N) hN h5 with ⟨k', h10, h11⟩ | ⟨w, h10⟩
    · exact .inr (.inr ⟨m', s0, vs, (u.1, k'), ha, hl0, hm', Walk.ends_append.2 (.inr ⟨_, h4, h11⟩), h10, h6, h9, h8, h2⟩)
    · exact .inr (.inl (ends_lag_fail World.Off.grows hl0 (Walk.ends_append.2 (.inr ⟨_, h4, h10⟩))))

/-- **`EXECUTE IMMEDIATE` of a statement that is no query for INTO.** The text is what the read script asserts it to be, and the statement that BigQuery reads in it is `p` (`hr`, a premise on the parse of the text, which is an
answer of the analyzer like that for any other statement). A text that makes a function is left out: whether it is there behind the text is not said by the documents (`hf`).

題名: 文字列の値を確かめ、USING の値を変数に入れ、文字列の文を行うと読んだものは、文字列の文が関数を作らず、呼び出した側の変数のテーブルに書かないなら、`EXECUTE IMMEDIATE` のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `rd` — 読む名前
* `wr` — 書く名前
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 文字列の文の後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 文字列を確かめる文の場所
* `as` — 値を変数に入れる文の場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `p` — 文字列を読んだ文
* `f` — その、読んだもの -/
theorem sim_execute {rd : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Γ' : Scene} {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String} {p : Code} {f : Flow α}
    (ht : Prologue W S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit)
    (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .other p)
    (hp : ∀ C, Sim W (Level W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) (Level W S P wr { Γ' with callers := C }) (readsAny Can (W.Off P) R W.there S) p f)
    (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved) (hk : ∀ x ∈ Γ.vars, Spares R x.1 f) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ with procs := Γ'.procs, zone := Γ'.zone, holds := Γ'.holds }) (readsAny Can (W.Off P) R W.there S) (.execute e [] us) (Flow.stmt a (Flow.append (as.foldr .stmt .done) f)) := .of fun n m s hm o ho => by
  obtain ⟨below, hb, hr'⟩ := run_below W n
  rw [hr'] at ho
  show Meets _ _ ((Flow.stmt a (as.foldr .stmt .done)).append f) s o
  rcases execute_enters hS hP ht he hu hd List.nodup_nil hm ho with rfl | ⟨u, h3⟩ | ⟨m', s0, vs, u, ha, hl0, hm', h4, h5, h6, h9, h8, h2⟩
  · exact .quiet nofun id
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩
  simp only [show W.read _ _ = _ from hr _ _ _ h9, List.length_nil, ite_true] at h2
  refine Meets.lag ?_ hl0
  refine Meets.append (L1 := fun t v => t = m'.enter (usingVars us vs) ∧ v = u) (t := m'.enter (usingVars us vs)) ⟨fun t e => by cases e; exact .inl ⟨u, h4, rfl, rfl⟩, fun h => h.elim⟩ fun v hv => ?_
  obtain ⟨_, rfl⟩ := hv
  rw [← flow_append_done f]
  refine returns_meets (L1 := Level W S P wr { Γ' with callers := m'.vars :: Γ.callers }) (fun y hy => below_meets (hp _) (h9.level h5) hb hy) (fun t w h => h.1.choose_spec.2.saved.trans (hg.trans hm'.saved.symm))
    (fun k1 z t1 w hz h13 h14 o h12 => ?_) h2
  obtain ⟨t2, N, hj, _, ⟨x, ⟨xs, h15, h16⟩, h17⟩ | ⟨⟨xs, h15, h16⟩, _⟩⟩ := h12
  · match xs, h15, h16 with
    | [], _, .inl ⟨[], _, h16⟩ =>
      cases h16; subst h17
      refine ⟨fun t e => ?_, fun h => h.elim⟩
      cases e
      obtain ⟨st, k1, k2, k3, k5⟩ := h14.even hj
      have own : ∀ x ∈ Γ.vars, P x.1 = true := fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm'.scope.symm ▸ hx : x ∈ m'.vars.map _)
        exact (hm'.vars z hz).1
      have keeps : ∀ x ∈ Γ.vars, st.lookup x.1 = s0.1.lookup x.1 := fun x hx => (k5 _ (own x hx)).trans ((ends_keeps (World.Off.own (own x hx)) (hk x hx) h13).trans
        (h8 _ fun h => ht.fresh h (List.mem_map_of_mem (f := fun x : String × Ty × Core.Conv => x.1) hx)))
      exact .inl ⟨w, rfl, (Like.level (s := (st, t2.clock)) (hm'.back k2 hf hg (.inl (hz.resolve_left nofun)) (fun _ _ => rfl) keeps) k3).lag k1⟩
    | [], _, .inr (.inl ⟨_, h16, _⟩) => cases h16
    | [], _, .inr (.inr ⟨h16, _⟩) => cases h16
  · match xs, h15, h16 with
    | [], _, .inl ⟨[], _, h16⟩ => cases h16
    | [], _, .inr (.inl ⟨_, h16, _⟩) => cases h16
    | [], _, .inr (.inr ⟨h16, _⟩) => cases h16

end Flowtract.GoogleSql.Tree.Reference
