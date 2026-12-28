import Flowtract.GoogleSql.Tree.Script.ReferenceEnter
import Flowtract.GoogleSql.Tree.Script.Touched

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceCall — CALL of a procedure of the script

What is read for a CALL puts the arguments into variables, keeps the variables of the caller whose tables the body uses for its own, does the body, and brings the values back.

* `copies_ends` — statements that copy one variable into another, and where a value stands after them (`trace`).
* `sim_call` — the statement as a whole.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {m : Memory} {s : State}

/-! ## Copies -/

/-- 意味: 変数の値を、別の変数に入れる 1 つの文。入れる先のテーブル、元のテーブルと、型。 -/
structure Copy where
  dst : String
  src : String
  type : Ty

/-- 意味: 場所 `a` の文が、変数の値を、変えずに別の変数に入れうるか、失敗しうること。 -/
structure Copies (P : String → Bool) (Can : α → Nat → Meaning → Prop) (R : Parts α) (a : α) (c : Copy) : Prop where
  own : P c.dst = true
  type : c.type.sql?.isSome = true ∧ Ty.steady c.type = true
  sees : R.vars a c.src = some c.type
  reads : ∃ b, R.stmt a = .set b ∧ b.tables = [c.dst] ∧ b.cols.map (·.type) = [c.type] ∧
    ∀ k M, Can a k M → ∀ (V : Values) (T : Tables) v, V.value c.src = some (c.type, v) → Gives (M.reading V) T b (.ok [v])

/-- 意味: 文 `cs` を順に行った後にテーブル `n` にある値が、始まりにあったテーブル。 -/
def trace : List Copy → String → String
  | [], n => n
  | c :: cs, n => if trace cs n = c.dst then c.src else trace cs n

/-- 意味: `D` に挙げたどのテーブルも、その型の変数の値を 1 つ持つこと。 -/
def Good (D : List (String × Ty)) (s : State) : Prop := ∀ x ∈ D, ∃ v, s.lookup x.1 = some (some [[heldAs x.2 v]])

/-- 意味: `cs` のどの文も、その前に `D` のテーブルか、前の文が入れたテーブルから、同じ型の値を読むこと。 -/
def Sound : List (String × Ty) → List Copy → Prop
  | _, [] => True
  | D, c :: cs => (c.src, c.type) ∈ D ∧ Sound ((c.dst, c.type) :: D.filter (·.1 ≠ c.dst)) cs

theorem good_put {D : List (String × Ty)} {n : String} {t : Ty} {v : Value} (hg : Good D s) : Good ((n, t) :: D.filter (·.1 ≠ n)) ((n, some [[heldAs t v]]) :: s) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨v, by simp⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    obtain ⟨w, h3⟩ := hg x h1
    exact ⟨w, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 (of_decide_eq_true h2)]; exact h3⟩

/-- 題名: 変数の値を別の変数に入れる文を順に行うと、どのテーブルも、始まりにあったテーブル（`trace`）の値を持って終わりうるか、失敗しうる

変数:
* `cs` — 値を移す文
* `as` — その場所
* `D` — 値を持つテーブル
* `s` — 始まりの状態
* `k` — 時刻
* `M` — 関数の意味 -/
theorem copies_ends {M : Meaning} {k : Nat} : ∀ {cs : List Copy} {as : List α} {D : List (String × Ty)} {s : State} {j : Nat}, Each (Copies P Can R) as cs → (∀ a ∈ as, Can a k M) → Good D s → Sound D cs → j ≤ k →
    (∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) (s, j) (.on u) ∧ u.2 ≤ k ∧ ∀ n, u.1.lookup n = s.lookup (trace cs n)) ∨ ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) (s, j) (.fail u)
  | [], [], _, s, j, _, _, _, _, hj => .inl ⟨(s, j), rfl, hj, fun _ => rfl⟩
  | c :: cs, a :: as, D, s, j, ⟨⟨_, ⟨hq, hy⟩, hv, b, hs, hbt, hbc, hb⟩, h2⟩, hM, hg, ⟨hd1, hd2⟩, hj => by
    obtain ⟨v, h3⟩ := hg _ hd1
    have hM' := hM a List.mem_cons_self
    have hbu : ∀ x ∈ b.cols, x.type = c.type := fun x hm => by simpa using (hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : x.type ∈ [c.type])
    rcases gives_ends (W := W) (R := Parts.under R fun _ => M) (S := S) (s := s) hs (fun x hc => by rw [hbu x hc]; exact ⟨hq, steady_ok hy⟩) (hb k M hM' _ _ v (held_values hv h3)) with ⟨vs, h4, _, h5⟩ | ⟨u, h5⟩
    · cases h4
      rw [hbt, hbc] at h5
      have h6 := ends_any (g := W.Off P) (s := (s, j)) hM' hj h5
      rcases copies_ends h2 (fun a h => hM a (List.mem_cons_of_mem _ h)) (s := (c.dst, some [[heldAs c.type v]]) :: s) (j := k) (good_put hg) hd2 (Nat.le_refl k) with ⟨u, h7, h8, h9⟩ | ⟨u, h7⟩
      · refine .inl ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h6, h7⟩), h8, fun n => (h9 n).trans ?_⟩
        simp only [trace, List.lookup_cons]
        by_cases e : trace cs n = c.dst
        · simp [e, h3]
        · simp [e, beq_eq_false_iff_ne.2 e]
      · exact .inr ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h6, h7⟩)⟩
    · exact .inr ⟨_, (Walk.ends_append (f := .stmt a .done)).2 (.inl ⟨_, rfl, ends_any (s := (s, j)) hM' hj h5⟩)⟩

theorem trace_other : ∀ {cs : List Copy} {n : String}, n ∉ cs.map (·.dst) → trace cs n = n
  | [], _, _ => rfl
  | c :: cs, n, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [trace, trace_other h.2, ite_eq_right h.1]

theorem copies_own : ∀ {cs : List Copy} {as : List α}, Each (Copies P Can R) as cs → ∀ n ∈ cs.map (·.dst), P n = true
  | [], [], _, _, h => by cases h
  | _ :: _, _ :: _, ⟨h1, h2⟩, n, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact h1.own
    · exact copies_own h2 n h

/-! ## The statement -/

/-- 意味: CALL の引数 `a` の値が、名前 `n` の引数として、`h` のものであること。 -/
def Passed (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Γ : Scene) (a : Param × Argument) (h : Handed × String) : Prop := ∀ m s M r, Like W S P wr Γ m s → W.Passes M m a r →
  ∃ x, h.1.value M m x ∧ r = x.map (·.map fun v => ({ name := h.2, type := h.1.type, value := v } : Var))

/-- 意味: CALL と、読んだものが合っていること。

* `hand`、`names`、`fresh` — 引数の値を、呼び出した側の変数とも互いにも違うテーブルに入れる文
* `pass` — それが、引数の値であること
* `begin`、`sound`、`given`、`own` — 呼び出した側の変数を取っておき、引数の値を、引数のテーブルに入れる文。後には、どの引数も、自分の値を持つ
* `save` — 呼び出した側の変数の値を、本体の間に持つテーブル
* `now` — どの文も、書かれた文と同じ時刻に、同じ意味の下で行えること -/
structure Calls (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ : Scene) (as as' : List α) (ps : List (Param × Argument)) (hs : List (Handed × String)) (cs : List Copy)
    (save : String → String) : Prop where
  hand : Each (Hands W S P wr Can R Γ) as (hs.map (·.1))
  names : (hs.map (·.1.table)).Nodup
  fresh : ∀ n ∈ hs.map (·.1.table), n ∉ Γ.vars.map (·.1)
  pass : Each (Passed W S P wr Γ) ps hs
  begin : Each (Copies P Can R) as' cs
  sound : Sound (Γ.vars.map (fun x => (x.1, x.2.1)) ++ hs.map fun h => (h.1.table, h.1.type)) cs
  given : ∀ h ∈ hs, trace cs h.2 = h.1.table
  own : (∀ h ∈ hs, P h.2 = true) ∧ (hs.map (·.2)).Nodup
  save : ∀ x ∈ Γ.vars, trace cs (save x.1) = x.1
  now : W.Timely Γ (fun k M => ∀ b ∈ as ++ as', Can b k M) (fun N m (r : Option (Except Err (List Var))) => All (W.Passes N m) ps r)

/-- 意味: 引数を持つ、手続きの本体の始まりに見えるもの。 -/
def Scene.called (Γ : Scene) (hs : List (Handed × String)) (C : List (List Var)) : Scene :=
  { Γ with vars := hs.map fun h => (h.2, h.1.type, .keep), depth := Γ.depth + 1, callers := C }

/-- What is read before the body. -/
theorem calls_ends {as as' : List α} {ps : List (Param × Argument)} {hs : List (Handed × String)} {cs : List Copy} {save : String → String} (hc : Calls W S P wr Can R Γ as as' ps hs cs save)
    {s : State × Nat} (hm : Like W S P wr Γ m s.1 ∧ m.Past s.2) {N : Meaning} (hN : W.At m N) {r : Option (Except Err (List Var))} (hr : All (W.Passes N m) ps r) :
    (∃ vs u, r = some (.ok ((hs.zip vs).map fun h => { name := h.1.2, type := h.1.1.type, value := h.2 })) ∧ vs.length = hs.length ∧
        (readsAny Can (W.Off P) R W.there S).Ends (Flow.append (as.foldr .stmt .done) (as'.foldr .stmt .done)) s (.on u) ∧ m.Past u.2 ∧ (∀ n, P n = false → u.1.lookup n = s.1.lookup n) ∧
        (∀ x ∈ hs.zip vs, u.1.lookup x.1.2 = some (some [[heldAs x.1.1.type x.2]])) ∧ ∀ x ∈ Γ.vars, u.1.lookup (save x.1) = s.1.lookup x.1) ∨
      ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (Flow.append (as.foldr .stmt .done) (as'.foldr .stmt .done)) s (.fail u) := by
  obtain ⟨M, hM, h1⟩ := hc.now m N hm.1.zone hm.1.saved hm.1.funs hN
  obtain ⟨rs, h2, h3⟩ := h1 r hr
  -- the results of the arguments are those of what is handed over
  obtain ⟨xs, h4, h5⟩ : ∃ xs, Each (fun (h : Handed × String) x => h.1.value M m x) hs xs ∧
      rs = (hs.zip xs).map fun h => h.2.map (·.map fun v => ({ name := h.1.2, type := h.1.1.type, value := v } : Var)) := by
    have go : ∀ {ps : List (Param × Argument)} {hs : List (Handed × String)} {rs}, Each (Passed W S P wr Γ) ps hs → Each (W.Passes M m) ps rs → ∃ xs, Each (fun (h : Handed × String) x => h.1.value M m x) hs xs ∧
        rs = (hs.zip xs).map fun h => h.2.map (·.map fun v => ({ name := h.1.2, type := h.1.1.type, value := v } : Var)) := by
      intro ps
      induction ps with
      | nil =>
        intro hs rs h1 h2
        match hs, rs, h1, h2 with
        | [], [], _, _ => exact ⟨[], trivial, rfl⟩
      | cons p ps ih =>
        intro hs rs h1 h2
        match hs, rs, h1, h2 with
        | h :: hs, r :: rs, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
          obtain ⟨x, h5, rfl⟩ := h1 m s.1 M r hm.1 h3
          obtain ⟨xs, h6, rfl⟩ := ih h2 h4
          exact ⟨x :: xs, ⟨h5, h6⟩, rfl⟩
    exact go hc.pass h2
  have hn : none ∉ xs := fun hn => by
    obtain ⟨u, hu, h9⟩ := each_partner (Each.flip h4) _ hn
    obtain ⟨b, hbm, hb⟩ := each_partner (Each.flip hc.hand) u.1 (List.mem_map_of_mem hu)
    exact hb.total m s.1 _ M hm.1 (hM b (List.mem_append_left _ hbm)) h9
  rcases hands_ends hc.hand (fun b hb => hM b (List.mem_append_left _ hb)) (by simpa only [List.map_map, Function.comp_def] using hc.names) (by simpa only [List.map_map, Function.comp_def] using hc.fresh) hm.1 hm.2.1
    (Each.map_left (R := fun (u : Handed) r => u.value M m r) (f := fun u : Handed × String => u.1) |>.1 h4) hn with ⟨vs, u, rfl, hl, h9, h10, _, h12, h13⟩ | ⟨u, h9⟩
  · have hl : vs.length = hs.length := by simpa using hl
    have h12 : ∀ x ∈ hs.zip vs, u.1.lookup x.1.1.table = some (some [[heldAs x.1.1.type x.2]]) := fun x hx =>
      h12 (x.1.1, x.2) (by rw [List.zip_map_left]; exact List.mem_map_of_mem (f := Prod.map (fun u : Handed × String => u.1) id) hx)
    have h13 : ∀ n, n ∉ hs.map (·.1.table) → u.1.lookup n = s.1.lookup n := by simpa only [List.map_map, Function.comp_def] using h13
    have old : ∀ x ∈ Γ.vars, u.1.lookup x.1 = s.1.lookup x.1 := fun x hx => h13 _ fun h => hc.fresh _ h (List.mem_map_of_mem (f := fun x : String × Ty × Core.Conv => x.1) hx)
    have good : Good (Γ.vars.map (fun x => (x.1, x.2.1)) ++ hs.map fun h => (h.1.table, h.1.type)) u.1 := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm.1.scope.symm ▸ hy : y ∈ m.vars.map _)
        exact ⟨z.value, (old _ hy).trans (hm.1.vars z hz).2⟩
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
        exact ⟨vs[i]'(by omega), h12 (hs[i], vs[i]'(by omega)) (by rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _)⟩
    rcases copies_ends (W := W) (S := S) hc.begin (fun b hb => hM b (List.mem_append_right _ hb)) good hc.sound h10 with ⟨w, h14, h15, h16⟩ | ⟨w, h14⟩
    · refine .inl ⟨vs, w, ?_, hl, Walk.ends_append.2 (.inr ⟨_, h9, h14⟩), ⟨h15, hm.2.2⟩, fun n hn => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · have e : rs = (((hs.zip vs).map fun h => ({ name := h.1.2, type := h.1.1.type, value := h.2 } : Var))).map fun v => some (.ok v) := by
          rw [h5, List.zip_map_right, List.map_map, List.map_map]; rfl
        rcases h3 with ⟨ws, h17, rfl⟩ | ⟨x, h17, _⟩ | ⟨h17, _⟩
        · rw [e] at h17
          rw [List.map_inj_right (fun _ _ h => by simpa using h)] at h17
          rw [h17]
        · rw [e] at h17; simp at h17
        · rw [e] at h17; simp at h17
      · rw [h16, trace_other fun h => by rw [copies_own hc.begin n h] at hn; cases hn]
        refine h13 _ fun h => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        obtain ⟨b, _, hb⟩ := each_partner (Each.flip hc.hand) x.1 (List.mem_map_of_mem hx)
        rw [hb.own] at hn; cases hn
      · rw [h16, hc.given _ (List.of_mem_zip hx).1]; exact h12 x hx
      · rw [h16, hc.save _ hx]; exact old x hx
    · exact .inr ⟨w, Walk.ends_append.2 (.inr ⟨_, h9, h14⟩)⟩
  · exact .inr ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h9⟩)⟩

/-- 意味: 手続きから戻る所と、読んだものが合っていること。`Γ'` は、本体の終わりに見えるもの。`outs` は、値を返す引数、受け取る変数と、型。

* `matched` — 値を返す引数と、受け取る変数の型が同じであること
* `gives`、`types`、`names` — `outs` が、値を返す引数のすべてで、受け取る変数が互いに違うこと
* `copy`、`sound`、`old`、`out` — 取っておいた値と、引数の値を、呼び出した側の変数に入れる文
* `now` — どの文も、同じ時刻に行えること -/
structure Backs (W : World) (P : String → Bool) (Can : α → Nat → Meaning → Prop) (R : Parts α) (Γ Γ' : Scene) (ps : List Param) (args : List Argument) (as : List α) (cs : List Copy) (save : String → String)
    (outs : List (String × String × Ty)) : Prop where
  matched : ∀ a ∈ ps.zip args, a.1.gives = true → ∀ n, a.2 = .variable n → ∃ t l, (n, t, l) ∈ Γ.vars ∧ sameType (a.1.type.getD t) t = .same
  gives : givesBack ps args = outs.map fun o => (o.1, o.2.1)
  types : ∀ o ∈ outs, (o.1, o.2.2, .keep) ∈ Γ'.vars ∧ (o.2.1, o.2.2, .keep) ∈ Γ.vars ∧ P o.2.1 = true ∧ ∃ q, o.2.2.sql? = some q ∧ q.storedAsIs = true
  names : (outs.map (·.2.1)).Nodup
  copy : Each (Copies P Can R) as cs
  sound : Sound (Γ.vars.map (fun x => (save x.1, x.2.1)) ++ outs.map fun o => (o.1, o.2.2)) cs
  old : ∀ x ∈ Γ.vars, x.1 ∉ outs.map (·.2.1) → trace cs x.1 = save x.1
  out : ∀ o ∈ outs, trace cs o.2.1 = o.1
  now : W.Timely Γ (fun k M => ∀ b ∈ as, Can b k M) (fun _ _ (_ : Unit) => True)

theorem Like.turn {u : State} (h : Like W S P wr Γ m s) (hu : ∀ n, P n = false → u.lookup n = s.lookup n) (hv : ∀ x ∈ Γ.vars, u.lookup x.1 = s.lookup x.1) : Like W S P wr Γ m u :=
  ⟨h.tables.turn h.clean hu, h.clean, h.scope, h.names, fun x hx => ⟨(h.vars x hx).1, (hv _ (h.scope ▸ List.mem_map_of_mem (f := fun x : Var => (x.name, x.type, x.limit)) hx)).trans (h.vars x hx).2⟩,
    h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩

/-- 題名: 引数の値を呼び出した側の変数に入れるときに許されるのは、型が同じで、書き込んでも変わらない値なら、引数の値だけである

変数:
* `M` — 関数の意味
* `xs` — 引数
* `ys` — 受け取る変数
* `r` — 値かエラー -/
theorem outs_same {M : Meaning} : ∀ {xs ys : List Var} {ts : List Ty}, xs.map (fun x => (x.type, x.limit)) = ts.map (·, .keep) → ys.map (fun x => (x.type, x.limit)) = ts.map (·, .keep) →
    (∀ t ∈ ts, ∃ q, t.sql? = some q ∧ q.storedAsIs = true) → ∀ {r}, All (fun (a : Var × Var) r => ∃ b : Bool, Converts M (sameType a.1.type a.2.type) a.1.type a.2.type (if b then a.2.limit else .keep) a.1.value r) (xs.zip ys) r →
    r = some (.ok (xs.map (·.value))) := by
  intro xs ys ts h1 h2 h3 r ⟨rs, h4, h5⟩
  have key : ∀ {xs ys : List Var} {ts : List Ty} {rs}, xs.map (fun x => (x.type, x.limit)) = ts.map (·, .keep) → ys.map (fun x => (x.type, x.limit)) = ts.map (·, .keep) → (∀ t ∈ ts, ∃ q, t.sql? = some q ∧ q.storedAsIs = true) →
      Each (fun (a : Var × Var) r => ∃ b : Bool, Converts M (sameType a.1.type a.2.type) a.1.type a.2.type (if b then a.2.limit else .keep) a.1.value r) (xs.zip ys) rs → rs = (xs.map (·.value)).map fun v => some (.ok v) := by
    intro xs
    induction xs with
    | nil => intro ys ts rs _ _ _ h; cases rs with
      | nil => rfl
      | cons => cases h
    | cons x xs ih =>
      intro ys ts rs h1 h2 h3 h
      match ys, ts, rs, h1, h2, h with
      | [], _ :: _, _, _, h2, _ => cases h2
      | _, [], _, h1, _, _ => cases h1
      | y :: ys, t :: ts, r :: rs, h1, h2, ⟨⟨b, z, h4, h5⟩, h6⟩ =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1 h2
        obtain ⟨⟨rfl, _⟩, h1⟩ := h1
        obtain ⟨⟨h7, h8⟩, h2⟩ := h2
        rw [ih h1 h2 (fun t h => h3 t (List.mem_cons_of_mem _ h)) h6]
        have h9 : (if b then y.limit else Core.Conv.keep) = .keep := by cases b <;> simp [h8]
        rw [h7, sameType, coercion_self] at h4
        rw [h7, h9] at h5
        cases h4
        obtain ⟨w, h10, rfl⟩ := h5
        obtain ⟨q, hq, hy⟩ := h3 _ List.mem_cons_self
        have : w = .ok x.value := by
          simp only [Kept, fitted, Core.strict1] at h10
          have h11 : Stored x.type x.value w := by cases hx : x.value <;> rw [hx] at h10 <;> exact h10
          exact h11.elim id fun h => h.trans (by simp only [writtenAs, hq, write_same hy]; rfl)
        rw [this]; rfl
  have h4 := key h1 h2 h3 h4
  rcases h5 with ⟨ws, h6, rfl⟩ | ⟨x, h6, _⟩ | ⟨h6, _⟩
  · rw [h4] at h6
    rw [map_ok_inj h6.symm]
  · rw [h4] at h6; simp at h6
  · rw [h4] at h6; simp at h6

/-- What is read after the body. `u` is the state behind the body and `s` the one in which the caller stands. -/
theorem backs_meets {Γ' : Scene} {ps : List Param} {args : List Argument} {as : List α} {cs : List Copy} {save : String → String} {outs : List (String × String × Ty)} (hc : Backs W P Can R Γ Γ' ps args as cs save outs)
    (hm : Like W S P wr Γ m s) (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved) (hz : Γ.zone = none) (hz' : Γ'.zone = none) {t : Memory} {u : State × Nat} (h' : Level W S P wr { Γ' with callers := m.vars :: Γ.callers } t u)
    (hn : ∀ x ∈ Γ.vars, P (save x.1) = true) (hk : ∀ x ∈ Γ.vars, u.1.lookup (save x.1) = s.lookup x.1) {k z : Bool} {o : Outcome} {q : Prop}
    (h : W.During t (fun t' M => answered (Outs M (m.back k z t') t' (givesBack ps args)) (Assigned (m.back k z t') ((givesBack ps args).map (·.2)))) o) :
    Meets q (Level W S P wr { Γ with procs := Γ'.procs, holds := Γ'.holds }) (readsAny Can (W.Off P) R W.there S) (as.foldr .stmt .done) u o := by
  obtain ⟨t', N, hj, hN, h⟩ := h
  obtain ⟨st, hl0, h1, hpast, hown⟩ := h'.even hj
  refine Meets.lag (s0 := (st, t'.clock)) ?_ hl0
  replace hk : ∀ x ∈ Γ.vars, st.lookup (save x.1) = s.lookup x.1 := fun x hx => (hown _ (hn x hx)).trans (hk x hx)
  obtain ⟨M, hM, _⟩ := hc.now t' N (h1.zone.trans (hz'.trans hz.symm)) (h1.saved.trans hg) (h1.funs.trans hf) hN
  have good : Good (Γ.vars.map (fun x => (save x.1, x.2.1)) ++ outs.map fun o => (o.1, o.2.2)) st := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm.scope.symm ▸ hy : y ∈ m.vars.map _)
      exact ⟨z.value, (hk _ hy).trans (hm.vars z hz).2⟩
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, e⟩ := List.mem_map.1 (h1.scope.symm ▸ (hc.types o ho).1 : _ ∈ t'.vars.map _)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact ⟨z.value, by rw [← e1, ← (Prod.mk.inj e2).1]; exact (h1.vars z hz).2⟩
  rcases copies_ends (W := W) (S := S) hc.copy hM good hc.sound (Nat.le_refl t'.clock) with ⟨w, h2, h3, h4⟩ | ⟨w, h2⟩
  rotate_left
  · exact .fail ⟨w, h2⟩
  -- the state in which only the tables of the caller's variables are as before
  let base : State := (Γ.vars.map (·.1)).zip ((Γ.vars.map (·.1)).map fun n => (s.lookup n).getD none) ++ st
  have own : ∀ x ∈ Γ.vars, P x.1 = true := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm.scope.symm ▸ hx : x ∈ m.vars.map _)
    exact (hm.vars z hz).1
  have b1 : ∀ n, P n = false → base.lookup n = st.lookup n := fun n hn => lookup_zip_out fun h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    rw [own x hx] at hn; cases hn
  have b2 : ∀ x ∈ Γ.vars, base.lookup x.1 = s.lookup x.1 := fun x hx => by
    refine (lookup_zip_map (List.mem_map_of_mem hx)).trans ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm.scope.symm ▸ hx : x ∈ m.vars.map _)
    simp [(hm.vars z hz).2]
  have back := hm.back (k := k) (z := z) h1 hf hg (.inr (hz'.trans hz.symm)) b1 b2
  rw [hz', ← hz] at back
  -- the values that come back
  have t1 : Holds Γ'.vars (outs.map (·.1)) (outs.map fun o => (o.2.2, .keep)) := each_maps fun o ho => (hc.types o ho).1
  have t2 : Holds Γ.vars (outs.map (·.2.1)) (outs.map fun o => (o.2.2, .keep)) := each_maps fun o ho => (hc.types o ho).2.1
  obtain ⟨xs, f1, f2⟩ := h1.found t1
  obtain ⟨ys, f3, f4⟩ := back.found t2
  have g1 : (givesBack ps args).map (·.1) = outs.map (·.1) := by rw [hc.gives, List.map_map]; rfl
  have g2 : (givesBack ps args).map (·.2) = outs.map (·.2.1) := by rw [hc.gives, List.map_map]; rfl
  have only : ∀ {r}, Outs N (m.back k z t') t' (givesBack ps args) r → r = some (.ok (xs.map (·.value))) := fun {r} h => by
    simp only [Outs, g1, g2, f1, f3] at h
    refine outs_same (ts := outs.map (·.2.2)) (f2.trans (by rw [List.map_map]; rfl)) (f4.trans (by rw [List.map_map]; rfl)) (fun t ht => ?_) h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ht
    exact (hc.types o ho).2.2.2
  rcases h with ⟨r, h5, h6⟩ | ⟨h5, _⟩
  rotate_left
  · cases only h5
  cases only h5
  rw [g2] at h6
  cases h6
  refine ⟨fun t e => ?_, fun h => h.elim⟩
  cases e
  have hl : xs.length = outs.length := by simpa using congrArg List.length f2
  let cols : List Col := outs.map fun o => ⟨0, "", "", o.2.2⟩
  have typed : Typed? Γ.vars (outs.map (·.2.1)) cols := t2.typed (Γ := { Γ with procs := Γ'.procs, holds := Γ'.holds }) (by simp [cols])
  have done := back.puts hc.names typed (fun n hn => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hn; exact (hc.types o ho).2.2.1) (vs := xs.map (·.value)) (by simp [cols, hl])
  have ct : cols.map (·.type) = outs.map (·.2.2) := by simp [cols]
  rw [ct] at done
  refine .inl ⟨w, h2, Like.level (s := w) (done.turn (fun n hn => ?_) (fun x hx => ?_)) ⟨h3, hpast.2⟩⟩
  · have n1 : n ∉ outs.map (·.2.1) := fun h => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h; rw [(hc.types o ho).2.2.1] at hn; cases hn
    rw [h4, trace_other fun h => by rw [copies_own hc.copy n h] at hn; cases hn]
    exact (b1 n hn).symm.trans (lookup_zip_out n1).symm
  · by_cases hx' : x.1 ∈ outs.map (·.2.1)
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 hx'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      rw [h4, ← e, hc.out _ ho]
      have hix : i < xs.length := by omega
      -- the variable of the body
      have l1 : ((outs.map (·.2.1)).zip (xs.map (·.value))).lookup outs[i].2.1 = some xs[i].value :=
        lookup_nodup (by rw [List.map_fst_zip (by simp [hl])]; exact hc.names) (by
          refine List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      have l2 : ((outs.map (·.2.1)).zip (outs.map (·.2.2))).lookup outs[i].2.1 = some outs[i].2.2 :=
        lookup_nodup (by rw [List.map_fst_zip (by simp)]; exact hc.names) (by
          refine List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      rw [lookup_app, cells_lookup l1 l2]
      have h7 : t'.var? outs[i].1 = some xs[i] := by
        obtain ⟨y, e1, e2⟩ := Each.get (each_mapM.1 f1) (i := i) (a := outs[i].1) (by simp [hi])
        rw [List.getElem?_eq_getElem hix] at e1; cases e1; exact e2
      obtain ⟨h8, h9⟩ := var_name h7
      have h10 : xs[i].type = outs[i].2.2 := by
        have := congrArg (·[i]?) f2
        simp [hix, hi] at this
        exact this.1
      have := (h1.vars _ h8).2
      rw [h9, h10] at this
      exact this
    · rw [h4, hc.old x hx hx', hk x hx]
      exact (b2 x hx).symm.trans (lookup_zip_out hx').symm

/-- **CALL.** The procedure is one the script made, of a known body, and the call stands less deep than the limit. Two things are asked that no reader's rule gives:

* `hz`: no default time zone is set where the call stands. The documents do not say whether the body starts with the one that was set (`World.Calls` permits both), and what was read has only one of them.
* `hf`: the body makes no function. Whether a temporary function outlives the body is not said either.

A RETURN in the body is permitted to end the whole script (`World.Returns`), which what was read does not do, so `hp` asks that such a body can fail (`Sim`).

題名: 引数を変数に入れ、本体を行い、値を呼び出した側の変数に戻すと読んだものは、既定の時間帯が設定されておらず、本体が関数を作らないなら、CALL のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `rd` — 読む名前
* `wr` — 書く名前
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 本体の終わりに見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `n` — 手続きの名前
* `p` — 手続き
* `args` — 引数
* `as` — 引数の値を計算する文の場所
* `as'` — 変数を取っておき、引数に値を入れる文の場所
* `as''` — 値を戻す文の場所
* `hs` — 引数の値
* `cs` — 本体の前に値を移す文
* `cs'` — 本体の後に値を移す文
* `save` — 呼び出した側の変数の値を、本体の間に持つテーブル
* `outs` — 値を返す引数と、受け取る変数
* `f` — 本体を読んだもの -/
theorem sim_call {rd : String → Prop} (hS : W.Still rd wr S) {Γ' : Scene} {n : String} {p : Procedure} {args : List Argument} {as as' as'' : List α} {hs : List (Handed × String)} {cs cs' : List Copy} {save : String → String}
    {outs : List (String × String × Ty)} {f : Flow α} (hl : Γ.procs.lookup n = some p) (hd : Γ.depth + 1 < depthLimit) (ha : p.params.length = args.length) (hz : Γ.zone = none)
    (hu : ∀ a ∈ args, a.Uses rd) (hc : Calls (W.frozen S) S P wr Can R Γ as as' (p.params.zip args) hs cs save) (hb : Backs W P Can R Γ Γ' p.params args as'' cs' save outs)
    (hp : ∀ C, Sim W (Level W S P wr (Γ.called hs C)) (Level W S P wr { Γ' with callers := C }) (readsAny Can (W.Off P) R W.there S) p.body f)
    (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved) (hz' : Γ'.zone = none) (hk : ∀ x ∈ Γ.vars, Spares R (save x.1) f) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ with procs := Γ'.procs, holds := Γ'.holds }) (readsAny Can (W.Off P) R W.there S) (.call n args)
      (Flow.append (Flow.append (as.foldr .stmt .done) (as'.foldr .stmt .done)) (f.append (as''.foldr .stmt .done))) := .of fun j m s hm o ho => by
  obtain ⟨below, hbl, hr'⟩ := run_below W j
  rw [hr'] at ho
  generalize hq : (deep _ m ≤ j) = q
  replace hq : q → f.size + (depthLimit - m.depth) ≤ j := by subst hq; intro h; simp only [deep, size_append] at h; omega
  have r1 : m.procs = Γ.procs := congrArg (·.1) hm.1.choose_spec.2.rest
  have r2 : m.depth = Γ.depth := congrArg (·.2.1) hm.1.choose_spec.2.rest
  have r3 : m.callers = Γ.callers := congrArg (·.2.2) hm.1.choose_spec.2.rest
  rcases ho with ⟨h1, _⟩ | ⟨_, h1⟩
  · omega
  rw [r1, hl] at h1
  dsimp only at h1
  split at h1
  rotate_left
  · rename_i h2
    refine absurd ⟨ha, ?_⟩ h2
    rw [hb.gives, List.map_map]; exact hb.names
  rcases h1 with ⟨⟨a, h2, h3, y, z, h4, h5, h6⟩, _⟩ | ⟨m', M, ha', hM, h1⟩
  · obtain ⟨t, l, h7, h8⟩ := hb.matched a h2 h3 y h4
    obtain ⟨h9, h10⟩ := var_name h5
    have h11 : (z.name, z.type, z.limit) ∈ Γ.vars := hm.1.choose_spec.2.scope ▸ List.mem_map_of_mem (f := fun x : Var => (x.name, x.type, x.limit)) h9
    rw [h10] at h11
    cases one_type hm.1.choose_spec.2.names h7 h11
    exact absurd h8 h6
  obtain ⟨st, hl0, hm', hpast, _⟩ := hm.even ha'
  have r1 : m'.procs = Γ.procs := congrArg (·.1) hm'.rest
  have r2 : m'.depth = Γ.depth := congrArg (·.2.1) hm'.rest
  have r3 : m'.callers = Γ.callers := congrArg (·.2.2) hm'.rest
  refine Meets.lag (s0 := (st, m'.clock)) ?_ hl0
  rcases h1 with ⟨r, h1, h2⟩ | ⟨h1, h2⟩
  rotate_left
  · subst h2; exact .quiet nofun id
  rw [passes_same hS hm'.wrote hu] at h1
  rcases calls_ends (W := W.frozen S) hc (s := (st, m'.clock)) ⟨Like.frozen.1 hm', hpast⟩ hM h1 with ⟨vs, u, h3, hl', h4, h5, h6, h7, h8⟩ | ⟨u, h3⟩
  rotate_left
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩
  cases h3
  obtain ⟨z, hz1, h2⟩ := h2
  have hz2 : z = none := hz1.elim (fun h => h.trans (hm'.zone.trans hz)) id
  subst hz2
  -- the body begins
  have h9 : Like W S P wr (Γ.called hs (m'.vars :: Γ.callers))
      { m'.enter ((hs.zip vs).map fun h => { name := h.1.2, type := h.1.1.type, value := h.2 }) with zone := none, depth := m'.depth + 1 } u.1 := by
    refine ⟨hm'.tables.turn hm'.clean h6, hm'.clean, ?_, ?_, ?_, hm'.funs, ?_, hm'.saved, hz.symm, hm'.wrote, hm'.holds⟩
    · simp only [Memory.enter, Scene.called, List.map_map]
      have : ∀ {hs : List (Handed × String)} {vs : List Value}, vs.length = hs.length → (hs.zip vs).map (fun u => (u.1.2, u.1.1.type, Core.Conv.keep)) = hs.map fun u => (u.2, u.1.type, .keep) := by
        intro us
        induction us with
        | nil => intro vs _; rfl
        | cons u us ih =>
          intro vs hl
          cases vs with
          | nil => cases hl
          | cons v vs => simp only [List.zip_cons_cons, List.map_cons, ih (by simpa using hl)]
      exact this hl'
    · simpa only [Scene.called, List.map_map, Function.comp_def] using hc.own.2
    · intro x hx
      obtain ⟨⟨h, v⟩, h10, rfl⟩ := List.mem_map.1 hx
      exact ⟨hc.own.1 h (List.of_mem_zip h10).1, h7 _ h10⟩
    · simp only [Memory.enter, Scene.called, r1, r2, r3]
  refine Meets.append (L1 := fun t v => t = m ∧ v = u) (t := m) ⟨fun t e => by cases e; exact .inl ⟨u, h4, rfl, rfl⟩, fun h => h.elim⟩ fun v hv => ?_
  obtain ⟨_, rfl⟩ := hv
  refine returns_meets (L1 := Level W S P wr { Γ' with callers := m'.vars :: Γ.callers }) (fun y hy => below_meets (hp _) (h9.level h5) hbl (fun h => by have := hq h; have := SameDepth.ages ha'; simp only [deep]; omega) hy) (fun t w h => h.1.choose_spec.2.saved.trans (hg.trans hm'.saved.symm)) (fun k1 z t1 w _ h13 h14 o h12 => ?_) h2
  have own : ∀ x ∈ Γ.vars, P (save x.1) = true := fun x hx => by
    by_cases e : save x.1 ∈ cs.map (·.dst)
    · exact copies_own hc.begin _ e
    · rw [← trace_other e, hc.save x hx]
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hm'.scope.symm ▸ hx : x ∈ m'.vars.map _)
      exact (hm'.vars z hz).1
  exact backs_meets hb hm' hf hg hz hz' h14 own (fun x hx => (ends_keeps (World.Off.own (own x hx)) (hk x hx) h13).trans (h8 x hx)) h12

end Flowtract.GoogleSql.Tree.Reference
