import Flowtract.GoogleSql.Tree.Script.ReferenceStraight
import Flowtract.GoogleSql.Tree.Script.ReferenceWhole
import Flowtract.GoogleSql.Tree.Script.Said.Blocks
import Flowtract.GoogleSql.Tree.Answered

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Checks — statements that are passed over, and the reader's own checks

* `passed_matched` — a statement that changes neither a row nor a column when it runs (GRANT, SET OPTIONS, ALTER of a default, of NOT NULL or of a key). Nothing is read for it. That it succeeds is what a delivered sentence asks to
  confirm; `silent_asks` says that the reader leaves some such sentence about the object of each of these statements, not that every part of the statement is named in one. SET OPTIONS with an expiration is
  passed over too, although rows can go away later: that is no part of the written script here, and the sentence for it says so (`fadeNote`).
* `checked_matched` — a statement on tables with checks of the reader's own before and behind it: the default values it declares are computed before it, the keys that it can break are asked behind it.
* `passed_checked_matched` — a statement that is passed over, where only the checks are read: ALTER TABLE that declares a key or a default value.

A check changes nothing. It must not drop a run without notice either: where it had no outcome at all, what is read would permit nothing. So it is asked that every check has one (`Weighs`), and `keyCheck_weighs`,
`tried_weighs` show it for the checks the reader writes, where the tables have rows of the columns the script sees (`Stocked`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd : String → Prop} {wr : Writes} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-! ## Statements that are passed over -/

/-- 題名: 渡した前提の一覧が、成功することを挙げる、行も列もすぐには変えない文には、読んだ側に何も無くてよい

変数:
* `W` — スクリプトの周り
* `Γ` — 文の前に見えるもの
* `ts` — 渡した前提の文の並び
* `what` — 文の言うこと
* `name` — 文の対象
* `hc` — 前提の文が挙げる文が、断られないこと -/
theorem passed_matched {ts : List String} {what name : String} (hs : Γ.saved = none) (hc : W.Confirmed ts) (ht : ∃ t ∈ ts, Asks t what name) :
    Matched W S P rd wr Can (places α) Γ (.passed what name) .done Γ := .passed hs (hc what name ht)

/-- 意味: 前提の文の並びに、`name` についての文 `what` が成功することを言うものがあることの検査。 -/
def asksB (ts : List String) (what name : String) : Bool :=
  ts.any fun t => [grantEffect, optionEffect, clearEffect, alterEffect, undemandEffect, stayEffect].any (fun e => t == passedNote what name e) || t == fadeNote what name || t == absentNote what name || t == demandNote what name || t == leavesNote what name

theorem asksB_ok {ts : List String} {what name : String} (h : asksB ts what name = true) : ∃ t ∈ ts, Asks t what name := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (((⟨e, _, h⟩ | h) | h) | h) | h
  · exact ⟨t, ht, .inl ⟨e, h⟩⟩
  · exact ⟨t, ht, .inr (.inl h)⟩
  · exact ⟨t, ht, .inr (.inr (.inl h))⟩
  · exact ⟨t, ht, .inr (.inr (.inr (.inl h)))⟩
  · exact ⟨t, ht, .inr (.inr (.inr (.inr h)))⟩

/-- 題名: 行か後の文に関わる設定についての前提の文は、どれも、その文が成功することを言う -/
theorem setting_asks {x : (RawOption → Bool) × (String → String → String)} (h : x ∈ settingNotes) (what name : String) : Asks (x.2 what name) what name := by
  simp only [settingNotes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inl ⟨_, rfl⟩

theorem option_asks {gone : Bool} {place : Option String} {kind name : String} {actions : List RawAction} : ∃ what, ∃ t ∈ optionNotes gone place kind name actions, Asks t what name := by
  unfold optionNotes
  dsimp only
  split
  · exact ⟨_, _, List.mem_singleton.2 rfl, .inr (.inr (.inl rfl))⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨t, ht⟩ := List.isEmpty_eq_false_iff_exists_mem.1 h.2
      obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ht
      split at hm
      · cases hm
      · exact ⟨_, t, List.mem_append_left _ (List.mem_append_right _ ht), List.mem_singleton.1 hm ▸ setting_asks hx _ _⟩
    · exact ⟨_, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 (Eq.refl (passedNote _ name optionEffect)))), .inl ⟨_, rfl⟩⟩

/-- 意味: 行も列も変えないので読み飛ばす種類の文の、対象。GRANT と、設定か既定の値かキーを変える文。 -/
def _root_.Flowtract.GoogleSql.Tree.RawStmt.skips : RawStmt → Option String
  | .access false g => some (grantObject g)
  | .alter _ (path, _, _) | .options path _ _ => some (pathName path)
  | _ => none

/-- **No statement is passed over in silence.** The sentences are those of `RawStmt.silentNotes`, which reach the answer (`commands_passed`, `Translate.Delivered.statementPremises`).

題名: 読み飛ばす種類の文には、その対象について、文か、その一部が成功することを言う前提の文が、少なくとも 1 つある

文のどの部分も挙げてあることは、述べない。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `st` — 文
* `name` — 文の対象 -/
theorem silent_asks {s : Tree.Scope} {place : Option String} {st : RawStmt} {name : String} (h : st.skips = some name) : ∃ what, ∃ t ∈ st.silentNotes s place, Asks t what name := by
  unfold RawStmt.skips at h
  split at h
  · rename_i g
    cases h
    have h1 : ∃ what, ∃ t ∈ (RawStmt.access false g).passedNotes s place, Asks t what (grantObject g) := by
      unfold RawStmt.passedNotes grantNotes
      exact ⟨_, _, List.mem_cons_self, .inl ⟨grantEffect, rfl⟩⟩
    exact h1.imp fun _ ⟨t, h2, h3⟩ => ⟨t, List.mem_append_right _ h2, h3⟩
  · rename_i view path actions quiet
    cases h
    by_cases h1 : actions.all (·.only?.isSome) = true
    · obtain ⟨w, t, ht, h2⟩ := option_asks (gone := quiet.getD false && !view && s.lacks (pathName path)) (place := place) (kind := if view then "ALTER VIEW" else "ALTER TABLE") (name := pathName path) (actions := actions)
      refine ⟨w, t, List.mem_append_right _ ?_, h2⟩
      simp only [RawStmt.passedNotes, h1, Bool.true_or, ite_true]
      exact ht
    · have h3 : s.idleNote place (pathName path) actions ∈ (RawStmt.alter view (path, actions, quiet)).silentNotes s place :=
        List.mem_append_left _ (by simp only [h1]; exact List.mem_singleton.2 rfl)
      by_cases h4 : (s.table? (pathName path)).isNone = true
      · exact ⟨_, _, h3, .inr (.inr (.inl (by unfold Scope.idleNote; rw [ite_eq_left h4])))⟩
      · exact ⟨_, _, h3, .inl ⟨alterEffect, by unfold Scope.idleNote; rw [ite_eq_right h4]; rfl⟩⟩
  · rename_i path os quiet
    cases h
    obtain ⟨w, t, ht, h2⟩ := option_asks (gone := quiet.getD false && !false && s.lacks (pathName path)) (place := place) (kind := "ALTER TABLE") (name := pathName path) (actions := [.options os])
    exact ⟨w, t, List.mem_append_right _ ht, h2⟩
  · cases h

/-! ## Checks -/

/-- 意味: 何も変えない文 `c` に、テーブルの内容が `T` のとき、結果があると言えること。どの関数にも結果があり、書き方のどこにも結果の無いところが無い。ASSERT では、行が 1 つで列が 1 つの問い合わせに限る。 -/
def Weighs (M : Meaning) (T : Tables) : Command → Prop
  | .assert q => q.scan.Meets (.answered M T) ∧ q.Fits M T ∧ ∃ c, q.output = [c] ∧ ∃ h es g, q.scan = .project h es (.singleRow g)
  | .query _ q => q.scan.Meets (.answered M T) ∧ q.Fits M T
  | _ => False

theorem lone_row {M : Meaning} {T : Tables} {q : Stmt} {c : String × Col} {h : Head} {es : List (Col × Expr)} {g : Head} {rows : List (List Value)} (ho : q.output = [c]) (hs : q.scan = .project h es (.singleRow g))
    (hr : Stmt.Ev M T q (.ok rows)) : ∃ v, rows = [[v]] := by
  cases hr with
  | rows h1 h2 h3 =>
    rw [hs] at h1
    cases h1 with
    | project h4 h5 h6 =>
      cases h4
      cases h5 with
      | cons _ h7 =>
        cases h7
        obtain rfl := List.perm_singleton.1 (delivered_perm h6)
        rw [ho] at h2
        obtain ⟨xs, h8, h9⟩ := Option.bind_eq_some_iff.1 (by simpa only [List.mapM_cons, List.mapM_nil, bind, pure, Option.bind_some] using h2)
        cases h9
        obtain ⟨v, _, h10⟩ := Option.bind_eq_some_iff.1 (by simpa only [Asn.vals, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, bind, pure, Option.bind_some] using h8)
        cases h10
        exact ⟨v, List.perm_singleton.1 h3⟩

theorem weighs_step {E : String → Option Bool} {M N : Meaning} {st : State} {c : Command} (h : Weighs M (st.tables (S N)) c) : Step.Ev M E (S N) st c (.ok st) ∨ ∃ e, Step.Ev M E (S N) st c (.error e) := by
  cases c with
  | assert q =>
    obtain ⟨h1, h2, c, h3, hd, es, g, h4⟩ := h
    obtain ⟨r, hr⟩ := Stmt.outcome h1 h2
    cases r with
    | error e => exact .inr ⟨e, .fail trivial (.assertErr hr)⟩
    | ok rows =>
      obtain ⟨v, rfl⟩ := lone_row h3 h4 hr
      by_cases hv : v = some (.bool true)
      · subst hv; exact .inl (.run (c := .assert q) trivial (.assert hr))
      · exact .inr ⟨_, .fail trivial (.assertFails hr hv)⟩
  | query b q =>
    obtain ⟨r, hr⟩ := Stmt.outcome h.1 h.2
    cases hx : (r >>= stored q.types) with
    | error e => exact .inr ⟨e, .fail trivial (.queryErr ⟨r, hr, hx.symm⟩)⟩
    | ok rows => exact .inl (.run (c := .query b q) trivial (.query ⟨r, hr, hx.symm⟩))
  | _ => exact h.elim

/-- 題名: どれにも結果がある確かめの並びは、何も変えずに成功するか、失敗する

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `M` — 関数の意味
* `N` — 前からあるものを読む時の、関数の意味
* `st` — 状態
* `ks` — 確かめの並び -/
theorem weighs_checks {E : String → Option Bool} {M N : Meaning} {st : State} : ∀ {ks : List Command}, (∀ c ∈ ks, Weighs M (st.tables (S N)) c) → Checks S E M N st ks
  | [], _ => .inl rfl
  | c :: ks, h => by
    rcases weighs_step (E := E) (h c List.mem_cons_self) with h1 | ⟨e, h1⟩
    · exact (weighs_checks (E := E) fun c hc => h c (List.mem_cons_of_mem _ hc)).imp (fun h2 => .inl ⟨st, h1, h2⟩) fun ⟨e, h2⟩ => ⟨e, .inl ⟨st, h1, h2⟩⟩
    · exact .inr ⟨e, .inr ⟨e, rfl, h1⟩⟩

theorem weighs_leaves {M : Meaning} {T : Tables} {c : Command} (h : Weighs M T c) : c.writes ++ c.dropped = [] := by
  cases c with
  | assert | query => rfl
  | _ => exact h.elim

/-! ## The checks of keys -/

/-- 意味: キーの確かめが使う関数に、どの引数の値でも結果があること。 -/
structure Totals (M : Meaning) : Prop where
  not : ∀ t v, ∃ r, M.scalar (Build.fn "GoogleSQL:$not") [] t [v] r
  null : ∀ t v, ∃ r, M.scalar (Build.fn "GoogleSQL:$is_null") [] t [v] r
  equal : ∀ t a b, ∃ r, M.scalar (Build.fn "GoogleSQL:$equal") [] t [a, b] r

theorem leaf_total {D : Decls} {w : Core.World} {n : String} {f : Fn} {op : Core.Fn} (k : Leaf D f op) (t : Ty) (vs : List Value) : ∃ r, (meaning D w n).scalar f [] t vs r := by
  refine ⟨op.app w.env vs, ?_⟩
  simp only [meaning, k.free, k.fixed]
  exact ⟨.fn op, by simp only [calledFor, k.untyped, calledOp]; rw [k.op, k.safe]; rfl, rfl⟩

/-- 題名: 契約が同じ名前を使わなければ、キーの確かめが使う関数には、どの引数の値でも結果がある

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem totals_meaning {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ≠ "GoogleSQL:$is_true" ∧ e.name ≠ "GoogleSQL:$not") (h1 : Extern.leaves D.externs (builtin "$is_null") = true)
    (h2 : Extern.leaves D.externs (builtin "$equal") = true) : Totals (meaning D w n) where
  not t v := by
    have callee : scalarCallee D (Build.fn "GoogleSQL:$not") = none := by
      have : D.extern? "GoogleSQL:$not" (Build.fn "GoogleSQL:$not").sig = none := by
        rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
        intro e he h
        exact (hD e he).2 (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1
      rw [scalarCallee]
      show (D.extern? "GoogleSQL:$not" _).bind _ = none
      rw [this]; rfl
    refine ⟨Core.Fn.not.app w.env [v], ?_⟩
    simp only [meaning, callee]
    exact ⟨.fn .not, by rfl, by rfl⟩
  null t v := leaf_total (.isNull h1) t _
  equal t a b := leaf_total (.equal h2) t _

/-- 意味: 列 `cols` の `i` 番目が、値の意味を持つ型の列であること。 -/
def Valued (cols : List (String × Option Ty)) (i : Nat) : Prop := ∃ c t, cols[i]? = some (c, some t) ∧ t.sql?.isSome = true

/-- A column without value semantics, such as one of the type GEOGRAPHY, has no value in the model, and nothing is asked of it: no check reads it (`columnsFrom`).

意味: テーブル `n` に、内容かエラーがあり、どの行にも、列 `cols` のうち値の意味を持つどの列の値もあること。 -/
def Stocked (T : Tables) (n : String) (cols : List (String × Option Ty)) : Prop := (∃ r, T n r) ∧ ∀ K, T n (.ok K) → ∀ r ∈ K, ∀ i, Valued cols i → ∃ v, r i = some v

/-- The columns that a check reads, and where they stand in the table. -/
theorem columnsFrom_mem {b : Nat} {cols : List (String × Option Ty)} {x : Nat × Col} (h : x ∈ columnsFrom b cols) : Valued cols x.1 ∧ x.2.type.sql?.isSome = true := by
  obtain ⟨k, h1, h2⟩ := List.mem_filterMap.1 h
  obtain ⟨t, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨h4, h5⟩ := Option.filter_eq_some_iff.1 h3
  refine ⟨⟨k.1.1, t, ?_, h5⟩, h5⟩
  rw [List.mem_zipIdx_iff_getElem?.1 h1, ← h4]

theorem head_ids {xs : List (Nat × Col)} (h : ∀ x ∈ xs, x.2.type.sql?.isSome = true) : Head.ids ⟨xs.map (·.2), false, []⟩ = xs.map (·.2.id) := by
  unfold Head.ids Head.cols
  rw [kept_all (List.all_eq_true.2 fun c hc => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact h x hx), List.map_map]; rfl

theorem head_at {xs : List (Nat × Col)} (h : ∀ x ∈ xs, x.2.type.sql?.isSome = true) : Head.at ⟨xs.map (·.2), false, []⟩ (xs.map (·.1)) = xs.map (·.1) := by
  unfold Head.at
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, h x List.mem_cons_self, ite_true]
    exact congrArg _ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Totals.reading {M : Meaning} (h : Totals M) (V : Values) : Totals (M.reading V) := by
  have h1 : ∀ n, n = "GoogleSQL:$not" ∨ n = "GoogleSQL:$is_null" ∨ n = "GoogleSQL:$equal" → (Build.fn n).variable? = none ∧ definition V.defs (Build.fn n) = none := fun n hf => by
    have h2 : (Build.fn n).variable? = none := by rcases hf with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h2, by unfold definition; rw [ite_eq_right]; rintro ⟨_, _, h3⟩; rcases hf with rfl | rfl | rfl <;> revert h3 <;> decide +kernel⟩
  refine ⟨fun t v => ?_, fun t v => ?_, fun t a b => ?_⟩
  · simp only [Meaning.reading, (h1 _ (.inl rfl)).1, (h1 _ (.inl rfl)).2]; exact h.not t v
  · simp only [Meaning.reading, (h1 _ (.inr (.inl rfl))).1, (h1 _ (.inr (.inl rfl))).2]; exact h.null t v
  · simp only [Meaning.reading, (h1 _ (.inr (.inr rfl))).1, (h1 _ (.inr (.inr rfl))).2]; exact h.equal t a b

theorem Totals.define {M : Meaning} (h : Totals M) : ∀ ds : List (String × FunDef), Totals (M.define ds)
  | [] => h
  | _ :: ds => .reading (Totals.define h ds) _

/-- 題名: 確かめに使う関数は、変数と一時関数を読めるようにした意味でも、いつも結果を持つ

変数:
* `M` — 関数の意味
* `m` — 状態 -/
theorem Totals.meaning {M : Meaning} (h : Totals M) (m : Memory) : Totals (m.meaning M) := .reading (h.define _) _

variable {M : Meaning} {T : Tables} {O C : List ColId}

theorem table_weighs {n : String} {b : Nat} {cols : List (String × Option Ty)} (h : Stocked T n cols) :
    (Scan.table ⟨(columnsFrom b cols).map (·.2), false, []⟩ n "" ((columnsFrom b cols).map (·.1))).Meets (.answered M T) ∧
      (Scan.table ⟨(columnsFrom b cols).map (·.2), false, []⟩ n "" ((columnsFrom b cols).map (·.1))).Fits M (.of T) O := by
  have h0 : ∀ x ∈ columnsFrom b cols, x.2.type.sql?.isSome = true := fun x hx => (columnsFrom_mem hx).2
  refine ⟨.inr h.1, h.1, fun i hi => ?_, ?_⟩
  · rw [head_at h0] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact fun t ht r hr => h.2 t ht r hr _ (columnsFrom_mem hx).1
  · have := congrArg List.length (head_ids h0)
    rw [head_at h0]
    simpa [Head.ids] using Nat.le_of_eq this

theorem exprs_all {A : Tree.Asks} {p : Prop} {S : InSight} : ∀ {es : List Expr}, (∀ e ∈ es, e.Meets A ∧ e.Fits M S O C) → Exprs.Meets A es ∧ Exprs.Fits M p S O C es
  | [], _ => ⟨trivial, trivial⟩
  | e :: es, h =>
    let ⟨h1, h2⟩ := h e List.mem_cons_self
    let ⟨h3, h4⟩ := exprs_all (es := es) fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨⟨h1, h3⟩, fun _ => h2, h4⟩

theorem plain_inside {n : String} (h : (Build.fn n).variable? = none) (g : Fn) : Build.fn n ≠ g.inside := fun e => by
  obtain ⟨_, h1⟩ := Fn.inside_variable g
  rw [← e, h] at h1; cases h1

theorem junction_weighs {n : String} (hn : n = "GoogleSQL:$and" ∨ n = "GoogleSQL:$or") {t : Ty} {S : InSight} {es : List Expr} (h : ∀ e ∈ es, e.Meets (.answered M T) ∧ e.Fits M S O C) :
    (Expr.call (Build.fn n) t es).Meets (.answered M T) ∧ (Expr.call (Build.fn n) t es).Fits M S O C := by
  rcases hn with rfl | rfl <;>
    exact ⟨⟨.inl (by decide), (exprs_all (p := True) h).1⟩, plain_inside (by decide +kernel), fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, (exprs_all h).2⟩

theorem plain_weighs {n : String} {t : Ty} {S : InSight} {es : List Expr} (hv : (Build.fn n).variable? = none) (hl : n ∉ lazyNames) (hp : es.filterMap partOf = []) (hs : valueArgs es = es)
    (hf : ∀ vs, vs.length = es.length → ∃ r, M.scalar (Build.fn n) [] t vs r) (h : ∀ e ∈ es, e.Meets (.answered M T) ∧ e.Fits M S O C) :
    (Expr.call (Build.fn n) t es).Meets (.answered M T) ∧ (Expr.call (Build.fn n) t es).Fits M S O C := by
  obtain ⟨h1, h2⟩ := exprs_all h
  exact ⟨⟨.inr (.inr fun vs hvs => by rw [hp]; exact hf vs (by rw [hvs, hs])), h1⟩, plain_inside hv, fun h => absurd h hl, h2⟩

theorem not_weighs (hM : Totals M) {S : InSight} {e : Expr} (hp : partOf e = none) (h : e.Meets (.answered M T) ∧ e.Fits M S O C) :
    (Expr.call (Build.fn "GoogleSQL:$not") Build.boolT [e]).Meets (.answered M T) ∧ (Expr.call (Build.fn "GoogleSQL:$not") Build.boolT [e]).Fits M S O C :=
  plain_weighs (by decide +kernel) (by decide) (by simp [hp]) (by simp [valueArgs, hp]) (fun vs hvs => by obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hvs; exact hM.not _ v) (by simpa using h)

theorem null_weighs (hM : Totals M) {S : InSight} {c : Col} (h : c.id ∈ C) :
    (Expr.call (Build.fn "GoogleSQL:$is_null") Build.boolT [Build.at_ c]).Meets (.answered M T) ∧ (Expr.call (Build.fn "GoogleSQL:$is_null") Build.boolT [Build.at_ c]).Fits M S O C :=
  plain_weighs (by decide +kernel) (by decide) rfl rfl (fun vs hvs => by obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hvs; exact hM.null _ v) (by simpa [Build.at_, Expr.Meets, Expr.Fits] using h)

theorem same_weighs (hM : Totals M) {S : InSight} {ds cs : List Col} (hd : ∀ d ∈ ds, d.id ∈ C) (hc : ∀ c ∈ cs, c.id ∈ O) :
    (keyBreaks.sameKeys ds cs).Meets (.answered M T) ∧ (keyBreaks.sameKeys ds cs).Fits M S O C := by
  have h : ∀ e ∈ (ds.zip cs).map fun x => Expr.call (Build.fn "GoogleSQL:$equal") Build.boolT [Build.at_ x.1, Build.out x.2], e.Meets (.answered M T) ∧ e.Fits M S O C := fun e he => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have h1 := List.of_mem_zip hx
    exact plain_weighs (by decide +kernel) (by decide) rfl rfl (fun vs hvs => by match vs, hvs with | [a, b], _ => exact hM.equal _ a b)
      (by simpa [Build.at_, Build.out, Expr.Meets, Expr.Fits] using ⟨hd _ h1.1, hc _ h1.2⟩)
  unfold keyBreaks.sameKeys
  split
  · rename_i e he; exact h e (he ▸ List.mem_singleton.2 rfl)
  · exact junction_weighs (.inl rfl) h

theorem exists_weighs {S : InSight} {ks : List Col} {q : Scan} (hk : ∀ c ∈ ks, c.id ∈ C) (h : q.Meets (.answered M T) ∧ q.Fits M S (ks.map (·.id))) :
    (Expr.subquery Build.boolT "EXISTS" (ks.map (·, false)) none q).Meets (.answered M T) ∧ (Expr.subquery Build.boolT "EXISTS" (ks.map (·, false)) none q).Fits M S O C :=
  ⟨⟨trivial, h.1⟩, fun p hp => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp; exact hk c hc, trivial, by simpa [Function.comp_def] using h.2, .inl ⟨rfl, rfl⟩⟩

theorem filter_weighs {S : InSight} {h : Head} {i : Scan} {p : Expr} (hh : i.head = h) (h1 : i.Meets (.answered M T) ∧ i.Fits M S O) (h2 : p.Meets (.answered M T) ∧ p.Fits M S O h.ids) :
    (Scan.filter h i p).Meets (.answered M T) ∧ (Scan.filter h i p).Fits M S O := by
  subst hh; exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, List.Subset.refl _⟩

theorem lookup_ids {b : Nat} {cols : List (String × Option Ty)} {ks : List Nat} {kc : List Col} (h : ks.mapM ((columnsFrom b cols).lookup ·) = some kc) :
    ∀ c ∈ kc, c.id ∈ Head.ids ⟨(columnsFrom b cols).map (·.2), false, []⟩ := fun c hc => by
  obtain ⟨k, _, h1⟩ := Tree.Each.of_mem (each_mapM.1 h) c hc
  rw [head_ids fun x hx => (columnsFrom_mem hx).2]
  exact List.mem_map_of_mem (f := fun x : Nat × Col => x.2.id) (List.lookup_eq_some_iff.1 h1 |>.elim fun _ h => h.elim fun _ h => h.1 ▸ List.mem_append_right _ List.mem_cons_self)

/-- 題名: 主キーを破る行を探す問い合わせには、テーブルの行に列の数の値があれば、いつも結果がある -/
theorem keyBreaks_weighs (hM : Totals M) {n : String} {cols : List (String × Option Ty)} {ks : List Nat} {q : Scan} (hT : Stocked T n cols) (h : keyBreaks n cols ks = some q) :
    q.Meets (.answered M T) ∧ q.Fits M (.of T) O := by
  obtain ⟨kc, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨kd, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine filter_weighs rfl (table_weighs hT) (junction_weighs (.inr rfl) fun e he => ?_)
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact null_weighs hM (lookup_ids h1 c hc)
  · obtain rfl := List.mem_singleton.1 he
    refine exists_weighs (lookup_ids h1) ?_
    obtain ⟨h3, h4⟩ := filter_weighs (O := kc.map (·.id)) rfl (table_weighs (b := 1 + cols.length) hT) (same_weighs hM (lookup_ids h2) fun c hc => List.mem_map_of_mem hc)
    exact ⟨h3, h4, ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩, List.Subset.refl _⟩

theorem refBreaks_weighs (hM : Totals M) {n p : String} {cols pcols : List (String × Option Ty)} {ks ps : List Nat} {q : Scan} (hT : Stocked T n cols) (hU : Stocked T p pcols) (h : refBreaks n cols ks p pcols ps = some q) :
    q.Meets (.answered M T) ∧ q.Fits M (.of T) O := by
  unfold refBreaks at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨kc, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨kd, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine filter_weighs rfl (table_weighs hT) (junction_weighs (.inl rfl) fun e he => ?_)
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact not_weighs hM rfl (null_weighs hM (lookup_ids h1 c hc))
  · obtain rfl := List.mem_singleton.1 he
    exact not_weighs hM rfl (exists_weighs (lookup_ids h1) (filter_weighs rfl (table_weighs hU) (same_weighs hM (lookup_ids h2) fun c hc => List.mem_map_of_mem hc)))

theorem noneBreaks_weighs (hM : Totals M) {q : Scan} (h : q.Meets (.answered M T) ∧ q.Fits M (.of T) []) : Weighs M T (noneBreaks q) := by
  obtain ⟨h1, h2⟩ := not_weighs (O := []) (C := []) (S := .of T) hM (e := .subquery Build.boolT "EXISTS" [] none q) rfl (exists_weighs (ks := []) nofun h)
  refine ⟨⟨⟨h1, trivial⟩, trivial⟩, ⟨⟨⟨rfl, h2, trivial⟩, ?_⟩, ?_⟩, _, rfl, _, _, _, rfl⟩
  · exact fun i hi => hi
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact List.mem_singleton.2 rfl

/-- **The check of a key always has an outcome**: it cannot drop a run without notice. What it rests on is that the rows the script sees have the columns it sees (`Stocked`).

題名: キーの確かめには、見えるテーブルの行に、値の意味を持つどの列の値もあれば、いつも結果がある

変数:
* `M` — 関数の意味
* `T` — 確かめるときのテーブルの内容
* `s` — 文の後に見えるもの
* `n` — キーのあるテーブル
* `cols` — その列
* `k` — キー
* `c` — 確かめの文
* `hT` — キーのあるテーブルの行に、値の意味を持つどの列の値もあること
* `hU` — キーの指すテーブルの行に、同じことが言えること -/
theorem checkOf_weighs (hM : Totals M) {s : Tree.Scope} {n : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} (hT : Stocked T n cols)
    (hU : ∀ r ∈ k.refers, ∀ pcols, s.columns? r.1 = some pcols → Stocked T r.1 pcols) (h : s.checkOf n cols k = some c) : Weighs M T c := by
  unfold Scope.checkOf at h
  have hany : (anyRow n cols).Meets (.answered M T) ∧ (anyRow n cols).Fits M (.of T) [] := table_weighs hT
  split at h
  · cases h
    refine noneBreaks_weighs hM ?_
    cases h1 : (keyPlaces cols k.columns).bind (keyBreaks n cols) with
    | none => exact hany
    | some q => obtain ⟨ks, _, h2⟩ := Option.bind_eq_some_iff.1 h1; exact keyBreaks_weighs hM hT h2
  · rename_i p ps hr
    obtain ⟨pcols, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    refine noneBreaks_weighs hM ?_
    cases h1 : (keyPlaces cols k.columns).bind fun ks => (keyPlaces pcols ps).bind (refBreaks n cols ks p pcols) with
    | none => exact hany
    | some q =>
      obtain ⟨ks, _, h2⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨qs, _, h3⟩ := Option.bind_eq_some_iff.1 h2
      exact refBreaks_weighs hM hT (hU _ hr _ h0) h3

/-- Nothing is asked of a table without a key that no key refers to.

意味: `s` で見える、キーのあるテーブルと、そのキーの指すテーブルの、どの行にも、見える列のうち値の意味を持つどの列の値もあること。 -/
def Tree.Scope.Full (s : Tree.Scope) (T : Tables) : Prop :=
  ∀ t ∈ s.tables, ∀ k ∈ (s.mayHave t).eraseDups,
    Stocked T t.name (t.cols.map fun c => (c.1, some c.2)) ∧ ∀ r ∈ k.refers, ∀ cols, s.columns? r.1 = some cols → Stocked T r.1 cols

/-- **Where `Stocked` comes from**: a condition on what the script has written up to there (`Scene.holds`, which `Like.holds` gives for every state of the place), and the declared columns of what was there before.

題名: スクリプトの書く行が列に合い、スクリプトの前のテーブルの行も列に合うなら、途中のどの状態でも、読めるテーブルの行には、値の意味を持つどの列の値もある

変数:
* `J` — そこまでに書いたテーブルの内容の条件
* `st` — 途中の状態
* `T` — スクリプトの前のテーブルの内容
* `n` — テーブル
* `cols` — その列
* `hw` — 途中の状態で、`J` が成り立つこと
* `hk` — `J` に当たる行に、値の意味を持つどの列の値もあること
* `hb` — そこまでに書いていないかもしれないなら、スクリプトの前のテーブルについての、同じこと -/
theorem stocked_state {st : State} {n : String} {cols : List (String × Option Ty)} {J : AtPlace} (hw : J.Met st) (hk : ∀ K, J n (some (some K)) → ∀ r ∈ K, ∀ i, Valued cols i → i < r.length) (hb : J n none → Stocked T n cols) :
    Stocked (st.tables T) n cols := by
  unfold Stocked State.tables
  have hh := hw n
  cases h : st.lookup n with
  | none => exact hb (h ▸ hh)
  | some c =>
    cases c with
    | none => exact ⟨⟨_, rfl⟩, nofun⟩
    | some K =>
      refine ⟨⟨_, rfl⟩, fun K' h' r hr i hi => ?_⟩
      cases h'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact ⟨_, List.getElem?_eq_getElem (hk K (h ▸ hh) x hx i hi)⟩

/-- 題名: 文の後に加えるキーの確かめには、どれにも、いつも結果がある -/
theorem keyChecks_weigh (hM : Totals M) {s s' : Tree.Scope} {cs : List Command} (hF : Tree.Scope.Full s' T) : ∀ c ∈ s.keyChecks s' cs, Weighs M T c := fun c hc => by
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, hk, hc⟩ := List.mem_filterMap.1 hc
  split at hc
  · cases hc
  · exact checkOf_weighs hM (hF t ht k hk).1 (hF t ht k hk).2 hc

/-- 題名: 既定の値の確かめには、式のどの部分にも意味があれば、いつも結果がある -/
theorem tried_weighs {name : String} {e : Expr} (hq : e.type.sql?.isSome = true) (h : e.Meets (.answered M T) ∧ e.Fits M (.of T) [] []) : Weighs M T (tried name e) := by
  refine ⟨⟨⟨h.1, trivial⟩, trivial⟩, ⟨⟨rfl, h.2, trivial⟩, ?_⟩, ?_⟩
  · intro i hi
    refine List.mem_append_right _ ?_
    simpa [Head.ids, Head.cols, Tree.kept, hq] using hi
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    simp [Scan.head, Head.ids, Head.cols, Tree.kept, hq]

/-! ## The forms -/

/-- 題名: 前と後に確かめを加えて読んだ文は、書かれた文のすることをする

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `I` — 起こる意味と状態
* `ks` — 前の確かめ
* `cs` — 文
* `ls` — 後の確かめ -/
theorem Covers.checked {E : String → Option Bool} {I : Meaning → Meaning → State → Prop} {ks cs cs' ls : List Command} (h : Covers S E I cs cs') (hk : ∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c)
    (hl : ∀ M N st t, I M N st → Did E S M N st cs' (.ok t) → ∀ c ∈ ls, Weighs M (t.tables (S N)) c) : Covers S E I cs (ks ++ (cs' ++ ls)) :=
  .before (fun M N st hi => weighs_checks (hk M N st hi)) (.behind (fun M N st t hi hd => weighs_checks (hl M N st t hi hd)) h)

/-- **A statement on tables, with the reader's checks around it.**

題名: 文の前に既定の値を、後にキーを確かめて読んだ文は、書かれた文に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ` — 文の前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `as` — 読んだ文の場所
* `I` — 起こる意味と状態
* `ks`、`ls` — 前と後の確かめ
* `cs` — 書かれた文
* `cs'` — 確かめのほかに読んだ文 -/
theorem checked_matched {as : List (List Nat × Reading α)} {I : Meaning → Meaning → State → Prop} {ks cs cs' ls : List Command} (hu : (Code.tables cs).Uses rd wr) (hv : ∀ c ∈ cs', c.Leaves wr ∧ c.Leaves Γ.holds.written)
    (hb : Γ.saved = none ∨ ∀ c ∈ cs, c.barred = some false) (hc : ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone)) (h : Covers S W.there I cs cs')
    (hi : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) (hk : ∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c)
    (hl : ∀ M N st t, I M N st → Did W.there S M N st cs' (.ok t) → ∀ c ∈ ls, Weighs M (t.tables (S N)) c) (hks : ∀ c ∈ ks ++ ls, c.writes ++ c.dropped = []) (hr : Reads (places α) Γ P as (ks ++ (cs' ++ ls))) :
    Matched W S P rd wr Can (places α) Γ (.tables cs) (as.foldr .stmt .done) Γ :=
  .tables hu (fun c hc' => by
      have no : c ∈ ks ++ ls → c.Leaves wr ∧ c.Leaves Γ.holds.written := fun h => ⟨leaves_nothing (hks c h), leaves_nothing (hks c h)⟩
      rcases List.mem_append.1 hc' with h1 | h1
      · exact no (List.mem_append_left _ h1)
      · exact (List.mem_append.1 h1).elim (hv c) fun h2 => no (List.mem_append_right _ h2))
    hb (timely_all (W := W.frozen S) hc) (h.checked hk hl) hi hr

/-- 題名: 何も書かれていない所に、確かめだけを読んでよい

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ` — 見えるもの
* `Can` — 場所ごとの、選べる意味
* `as` — 読んだ文の場所
* `ls` — 確かめ -/
theorem idle_matched {as : List (List Nat × Reading α)} {ls : List Command} (hs : Γ.saved = none) (hc : ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone))
    (hl : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c) (hks : ∀ c ∈ ls, c.writes ++ c.dropped = []) (hr : Reads (places α) Γ P as ls) :
    Matched W S P rd wr Can (places α) Γ (.tables []) (as.foldr .stmt .done) Γ :=
  checked_matched (as := as) (I := fun M N st => ∀ c ∈ ls, Weighs M (st.tables (S N)) c) (ks := []) (cs' := []) (ls := ls)
    (fun _ h => absurd h List.not_mem_nil) nofun (.inl hs) hc (.refl _) hl (fun _ _ _ _ _ hc => absurd hc List.not_mem_nil) (fun M N st t hi hd => by cases hd; exact hi) hks hr

theorem tables_nil {n : Nat} {m : Memory} : (Code.tables []).Run W n m (.on m) := by
  cases n <;> exact .inr ⟨by simp, m.now, W.meaning (m.saved.elim m.now (·.time)) m.now m.zone, Nat.le_refl _, rfl, .inl ⟨.ok m.tables, rfl, rfl⟩⟩

theorem idle_before {β : Type} {R : Parts β} {Can : β → Nat → Meaning → Prop} {Γ' : Scene} {p : Code} {f g : Flow β} (h : Matched W S P rd wr Can R Γ (.tables []) f Γ) (h' : Matched W S P rd wr Can R Γ p g Γ') :
    Matched W S P rd wr Can R Γ p (f.append g) Γ' := .alike (q := .seq (.tables []) p) (fun _ m _ h1 => run_seq.2 (.inl ⟨m, tables_nil, h1⟩)) (.seq h h')

theorem idle_after {β : Type} {R : Parts β} {Can : β → Nat → Meaning → Prop} {Γ' : Scene} {p : Code} {f g : Flow β} (h : Matched W S P rd wr Can R Γ p f Γ') (h' : Matched W S P rd wr Can R Γ' (.tables []) g Γ') :
    Matched W S P rd wr Can R Γ p (f.append g) Γ' := .alike (q := .seq p (.tables [])) (fun _ _ o h1 => by
  refine run_seq.2 ?_
  cases o with
  | on t => exact .inl ⟨t, h1, tables_nil⟩
  | _ => exact .inr ⟨h1, trivial⟩) (.seq h h')

/-- **A statement that is passed over, of which the checks are read**: ALTER TABLE that declares a key or a default value.

題名: 行も列も変えない文の代わりに、確かめだけを読んだものは、その文に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ` — 文の前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `ts` — 渡した前提の文の並び
* `what` — 文の言うこと
* `name` — 文の対象
* `as` — 読んだ文の場所
* `ls` — 確かめ -/
theorem passed_checked_matched {ts : List String} {what name : String} {as : List (List Nat × Reading α)} {ls : List Command} (hs : Γ.saved = none) (hp : W.Confirmed ts) (ht : ∃ t ∈ ts, Asks t what name)
    (hc : ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone)) (hl : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c)
    (hks : ∀ c ∈ ls, c.writes ++ c.dropped = []) (hr : Reads (places α) Γ P as ls) : Matched W S P rd wr Can (places α) Γ (.passed what name) (as.foldr .stmt .done) Γ := by
  have h := idle_after (passed_matched (P := P) (rd := rd) (wr := wr) (S := S) (Can := Can) hs hp ht) (idle_matched hs hc hl hks hr)
  exact h

end Flowtract.GoogleSql.Tree.Reference
