import Flowtract.GoogleSql.Tree.Script.ReferenceEnter
import Flowtract.GoogleSql.Tree.Script.WiderStep
import Flowtract.GoogleSql.Tree.Script.Fields

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceInto — EXECUTE IMMEDIATE of a query

* `sim_lookup` — without INTO: the query is run, and its rows are given to nobody.
* `sim_into` — with INTO and one variable: the query is read as a subquery that is one value, and the variable gets it.
* `sim_intos` — with INTO and several variables: the rows are put into a temporary table first, and then the variables get its values one after the other.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {m : Memory} {s : State}

/-- 題名: 文字列の中から見える状態と、外から見える状態が、同じ状態に対応するなら、時間がたった後にも、同じ状態に対応する

変数:
* `m` — 外から見える状態
* `m'` — 時間がたった後の、外から見える状態
* `vs` — 文字列が見る変数
* `s` — 読んだ文の状態
* `j` — 読んだ文の時刻 -/
theorem Like.both {Γ' : Scene} {m m' : Memory} {vs : List Var} {s : State} {j : Nat} (h : Like W S P wr Γ m s) (h' : Like W S P wr Γ' (m.enter vs) s) (hj : m.Past j) (hc : m.saved = none ∨ W.Lasting) (ha : W.Ages m m') :
    ∃ st, Lags (W.Off P) (s, j) (st, m'.clock) ∧ Like W S P wr Γ m' st ∧ Like W S P wr Γ' (m'.enter vs) st ∧ m'.Past m'.clock ∧ (m'.saved = none ∨ W.Lasting) := by
  obtain ⟨st, h1, h2⟩ := h'.ages (ha.with (·.enter vs) (fun _ => ⟨rfl, rfl⟩) fun _ _ _ => rfl) hc
  obtain ⟨h3, h4⟩ := Memory.past_ages hj ha
  have h1 : s.Worn (W.Off P m'.clock) st := h1
  have own : ∀ n, P n = true → st.lookup n = s.lookup n := fun n hn => h1.same fun r hr => by rw [hr.1] at hn; cases hn
  have hw := h.wrote.ages ha
  have hh := h.holds.ages ha
  obtain ⟨k, T, _, _, rfl⟩ := ha
  exact ⟨st, ⟨h3.1, h1⟩, ⟨h2.tables, h2.clean, h.scope, h.names, fun x hx => ⟨(h.vars x hx).1, (own _ (h.vars x hx).1).trans (h.vars x hx).2⟩, h.funs, h.rest, h.saved, h.zone, hw, hh⟩, h2, ⟨Nat.le_refl _, h3.2⟩, hc⟩

/-- 題名: 対応する状態では、書かれた問い合わせの結果は、読んだ文での同じ問い合わせにも許される

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見えるもの
* `τ` — 読んだ文が読める変数
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態
* `M` — 関数の意味
* `q` — 問い合わせ -/
theorem Like.query {τ : VarTypes} (h : Like W S P wr Γ m s) (hS : W.Still rd wr S) (hv : VarTypes.Sees τ Γ) (hP : ∀ M n r, P n = true → ¬ S M n r) {M : Meaning} {q : Stmt}
    (hq : q.scan.Meets (.within rd)) {r} (he : W.Query M m q r) : Stmt.Ev (M.reading (s.values τ)) (s.tables (S M)) q r := by
  rw [query_same hS h.wrote hq] at he
  exact Stmt.Ev.wider (h.reading hv M) (fun _ _ => h.tables.tables hP M) he

/-- 題名: 結果を誰にも渡さない問い合わせの文字列は、文字列を確かめ、値を変数に入れ、同じ問い合わせを行うと読めば、`EXECUTE IMMEDIATE` のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 文字列を確かめる文の場所
* `as` — 値を変数に入れる文の場所
* `b` — 問い合わせの場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q` — 文字列を読んだ問い合わせ -/
theorem sim_lookup (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a b : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String} {q : Stmt} {x : Bool}
    (ht : Prologue W S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit)
    (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) (hq : q.scan.Meets (.within rd)) (hs : R.stmt b = .other (.query x q))
    (hv : ∀ C, VarTypes.Sees (R.vars b) (Γ.inside (us.map fun u => (u.1, u.2.type)) C))
    (hW : ∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can b) (fun N m => (W.frozen S).Query N m q)) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.execute e [] us) (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt b .done))) := .of fun n m s hm o ho => by
  obtain ⟨below, hb, hr'⟩ := run_below W n
  rw [hr'] at ho
  show Meets _ _ ((Flow.stmt a (as.foldr .stmt .done)).append (.stmt b .done)) s o
  rcases execute_enters hS hP ht he hu hd List.nodup_nil hm ho with rfl | ⟨u, h3⟩ | ⟨m1, s0, vs, u, ha0, hl0, hcalm, _, h4, h5, h6, h9, _, h2⟩
  · exact .quiet nofun id
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩
  simp only [show W.read _ _ = _ from hr _ _ _ h9, List.length_nil, ite_true] at h2
  refine Meets.lag ?_ hl0
  refine Meets.append (L1 := fun t v => t = m1 ∧ v = u) (t := m1) ⟨fun t e => by cases e; exact .inl ⟨u, h4, rfl, rfl⟩, fun h => h.elim⟩ fun v hv' => ?_
  obtain ⟨_, rfl⟩ := hv'
  obtain ⟨m2, N, hj, hN, ⟨r, h7, rfl⟩ | ⟨_, rfl⟩⟩ := h2
  rotate_left
  · exact .quiet nofun id
  obtain ⟨st, hl1, h6j, h10, hpast, hcalm'⟩ := Like.both h6 h9 h5 hcalm hj
  refine Meets.lag (s0 := (st, m2.clock)) ?_ hl1
  have h7 : W.Query N _ q r := h7
  obtain ⟨M, hM, h11⟩ := hW _ _ N h10.zone h10.saved h10.funs hN
  rw [query_same hS h10.wrote hq] at h7
  have h12 : (W.frozen S).Query M _ q r := h11 _ h7
  rw [← query_same hS h10.wrote hq] at h12
  have h13 := h10.query hS (hv _) hP hq h12
  have done : ∀ {c}, Command.Ev (M.reading (st.values (R.vars b))) (st.tables (S M)) (.query x q) (.ok c) → c = [] → (readsAny Can (W.Off P) R W.there S).Ends (.stmt b .done) (st, m2.clock) (.on (st, m2.clock)) := fun h hc => by
    subst hc
    refine ends_any (o := .on st) hM (Nat.le_refl m2.clock) (ends_stmt.2 ?_)
    show Original.Step _ _ _ _ _ (R.stmt b) _
    rw [hs]; exact .other (Step.Ev.run (c := .query x q) (rs := []) (by trivial) h)
  have bad : ∀ {y}, Command.Ev (M.reading (st.values (R.vars b))) (st.tables (S M)) (.query x q) (.error y) → ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt b .done) (st, m2.clock) (.fail u) := fun {y} h => by
    refine ⟨(st, m2.clock), ends_any (o := .fail st) hM (Nat.le_refl m2.clock) (ends_stmt.2 ⟨rfl, .inl ⟨y, ?_⟩⟩)⟩
    show Original.Step _ _ _ _ _ (R.stmt b) _
    rw [hs]; exact .other (.fail (by trivial) h)
  cases r with
  | ok rows =>
    cases hw : stored q.types rows with
    | ok rows' => exact ⟨fun t e => by cases e; exact .inl ⟨_, done (.query ⟨_, h13, by simp [hw, bind, Except.bind]; rfl⟩) rfl, Like.level (s := (st, m2.clock)) h6j hpast hcalm'⟩, fun h => h.elim⟩
    | error y => exact .fail (bad (y := y) (.queryErr ⟨_, h13, by simp [hw, bind, Except.bind]⟩))
  | error y => exact .fail (bad (y := y) (.queryErr ⟨_, h13, rfl⟩))

/-! ## INTO one variable -/

/-- 意味: 式 `e` が、問い合わせ `q` の 1 つの列の、ただ 1 つの行の値であること。行が無ければ NULL、2 行以上ならエラー。 -/
structure Fetches (q : Stmt) (e : Expr) : Prop where
  cols : q.output.map (·.2.type) = [e.type]
  zero : ∀ {M T}, Stmt.Ev M T q (.ok []) → Expr.Ev M (.mk T []) .empty .empty e (.ok none)
  one : ∀ {M T vs}, Stmt.Ev M T q (.ok [vs]) → ∃ v, vs = [v] ∧ Expr.Ev M (.mk T []) .empty .empty e (.ok v)
  many : ∀ {M T vs ws l}, Stmt.Ev M T q (.ok (vs :: ws :: l)) → ∃ x, Expr.Ev M (.mk T []) .empty .empty e (.error x)
  error : ∀ {M T x}, Stmt.Ev M T q (.error x) → Expr.Ev M (.mk T []) .empty .empty e (.error x)

/-- 題名: 列が 1 つの問い合わせを、値としての副問い合わせにしたものは、そのただ 1 つの行の値である

変数:
* `q` — 問い合わせ
* `t` — 列の型 -/
theorem Fetches.subquery {q : Stmt} {t : Ty} (hc : q.output.map (·.2.type) = [t]) (hi : q.output.map (·.2.id) = q.scan.head.ids) : Fetches q (.subquery t "SCALAR" [] none q.scan) := by
  have hp : Params .empty .empty [] .empty := ⟨[], rfl, rfl⟩
  have rows : ∀ {M T r}, Stmt.Ev M T q (.ok r) → ∃ l : List Asn, Scan.Ev M (.mk T []) .empty q.scan (.ok l) ∧ ∃ vs, l.mapM (Asn.vals · q.scan.head.ids) = some vs ∧ r.Perm vs := fun h => by
    cases h with | rows h1 h2 h3 => exact ⟨_, h1, _, hi ▸ h2, h3⟩
  refine ⟨hc, fun h => ?_, fun {M T vs} h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, h1, vs, h2, h3⟩ := rows h
    cases l with
    | nil => exact .scalarNone hp h1
    | cons a l => have := mapM_len h2; rw [← h3.length_eq] at this; cases this
  · obtain ⟨l, h1, ws, h2, h3⟩ := rows h
    have hl := mapM_len h2
    rw [← h3.length_eq] at hl
    match l, hl with
    | [a], _ =>
      have h4 : a.vals q.scan.head.ids = some vs := by
        cases h5 : a.vals q.scan.head.ids with
        | none => simp [h5] at h2
        | some v => simp [h5] at h2; subst h2; rw [List.singleton_inj.1 (List.perm_singleton.1 h3)]
      have h5 : vs.length = 1 := by
        rw [mapM_len h4, ← hi]; simpa using congrArg List.length hc
      match vs, h5 with
      | [v], _ => exact ⟨v, rfl, .scalarOne hp h1 h4⟩
  · obtain ⟨l, h1, ws, h2, h3⟩ := rows h
    have hl := mapM_len h2
    rw [← h3.length_eq] at hl
    match l, hl with
    | _ :: _ :: _, _ => exact ⟨_, .scalarMany hp h1⟩
  · cases h with | err h => exact .subErr hp h

/-- 意味: 1 つの変数に値を入れるもの。`place` は代入の場所、`set` は読んだ代入、`name`、`type`、`limit` は変数、`value` は値の式、`read` は読んだ代入の計算する式。 -/
structure Receiver (α : Type) where
  place : α
  set : Assign
  name : String
  type : Ty
  limit : Core.Conv
  value : Expr
  read : Expr

/-- 意味: 代入が、`Γ` で見える変数に、値の式の値を、変数の型と制限に合わせて入れるもので、値の式の型が変数の型と同じであること。 -/
structure Receiver.Fits (M : Nat → Meaning → Prop) (P : String → Bool) (R : Parts α) (Γ : Scene) (x : Receiver α) : Prop where
  stmt : R.stmt x.place = .set x.set
  tables : x.set.tables = [x.name]
  cols : x.set.cols.map (·.type) = [x.type]
  computes : Computes x.set [x.read]
  takes : ∀ k N, M k N → Takes N x.type x.limit x.value x.read
  same : x.value.type = x.type ∧ x.value.coercion x.type = .same
  var : (x.name, x.type, x.limit) ∈ Γ.vars
  own : P x.name = true
  sql : x.type.sql?.isSome = true
  steady : Steady x.type

/-- 題名: 値の式の値が分かっていれば、変数の型と制限に合わせた値が変数に入るか、失敗しうる。値の式が失敗しうるなら、代入も失敗しうる

変数:
* `x` — 代入
* `M` — 選んだ意味
* `s` — 前の状態
* `k` — 前の文の時刻
* `j` — 代入の時刻 -/
theorem Receiver.Fits.ends {x : Receiver α} (hx : x.Fits (Can x.place) P R Γ) {k j : Nat} (hj : k ≤ j) {M : Meaning} (hM : Can x.place j M) :
    (∀ w y, Expr.Ev (M.reading (s.values (R.vars x.place))) (.mk (s.tables (S M)) []) .empty .empty x.value (.ok w) → Kept x.type x.limit w y →
        (∃ z, y = .ok z ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt x.place .done) (s, k) (.on (cells [x.name] [x.type] [z] ++ s, j))) ∨
          ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt x.place .done) (s, k) (.fail u)) ∧
      ∀ e, Expr.Ev (M.reading (s.values (R.vars x.place))) (.mk (s.tables (S M)) []) .empty .empty x.value (.error e) → ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt x.place .done) (s, k) (.fail u) := by
  have hbl : x.set.cols.length = 1 := by simpa using congrArg List.length hx.cols
  have hbu : ∀ c ∈ x.set.cols, c.type = x.type := fun c hm => by simpa using (hx.cols ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hm : c.type ∈ [x.type])
  have bad : ∀ {r}, Refused (M.reading (s.values (R.vars x.place))) (s.tables (S M)) x.type x.read → Gives (M.reading (s.values (R.vars x.place))) (s.tables (S M)) x.set r := fun {r} h2 => by
    match hbs : x.set.cols, hbl with
    | [c], _ =>
      refine gives_refused hx.computes (fun c hm => by rw [hbu c hm]; exact hx.sql) (by simp [hbl]) (fun e he => ?_) (c := c) (e := x.read) (by simp [hbs]) (by rw [hbu c (by simp [hbs])]; exact h2) _
      cases List.mem_singleton.1 he
      rcases h2 with ⟨x, h2⟩ | ⟨v, h2, _⟩ <;> exact ⟨_, h2⟩
  have done : ∀ {r}, Gives (M.reading (s.values (R.vars x.place))) (s.tables (S M)) x.set r →
      (∃ vs, r = .ok vs ∧ vs.length = 1 ∧ (readsAny Can (W.Off P) R W.there S).Ends (.stmt x.place .done) (s, k) (.on (cells [x.name] [x.type] vs ++ s, j))) ∨
        ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (.stmt x.place .done) (s, k) (.fail u) := fun {r} h => by
    rcases gives_ends (W := W) (R := Parts.under R fun _ => M) (s := s) hx.stmt (fun c hc => by rw [hbu c hc]; exact ⟨hx.sql, hx.steady⟩) h with ⟨vs, rfl, hl, h2⟩ | ⟨w, h2⟩
    · rw [hx.tables, hx.cols] at h2
      exact .inl ⟨vs, rfl, hl.trans hbl, ends_any (o := .on _) hM hj h2⟩
    · exact .inr ⟨(w, j), ends_any (o := .fail w) hM hj h2⟩
  refine ⟨fun w y h1 h2 => ?_, fun e h => ?_⟩
  · rcases (hx.takes j M hM (s.values (R.vars x.place)) (s.tables (S M))).1 w h1 y ⟨some (.ok w), by rw [hx.same.2]; rfl, y, h2, rfl⟩ with ⟨z, u, rfl, h3, h0⟩ | h3
    · rcases done (.inl ⟨[z], [u], rfl, hbl.symm, (hx.computes _ _).1 _ (.cons h3 .nil), hx.cols ▸ restAll_one h0⟩) with ⟨vs, h4, _, h5⟩ | h4
      · cases h4; exact .inl ⟨z, rfl, h5⟩
      · exact .inr h4
    · rcases done (bad (r := .error .argument) h3) with ⟨_, h4, _⟩ | h4
      · cases h4
      · exact .inr h4
  · rcases done (bad (r := .error .argument) ((hx.takes j M hM _ _).2 _ h)) with ⟨_, h4, _⟩ | h4
    · cases h4
    · exact h4

/-- One value, or its error, is what a list of one gives. -/
theorem one_all {z : Option (Except Err Value)} {x : Except Err Value} {r : Except Err (List Value)} (h : z = some x)
    (h' : (∃ vs, [z] = vs.map (fun v => some (Except.ok (ε := Err) v)) ∧ some r = some (.ok vs)) ∨ (∃ e, some (.error e) ∈ [z] ∧ some r = some (.error e)) ∨ (none ∈ [z] ∧ some r = none)) :
    x.map (fun v => [v]) = r := by
  subst h
  rcases h' with ⟨vs, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨h1, _⟩
  · match vs, h1 with
    | [v], h1 => simp at h1; cases h1; cases h2; rfl
  · simp at h1; subst h1; cases h2; rfl
  · simp at h1

/-- **INTO one variable.** The value has the type of the variable (`hu'`): for another type the documents do not say whether BigQuery converts it.

題名: 1 つの変数への INTO は、文字列を確かめ、USING の値を変数に入れ、問い合わせのただ 1 つの行の値を変数に入れると読めば、列の型が変数の型と同じなら、`EXECUTE IMMEDIATE` のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 文字列を確かめる文の場所
* `as` — 値を変数に入れる文の場所
* `x` — INTO の代入
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q` — 文字列を読んだ問い合わせ -/
theorem sim_into (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {as : List α} {x : Receiver α} {e : Expr} {us : List (String × Expr)} {t : String} {q : Stmt}
    (ht : Prologue W S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit)
    (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) (hq : q.scan.Meets (.within rd))
    (hv : ∀ C, VarTypes.Sees (R.vars x.place) (Γ.inside (us.map fun u => (u.1, u.2.type)) C))
    (hW : ∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can x.place) (fun N m => (W.frozen S).Query N m q))
    (hf : Fetches q x.value) (hx : x.Fits (Can x.place) P R Γ) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.execute e [x.name] us) (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt x.place .done))) := .of fun j0 m s hm o ho => by
  obtain ⟨below, _, hr'⟩ := run_below W j0
  rw [hr'] at ho
  show Meets _ _ ((Flow.stmt a (as.foldr .stmt .done)).append (.stmt x.place .done)) s o
  rcases execute_enters hS hP ht he hu hd (List.nodup_cons.2 ⟨by simp, .nil⟩) hm ho with rfl | ⟨u, h3⟩ | ⟨m1, s0, vs, v, ha0, hl0, hcalm, _, h4, h5, h6, h9, _, h2⟩
  · exact .quiet nofun id
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩
  have hol : q.output.length = 1 := by simpa using congrArg List.length hf.cols
  simp only [show W.read _ _ = _ from hr _ _ _ h9, List.length_singleton, hol, Nat.one_ne_zero, ite_false, ite_true] at h2
  refine Meets.lag ?_ hl0
  refine Meets.append (L1 := fun t w => t = m1 ∧ w = v) (t := m1) ⟨fun t e => by cases e; exact .inl ⟨v, h4, rfl, rfl⟩, fun h => h.elim⟩ fun v hv' => ?_
  obtain ⟨_, rfl⟩ := hv'
  obtain ⟨m2, N, hj, hN, ⟨r, h7, h8⟩ | ⟨_, rfl⟩⟩ := h2
  rotate_left
  · exact .quiet nofun id
  obtain ⟨st, hl1, h6j, h10, hpast, hcalm'⟩ := Like.both h6 h9 h5 hcalm hj
  refine Meets.lag (s0 := (st, m2.clock)) ?_ hl1
  have hh : Holds Γ.vars [x.name] [(x.type, x.limit)] := ⟨hx.var, trivial⟩
  obtain ⟨xs, hx1, hx2⟩ := h6j.found hh
  obtain ⟨y0, rfl⟩ : ∃ y, xs = [y] := List.length_eq_one_iff.1 (by simpa using congrArg List.length hx2)
  obtain ⟨M, hM, h11⟩ := hW _ _ N h10.zone h10.saved h10.funs hN
  have read : ∀ {r}, W.Query N (m2.enter (usingVars us vs)) q r → Stmt.Ev (M.reading (st.values (R.vars x.place))) (st.tables (S M)) q r := fun {r} h7 => by
    rw [query_same hS h10.wrote hq] at h7
    have h12 : (W.frozen S).Query M _ q r := h11 r h7
    rw [← query_same hS h10.wrote hq] at h12
    exact h10.query hS (hv _) hP hq h12
  obtain ⟨g1, g2⟩ := hx.ends (W := W) (S := S) (s := st) (Nat.le_refl m2.clock) hM
  have good : ∀ {w y}, Expr.Ev (M.reading (st.values (R.vars x.place))) (.mk (st.tables (S M)) []) .empty .empty x.value (.ok w) → Kept x.type x.limit w y → y.map (fun v => [v]) = r →
      Meets (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.stmt x.place .done) (st, m2.clock) o := fun {w y} h1 h2 h3 => by
    rcases g1 w y h1 h2 with ⟨z, rfl, h4⟩ | h4
    · subst h3; cases h8
      refine ⟨fun t e => ?_, fun h => h.elim⟩
      cases e
      exact .inl ⟨_, h4, Like.level (s := (_, m2.clock)) (h6j.puts (by simp) (hh.typed (cs := [⟨default, "", "", x.type⟩]) rfl) (by simpa using hx.own) rfl) hpast hcalm'⟩
    · exact .fail h4
  obtain ⟨y, h12, h13⟩ := h7
  match y, h12, h13 with
  | none, _, h13 => cases h13
  | some (.error y), h12, h13 => exact .fail (g2 _ (hf.error (read h12)))
  | some (.ok []), h12, h13 =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at hx2
    have h13 : Held m2 [x.name] [none] (some r) := h13
    simp only [Held, hx1] at h13
    obtain ⟨zs, h14, h15⟩ := h13
    match zs, h14 with
    | [z], ⟨⟨b', y, h14, h16⟩, _⟩ =>
      have h14 : Kept x.type x.limit none y := by
        rw [hx2.1] at h14
        cases b' <;> simpa only [Kept, fitted, Core.strict1] using h14
      exact good (hf.zero (read h12)) h14 (one_all h16 h15)
  | some (.ok [ws]), h12, h13 =>
    obtain ⟨w, rfl, h1⟩ := hf.one (read h12)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at hx2
    rw [hx1] at h13
    obtain ⟨g, hg⟩ : ∃ g, q.output = [g] := List.length_eq_one_iff.1 hol
    have hg' : g.2.type = x.type := by have := hf.cols; rw [hg] at this; simpa [hx.same.1] using this
    simp only [hg] at h13
    obtain ⟨zs, h14, h15⟩ := h13
    match zs, h14 with
    | [z], ⟨⟨c, h14, h16⟩, _⟩ =>
      have h14 : Coerced N (sameType g.2.type y0.type) g.2.type y0.type w c := h14
      rw [show sameType g.2.type y0.type = .same by rw [hg', hx2.1]; simp [sameType, coercion]] at h14
      cases h14
      obtain ⟨c, h14, h16⟩ := h16
      rw [hx2.1, hx2.2] at h14
      exact good h1 h14 (one_all h16 h15)
  | some (.ok (_ :: _ :: _)), h12, h13 => exact .fail (g2 _ (hf.many (read h12)).choose_spec)

/-! ## INTO several variables -/

/-- 意味: 式 `e` が、行の幅が `w` のテーブル `n` の、位置 `i` の、ただ 1 つの行の値であること。行が無ければ NULL、2 行以上ならエラー。 -/
def Taken (n : String) (w i : Nat) (e : Expr) : Prop := ∀ (M : Meaning) (T : Tables) (rows : List (List Value)), T n (.ok (rows.map store)) → (∀ r ∈ rows, r.length = w) →
  (rows = [] → Expr.Ev M (.mk T []) .empty .empty e (.ok none)) ∧ (∀ r v, rows = [r] → r[i]? = some v → Expr.Ev M (.mk T []) .empty .empty e (.ok v)) ∧
    (1 < rows.length → ∃ x, Expr.Ev M (.mk T []) .empty .empty e (.error x))

/-- 題名: 1 行のテーブルの、決まった場所を読む副問い合わせは、そのただ 1 つの行の値である

変数:
* `s` — 副問い合わせの走査
* `p` — テーブルと、その場所
* `t` — 値の型 -/
theorem Taken.subquery {s : Scan} {p : Tree.Held} {t : Ty} (h : s.isHeld p = true) : Taken p.table p.width p.k (.subquery t "SCALAR" [] none s) := fun M T rows hT hw => by
  have hp : Params .empty .empty [] .empty := ⟨[], rfl, rfl⟩
  obtain ⟨l, h1, h2, h3⟩ := held_rows (M := M) (o := .empty) h hT fun r hr j hj => by
    obtain ⟨r, h, rfl⟩ := List.mem_map.1 hr
    exact ⟨_, List.getElem?_eq_getElem (by rw [hw r h]; exact hj)⟩
  rw [List.length_map] at h2
  refine ⟨fun e => ?_, fun r v e hv => ?_, fun e => ?_⟩
  · subst e; cases List.length_eq_zero_iff.1 h2; exact .scalarNone hp h1
  · subst e
    match l, h2 with
    | [a], _ => exact .scalarOne hp h1 (h3 0 a (store r) v rfl rfl hv)
  · match l, h2 with
    | [], h2 => simp at h2; omega
    | [_], h2 => simp at h2; omega
    | _ :: _ :: _, _ => exact ⟨_, .scalarMany hp h1⟩

/-- **Assignments one after the other**, whose values do not depend on what the ones before them wrote: together they write all the values, or fail.

題名: 変数への代入を順に行うと、値の式の値が、前の代入によらず決まっていれば、どの変数にもその値が入るか、失敗しうる

変数:
* `rs` — 代入の並び
* `h` — どの代入も、見える変数に入れるもの
* `K` — 前の代入の後も成り立つ、状態の性質
* `ws` — 値
* `ys` — 変数の型と制限に合わせた値
* `k` — 前の文の時刻
* `j` — 代入の時刻 -/
theorem receivers_end {j : Nat} {K : State → Prop} : ∀ {rs : List (Receiver α)}, (∀ x ∈ rs, x.Fits (Can x.place) P R Γ ∧ ∃ M, Can x.place j M) → (∀ x ∈ rs, ∀ s c, K s → K ((x.name, c) :: s)) →
    ∀ {ws : List Value} {ys : List (Except Err Value)}, Each (fun (x : Receiver α) w => ∀ M V s, K s → Expr.Ev (M.reading V) (.mk (s.tables (S M)) []) .empty .empty x.value (.ok w)) rs ws →
      Each (fun (x : Receiver α × Value) y => Kept x.1.type x.1.limit x.2 y) (rs.zip ws) ys → ∀ {m : Memory} {s : State} {k : Nat}, k ≤ j → K s → Like W S P wr Γ m s →
        (∃ zs s' k', ys = zs.map .ok ∧ k' ≤ j ∧ (readsAny Can (W.Off P) R W.there S).Ends (rs.foldr (fun x f => .stmt x.place f) .done) (s, k) (.on (s', k')) ∧ Like W S P wr Γ (m.put ((rs.map (·.name)).zip zs)) s') ∨
          ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (rs.foldr (fun x f => .stmt x.place f) .done) (s, k) (.fail u)
  | [], _, _, [], [], _, _, m, s, k, hk, _, hl => .inl ⟨[], s, k, rfl, hk, rfl, hl⟩
  | x :: rs, h, hK, w :: ws, y :: ys, ⟨h1, h2⟩, ⟨h3, h4⟩, m, s, k, hk, hs, hl => by
    obtain ⟨hx, M, hM⟩ := h x List.mem_cons_self
    have cat : ((x :: rs).foldr (fun x f => Flow.stmt x.place f) .done : Flow α) = (Flow.stmt x.place .done).append (rs.foldr (fun x f => .stmt x.place f) .done) := rfl
    rw [cat]
    rcases (hx.ends (W := W) (S := S) (s := s) hk hM).1 w y (h1 M _ s hs) h3 with ⟨z, rfl, h5⟩ | ⟨u, h5⟩
    · have h6 := hl.puts (ns := [x.name]) (cs := [⟨default, "", "", x.type⟩]) (vs := [z]) (by simp) (Holds.typed (us := [(x.type, x.limit)]) ⟨hx.var, trivial⟩ rfl) (by simpa using hx.own) rfl
      rcases receivers_end (fun x hm => h x (List.mem_cons_of_mem _ hm)) (fun x hm => hK x (List.mem_cons_of_mem _ hm)) h2 h4 (Nat.le_refl j) (hK x List.mem_cons_self s _ hs) h6 with ⟨zs, s', k', rfl, h7, h8, h9⟩ | ⟨u, h7⟩
      · exact .inl ⟨z :: zs, s', k', rfl, h7, Walk.ends_append.2 (.inr ⟨_, h5, h8⟩), h9⟩
      · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, h5, h7⟩)⟩
    · exact .inr ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h5⟩)⟩

/-- Every result, when none is an error; or the list of values of the answer. -/
theorem all_ok {zs : List (Option (Except Err Value))} {ys : List (Except Err Value)} {vs : List Value} {r : Except Err (List Value)} (h : zs = ys.map some) (hy : ys = vs.map .ok)
    (h' : (∃ vs, zs = vs.map (fun v => some (Except.ok (ε := Err) v)) ∧ some r = some (.ok vs)) ∨ (∃ e, some (.error e) ∈ zs ∧ some r = some (.error e)) ∨ (none ∈ zs ∧ some r = none)) : r = .ok vs := by
  subst h hy
  rcases h' with ⟨us, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨h1, _⟩
  · cases h2
    have : vs = us := by
      have : (vs.map fun v => some (Except.ok (ε := Err) v)) = us.map fun v => some (Except.ok (ε := Err) v) := by simpa [Function.comp_def] using h1
      exact List.map_inj_right (fun a b h => by simpa using h) |>.1 this
    rw [this]
  · simp at h1
  · simp at h1

theorem write_len : ∀ {ts : List Core.SqlType} {r ws : List Value}, Core.Row.write r ts = some ws → ws.length = r.length
  | [], [], ws, h => by simp [Core.Row.write, Core.Datum.writeFields] at h; subst h; rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Core.Row.write, Core.Datum.writeFields] at h; subst h; rfl
  | _ :: _, _ :: _, ws, h => by
    obtain ⟨y, zs, rfl, _, h4⟩ := writeFields_cons h
    simp [write_len h4]

theorem write_plain : ∀ {us : List Ty} {vs ws : List Value}, (∀ u ∈ us, u.sql?.isSome = true ∧ Steady u ∧ heldIn u = u) → vs.length = us.length → Core.Row.write vs (us.filterMap Ty.sql?) = some ws → ws = vs
  | [], [], ws, _, _, h => by simp [Core.Row.write, Core.Datum.writeFields] at h; exact h
  | u :: us, v :: vs, ws, hu, hl, h => by
    obtain ⟨h1, h2, h3⟩ := hu u List.mem_cons_self
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h1
    rw [List.filterMap_cons_some ht] at h
    obtain ⟨y, zs, rfl, h4, h5⟩ := writeFields_cons h
    have h6 : heldAs u v = v := by cases u <;> first | rfl | cases h3
    have h7 := h2 v t [y] (by rw [h3]; exact ht) (by rw [h6]; exact h4)
    rw [h6] at h7
    rw [write_plain (fun u hm => hu u (List.mem_cons_of_mem _ hm)) (by simpa using hl) h5, List.singleton_inj.1 h7]

/-- 意味: 変数の並びと値の並びが、決まれば、変数ごとの値。 -/
theorem held_kept {xs : List Var} {rs : List (Receiver α)} (hx : xs.map (fun x => (x.type, x.limit)) = rs.map fun x => (x.type, x.limit)) : ∀ {zs}, Each (fun (a : Var × Value) r => ∃ (b : Bool) (x : Except Err Value),
      Kept a.1.type (if b then a.1.limit else .keep) a.2 x ∧ r = some x) (xs.zip (rs.map fun _ => none)) zs →
    ∃ ys, zs = ys.map some ∧ Each (fun (x : Receiver α × Value) y => Kept x.1.type x.1.limit x.2 y) (rs.zip (rs.map fun _ => none)) ys := by
  induction xs generalizing rs with
  | nil => intro zs h; match rs, hx with | [], _ => cases zs with | nil => exact ⟨[], rfl, trivial⟩ | cons => cases h
  | cons x xs ih =>
    intro zs h
    match rs, hx, zs, h with
    | r :: rs, hx, z :: zs, ⟨⟨b, y, h1, h2⟩, h3⟩ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hx
      obtain ⟨ys, rfl, h4⟩ := ih hx.2 h3
      subst h2
      refine ⟨y :: ys, rfl, ?_, h4⟩
      have h1 : Kept x.type (if b then x.limit else .keep) none y := h1
      show Kept r.type r.limit none y
      rw [← hx.1.1]
      cases b <;> simpa only [Kept, fitted, Core.strict1] using h1

theorem convert_kept {N : Meaning} {rs : List (Receiver α)} : ∀ {xs : List Var} {cs : List (String × Col)} {vs : List Value}, xs.map (fun x => (x.type, x.limit)) = rs.map (fun x => (x.type, x.limit)) →
    cs.map (·.2.type) = rs.map (·.type) → vs.length = rs.length → ∀ {zs}, Each (fun (a : ((Ty × (Ty → Coercion)) × Value) × Var) => Converts N (a.1.1.2 a.2.type) a.1.1.1 a.2.type a.2.limit a.1.2)
      (((cs.map fun c => (c.2.type, sameType c.2.type)).zip vs).zip xs) zs →
    ∃ ys, zs = ys.map some ∧ Each (fun (x : Receiver α × Value) y => Kept x.1.type x.1.limit x.2 y) (rs.zip vs) ys := by
  induction rs with
  | nil => intro xs cs vs hx hc hv zs h; match xs, cs, vs, hx, hc, hv, zs, h with | [], [], [], _, _, _, [], _ => exact ⟨[], rfl, trivial⟩
  | cons r rs ih =>
    intro xs cs vs hx hc hv zs h
    match xs, cs, vs, hx, hc, hv, zs, h with
    | x :: xs, c :: cs, v :: vs, hx, hc, hv, z :: zs, ⟨⟨w, h1, h2⟩, h3⟩ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hx hc
      obtain ⟨ys, rfl, h4⟩ := ih hx.2 hc.2 (by simpa using hv) h3
      have h1 : Coerced N (sameType c.2.type x.type) c.2.type x.type v w := h1
      rw [show sameType c.2.type x.type = .same by rw [hc.1, hx.1.1]; simp [sameType, coercion]] at h1
      cases h1
      obtain ⟨y, h5, h6⟩ := h2
      subst h6
      refine ⟨y :: ys, rfl, ?_, h4⟩
      have h5 : Kept x.type x.limit v y := h5
      rw [hx.1.1, hx.1.2] at h5
      exact h5

/-- **INTO several variables.** The query is run once, into a temporary table, and every variable gets the value at its place.

題名: いくつかの変数への INTO は、文字列を確かめ、USING の値を変数に入れ、問い合わせの行を一時テーブルに入れ、その決まった場所の値を順に変数に入れると読めば、列の型が変数の型と同じなら、`EXECUTE IMMEDIATE` のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 文字列を確かめる文の場所
* `as` — 値を変数に入れる文の場所
* `d` — 一時テーブルを作る文の場所
* `rs` — INTO の代入の並び
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q` — 文字列を読んだ問い合わせ
* `q'` — 一時テーブルを作る文の問い合わせ
* `n` — 一時テーブル
* `p` — スクリプトの間だけのテーブルであること -/
theorem sim_intos (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a d : α} {as : List α} {rs : List (Receiver α)} {e : Expr} {us : List (String × Expr)} {t : String} {q q' : Stmt}
    {n : String} {p : Bool}
    (ht : Prologue W S P wr Can R Γ a as e us t) (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (hd : Γ.depth + 1 < depthLimit)
    (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) (hq : q.scan.Meets (.within rd))
    (hv : ∀ C, VarTypes.Sees (R.vars d) (Γ.inside (us.map fun u => (u.1, u.2.type)) C))
    (hW : ∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can d) (fun N m => (W.frozen S).Query N m q))
    (hs : R.stmt d = .other (.create n .replace p q')) (hq' : q'.scan = q.scan ∧ q'.output.map (·.2.id) = q.output.map (·.2.id)) (hty : q.output.map (·.2.type) = rs.map (·.type))
    (hty' : q'.types = (rs.map (·.type)).filterMap Ty.sql?) (hn : P n = true) (hnv : n ∉ Γ.vars.map (·.1)) (h0 : rs ≠ []) (hnd : (rs.map (·.name)).Nodup)
    (hx : ∀ x ∈ rs, x.Fits (Can x.place) P R Γ ∧ heldIn x.type = x.type ∧ ∀ C, W.Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can x.place) (fun _ _ (_ : Unit) => False))
    (hf : ∀ i x, rs[i]? = some x → Taken n rs.length i x.value) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.execute e (rs.map (·.name)) us)
      (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt d (rs.foldr (fun x f => .stmt x.place f) .done)))) := .of fun j0 m s hm o ho => by
  obtain ⟨below, _, hr'⟩ := run_below W j0
  rw [hr'] at ho
  show Meets _ _ ((Flow.stmt a (as.foldr .stmt .done)).append ((Flow.stmt d .done).append (rs.foldr (fun x f => .stmt x.place f) .done))) s o
  rcases execute_enters hS hP ht he hu hd hnd hm ho with rfl | ⟨u, h3⟩ | ⟨m1, s0, vs, v, ha0, hl0, hcalm, _, h4, h5, h6, h9, _, h2⟩
  · exact .quiet nofun id
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h3⟩)⟩
  have hol : (rs.map (·.name)).length = q.output.length := by simpa using (congrArg List.length hty).symm
  have h0' : ¬ (rs.map (·.name)).length = 0 := by simpa using h0
  simp only [show W.read _ _ = _ from hr _ _ _ h9, ite_eq_right h0', ite_eq_left hol] at h2
  refine Meets.lag ?_ hl0
  refine Meets.append (L1 := fun t w => t = m1 ∧ w = v) (t := m1) ⟨fun t e => by cases e; exact .inl ⟨v, h4, rfl, rfl⟩, fun h => h.elim⟩ fun v hv' => ?_
  obtain ⟨_, rfl⟩ := hv'
  obtain ⟨m2, N, hj, hN, ⟨r, h7, h8⟩ | ⟨_, rfl⟩⟩ := h2
  rotate_left
  · exact .quiet nofun id
  obtain ⟨st, hl1, h6j, h10, hpast, hcalm'⟩ := Like.both h6 h9 h5 hcalm hj
  refine Meets.lag (s0 := (st, m2.clock)) ?_ hl1
  have hh : Holds Γ.vars (rs.map (·.name)) (rs.map fun x => (x.type, x.limit)) := by
    have : ∀ l : List (Receiver α), (∀ x ∈ l, x ∈ rs) → Holds Γ.vars (l.map (·.name)) (l.map fun x => (x.type, x.limit)) := by
      intro l
      induction l with
      | nil => exact fun _ => trivial
      | cons x l ih => exact fun h => ⟨(hx x (h x List.mem_cons_self)).1.var, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    exact this rs fun _ h => h
  obtain ⟨xs, hx1, hx2⟩ := h6j.found hh
  obtain ⟨M, hM, h11⟩ := hW _ _ N h10.zone h10.saved h10.funs hN
  have can : ∀ x ∈ rs, x.Fits (Can x.place) P R Γ ∧ ∃ M, Can x.place m2.clock M := fun x hm => by
    obtain ⟨M, hM, _⟩ := (hx x hm).2.2 _ _ N h10.zone h10.saved h10.funs hN
    exact ⟨(hx x hm).1, M, hM⟩
  have read : ∀ {r}, W.Query N (m2.enter (usingVars us vs)) q r → Stmt.Ev (M.reading (st.values (R.vars d))) (st.tables (S M)) q' r := fun {r} h7 => by
    rw [query_same hS h10.wrote hq] at h7
    have h12 : (W.frozen S).Query M _ q r := h11 r h7
    rw [← query_same hS h10.wrote hq] at h12
    cases h10.query hS (hv _) hP hq h12 with
    | rows h1 h2 h3 =>
      refine .rows (hq'.1 ▸ h1) ?_ h3
      rw [show (q'.output.map (·.2.id)) = _ from hq'.2]; exact h2
    | err h => exact .err (hq'.1 ▸ h)
  -- the temporary table
  have made : ∀ {rows}, Stmt.Ev (M.reading (st.values (R.vars d))) (st.tables (S M)) q' (.ok rows) → ∀ {rows'}, stored q'.types rows = .ok rows' →
      (readsAny Can (W.Off P) R W.there S).Ends (.stmt d .done) (st, m2.clock) (.on ((n, some rows') :: st, m2.clock)) := fun {rows} h {rows'} hw => by
    refine ends_any (o := .on _) hM (Nat.le_refl m2.clock) (ends_stmt.2 ?_)
    show Original.Step _ _ _ _ _ (R.stmt d) _
    rw [hs]; exact .other (Step.Ev.run (c := .create n .replace p q') (rs := [rows']) (.inl rfl) (.create ⟨_, h, hw.symm⟩))
  have bad : ∀ {y}, Put q'.types (Stmt.Ev (M.reading (st.values (R.vars d))) (st.tables (S M)) q') (.error y) →
      ∃ u, (readsAny Can (W.Off P) R W.there S).Ends ((Flow.stmt d .done).append (rs.foldr (fun x f => .stmt x.place f) .done)) (st, m2.clock) (.fail u) := fun {y} h => by
    refine ⟨_, Walk.ends_append.2 (.inl ⟨(st, m2.clock), rfl, ends_any (o := .fail st) hM (Nat.le_refl m2.clock) (ends_stmt.2 ⟨rfl, .inl ⟨y, ?_⟩⟩)⟩)⟩
    show Original.Step _ _ _ _ _ (R.stmt d) _
    rw [hs]; exact .other (.fail (.inl rfl) (.createErr h))
  have hnr : ∀ x ∈ rs, n ≠ x.name := fun x hm e => hnv (e ▸ List.mem_map_of_mem (f := fun x : String × Ty × Core.Conv => x.1) (hx x hm).1.var)
  -- what follows, once the table is there
  have next : ∀ {rows' : List (List Value)} {ws : List Value} {ys : List (Except Err Value)}, (∀ r ∈ rows', r.length = rs.length) →
      (readsAny Can (W.Off P) R W.there S).Ends (.stmt d .done) (st, m2.clock) (.on ((n, some rows') :: st, m2.clock)) →
      Each (fun (x : Receiver α) w => ∀ M (T : Tables), T n (.ok (rows'.map store)) → Expr.Ev M (.mk T []) .empty .empty x.value (.ok w)) rs ws →
      Each (fun (x : Receiver α × Value) y => Kept x.1.type x.1.limit x.2 y) (rs.zip ws) ys → (∀ zs, ys = zs.map .ok → r = .ok zs) →
      Meets (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) ((Flow.stmt d .done).append (rs.foldr (fun x f => .stmt x.place f) .done)) (st, m2.clock) o := fun {rows' ws ys} _ h1 h2 h3 h12 => by
    rcases receivers_end (W := W) (S := S) (P := P) (wr := wr) (Can := Can) (R := R) (j := m2.clock) (K := fun s => s.lookup n = some (some rows')) can (fun x hm s c h => by rw [List.lookup_cons, beq_false_of_ne (hnr x hm)]; exact h)
      (Each.mono (fun x w h M V s hs => h _ _ (by unfold State.tables; rw [hs])) h2) h3 (s := (n, some rows') :: st) (Nat.le_refl _) (by simp) (h6j.beside hn hnv) with ⟨zs, s', k', h13, h14, h15, h16⟩ | ⟨u, h13⟩
    · cases h12 zs h13; cases h8
      refine ⟨fun t e => ?_, fun h => h.elim⟩
      cases e
      exact .inl ⟨_, Walk.ends_append.2 (.inr ⟨_, h1, h15⟩), Like.level (s := (s', k')) h16 ⟨h14, hpast.2⟩ hcalm'⟩
    · exact .fail ⟨u, Walk.ends_append.2 (.inr ⟨_, h1, h13⟩)⟩
  have indexed : ∀ {Q : Receiver α → Value → Prop} {l : List (Receiver α)} {ws : List Value}, ws.length = l.length → (∀ (i : Nat) (x : Receiver α) (w : Value), l[i]? = some x → ws[i]? = some w → Q x w) → Each Q l ws := by
    intro Q l
    induction l with
    | nil => intro ws hl _; match ws, hl with | [], _ => trivial
    | cons x l ih => intro ws hl h; match ws, hl with | w :: ws, hl => exact ⟨h 0 x w rfl rfl, ih (by simpa using hl) fun i x w h1 h2 => h (i + 1) x w (by simpa using h1) (by simpa using h2)⟩
  obtain ⟨y, h12, h13⟩ := h7
  match y, h12, h13 with
  | none, _, h13 => cases h13
  | some (.error y), h12, h13 => exact .fail (bad ⟨_, read h12, rfl⟩)
  | some (.ok []), h12, h13 =>
    have h13 : Held m2 (rs.map (·.name)) ((rs.map (·.name)).map fun _ => none) (some r) := h13
    simp only [Held, hx1] at h13
    obtain ⟨zs, h14, h15⟩ := h13
    obtain ⟨ys, h16, h17⟩ := held_kept (rs := rs) hx2 (by simpa [Function.comp_def] using h14)
    refine next (rows' := []) (ws := rs.map fun _ => none) nofun (made (read h12) rfl) (indexed (by simp) fun i x w h1 h2 M T hT => ?_) h17 fun vs h => all_ok h16 h h15
    have h2 : w = none := by simp only [List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2; exact h2.symm
    subst h2
    exact (hf i x h1 M T [] hT nofun).1 rfl
  | some (.ok [ws]), h12, h13 =>
    have h1 := read h12
    have hl : ws.length = rs.length := by
      have := stmt_len h12 ws List.mem_cons_self
      rw [this, ← hol, List.length_map]
    rw [hx1] at h13
    obtain ⟨zs, h14, h15⟩ := h13
    obtain ⟨ys, h16, h17⟩ := convert_kept (rs := rs) hx2 hty hl h14
    cases hw : stored q'.types [ws] with
    | error y => exact .fail (bad (y := y) ⟨_, h1, by simp [hw, bind, Except.bind]⟩)
    | ok rows' =>
      have h18 : rows' = [ws] := by
        cases h18 : Core.Row.write ws q'.types with
        | none => simp [stored, writeAll, h18] at hw
        | some ws' =>
          simp [stored, writeAll, h18] at hw
          rw [hty'] at h18
          rw [← hw, write_plain (fun u hm => by obtain ⟨x, h, rfl⟩ := List.mem_map.1 hm; exact ⟨(hx x h).1.sql, (hx x h).1.steady, (hx x h).2.1⟩) (by simpa using hl) h18]
      subst h18
      have hlr : ∀ r ∈ [ws], r.length = rs.length := fun r hm => by cases List.mem_singleton.1 hm; exact hl
      exact next (rows' := [ws]) hlr (made h1 hw) (indexed hl fun i x w h1 h2 M T hT => (hf i x h1 M T [ws] hT hlr).2.1 _ _ rfl h2) h17 fun vs h => all_ok h16 h h15
  | some (.ok (w1 :: w2 :: ws)), h12, h13 =>
    have h1 := read h12
    cases hw : stored q'.types (w1 :: w2 :: ws) with
    | error y => exact .fail (bad (y := y) ⟨_, h1, by simp [hw, bind, Except.bind]⟩)
    | ok rows' =>
      have h18 : (w1 :: w2 :: ws).mapM (Core.Row.write · q'.types) = some rows' := by
        unfold stored writeAll at hw
        split at hw
        · rename_i h; cases hw; exact h
        · cases hw
      have h19 := mapM_len h18
      have h20 : ∀ r ∈ rows', r.length = rs.length := fun r hm => by
        obtain ⟨r0, h21, h22⟩ := each_partner (Each.flip (each_mapM.1 h18)) r hm
        rw [write_len h22, stmt_len h12 r0 h21, ← hol, List.length_map]
      obtain ⟨x, rs', hrs⟩ := List.exists_cons_of_ne_nil h0
      have hm : x ∈ rs := hrs ▸ List.mem_cons_self
      obtain ⟨M', hM'⟩ := (can x hm).2
      obtain ⟨e, h21⟩ := (hf 0 x (by rw [hrs]; rfl) (M'.reading (State.values (R.vars x.place) ((n, some rows') :: st))) (State.tables (S M') ((n, some rows') :: st)) rows' (by simp [State.tables]) h20).2.2 (by rw [h19]; simp)
      obtain ⟨u, h22⟩ := ((can x hm).1.ends (W := W) (S := S) (Nat.le_refl _) hM').2 e h21
      have h23 : (readsAny Can (W.Off P) R W.there S).Ends ((Flow.stmt x.place .done).append (rs'.foldr (fun x f => .stmt x.place f) .done)) ((n, some rows') :: st, m2.clock) (.fail u) :=
        Walk.ends_append.2 (.inl ⟨u, rfl, h22⟩)
      exact .fail ⟨u, Walk.ends_append.2 (.inr ⟨_, made h1 hw, by rw [hrs]; exact h23⟩)⟩

end Flowtract.GoogleSql.Tree.Reference
