import Flowtract.GoogleSql.Tree.Script.Said.Served

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Acts — one statement after another, each with an effect of its own

`Goes` is the leaf of processing outside the script: what was read does something to the state that the written memory answers, or it fails. The pieces are joined by `Goes.append`; `goes_quiet`, `goes_gets` and
`goes_writes` are the three kinds of statement that are read for a contract.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: `M` で、`IS NULL`、`NOT` と `=` が、値から決まる結果を持つこと。 -/
structure Meaning.Judging (M : Meaning) : Prop where
  isNull : ∀ (f : Fn) (t : Ty) (v : Value), f.name = "GoogleSQL:$is_null" → f.safe = false → M.scalar f [] t [v] (.ok (some (.bool v.isNone)))
  negates : ∀ (f : Fn) (t : Ty) (b : Bool), f.name = "GoogleSQL:$not" → f.safe = false → M.scalar f [] t [some (.bool b)] (.ok (some (.bool !b)))
  compares : M.Comparing

namespace Reference

open Control (Flow Out)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop} {c : Nat}

/-- 意味: 時刻 `c` までに、読んだ `f` が、状態 `m` に対応する状態から、`m'` に対応する状態で終わりうるか、失敗しうること。`K` は前の、`K'` は後の、状態の性質。`g` が偽なら、失敗しうる。 -/
def Goes (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Γ : Scene) (Can : List Nat × Reading α → Nat → Meaning → Prop) (c : Nat) (K K' : State → Prop) (m m' : Memory) (g : Prop)
    (f : Flow (List Nat × Reading α)) : Prop := ∀ s j, j ≤ c → Like W S P wr Γ m s → K s →
  (g ∧ ∃ t i, i ≤ c ∧ (readsAny Can (W.Off P) (places α) W.there S).Ends f (s, j) (.on (t, i)) ∧ Like W S P wr Γ m' t ∧ K' t) ∨ ∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends f (s, j) (.fail u)

variable {K K' K1 : State → Prop} {m m' m1 : Memory} {g g' : Prop} {f f' : Flow (List Nat × Reading α)}

theorem Goes.append (h : Goes W S P wr Γ Can c K K1 m m1 g f) (h' : Goes W S P wr Γ Can c K1 K' m1 m' g' f') : Goes W S P wr Γ Can c K K' m m' (g ∧ g') (f.append f') := fun s j hj hm hk => by
  rcases h s j hj hm hk with ⟨h1, t, i, h2, h3, h4, h5⟩ | ⟨u, h1⟩
  · rcases h' t i h2 h4 h5 with ⟨h6, t', i', h7, h8, h9⟩ | ⟨u, h6⟩
    · exact .inl ⟨⟨h1, h6⟩, t', i', h7, Walk.ends_append.2 (.inr ⟨_, h3, h8⟩), h9⟩
    · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, h3, h6⟩)⟩
  · exact .inr ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h1⟩)⟩

theorem Goes.nil (h : ∀ s, K s → K' s) : Goes W S P wr Γ Can c K K' m m True (.done : Flow (List Nat × Reading α)) := fun s j hj hm hk => .inl ⟨trivial, s, j, hj, rfl, hm, h s hk⟩

theorem Goes.weaken (h : Goes W S P wr Γ Can c K K1 m m' g f) (hk : ∀ s, K' s → K s) (hg : g → g') : Goes W S P wr Γ Can c K' K1 m m' g' f := fun s j hj hm h1 => (h s j hj hm (hk s h1)).imp_left fun h => ⟨hg h.1, h.2⟩

/-- 意味: 答えに許されるもの `A` から、`b` を得ること。`F` は、答えの行と、得るものの関係。`g` が偽なら、得られずに、エラーか、得るものの無い行が許される。 -/
def Comes {β : Type} (A : Except Err (List (List Value)) → Prop) (F : List (List Value) → β → Prop) (b : β) (g : Prop) : Prop :=
  (g ∧ ∃ t, A (.ok t) ∧ F t b) ∨ ((∃ e, A (.error e)) ∨ ∃ t, A (.ok t) ∧ ∀ b, ¬ F t b)

/-- An answer always leads to something. -/
theorem comes_some {β : Type} [Inhabited β] {A : Except Err (List (List Value)) → Prop} {F : List (List Value) → β → Prop} {r : Except Err (List (List Value))} (h : A r) :
    ∃ b g, Comes A F b g ∧ (g → ∃ t, r = .ok t ∧ F t b) := by
  cases r with
  | error e => exact ⟨default, False, .inr (.inl ⟨e, h⟩), nofun⟩
  | ok t =>
    by_cases hf : ∃ b, F t b
    · exact hf.imp fun b hb => ⟨True, .inl ⟨trivial, t, h, hb⟩, fun _ => ⟨t, rfl, hb⟩⟩
    · exact ⟨default, False, .inr (.inr ⟨t, h, fun b hb => hf ⟨b, hb⟩⟩), nofun⟩

variable {A : Except Err (List (List Value)) → Prop} {a : List Nat × Reading α} {M : Meaning} {s t : State} {j : Nat}

theorem step_on (hM : Can a c M) (hj : j ≤ c) (h : Original.Step M a.2.vars W.there (S M) s a.2.stmt (.ok t)) : (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.on (t, c)) :=
  ends_any (s := (s, j)) (o := .on t) hM hj (ends_stmt.2 h)

theorem step_fail {e : Err} (hM : Can a c M) (hj : j ≤ c) (h : Original.Step M a.2.vars W.there (S M) s a.2.stmt (.error e)) : ∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.fail u) :=
  ⟨(s, c), ends_any (s := (s, j)) (o := .fail s) hM hj (ends_stmt.2 ⟨rfl, .inl ⟨e, h⟩⟩)⟩

/-! ## What the statements read -/

/-- 意味: 読んだ文 `x` から、値を取っておいたテーブル `hs` が、その型で見えること。 -/
def Holding (hs : List (String × Ty)) (x : Reading α) : Prop := ∀ h ∈ hs, x.vars h.1 = some h.2

/-- 意味: 状態 `s` で、テーブル `hs` に値 `vs` があり、読むもの `src` の答えに `r` が許されること。 -/
def AtHand (S : Meaning → Tables) (M : Meaning) (hs : List (String × Ty)) (vs : List Value) (src : Source) (r : Except Err (List (List Value))) (s : State) : Prop :=
  Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs ∧ src.Answers M (s.tables (S M)) vs r

theorem AtHand.knows {hs : List (String × Ty)} {vs : List Value} {src : Source} {r : Except Err (List (List Value))} (h : AtHand S M hs vs src r s) {x : Reading α} (hx : Holding hs x) : Knows (s.values x.vars) hs vs :=
  Each.mono_mem (fun a ha _ h1 => held_values (hx a ha) h1) h.1

theorem AtHand.same {hs : List (String × Ty)} {vs : List Value} {src : Source} {r : Except Err (List (List Value))} (h : AtHand S M hs vs src r s) (h1 : ∀ x ∈ hs, t.lookup x.1 = s.lookup x.1) (h2 : ∀ n ∈ src.names, t.lookup n = s.lookup n) :
    AtHand S M hs vs src r t :=
  ⟨Each.mono_mem (fun a ha _ h3 => (h1 a ha).trans h3) h.1, h.2.moves fun n hn r h3 => by unfold State.tables at h3 ⊢; rw [h2 n hn]; exact h3⟩

/-! ### Nothing is given -/

/-- 意味: 式 `b` が、`EXISTS (…) IS NOT NULL` で、副問い合わせの走査が `s` であること。 -/
def Exists (b : Expr) (s : Scan) : Prop := ∃ f h u v w, b = .call f u [.call h v [.subquery w "EXISTS" [] none s]] ∧ (f.name = "GoogleSQL:$not" ∧ f.safe = false) ∧ h.name = "GoogleSQL:$is_null" ∧ h.safe = false

/-- A function of one value, by its name. -/
theorem one_ev {f : Fn} {u : Ty} {e : Expr} {V : Values} {x : Ctx} (hn : f.name ∉ lazyNames ∧ variablePrefix.toList.isPrefixOf f.name.toList = false ∧ calledPrefix.toList.isPrefixOf f.name.toList = false) (hp : partOf e = none) :
    (∀ v r, Expr.Ev (M.reading V) x .empty .empty e (.ok v) → M.scalar f [] u [v] r → Expr.Ev (M.reading V) x .empty .empty (.call f u [e]) r) ∧
      ∀ d, Expr.Ev (M.reading V) x .empty .empty e (.error d) → Expr.Ev (M.reading V) x .empty .empty (.call f u [e]) (.error d) := by
  obtain ⟨h1, h2, h3⟩ := hn
  have ha : valueArgs [e] = [e] := by simp [valueArgs, hp]
  have hf : [e].filterMap partOf = [] := by simp [hp]
  have hv : f.variable? = none := by unfold Fn.variable?; rw [h2]; rfl
  have hd : definition V.defs f = none := ite_eq_right fun h => absurd h.2.2 (by rw [h3]; exact Bool.false_ne_true)
  refine ⟨fun v r he hr => .call h1 (by rw [ha]; exact .cons he .nil) ?_, fun d he => .callErr h1 (by rw [ha]; exact .err List.mem_cons_self he)⟩
  rw [hf]
  simp only [Meaning.reading, hv, hd]
  exact hr

/-- 題名: 効果の無い処理のために読んだ確認は、契約の関数の呼び出しに行かエラーがあれば、何も変えずに終わるか、失敗しうる

変数:
* `a` — 確認の場所
* `b` — 確かめる条件
* `src` — 契約の関数の呼び出し
* `r` — その答え -/
theorem goes_quiet (hJ : M.Judging) (hM : Can a c M) {hs : List (String × Ty)} {vs : List Value} {src : Source} {r : Except Err (List (List Value))} {cmd : Command} {k : Col} {b : Expr} {q : Scan} {ps : List (ColId × Nat)}
    (hx : Holding hs a.2) (h1 : a.2.stmt = .other cmd) (h2 : (Original.other cmd).value? = some (k, b)) (h3 : Exists b q) (h4 : Shown hs src q ps) (hK : ∀ t, K t → AtHand S M hs vs src r t) :
    Goes W S P wr Γ Can c K K m m (∃ t, r = .ok t) (.stmt a .done) := fun s j hj hm hk => by
  have hR := hK s hk
  obtain ⟨h5, h6⟩ := assert_step (M := M) (τ := a.2.vars) (E := W.there) (T := S M) (st := s) h2
  obtain ⟨f, h, u, v, w, rfl, ⟨hf, hf'⟩, hh, hh'⟩ := h3
  obtain ⟨k1, k2⟩ := h4.any (M := M) (T := s.tables (S M)) (u := w) (hR.knows hx)
  have hn : partOf (.call h v [.subquery w "EXISTS" [] none q]) = none := rfl
  obtain ⟨n1, n2⟩ := one_ev (M := M) (V := s.values a.2.vars) (x := .mk (s.tables (S M)) []) (f := f) (u := u) (by rw [hf]; decide +kernel) hn
  obtain ⟨i1, i2⟩ := one_ev (M := M) (V := s.values a.2.vars) (x := .mk (s.tables (S M)) []) (f := h) (u := v) (e := .subquery w "EXISTS" [] none q) (by rw [hh]; decide +kernel) rfl
  cases r with
  | error e =>
    obtain ⟨d, h7⟩ := h6 _ (n2 _ (i2 _ (k2 _ hR.2))) nofun
    exact .inr (step_fail hM hj (h1 ▸ h7))
  | ok t =>
    obtain ⟨x, h7⟩ := k1 t hR.2
    exact .inl ⟨⟨t, rfl⟩, s, c, Nat.le_refl c, step_on hM hj (h1 ▸ h5 (n1 _ _ (i1 _ _ h7 (hJ.isNull h v _ hh hh')) (hJ.negates f u _ hf hf'))), hm, hk⟩

/-! ### A variable gets the value -/

/-- 意味: 答えの行 `t` が、変数に入れる値 `v` を決めること。行が 1 つなら、その位置 `p` の値、行が無ければ NULL。 -/
def Only (p : Nat) (t : List (List Value)) (v : Value) : Prop := t = [] ∧ v = none ∨ ∃ r, t = [r] ∧ r[p]? = some v

theorem Shown.many {a : Source} {s : Scan} {ps : List (ColId × Nat)} {args : List (String × Ty)} {vs : List Value} {V : Values} {T : Tables} (h : Shown args a s ps) {u : Ty} (hv : Knows V args vs) {x y : List Value} {t : List (List Value)}
    (ht : a.Answers M T vs (.ok (x :: y :: t))) : Expr.Ev (M.reading V) (.mk T []) .empty .empty (.subquery u "SCALAR" [] none s) (.error .manyRows) := by
  obtain ⟨l, h1, h2⟩ := (h M V T vs hv).1 _ ht
  match l, h2 with
  | _ :: _ :: _, _ => exact .scalarMany ⟨[], rfl, rfl⟩ h1

/-- 題名: 変数に入れるために読んだ代入は、契約の関数の呼び出しのただ 1 つの値を変数に入れて終わるか、失敗しうる

変数:
* `a` — 代入の場所
* `n`、`u` — 変数の名前と型
* `src` — 契約の関数の呼び出し
* `p` — 答えの中の位置
* `v` — 入れる値 -/
theorem goes_gets (hM : Can a c M) {hs : List (String × Ty)} {vs : List Value} {src : Source} {n : String} {u : Ty} {l : Core.Conv} {q : Scan} {ps : List (ColId × Nat)} {d : Col} {p : Nat} {v : Value}
    (hx : Holding hs a.2) (hP : P n = true) (hn : (n, u, l) ∈ Γ.vars) (hu : u.sql?.isSome = true) (hy : Steady u) (h1 : Puts n u (.subquery u "SCALAR" [] none q) a.2.stmt) (h2 : q.head.cols = [d]) (h3 : ps.lookup d.id = some p)
    (h4 : Shown hs src q ps) (hK : ∀ t, K t → ∀ r, A r → AtHand S M hs vs src r t) (hK' : ∀ t w, K t → K ((n, w) :: t)) (hc : Comes A (Only p) v g)
    (hw : ∀ t, A (.ok t) → ∀ r ∈ t, p < r.length) :
    Goes W S P wr Γ Can c K K m (m.put [(n, v)]) g (.stmt a .done) := fun s j hj hm hk => by
  obtain ⟨b, hb⟩ := h1.assign
  rw [hb] at h1
  obtain ⟨c1, c2, c3⟩ := h1.computes hu
  have hl : b.cols.length = 1 := by simpa using congrArg List.length c2
  have hbu : ∀ x ∈ b.cols, x.type = u := fun x hm => by simpa using (c2 ▸ List.mem_map_of_mem (f := fun x : Col => x.type) hm : x.type ∈ [u])
  have fails : ∀ {e}, Expr.Ev (M.reading (s.values a.2.vars)) (.mk (s.tables (S M)) []) .empty .empty (.subquery u "SCALAR" [] none q) (.error e) → ∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.fail u) := fun {e} h => by
    obtain ⟨y, h5⟩ := (c3 _ _).2 (fun e' he => by cases List.mem_singleton.1 he; exact ⟨_, h⟩) e (.err List.mem_cons_self h)
    exact step_fail (e := y) hM hj (by rw [hb]; exact .setErr h5)
  rcases hc with ⟨hg, t, h5, h6⟩ | ⟨e, h6⟩ | ⟨t, h6, h7⟩
  · have hR := hK s hk _ h5
    have h7 := (h4.scalar (M := M) (T := s.tables (S M)) (u := u) h2 h3 (hR.knows hx)).1 t v hR.2 h6
    have h8 : Gives (M.reading (s.values a.2.vars)) (s.tables (S M)) b (.ok [v]) := .inl ⟨[v], [v], rfl, hl.symm, (c3 _ _).1 _ (.cons h7 .nil), restAll_same _ _⟩
    rcases gives_ends (W := W) (R := Parts.under (places α) fun _ => M) (a := a) hb (fun x hm => by rw [hbu x hm]; exact ⟨hu, hy⟩) h8 with ⟨vs', e, _, h9⟩ | ⟨u', h9⟩
    · cases e
      · refine .inl ⟨hg, _, c, Nat.le_refl c, ends_any (s := (s, j)) hM hj h9, ?_, ?_⟩
        · rw [c1]
          exact hm.puts (ns := [n]) (cs := b.cols) (vs := [v]) (by simp) ⟨hl, fun x t hx => by
            rw [c2] at hx
            simp only [List.zip_cons_cons, List.zip_nil_right, List.lookup_cons, List.lookup_nil] at hx
            split at hx
            · rename_i e; cases hx; rw [beq_iff_eq.1 e]; exact ⟨l, hn⟩
            · cases hx⟩ (by simpa using hP) hl.symm
        · rw [c1, c2]; exact hK' s _ hk
    · exact .inr ⟨_, ends_any (s := (s, j)) hM hj h9⟩
  · have hR := hK s hk _ h6
    exact .inr (fails ((h4.scalar (M := M) (T := s.tables (S M)) (u := u) h2 h3 (hR.knows hx)).2 e hR.2))
  · have hR := hK s hk _ h6
    match t with
    | [] => exact absurd (.inl ⟨rfl, rfl⟩) (h7 none)
    | [r] => exact absurd (.inr ⟨r, rfl, List.getElem?_eq_getElem (hw _ h6 r List.mem_cons_self)⟩) (h7 _)
    | x :: y :: t => exact .inr (fails (h4.many (hR.knows hx) hR.2))

/-! ### A table gets the rows -/

/-- 意味: 答えの行 `t` が、列の型が `ts` のテーブルの内容 `c` を決めること。`pos` は、列ごとの、答えの中の位置。行の順は、どれでもよい。値は、テーブルに書き込んだときの形になる。 -/
def Becomes (pos : List Nat) (ts : List Core.SqlType) (t c : List (List Value)) : Prop := ∃ rows us, t.mapM (fun u => pos.mapM (u[·]?)) = some rows ∧ us.Perm rows ∧ writeAll ts us = some c

/-- 意味: 読んだ文 `as` が、`src` の答えの行を、テーブル `n` の新しい内容にするものであること。作り直すか、いまの行をすべて除いてから入れる。`pos` と `ts` は、列ごとの、答えの中の位置と型。 -/
inductive Writes (hs : List (String × Ty)) (src : Source) (pos : List Nat) (ts : List Core.SqlType) (n : String) : List (Reading α) → Prop
  | makes {x : Reading α} {p : Bool} {q : Stmt} : x.on = true → Holding hs x → x.stmt = .other (.create n .replace p q) → q.types = ts → Relays hs q src pos → Writes hs src pos ts n [x]
  | refills {x y : Reading α} {t : Target} {s : Scan} {cs : List Col} {ps : List (ColId × Nat)} : x.on = true → y.on = true → Holding hs y → x.stmt = .other (.dml t .truncate) →
      y.stmt = .other (.dml t (.insert [(s, cs.map fun c => .col c false)])) → t.name = n → t.types = ts → Shown hs src s ps → cs.mapM (fun c => ps.lookup c.id) = some pos → n ∉ src.names → n ∉ hs.map (·.1) →
      Writes hs src pos ts n [x, y]

/-- What stands in a state is what its names lead to. -/
theorem Like.look (h : Like W S P wr Γ m s) (he : ∀ n, t.lookup n = s.lookup n) : Like W S P wr Γ m t :=
  ⟨fun n => by rw [he n]; exact h.tables n, h.clean, h.scope, h.names, fun x hx => ⟨(h.vars x hx).1, (he _).trans (h.vars x hx).2⟩, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩

theorem lookup_past {n k : String} {x : Option (List (List Value))} (h : k ≠ n) : List.lookup k ((n, x) :: s) = s.lookup k := by rw [List.lookup_cons, beq_false_of_ne h]

/-- The names that a scan of a whole table reads are its columns. -/
theorem target_empty (t : Target) {T : Tables} (h : T t.name (.ok [])) : Scan.Ev M (.mk T []) .empty t.scan (.ok []) := .table (rows := []) h rfl (.refl _)

/-- 題名: テーブルの行のために読んだ文は、契約の関数の呼び出しの行をテーブルの内容にして終わるか、失敗しうる

変数:
* `as` — 文の場所
* `src` — 行を読むもの
* `pos`、`ts` — 列ごとの、答えの中の位置と型
* `n` — テーブルの名前
* `d` — 新しい内容
* `hF` — 新しい内容がテーブルに入ると、読んだ側と書かれた側が、また対応すること -/
theorem goes_writes {hs : List (String × Ty)} {vs : List Value} {src : Source} {pos : List Nat} {ts : List Core.SqlType} {n : String} {as : List (List Nat × Reading α)} (h : Writes hs src pos ts n (as.map (·.2)))
    (hM : ∀ a ∈ as, Can a c M) (hK : ∀ t, K t → ∀ r, A r → AtHand S M hs vs src r t) {d : List (List Value)} (hK' : ∀ t, K t → K' ((n, some d) :: t)) (hF : ∀ s, (∃ t, Becomes pos ts t d) → Like W S P wr Γ m s → Like W S P wr Γ m' ((n, some d) :: s))
    (hq : ∀ s s' : State, (∀ k, s'.lookup k = s.lookup k) → K' s → K' s') (hc : Comes A (Becomes pos ts) d g) (hw : ∀ t, A (.ok t) → ∀ r ∈ t, ∀ p ∈ pos, p < r.length) :
    Goes W S P wr Γ Can c K K' m m' g (as.foldr .stmt .done) := fun s j hj hm hk => by
  have cases' : (∃ t us rows, g ∧ A (.ok t) ∧ t.mapM (fun u => pos.mapM (u[·]?)) = some rows ∧ us.Perm rows ∧ writeAll ts us = some d) ∨ (∃ e, A (.error e)) ∨
      ∃ t rows, A (.ok t) ∧ t.mapM (fun u => pos.mapM (u[·]?)) = some rows ∧ writeAll ts rows = none := by
    rcases hc with ⟨hg, t, h1, rows, us, h2, h3, h4⟩ | h1 | ⟨t, h1, h2⟩
    · exact .inl ⟨t, us, rows, hg, h1, h2, h3, h4⟩
    · exact .inr (.inl h1)
    · obtain ⟨rows, h3⟩ := rows_at (is := pos) (t := t) (hw t h1)
      have h3 := mapM_some.2 h3
      refine .inr (.inr ⟨t, rows, h1, h3, ?_⟩)
      cases h4 : writeAll ts rows with
      | none => rfl
      | some c => exact absurd ⟨rows, rows, h3, .refl _, h4⟩ (h2 c)
  generalize hs' : as.map (·.2) = l at h
  cases h with
  | makes h1 h2 h3 h4 h5 =>
    match as, hs' with
    | [a], e =>
      cases e
      have hM := hM a List.mem_cons_self
      have fails : ∀ {e}, Tree.Put _ (Stmt.Ev (M.reading (s.values a.2.vars)) (s.tables (S M)) _) (.error e) → _ := fun {e} h =>
        step_fail (P := P) (W := W) (e := e) hM hj (by rw [h3]; exact .other (.fail (by simp [Command.runs]) (.createErr h)))
      rcases cases' with ⟨t, us, rows, hg, h6, h7, h8, h9⟩ | ⟨e, h6⟩ | ⟨t, rows, h6, h7, h8⟩
      · have hR := hK s hk _ h6
        have h10 := (h5 M _ (s.tables (S M)) vs (hR.knows h2)).1 t rows us hR.2 h7 h8
        exact .inl ⟨hg, _, c, Nat.le_refl c, step_on hM hj (by rw [h3]; exact .other (.run (by simp [Command.runs]) (.create ⟨_, h10, by simp [stored, h4, h9, bind, Except.bind]⟩))), hF s ⟨_, _, _, h7, h8, h9⟩ hm, hK' s hk⟩
      · have hR := hK s hk _ h6
        exact .inr (fails ⟨_, (h5 M _ (s.tables (S M)) vs (hR.knows h2)).2 e hR.2, rfl⟩)
      · have hR := hK s hk _ h6
        exact .inr (fails ⟨_, (h5 M _ (s.tables (S M)) vs (hR.knows h2)).1 t rows rows hR.2 h7 (.refl _), by simp [stored, h4, h8, bind, Except.bind]; rfl⟩)
  | @refills _ _ t q cs ps h1 h1' h2 h3 h4 h5 h6 h7 h8 h9 h9' =>
    match as, hs' with
    | [a, b], e =>
      cases e
      subst h5
      have hM1 := hM a List.mem_cons_self
      have hM2 := hM b (List.mem_cons_of_mem _ List.mem_cons_self)
      have e1 : (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.on ((t.name, some []) :: s, c)) :=
        step_on hM1 hj (by rw [h3]; exact .other (.run (by simp [Command.runs]) (.dml ⟨.ok [], .truncate, rfl⟩)))
      have past : ∀ {r}, A r → AtHand S M hs vs src r ((t.name, some []) :: s) := fun {r} hr => (hK s hk r hr).same (fun x hx => lookup_past fun e => h9' (e ▸ List.mem_map_of_mem hx)) fun n hn => lookup_past fun e => h9 (e ▸ hn)
      have fails : ∀ {e}, Dml.Put (M.reading (State.values b.2.vars ((t.name, some []) :: s))) (.mk (State.tables (S M) ((t.name, some []) :: s)) []) t (.insert [(q, cs.map fun c => .col c false)]) (.error e) →
          ∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends ([a, b].foldr .stmt .done) (s, j) (.fail u) := fun {e} h => by
        obtain ⟨u, h⟩ := step_fail (W := W) (S := S) (Can := Can) (a := b) (M := M) (s := (t.name, some []) :: s) (e := e) hM2 (Nat.le_refl c) (by rw [h4]; exact .other (.fail (by simp [Command.runs]) (.dmlErr h)))
        exact ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, e1, h⟩)⟩
      rcases cases' with ⟨r, us, rows, hg, k1, k2, k3, k4⟩ | ⟨e, k1⟩ | ⟨r, rows, k1, k2, k3⟩
      · have hR := past k1
        have k5 := (h7.added h8 (hR.knows h2)).1 r rows hR.2 k2
        by_cases hf : ∀ u ∈ rows, fitsAll t.limits u = true
        · refine .inl ⟨hg, (t.name, some d) :: (t.name, some []) :: s, c, Nat.le_refl c, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, e1, step_on hM2 (Nat.le_refl c) ?_⟩), (hF s ⟨_, _, _, k2, k3, k4⟩ hm).look ?_, hq _ _ ?_ (hK' s hk)⟩
          · rw [h4]
            refine .other (.run (by simp [Command.runs]) (.dml ⟨.ok us, .insert (old := []) (target_empty t ?_) trivial k5 hf (by simpa using k3), by simp [stored, h6, k4, bind, Except.bind]⟩))
            simp [State.tables]
          all_goals
            intro k
            by_cases e : k = t.name
            · subst e; simp
            · rw [lookup_past e, lookup_past e, lookup_past e]
        · obtain ⟨u, hu⟩ := Classical.not_forall.1 hf
          obtain ⟨hu, hf⟩ := Classical.not_imp.1 hu
          exact .inr (fails ⟨_, .insertUnfit k5 hu (by simpa using hf), rfl⟩)
      · have hR := past k1
        exact .inr (fails ⟨_, .insertErr ((h7.added h8 (hR.knows h2)).2 e hR.2), rfl⟩)
      · have hR := past k1
        have k5 := (h7.added h8 (hR.knows h2)).1 r rows hR.2 k2
        by_cases hf : ∀ u ∈ rows, fitsAll t.limits u = true
        · refine .inr (fails ⟨.ok rows, .insert (old := []) (target_empty t ?_) trivial k5 hf (by simp), by simp [stored, h6, k3, bind, Except.bind]; rfl⟩)
          simp [State.tables]
        · obtain ⟨u, hu⟩ := Classical.not_forall.1 hf
          obtain ⟨hu, hf⟩ := Classical.not_imp.1 hu
          exact .inr (fails ⟨_, .insertUnfit k5 hu (by simpa using hf), rfl⟩)

end Reference

end Flowtract.GoogleSql.Tree
