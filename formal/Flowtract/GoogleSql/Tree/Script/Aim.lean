import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Fit

/-!
# Flowtract.GoogleSql.Tree.Script.Aim — the statements Flowtract writes for the conditions of a script

IF, CASE and RAISE become an ASSERT or a variable that holds a condition (`Control.Op`). What such a text was read as is compared with what it is written for
(`Aim.part`), and `Aim.permits` says that a statement of this shape does what `Control.Op.Ends` says of it. No name in the text and no place is trusted for this: only the tree
that was read counts, except that the condition itself is the part of the tree that stands where the text of the condition was written.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-! ## What it has to do -/

/-- 意味: 条件の結果を、条件として見たもの。TRUE なら真、FALSE か NULL なら偽。エラーと、BOOL でない値では「なし」。 -/
def tested : Except Err Value → Option Bool
  | .ok v => if v.isBoolish then some (decide (v = some (.bool true))) else none
  | .error _ => none

/-- **What the statement has to do** where it is run, as `Control.Op.Ends` says it. `C`: the outcomes of the condition.

意味: 条件か RAISE のための役目 `a` の文を実行するとき、結果として許さなければならないもの。`f` は、変数の値。結果の「なし」は失敗、`some none` は、何も変えない成功、
`some (some b)` は、変数に `b` を入れる成功。文を実行しないときのことは、条件の付いた文の意味（`Original.Step`）が述べる。 -/
def Aim.Needs (f : String → Bool) (C : Except Err Value → Prop) : Aim → Option (Option Bool) → Prop
  | .ask want, o => ∃ r, C r ∧ o = if tested r = some want then some none else none
  | .raise, o => o = none
  | .flag, o => ∃ r, C r ∧ o = (tested r).map some
  | .otherwise yes, o => o = some (some !f yes)

/-- 意味: 役目の中の変数。 -/
def Aim.names : Aim → List String
  | .otherwise yes => [yes]
  | _ => []

/-! ## The functions of these texts -/

/-- 意味: `IS TRUE` と `NOT` が、GoogleSQL の意味を持つこと。 -/
structure Truths (M : Meaning) : Prop where
  isTrue : ∀ sg t v, M.scalar ⟨"GoogleSQL:$is_true", sg, false⟩ [] t [v]
    (if v.isBoolish then .ok (some (.bool (decide (v = some (.bool true))))) else .error .typeMismatch)
  not : ∀ sg t b, M.scalar ⟨"GoogleSQL:$not", sg, false⟩ [] t [some (.bool b)] (.ok (some (.bool !b)))

/-- 題名: 条件のために書く文が使う `IS TRUE` と `NOT` は、外部の処理として宣言されていなければ、GoogleSQL の意味を持つ

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem truths_meaning {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ≠ "GoogleSQL:$is_true" ∧ e.name ≠ "GoogleSQL:$not") :
    Truths (meaning D w n) := by
  have callee : ∀ {m sg}, (∀ e ∈ D.externs, e.name ≠ m) → scalarCallee D ⟨m, sg, false⟩ = none := fun {m sg} hm => by
    have : D.extern? m sg = none := by
      rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
      intro e he h
      exact hm e he (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1
    rw [scalarCallee]
    show (D.extern? m sg).bind _ = none
    rw [this]; rfl
  have typed : ∀ {m sg}, m = "GoogleSQL:$is_true" ∨ m = "GoogleSQL:$not" → typedOf ⟨m, sg, false⟩ = none := fun {m sg} hm => by
    unfold typedOf
    rcases hm with rfl | rfl
    all_goals
      cases sg.ret.type.bind (·.sql?) with
      | none => rfl
      | some t => cases (expand sg.args []).mapM (·.bind (·.sql?)) <;> rfl
  refine ⟨fun sg t v => ?_, fun sg t b => ?_⟩
  · show (meaning D w n).scalar _ _ _ _ _
    simp only [meaning, callee fun e he => (hD e he).1]
    refine ⟨.fn (.is true), ?_, ?_⟩
    · rw [calledFor, typed (.inl rfl)]; rfl
    · rfl
  · show (meaning D w n).scalar _ _ _ _ _
    simp only [meaning, callee fun e he => (hD e he).2]
    refine ⟨.fn .not, ?_, ?_⟩
    · rw [calledFor, typed (.inr rfl)]; rfl
    · rfl

/-! ## The expressions -/

section

variable {M : Meaning} {V : Values} {x : Ctx} {o r : Asn}

theorem reads_flag {n : String} {b : Bool} {e : Expr} (h : e.readsFlag n = true) (hV : V n = some (boolTy, some (.bool b))) :
    Expr.Ev (M.reading V) x o r e (.ok (some (.bool b))) := by
  unfold Expr.readsFlag at h
  split at h
  · rename_i f t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, rfl⟩ := h
    refine .call (Fn.variable_plain h1).1 .nil ?_
    simp only [Meaning.reading, h1]
    exact .inl ⟨trivial, _, hV, rfl⟩
  · cases h

theorem isBool_ev {b : Bool} {e : Expr} (h : e.isBool b = true) : Expr.Ev M x o r e (.ok (some (.bool b))) := by
  unfold Expr.isBool at h
  split at h
  · rename_i t c l f
    have : c = b := by simpa using h
    subst this
    exact .lit rfl
  · cases h

theorem under_ok {name : String} {a e : Expr} (h : e.under name = some a) : ∃ sg t, e = .call ⟨name, sg, false⟩ t [a] ∧ partOf a = none := by
  unfold Expr.under at h
  split at h
  · rename_i f t b
    split at h
    · rename_i hf
      cases h
      obtain ⟨m, sg, s⟩ := f
      obtain ⟨h1, h2, h3⟩ := hf
      dsimp only at h1 h2
      subst h1; subst h2
      exact ⟨sg, t, rfl, h3⟩
    · cases h
  · cases h

/-- A function of one value, of a name that a script does not define. -/
theorem under_ev {name : String} {a : Expr} {sg : Sig} {t : Ty} {v : Value} {res : Except Err Value} (hn : name ∉ lazyNames) (hp : partOf a = none)
    (hd : ∀ s, (⟨name, s, false⟩ : Fn).variable? = none ∧ definition V.defs ⟨name, s, false⟩ = none) (h : Expr.Ev (M.reading V) x o r a (.ok v))
    (hs : M.scalar ⟨name, sg, false⟩ [] t [v] res) : Expr.Ev (M.reading V) x o r (.call ⟨name, sg, false⟩ t [a]) res := by
  refine .call hn (vs := [v]) ?_ ?_
  · simp only [valueArgs, List.filter_cons, hp, Option.isNone_none, List.filter_nil, ite_true]; exact .cons h .nil
  · simp only [List.filterMap_cons, hp, List.filterMap_nil, Meaning.reading, (hd sg).1, (hd sg).2]; exact hs

theorem under_err {name : String} {a : Expr} {sg : Sig} {t : Ty} {e : Err} (hn : name ∉ lazyNames) (hp : partOf a = none)
    (h : Expr.Ev (M.reading V) x o r a (.error e)) : Expr.Ev (M.reading V) x o r (.call ⟨name, sg, false⟩ t [a]) (.error e) := by
  refine .callErr hn ?_
  simp only [valueArgs, List.filter_cons, hp, Option.isNone_none, List.filter_nil, ite_true]; exact .err List.mem_cons_self h

theorem truth_free (ds : List (String × FunDef)) (s : Sig) : ∀ {name}, name = "GoogleSQL:$is_true" ∨ name = "GoogleSQL:$not" →
    (⟨name, s, false⟩ : Fn).variable? = none ∧ definition ds ⟨name, s, false⟩ = none := by
  have key : ∀ {name}, name = "GoogleSQL:$is_true" ∨ name = "GoogleSQL:$not" →
      variablePrefix.toList.isPrefixOf name.toList = false ∧ calledPrefix.toList.isPrefixOf name.toList = false := by
    rintro _ (rfl | rfl) <;> decide +kernel
  intro name h
  have h1 : (⟨name, s, false⟩ : Fn).variable? = none := by simp [Fn.variable?, (key h).1]
  exact ⟨h1, by unfold definition; rw [ite_eq_right]; rintro ⟨-, -, h2⟩; rw [(key h).2] at h2; cases h2⟩

/-- `e IS TRUE`. -/
theorem isTrue_ev (hT : Truths M) {a e : Expr} {res : Except Err Value} (h : e.under "GoogleSQL:$is_true" = some a) (ha : Expr.Ev (M.reading V) x o r a res) :
    ∃ res', Expr.Ev (M.reading V) x o r e res' ∧ match tested res with
      | some b => res' = .ok (some (.bool b))
      | none => ∃ d, res' = .error d := by
  obtain ⟨sg, t, rfl, hp⟩ := under_ok h
  cases res with
  | error d => exact ⟨_, under_err (by decide) hp ha, d, rfl⟩
  | ok v =>
    refine ⟨_, under_ev (by decide) hp (fun s => truth_free V.defs s (.inl rfl)) ha (hT.isTrue sg t v), ?_⟩
    cases hb : v.isBoolish <;> simp [tested, hb]

theorem not_ev (hT : Truths M) {a e : Expr} {b : Bool} (h : e.under "GoogleSQL:$not" = some a) (ha : Expr.Ev (M.reading V) x o r a (.ok (some (.bool b)))) :
    Expr.Ev (M.reading V) x o r e (.ok (some (.bool !b))) := by
  obtain ⟨sg, t, rfl, hp⟩ := under_ok h
  exact under_ev (by decide) hp (fun s => truth_free V.defs s (.inr rfl)) ha (hT.not sg t b)

theorem not_err {a e : Expr} {d : Err} (h : e.under "GoogleSQL:$not" = some a) (ha : Expr.Ev (M.reading V) x o r a (.error d)) :
    Expr.Ev (M.reading V) x o r e (.error d) := by
  obtain ⟨sg, t, rfl, hp⟩ := under_ok h
  exact under_err (by decide) hp ha

end

/-! ## The statements -/

section

variable {M : Meaning} {τ : VarTypes} {E : String → Option Bool} {T : Tables} {st : State}

private theorem bool_sql {c : Col} (hc : c.type = boolTy) : c.type.sql?.isSome = true := by rw [hc]; rfl

private theorem one_ids {c : Col} (hc : c.type.sql?.isSome = true) : (⟨[c], false, []⟩ : Head).ids = [c.id] := by
  unfold Head.ids Head.cols kept
  rw [List.filter_eq_self.2 (by simpa using hc)]
  rfl

private theorem one_ok {x : Ctx} {c : Col} {e : Expr} {g : Head} {v : Value} (hc : c.type.sql?.isSome = true)
    (h : Expr.Ev M x .empty .empty e (.ok v)) :
    ∃ a : Asn, a c.id = some v ∧ Scan.Ev M x .empty (.project ⟨[c], false, []⟩ [(c, e)] (.singleRow g)) (.ok [a]) := by
  refine ⟨Asn.only [c.id] (Asn.empty.with (.of [c.id] [v])), by simp [Asn.only, Asn.with, Asn.of], ?_⟩
  refine .project .singleRow (.cons (.cons h .nil) .nil) ?_
  unfold Delivered
  rw [one_ids hc]
  exact .refl _

private theorem one_err {x : Ctx} {c : Col} {e : Expr} {g : Head} {d : Err} (h : Expr.Ev M x .empty .empty e (.error d)) :
    Scan.Ev M x .empty (.project ⟨[c], false, []⟩ [(c, e)] (.singleRow g)) (.error d) :=
  .projectErr .singleRow (.err List.mem_cons_self (.err List.mem_cons_self h))

/-- An ASSERT. -/
theorem assert_step {c : Command} {k : Col} {e : Expr} (h : (Original.other c).value? = some (k, e)) :
    (Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.ok (some (.bool true))) → Original.Step M τ E T st (.other c) (.ok st)) ∧
    ∀ res, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e res → res ≠ .ok (some (.bool true)) →
      ∃ d, Original.Step M τ E T st (.other c) (.error d) := by
  unfold Original.value? at h
  split at h
  · rename_i heq
    cases heq
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      cases h
      have stmt : ∀ {v}, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.ok v) →
          ∀ {nm g}, Stmt.Ev (M.reading (st.values τ)) (st.tables T) ⟨[(nm, k)], .project ⟨[k], false, []⟩ [(k, e)] (.singleRow g), false⟩ (.ok [[v]]) := by
        intro v hv nm g
        obtain ⟨a, h1, h2⟩ := one_ok (g := g) (bool_sql hc) hv
        exact .rows h2 (by simp [Asn.vals, h1]) (.refl _)
      refine ⟨fun hv => ?_, fun res hr hne => ?_⟩
      · exact .other (.run (c := .assert _) (by trivial) (.assert (stmt hv)))
      · cases res with
        | error d => exact ⟨d, .other (.fail (by trivial) (.assertErr (.err (one_err hr))))⟩
        | ok v => exact ⟨_, .other (.fail (by trivial) (.assertFails (stmt hr) fun e => hne (by rw [e])))⟩
    · cases h
  · rename_i heq; cases heq
  · cases h

/-- A variable that holds a condition. -/
theorem flag_step {a : Assign} {k : Col} {e : Expr} (h : (Original.set a).value? = some (k, e)) :
    (∀ b, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.ok (some (.bool b))) →
      ∃ n, a.tables = [n] ∧ Original.Step M τ E T st (.set a) (.ok ((n, some [[some (.bool b)]]) :: st))) ∧
    ∀ d, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.error d) → Original.Step M τ E T st (.set a) (.error d) := by
  unfold Original.value? at h
  split at h
  · rename_i heq; cases heq
  · rename_i n b c hd d e' g heq
    cases heq
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hc, hb⟩ := hc
      cases h
      refine ⟨fun v hv => ⟨n, rfl, ?_⟩, fun d hd => ?_⟩
      · obtain ⟨a, h1, h2⟩ := one_ok (g := g) (bool_sql hc) hv
        obtain ⟨a', h3, h4⟩ : ∃ a' : Asn, a' b.id = some (some (.bool v)) ∧ Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty
            (.project ⟨[b], false, []⟩ [(b, .col k false)] (.project ⟨[k], false, []⟩ [(k, e)] (.singleRow g))) (.ok [a']) := by
          refine ⟨Asn.only [b.id] (a.with (.of [b.id] [some (.bool v)])), by simp [Asn.only, Asn.with, Asn.of], ?_⟩
          refine .project h2 (.cons (.cons (.col h1) .nil) .nil) ?_
          unfold Delivered
          rw [one_ids (bool_sql hb)]
          exact .refl _
        refine .set (vs := [some (.bool v)]) (ws := [some (.bool v)]) (.rows h4 (by simp [Assign.query, Asn.vals, h3]) (.refl _)) (restAll_same _ _) ?_
        simp [hb, heldAs, boolTy, Assign.held, Stmt.types, heldCol, heldIn]
        rfl
      · exact .setErr (.err (.input List.mem_cons_self (one_err hd)))
    · cases h
  · cases h

/-- 意味: 文 `o` を実行した結果として、`out` が許されること。`out` の「なし」は失敗、`some none` は、何も変えない成功、`some (some b)` は、変数 1 つに `b` だけを入れる成功。 -/
def Original.Does (M : Meaning) (τ : VarTypes) (E : String → Option Bool) (T : Tables) (st : State) (o : Original) : Option (Option Bool) → Prop
  | none => ∃ d, Original.Step M τ E T st o (.error d)
  | some none => Original.Step M τ E T st o (.ok st)
  | some (some b) => ∃ a n, o = .set a ∧ a.tables = [n] ∧ Original.Step M τ E T st o (.ok ((n, some [[some (.bool b)]]) :: st))

/-- 意味: 状態 `st` で、条件の式が `c`、条件を持つ変数の値が `f` のとき、役目 `a` の文が、結果 `out` を許さなければならないこと（`Aim.Needs`）。 -/
def Aim.Wants (M : Meaning) (τ : VarTypes) (T : Tables) (st : State) (f : String → Bool) (a : Aim) (c : Expr) (out : Option (Option Bool)) : Prop :=
  a.Needs f (Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty c) out

/-- **What a condition of the script permits, the statement written for it permits.**

題名: 条件と RAISE のために書いた文は、読んだ形が役目のとおりなら、役目が求める結果をどれも許す

変数:
* `M` — 関数の意味
* `τ` — 見える変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `a` — 役目
* `o` — 読んだ文
* `c` — その中の条件の式
* `f` — 変数の値
* `out` — 役目が求める結果 -/
theorem Aim.permits (hT : Truths M) {a : Aim} {o : Original} {c : Expr} (h : o.aimed a = some c) {f : String → Bool}
    (hf : ∀ n ∈ a.names, st.values τ n = some (boolTy, some (.bool (f n)))) {out : Option (Option Bool)}
    (hn : a.Wants M τ T st f c out) : o.Does M τ E T st out := by
  have ask : ∀ {o : Original} {e : Expr}, (∃ k, o.value? = some (k, e)) → (∃ x, o = .other x) →
      (Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.ok (some (.bool true))) → o.Does M τ E T st (some none)) ∧
      ∀ res, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e res → res ≠ .ok (some (.bool true)) → o.Does M τ E T st none := by
    rintro _ e ⟨k, hk⟩ ⟨x, rfl⟩; exact assert_step hk
  have set : ∀ {o : Original} {e : Expr}, (∃ k, o.value? = some (k, e)) → (∃ x, o = .set x) →
      (∀ b, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.ok (some (.bool b))) → o.Does M τ E T st (some (some b))) ∧
      ∀ d, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty e (.error d) → o.Does M τ E T st none := by
    rintro _ e ⟨k, hk⟩ ⟨x, rfl⟩
    refine ⟨fun b hb => ?_, fun d hd => ⟨d, (flag_step hk).2 d hd⟩⟩
    obtain ⟨n, h1, h2⟩ := (flag_step hk).1 b hb
    exact ⟨x, n, rfl, h1, h2⟩
  unfold Aim.Wants at hn
  unfold Original.aimed at h
  split at h
  · -- ASSERT of a condition
    rename_i want y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := ask ⟨k, h1⟩ ⟨y, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hn
    cases want with
    | true =>
      obtain ⟨res, h3, h4⟩ := isTrue_ev hT h2 hr
      cases ht : tested r with
      | none => rw [ht] at h4; obtain ⟨d, rfl⟩ := h4; exact key.2 _ h3 nofun
      | some b =>
        rw [ht] at h4; subst h4
        cases b with
        | true => exact key.1 h3
        | false => exact key.2 _ h3 (by simp)
    | false =>
      obtain ⟨b, h5, h2⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨res, h3, h4⟩ := isTrue_ev hT h2 hr
      cases ht : tested r with
      | none => rw [ht] at h4; obtain ⟨d, rfl⟩ := h4; exact key.2 _ (not_err h5 h3) nofun
      | some b =>
        rw [ht] at h4; subst h4
        cases b with
        | true => exact key.2 _ (not_ev hT h5 h3) (by simp)
        | false => exact key.1 (not_ev hT h5 h3)
  · -- ASSERT FALSE
    rename_i y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases hn
    simp only [Aim.part] at h2
    split at h2
    · rename_i h3; exact (ask ⟨k, h1⟩ ⟨y, rfl⟩).2 _ (isBool_ev h3) (by simp)
    · cases h2
  · -- the variable of a condition
    rename_i y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := set ⟨k, h1⟩ ⟨y, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hn
    obtain ⟨res, h3, h4⟩ := isTrue_ev hT h2 hr
    cases ht : tested r with
    | none => rw [ht] at h4; obtain ⟨d, rfl⟩ := h4; exact key.2 _ h3
    | some b => rw [ht] at h4; subst h4; exact key.1 _ h3
  · -- the variable of the other side
    rename_i yes y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases hn
    simp only [Aim.part] at h2
    split at h2
    · rename_i h3
      obtain ⟨b, h4, h5⟩ := (Option.any_eq_true ..).1 h3
      exact (set ⟨k, h1⟩ ⟨y, rfl⟩).1 _ (not_ev hT h4 (reads_flag h5 (hf yes (by simp [Aim.names]))))
    · cases h2
  · cases h

end

end Flowtract.GoogleSql.Tree
