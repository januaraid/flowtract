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

/-- 意味: フラグの値 `f` の下で、`gate` の付いた文を実行すること。 -/
def openFlag (f : String → Bool) : Option String → Bool
  | none => true
  | some n => f n

/-- **What the statement has to do**, as `Control.Op.Ends` says it. `C`: the outcomes of the condition.

意味: 条件か RAISE のための役目 `a` の文の結果として許さなければならないもの。値を入れる文（`value`）については、`guarded_open` と `guarded_shut` が述べる。`f` は、変数に入っている条件の値、`C` は、条件の式の結果。結果の「なし」は失敗、`some none` は、何も変えない成功、
`some (some b)` は、変数に `b` を入れる成功。 -/
def Aim.Needs (f : String → Bool) (C : Except Err Value → Prop) : Aim → Option (Option Bool) → Prop
  | .ask g want, o => if openFlag f g then ∃ r, C r ∧ o = if tested r = some want then some none else none else o = some none
  | .raise g, o => if openFlag f g then o = none else o = some none
  | .flag g, o => if openFlag f g then ∃ r, C r ∧ o = (tested r).map some else o = some (some false)
  | .otherwise g yes, o => o = some (some (openFlag f g && !f yes))
  | .value .., _ => False

/-- 意味: 役目の中の変数。 -/
def Aim.names : Aim → List String
  | .ask g _ | .raise g | .flag g => g.toList
  | .otherwise g yes => yes :: g.toList
  | .value g own => g :: own.toList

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
    exact ⟨trivial, _, hV, rfl⟩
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

theorem when_open {b : Bool} {g : Option String} {a e : Expr} {f : String → Bool} {res : Except Err Value} (h : e.whenFlag b g = some a)
    (hV : ∀ n ∈ g.toList, V n = some (boolTy, some (.bool (f n)))) (ho : openFlag f g = true) (ha : Expr.Ev (M.reading V) x o r a res) :
    Expr.Ev (M.reading V) x o r e res := by
  unfold Expr.whenFlag at h
  split at h
  · cases h; exact ha
  · split at h
    · rename_i hf
      cases h
      have := reads_flag (M := M) (x := x) (o := o) (r := r) hf.2.1 (hV _ (by simp))
      rw [show f _ = true from ho] at this
      exact .ifTrue hf.1 this ha
    · cases h
  · cases h

theorem when_closed {b : Bool} {g : Option String} {a e : Expr} {f : String → Bool} (h : e.whenFlag b g = some a)
    (hV : ∀ n ∈ g.toList, V n = some (boolTy, some (.bool (f n)))) (ho : openFlag f g = false) : Expr.Ev (M.reading V) x o r e (.ok (some (.bool b))) := by
  unfold Expr.whenFlag at h
  split at h
  · cases ho
  · split at h
    · rename_i hf
      have := reads_flag (M := M) (x := x) (o := o) (r := r) hf.2.1 (hV _ (by simp))
      rw [show f _ = false from ho] at this
      exact .ifElse hf.1 this (by simp) (isBool_ev hf.2.2)
    · cases h
  · cases h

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
        refine .set (vs := [some (.bool v)]) (ws := [some (.bool v)]) (.rows h4 (by simp [Assign.query, Asn.vals, h3]) (.refl _)) ?_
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
* `f` — 条件を持つ変数の値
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
    rename_i g want y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := ask ⟨k, h1⟩ ⟨y, rfl⟩
    have hg : ∀ n ∈ g.toList, st.values τ n = some (boolTy, some (.bool (f n))) := hf
    unfold Aim.Needs at hn
    cases ho : openFlag f g with
    | false =>
      simp only [ho, Bool.false_eq_true, ite_false] at hn
      subst hn
      refine key.1 ?_
      cases want
      · obtain ⟨_, h3, _⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨_, h3, _⟩ := Option.bind_eq_some_iff.1 h3
        exact when_closed h3 hg ho
      · obtain ⟨_, h3, _⟩ := Option.bind_eq_some_iff.1 h2
        exact when_closed h3 hg ho
    | true =>
      simp only [ho, ite_true] at hn
      obtain ⟨r, hr, rfl⟩ := hn
      cases want
      · obtain ⟨b, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨b', h3, h5⟩ := Option.bind_eq_some_iff.1 h3
        obtain ⟨res, h6, h7⟩ := isTrue_ev hT h4 hr
        cases ht : tested r with
        | none =>
          simp only [ht] at h7
          obtain ⟨d, rfl⟩ := h7
          simpa using key.2 _ (when_open h3 hg ho (not_err h5 h6)) nofun
        | some v =>
          simp only [ht] at h7
          subst h7
          have := when_open h3 hg ho (not_ev hT h5 h6)
          cases v
          · simpa using key.1 this
          · simpa using key.2 _ this (by simp)
      · obtain ⟨b, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨res, h6, h7⟩ := isTrue_ev hT h4 hr
        cases ht : tested r with
        | none =>
          simp only [ht] at h7
          obtain ⟨d, rfl⟩ := h7
          simpa using key.2 _ (when_open h3 hg ho h6) nofun
        | some v =>
          simp only [ht] at h7
          subst h7
          have := when_open h3 hg ho h6
          cases v
          · simpa using key.2 _ this (by simp)
          · simpa using key.1 this
  · -- RAISE
    rename_i g y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := ask ⟨k, h1⟩ ⟨y, rfl⟩
    unfold Aim.Needs at hn
    cases g with
    | none =>
      simp only [openFlag, ite_true] at hn
      subst hn
      simp only [Aim.part] at h2
      split at h2
      · rename_i h3; exact key.2 _ (isBool_ev h3) (by simp)
      · cases h2
    | some g =>
      simp only [Aim.part] at h2
      split at h2
      · rename_i h3
        obtain ⟨b, h4, h5⟩ : ∃ b, e.under "GoogleSQL:$not" = some b ∧ b.readsFlag g = true := by
          cases hb : e.under "GoogleSQL:$not" with
          | none => rw [hb] at h3; cases h3
          | some b => rw [hb] at h3; exact ⟨b, rfl, h3⟩
        have := not_ev (M := M) (V := st.values τ) (x := .mk (st.tables T) []) (o := .empty) (r := .empty) hT h4 (reads_flag h5 (hf g (by simp [Aim.names])))
        simp only [openFlag] at hn
        cases ho : f g with
        | false => simp only [ho, Bool.false_eq_true, ite_false] at hn; rw [ho] at this; subst hn; exact key.1 this
        | true => simp only [ho, ite_true] at hn; rw [ho] at this; subst hn; exact key.2 _ this (by simp)
      · cases h2
  · -- the variable of a condition
    rename_i g y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := set ⟨k, h1⟩ ⟨y, rfl⟩
    obtain ⟨b, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    unfold Aim.Needs at hn
    cases ho : openFlag f g with
    | false =>
      simp only [ho, Bool.false_eq_true, ite_false] at hn
      subst hn
      obtain ⟨res, h6, h7⟩ := isTrue_ev hT h3 (when_closed h4 hf ho)
      have h7 : res = .ok (some (.bool false)) := h7
      subst h7
      exact key.1 _ h6
    | true =>
      simp only [ho, ite_true] at hn
      obtain ⟨r, hr, rfl⟩ := hn
      obtain ⟨res, h6, h7⟩ := isTrue_ev hT h3 (when_open h4 hf ho hr)
      cases ht : tested r with
      | none => simp only [ht] at h7; obtain ⟨d, rfl⟩ := h7; exact key.2 d h6
      | some v => simp only [ht] at h7; subst h7; exact key.1 v h6
  · -- the variable of the other branch
    rename_i g yes y
    obtain ⟨⟨k, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have key := set ⟨k, h1⟩ ⟨y, rfl⟩
    simp only [Aim.Needs] at hn
    subst hn
    simp only [Aim.part] at h2
    split at h2
    · rename_i h3
      cases hb : (e.whenFlag false g).bind (·.under "GoogleSQL:$not") with
      | none => rw [hb] at h3; cases h3
      | some b =>
        rw [hb] at h3
        obtain ⟨b', h4, h5⟩ := Option.bind_eq_some_iff.1 hb
        have hg : ∀ n ∈ g.toList, st.values τ n = some (boolTy, some (.bool (f n))) := fun n hn => hf n (List.mem_cons_of_mem _ hn)
        have := not_ev (M := M) (V := st.values τ) (x := .mk (st.tables T) []) (o := .empty) (r := .empty) hT h5 (reads_flag h3 (hf yes List.mem_cons_self))
        cases ho : openFlag f g with
        | false => exact key.1 _ (when_closed h4 hg ho)
        | true => exact key.1 _ (when_open h4 hg ho this)
    · cases h2
  · cases h

end

/-! ## A value under a condition -/

section

variable {M : Meaning} {V : Values} {x : Ctx} {o : Asn}

theorem value_open {g : String} {shut : Expr → Bool} {e a : Expr} {r : Asn} {res : Except Err Value} (h : e.valueWhen g shut = some a)
    (hV : V g = some (boolTy, some (.bool true))) (ha : Expr.Ev (M.reading V) x o r a res) : Expr.Ev (M.reading V) x o r e res := by
  unfold Expr.valueWhen at h
  split at h
  · split at h
    · rename_i hf; cases h; exact .ifTrue hf.1 (reads_flag hf.2.1 hV) ha
    · cases h
  · cases h

theorem value_shut {g : String} {shut : Expr → Bool} {e a : Expr} {r : Asn} (h : e.valueWhen g shut = some a)
    (hV : V g = some (boolTy, some (.bool false))) : ∃ d, shut d = true ∧ ∀ res, Expr.Ev (M.reading V) x o r d res → Expr.Ev (M.reading V) x o r e res := by
  unfold Expr.valueWhen at h
  split at h
  · split at h
    · rename_i hf; exact ⟨_, hf.2.2, fun res hd => .ifElse hf.1 (reads_flag hf.2.1 hV) (by simp) hd⟩
    · cases h
  · cases h

private theorem exprs_open {g : String} {shut : Expr → Bool} (hV : V g = some (boolTy, some (.bool true))) {r : Asn} : ∀ {cs ds : List (Col × Expr)},
    (cs.mapM fun (c : Col × Expr) => (c.2.valueWhen g shut).map ((c.1, ·))) = some ds → ds.map (·.1) = cs.map (·.1) ∧
      ∀ res, Exprs.Ev (M.reading V) x o r (ds.map (·.2)) res → Exprs.Ev (M.reading V) x o r (cs.map (·.2)) res
  | [], ds, h => by cases h; exact ⟨rfl, fun _ h => h⟩
  | c :: cs, ds, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨a, h1, rfl⟩, ds', h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := exprs_open hV h2
    refine ⟨by simp [h3], fun res hr => ?_⟩
    cases hr with
    | cons h5 h6 => exact .cons (value_open h1 hV h5) (h4 _ h6)
    | err hm he =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .err List.mem_cons_self (value_open h1 hV he)
      · have h5 := h4 _ (.err hm he)
        generalize hk : cs.map (·.2) = k at h5
        cases h5 with
        | err hm' he' => subst hk; exact .err (List.mem_cons_of_mem _ hm') he'

/-- Every outcome without the condition is one with it, if the condition holds. -/
theorem scan_open {g : String} {shut : Expr → Bool} (hV : V g = some (boolTy, some (.bool true))) : ∀ {s s' : Scan}, s.valuesWhen g shut = some s' →
    ∀ res, Scan.Ev (M.reading V) x o s' res → Scan.Ev (M.reading V) x o s res
  | .project h cs i, s', hs, res, he => by
    simp only [Scan.valuesWhen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨ds, h1, i', h2, rfl⟩ := hs
    have key := fun r => exprs_open (M := M) (x := x) (o := o) (r := r) hV h1
    have hc : ds.map (·.1.id) = cs.map (·.1.id) := by
      have := congrArg (List.map (·.id)) (key .empty).1
      rw [List.map_map, List.map_map] at this
      exact this
    have rows : ∀ {l k}, Computed.Ev (M.reading V) x o ds l k → Computed.Ev (M.reading V) x o cs l k := by
      intro l
      induction l with
      | nil => intro k hk; cases hk with
        | nil => exact .nil
        | err hm _ => cases hm
      | cons r l ih => intro k hk; cases hk with
        | cons h3 h4 => rw [hc]; exact .cons ((key r).2 _ h3) (ih h4)
        | err hm h3 => exact .err hm ((key _).2 _ h3)
    cases he with
    | project h3 h4 h5 => exact .project (scan_open hV h2 _ h3) (rows h4) h5
    | projectErr h3 h4 => exact .projectErr (scan_open hV h2 _ h3) (rows h4)
    | input hm h3 => cases List.mem_singleton.1 hm; exact .input List.mem_cons_self (scan_open hV h2 _ h3)
  | .singleRow h, s', hs, res, he => by cases hs; exact he

end

section

variable {M : Meaning} {τ : VarTypes} {E : String → Option Bool} {T : Tables} {st : State}

/-- 題名: 条件の変数が真のとき、条件を付けて書いた代入は、条件の無い代入の結果をどれも許す

変数:
* `M` — 関数の意味
* `τ` — 見える変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `g` — 条件の変数
* `own` — 前の値を保つ変数と、その型
* `w` — 条件を付けた文
* `w'` — 条件の無い文
* `res` — 結果 -/
theorem guarded_open {g : String} {own : Option (String × Ty)} {w w' : Original} (h : w.unguarded g own = some w') (hg : st.values τ g = some (boolTy, some (.bool true)))
    {res : Except Err State} (hs : Original.Step M τ E T st w' res) : Original.Step M τ E T st w res := by
  -- the same assignment, with a scan that permits more
  have key : ∀ {a : Assign} {s : Scan}, (∀ r, Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty s r → Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty a.scan r) →
      Original.Step M τ E T st (.set { a with scan := s }) res → Original.Step M τ E T st (.set a) res := by
    intro a s hk hs
    have stmt : ∀ r, Stmt.Ev (M.reading (st.values τ)) (st.tables T) (Assign.query { a with scan := s }) r → Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query r := by
      intro r hr
      have scan : ∀ r, Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty (Assign.query { a with scan := s }).scan r →
          Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty a.query.scan r := by
        intro r hr
        cases hr with
        | project h3 h4 h5 => exact .project (hk _ h3) h4 h5
        | projectErr h3 h4 => exact .projectErr (hk _ h3) h4
        | input hm h3 => cases List.mem_singleton.1 hm; exact .input List.mem_cons_self (hk _ h3)
      cases hr with
      | rows h1 h2 h3 => exact .rows (scan _ h1) h2 h3
      | err h1 => exact .err (scan _ h1)
    cases hs with
    | set h1 h2 => exact .set (stmt _ h1) h2
    | unfit h1 h2 => exact .unfit (stmt _ h1) h2
    | setErr h1 => exact .setErr (stmt _ h1)
  unfold Original.unguarded at h
  split at h
  · rename_i a
    split at h
    · rename_i n t
      split at h
      · split at h
        · obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          rename_i m b c hd d e k _
          have h2 : (Scan.project hd [(d, e)] (.singleRow k)).valuesWhen g (fun x => x.readsOwn n && decide (x.type = t)) = some (.project hd [(d, v)] (.singleRow k)) := by
            simp only [Scan.valuesWhen, List.mapM_cons, List.mapM_nil, h1]; rfl
          exact key (a := ⟨[m], [b], [.col c false], _⟩) (scan_open hg h2) hs
        · cases h
      · cases h
    · obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact key (scan_open hg h1) hs
  · cases h

/-- 意味: 型 `t` の変数の値 `v` を、変数のテーブルに書き込んでも、変わらないこと。変数が持つ値は、前に書き込んだもので、書き込んだ値はもう一度書き込んでも変わらない
（`Core.Row.write_again`）。 -/
def SettledValue (t : Ty) (v : Value) : Prop := ∀ u, (heldIn t).sql? = some u → Core.Row.write [heldAs t v] [u] = some [heldAs t v]

/-- 題名: 条件の変数が偽のとき、条件を付けて書いた SET は、変数の前の値をそのまま入れて成功することを許す

変数:
* `M` — 関数の意味
* `τ` — 見える変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `g` — 条件の変数
* `n` — 値を入れる変数
* `w` — 条件を付けた文
* `w'` — 条件の無い文
* `t` — 変数の型
* `v` — 変数の前の値 -/
theorem guarded_shut {g n : String} {t : Ty} {w w' : Original} (h : w.unguarded g (some (n, t)) = some w') (hg : st.values τ g = some (boolTy, some (.bool false)))
    {v : Value} (hv : st.values τ n = some (t, v)) (ht : t.sql?.isSome = true) (hs : SettledValue t v) :
    Original.Step M τ E T st w (.ok ((n, some [[heldAs t v]]) :: st)) := by
  unfold Original.unguarded at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rename_i m b c hd d e k hc
        obtain ⟨rfl, rfl, rfl, hb, hct⟩ := hc
        obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨own, h2, h3⟩ := value_shut (M := M) (x := .mk (st.tables T) []) (o := .empty) (r := .empty) h1 hg
        have hv' : Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty .empty own (.ok v) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨h2, h4⟩ := h2
          unfold Expr.readsOwn at h2
          split at h2
          · rename_i f t'
            simp only [decide_eq_true_eq] at h2
            have h4 : t' = t := h4
            subst h4
            refine .call (Fn.variable_plain h2).1 .nil ?_
            simp only [Meaning.reading, h2]
            exact ⟨trivial, _, hv, rfl⟩
          · cases h2
        obtain ⟨a1, h5, h6⟩ := one_ok (g := k) (by rw [hct]; exact ht) (h3 _ hv')
        obtain ⟨a2, h7, h8⟩ : ∃ a' : Asn, a' b.id = some v ∧ Scan.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty
            (.project ⟨[b], false, []⟩ [(b, .col d false)] (.project ⟨[d], false, []⟩ [(d, e)] (.singleRow k))) (.ok [a']) := by
          refine ⟨Asn.only [b.id] (a1.with (.of [b.id] [v])), by simp [Asn.only, Asn.with, Asn.of], ?_⟩
          refine .project h6 (.cons (.cons (.col h5) .nil) .nil) ?_
          unfold Delivered
          rw [one_ids (by rw [hb]; exact ht)]
          exact .refl _
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql ht)
        refine .set (vs := [v]) (ws := [heldAs t v]) (.rows h8 (by simp [Assign.query, Asn.vals, h7]) (.refl _)) ?_
        simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, hb, Assign.held, Stmt.types, heldCol, List.filterMap_cons, hu, List.filterMap_nil]
        exact hs u hu
      · cases h
    · cases h
  · cases h

end

end Flowtract.GoogleSql.Tree
