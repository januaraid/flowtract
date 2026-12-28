import Flowtract.GoogleSql.Tree.Script.Keyed
import Flowtract.GoogleSql.Tree.Script.ActsNode
import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Core.Merge.Forms

/-!
# Flowtract.GoogleSql.Tree.Script.KeysAsked — what a passed check of a declared key says of the rows

`Scope.keyCheck` writes the ASSERT that is placed after a statement (`noneBreaks`, over `keyBreaks`, `refBreaks` or `anyRow`). Here is what it says in the meaning of the statements
themselves (`Command.Ev`), in which the theorems about whole scripts are stated: where it ends without an error, the rows the table has at that moment satisfy the key.

意味: 文の後に置くキーの確認が通るなら、そのときのテーブルの行がキーを守ること。
-/

namespace Flowtract.GoogleSql.Tree

open Core Build

/-! ## What the rows have to satisfy -/

/-- 意味: テーブルの行の並び `rows` の、番号が `ks` の列が、主キーであること。どの行でも値があって NULL でなく、どの列も SQL の `=` で等しい 2 行が無い。 -/
def KeyStands (ks : List Nat) (rows : List Stored) : Prop :=
  (∀ r ∈ rows, ∀ k ∈ ks, ∃ d, r k = some (some d)) ∧ rows.Pairwise fun a b => ¬ ∀ k ∈ ks, KeyEqual (a k) (b k)

/-- 意味: 行の並び `rows` の、番号が `ks` の列が、行の並び `prows` の、番号が `ps` の列を指す外部キーであること。`ks` のどれも NULL でない行には、組の値がどれも SQL の `=` で等しい行が `prows` にある。 -/
def RefStands (ks ps : List Nat) (rows prows : List Stored) : Prop :=
  ∀ r ∈ rows, (∃ k ∈ ks, r k = some none) ∨ ∃ p ∈ prows, ∀ k ∈ ks.zip ps, KeyEqual (r k.1) (p k.2)

/-! ## The functions of the check -/

/-- 意味: 確認の文が使う `=`、NOT、IS NULL が、GoogleSQL の意味だけを持つこと。 -/
structure CheckMeant (M : Meaning) : Prop where
  equal : ∀ sg t a b res, M.scalar ⟨"GoogleSQL:$equal", sg, false⟩ [] t [a, b] res → res = Core.equal [a, b]
  not : ∀ sg t b res, M.scalar ⟨"GoogleSQL:$not", sg, false⟩ [] t [some (.bool b)] res → res = .ok (some (.bool !b))
  isNull : ∀ sg t a res, M.scalar ⟨"GoogleSQL:$is_null", sg, false⟩ [] t [a] res → res = .ok (some (.bool a.isNone))
  form : ∀ n ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg ps rs res, ¬ M.form ⟨n, sg, false⟩ ps rs res

/-- 題名: 契約の相手に同じ名前が無ければ、変換が使う関数の意味で、確認の文の `=`、NOT、IS NULL は GoogleSQL のものである

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem check_meant {D : Decls} {w : Core.World} {n : String}
    (hD : ∀ e ∈ D.externs, e.name ∉ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"]) : CheckMeant (meaning D w n) := by
  have callee : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg, scalarCallee D ⟨m, sg, false⟩ = none := fun m hm sg => by
    have : D.extern? m sg = none := by
      rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
      intro e he h
      exact hD e he ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1 ▸ hm)
    rw [scalarCallee]
    show (D.extern? m sg).bind _ = none
    rw [this]; rfl
  have typed : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg, typedOf ⟨m, sg, false⟩ = none := fun m hm sg => by
    unfold typedOf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals
      cases sg.ret.type.bind (·.sql?) with
      | none => rfl
      | some t => cases (expand sg.args []).mapM (·.bind (·.sql?)) <;> rfl
  have value : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg t vs res op, (meaning D w n).scalar ⟨m, sg, false⟩ [] t vs res →
      freshOf m = none → calledFor ⟨m, sg, false⟩ [] t.sql? vs.length = some op → res = op.value w.env vs := by
    intro m hm sg t vs res op h hf ho
    simp only [meaning, callee m hm] at h
    rw [hf] at h
    obtain ⟨op', h1, h2⟩ := h
    rw [ho] at h1; cases h1; exact h2
  refine ⟨fun sg t a b res h => ?_, fun sg t b res h => ?_, fun sg t a res h => ?_, ?_⟩
  · refine (value _ (by simp) _ _ _ _ (.fn .eq) h rfl (by rw [calledFor, typed _ (by simp)]; rfl)).trans (congrFun (Core.Fn.eq_app w.env) [a, b])
  · exact value _ (by simp) _ _ _ _ (.fn .not) h rfl (by rw [calledFor, typed _ (by simp)]; rfl)
  · refine (value _ (by simp) _ _ _ _ (.fn .isNull) h rfl (by rw [calledFor, typed _ (by simp)]; rfl)).trans ?_
    cases a <;> rfl
  · rintro m hm sg ps rs res ⟨-, -, -, op, ho, he⟩
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
    have hp : ps ∈ partsOf m := mem_partsOf.2 (by rw [show opOf m ps = some o from h1]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [show partsOf "GoogleSQL:$equal" = [[]] by decide +kernel, List.mem_singleton] at hp
      subst hp; cases h1; cases h2; exact he
    · rw [show partsOf "GoogleSQL:$not" = [[]] by decide +kernel, List.mem_singleton] at hp
      subst hp; cases h1; cases h2; exact he
    · rw [show partsOf "GoogleSQL:$is_null" = [[]] by decide +kernel, List.mem_singleton] at hp
      subst hp; cases h1; cases h2; exact he

/-! ## The expressions of the check -/

namespace Asked

variable {M : Meaning} {x : Ctx} {o r : Asn}

/-- 意味: 式 `e` の結果が、`v` のほかに無いこと。 -/
def Only (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (v : Except Err Value) : Prop := ∀ res, Expr.Ev M x o r e res → res = v

theorem only_at {c : Col} {v : Value} (h : r c.id = some v) : Only M x o r (Build.at_ c) (.ok v) := fun _ hv => (is_at h _).1 hv
theorem only_out {c : Col} {v : Value} (h : o c.id = some v) : Only M x o r (out c) (.ok v) := fun _ hv => (is_out h _).1 hv

/-- An ordinary function of a check, on arguments whose values are known. -/
theorem call_inv {m : String} (hm : m ∉ lazyNames) (hform : ∀ sg ps rs res, ¬ M.form ⟨m, sg, false⟩ ps rs res) {t : Ty} {as : List Expr}
    (hp : ∀ a ∈ as, partOf a = none) {res} (h : Expr.Ev M x o r (.call (fn m) t as) res) :
    (∃ vs, Exprs.Ev M x o r as (.ok vs) ∧ M.scalar (fn m) [] t vs res) ∨ ∃ e, Exprs.Ev M x o r as (.error e) ∧ res = .error e := by
  have hv : valueArgs as = as := List.filter_eq_self.2 fun a ha => by rw [hp a ha]; rfl
  have hq : as.filterMap partOf = [] := List.filterMap_eq_nil_iff.2 hp
  have hm' : (fn m).name ∉ lazyNames := hm
  generalize he : Expr.call (fn m) t as = e at h
  cases h with
  | call _ h1 h2 => cases he; rw [hv] at h1; rw [hq] at h2; exact .inl ⟨_, h1, h2⟩
  | callErr _ h1 => cases he; rw [hv] at h1; exact .inr ⟨_, h1, rfl⟩
  | callForm _ _ h1 => cases he; exact absurd h1 (hform _ _ _ _)
  | conn h1 => cases he; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (by rw [show m = _ from h1]; decide) hm
  | connBad h1 => cases he; rcases h1 with h1 | h1 <;> exact absurd (by rw [show m = _ from h1]; decide) hm
  | first h1 => cases he; rcases h1 with h1 | h1 <;> exact absurd (by rw [show m = _ from h1]; decide) hm
  | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 =>
    cases he; exact absurd (by rw [show m = _ from h1]; decide) hm
  | early h1 => cases he; exact absurd h1 hm'
  | _ => cases he

theorem only_exprs {as : List Expr} {vs : List Value} (h : Each (fun a v => Only M x o r a (.ok v)) as vs) {res} (hr : Exprs.Ev M x o r as res) : res = .ok vs := by
  induction as generalizing vs res with
  | nil => cases vs with
    | nil => cases hr with
      | nil => rfl
      | err h1 => cases h1
    | cons => exact h.elim
  | cons a as ih => cases vs with
    | nil => exact h.elim
    | cons v vs => cases hr with
      | cons h1 h2 => cases h.1 _ h1; cases ih h.2 h2; rfl
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · cases h.1 _ h2
        · cases ih h.2 (.err h1 h2)

theorem only_equal (hM : CheckMeant M) {t : Ty} {a b : Expr} {v u : Value} (hp : partOf a = none) (hq : partOf b = none) (ha : Only M x o r a (.ok v))
    (hb : Only M x o r b (.ok u)) : Only M x o r (.call (fn "GoogleSQL:$equal") t [a, b]) (Core.equal [v, u]) := fun res h => by
  rcases call_inv (by decide) (hM.form _ (by simp)) (by simp [hp, hq]) h with ⟨vs, h1, h2⟩ | ⟨e, h1, rfl⟩
  · cases only_exprs (as := [a, b]) (vs := [v, u]) ⟨ha, hb, trivial⟩ h1; exact hM.equal _ _ _ _ _ h2
  · cases only_exprs (as := [a, b]) (vs := [v, u]) ⟨ha, hb, trivial⟩ h1

theorem only_isNull (hM : CheckMeant M) {t : Ty} {a : Expr} {v : Value} (hp : partOf a = none) (ha : Only M x o r a (.ok v)) :
    Only M x o r (.call (fn "GoogleSQL:$is_null") t [a]) (.ok (some (.bool v.isNone))) := fun res h => by
  rcases call_inv (by decide) (hM.form _ (by simp)) (by simp [hp]) h with ⟨vs, h1, h2⟩ | ⟨e, h1, rfl⟩
  · cases only_exprs (as := [a]) (vs := [v]) ⟨ha, trivial⟩ h1; exact hM.isNull _ _ _ _ h2
  · cases only_exprs (as := [a]) (vs := [v]) ⟨ha, trivial⟩ h1

/-- 意味: 式 `e` の値が、いつも TRUE か FALSE であること（エラーのときを除く）。 -/
def Sure (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) : Prop := ∀ v, Expr.Ev M x o r e (.ok v) → ∃ b, v = some (.bool b)

theorem not_ok (hM : CheckMeant M) {t : Ty} {a : Expr} (hp : partOf a = none) (ha : Sure M x o r a) {v : Value}
    (h : Expr.Ev M x o r (.call (fn "GoogleSQL:$not") t [a]) (.ok v)) : ∃ b, Expr.Ev M x o r a (.ok (some (.bool b))) ∧ v = some (.bool !b) := by
  rcases call_inv (by decide) (hM.form _ (by simp)) (by simp [hp]) h with ⟨vs, h1, h2⟩ | ⟨e, _, h⟩
  · cases h1 with
    | cons h1 h3 => cases h3 with
      | nil => obtain ⟨b, rfl⟩ := ha _ h1; exact ⟨b, h1, Except.ok.inj (hM.not _ _ _ _ h2)⟩
  · cases h

/-- What EXISTS says. -/
theorem exists_ok {t : Ty} {ps : List (Col × Bool)} {s : Scan} {v : Value} (h : Expr.Ev M x o r (.subquery t "EXISTS" ps none s) (.ok v)) :
    ∃ l p, Params o r ps p ∧ Scan.Ev M x p s (.ok l) ∧ v = some (.bool !l.isEmpty) := by
  generalize hk : "EXISTS" = k at h
  cases h with
  | «exists» h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
  | scalarNone | scalarOne | array => exact absurd hk (by decide)

theorem exists_sure {t : Ty} {ps : List (Col × Bool)} {s : Scan} : Sure M x o r (.subquery t "EXISTS" ps none s) := fun _ h => by
  obtain ⟨_, _, _, _, rfl⟩ := exists_ok h; exact ⟨_, rfl⟩

theorem conn_ok {abs : Bool} {m : String} (hm : m = if abs then "GoogleSQL:$or" else "GoogleSQL:$and") {t : Ty} {es : List Expr} {v : Value}
    (h : Expr.Ev M x o r (.call (fn m) t es) (.ok v)) : ∃ rs, Each (fun a v => Expr.Ev M x o r a v) es rs ∧ Core.OutN abs rs (.ok v) := by
  have hl : (fn m).name ∈ lazyNames := by subst hm; cases abs <;> decide
  generalize he : Expr.call (fn m) t es = e at h
  cases h with
  | call h1 | callForm h1 => cases he; exact absurd hl h1
  | conn h1 h2 h3 =>
    cases he
    refine ⟨_, operands_each h2, ?_⟩
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases abs <;> first | exact h3 | (subst hm; exact absurd (show _ = _ from h1) (by decide))
  | first h1 => cases he; subst hm; rcases h1 with h1 | h1 <;> cases abs <;> exact absurd h1 (by decide)
  | caseNo h1 | caseWith h1 | ifTrue h1 | ifElse h1 => cases he; subst hm; cases abs <;> exact absurd h1 (by decide)
  | _ => cases he

/-- **Where AND or OR of conditions that are never NULL has not the deciding value, every operand has the other one.** NULL would only be possible through a NULL operand. -/
theorem conn_all {abs : Bool} {m : String} (hm : m = if abs then "GoogleSQL:$or" else "GoogleSQL:$and") {t : Ty} {es : List Expr} {v : Value}
    (h : Expr.Ev M x o r (.call (fn m) t es) (.ok v)) (hs : ∀ e ∈ es, Sure M x o r e) :
    (v = some (.bool abs) ∧ ∃ e ∈ es, Expr.Ev M x o r e (.ok (some (.bool abs)))) ∨ (v = some (.bool !abs) ∧ ∀ e ∈ es, Expr.Ev M x o r e (.ok (some (.bool !abs)))) := by
  obtain ⟨rs, h1, h2⟩ := conn_ok hm h
  rcases h2 with ⟨e, _, h2⟩ | ⟨hv, h2⟩ | ⟨hv, _, h2⟩ | ⟨hv, h2⟩
  · cases h2
  · cases h2; obtain ⟨e, he, h3⟩ := each_left h1 _ hv; exact .inl ⟨rfl, e, he, h3⟩
  · obtain ⟨e, he, h3⟩ := each_left h1 _ hv; obtain ⟨b, h4⟩ := hs e he _ h3; cases h4
  · cases h2
    refine .inr ⟨rfl, fun e he => ?_⟩
    obtain ⟨res, h3, _, h4⟩ := each_mem h1 e he
    exact hv res h3 ▸ h4

theorem only_sure {e : Expr} {b : Bool} (h : Only M x o r e (.ok (some (.bool b)))) : Sure M x o r e := fun _ hv => ⟨b, Except.ok.inj (h _ hv)⟩

/-- 意味: 列の組 `ds` と `cs` を比べる条件は、いまの行と外側の行の値がどれも `=` で等しいときに限って TRUE になる。 -/
theorem same_ok (hM : CheckMeant M) {ds cs : List Col} (hv : ∀ y ∈ ds.zip cs, (r y.1.id).isSome = true ∧ (o y.2.id).isSome = true) {v : Value}
    (h : Expr.Ev M x o r (keyBreaks.sameKeys ds cs) (.ok v)) : v = some (.bool true) ↔ ∀ y ∈ ds.zip cs, KeyEqual (r y.1.id) (o y.2.id) := by
  have one : ∀ y ∈ ds.zip cs, ∀ res, Expr.Ev M x o r (.call (fn "GoogleSQL:$equal") boolT [Build.at_ y.1, out y.2]) res →
      (res = .ok (some (.bool true)) ↔ KeyEqual (r y.1.id) (o y.2.id)) := fun y hy res h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hv y hy).1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hv y hy).2
    rw [only_equal hM rfl rfl (only_at ha) (only_out hb) _ h, Core.equal_yes, ha, hb]
    exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h3⟩ => by cases h1; cases h2; exact h3⟩
  unfold keyBreaks.sameKeys at h
  split at h
  · rename_i e he
    obtain ⟨y, l, h1, rfl, h2⟩ := List.map_eq_cons_iff.1 he
    rw [List.map_eq_nil_iff] at h2; subst h2
    rw [h1] at one ⊢
    simpa using one y (by simp) _ h
  · obtain ⟨rs, h1, h2⟩ := conn_ok (abs := false) rfl h
    rw [and_allTrue h2]
    constructor
    · intro h3 y hy
      obtain ⟨res, h4, _, h5⟩ := each_mem h1 _ (List.mem_map_of_mem hy)
      exact (one y hy _ h5).1 (h3 _ h4)
    · intro h3 res hr
      obtain ⟨e, he, h4⟩ := each_left h1 _ hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      exact (one y hy _ h4).2 (h3 y hy)

/-! ## The rows of the check -/

theorem of_mapped {α : Type} {f : α → Option Value} {g : α → ColId} : ∀ {as : List α} {vs : List Value}, as.mapM f = some vs →
    (∀ a ∈ as, ∀ b ∈ as, g a = g b → f a = f b) → ∀ a ∈ as, Asn.of (as.map g) vs (g a) = f a ∧ (f a).isSome = true := by
  intro as vs h
  replace h := each_mapM.1 h
  induction as generalizing vs with
  | nil => intro _ _ ha; cases ha
  | cons b as ih =>
    cases vs with
    | nil => exact h.elim
    | cons v vs =>
      intro hg a ha
      simp only [List.map_cons, Asn.of]
      by_cases e : g a = g b
      · rw [ite_eq_left e, hg a ha b List.mem_cons_self e, h.1]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right e]
        rcases List.mem_cons.1 ha with rfl | ha
        · exact absurd rfl e
        · exact ih h.2 (fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) a ha

theorem lookup_mem' {β : Type} {k : Nat} {v : β} : ∀ {l : List (Nat × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem columnsFrom_mem {b : Nat} {cols : List (String × Option Ty)} {y : Nat × Col} (h : y ∈ columnsFrom b cols) :
    y.2.id = b + y.1 ∧ y.2.type.sql?.isSome = true := by
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.1 h
  obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨rfl, (Option.filter_eq_some_iff.1 h1).2⟩

/-- 意味: 走査の行 `a` が、テーブルの行 `s` の列の値を、`columnsFrom b cols` の列に持つこと。 -/
def Shows (b : Nat) (cols : List (String × Option Ty)) (s : Stored) (a : Asn) : Prop :=
  ∀ y ∈ columnsFrom b cols, a y.2.id = s y.1 ∧ (s y.1).isSome = true

/-- What a scan of the check reads. -/
theorem rows_found {b : Nat} {cols : List (String × Option Ty)} {n : String} {l : List Asn}
    (h : Scan.Ev M x o (.table ⟨(columnsFrom b cols).map (·.2), false, []⟩ n "" ((columnsFrom b cols).map (·.1))) (.ok l)) :
    ∃ rows, x.tables n (.ok rows) ∧ ∃ l', Each (Shows b cols) rows l' ∧ l.Perm l' := by
  have hk : kept ((columnsFrom b cols).map (·.2)) = (columnsFrom b cols).map (·.2) := List.filter_eq_self.2 fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc; exact (columnsFrom_mem hy).2
  have hat : Head.at ⟨(columnsFrom b cols).map (·.2), false, []⟩ ((columnsFrom b cols).map (·.1)) = (columnsFrom b cols).map (·.1) := by
    show ((((columnsFrom b cols).map (·.2)).zip ((columnsFrom b cols).map (·.1))).filter _).map _ = _
    rw [List.zip_map', List.filter_eq_self.2, List.map_map]
    · rfl
    · intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact (columnsFrom_mem hy).2
  cases h with
  | table h1 h2 h3 =>
    refine ⟨_, h1, _, (each_map_right _).2 (each_imp ?_ (each_mapM.1 h2)), h3⟩
    intro s _ vs _ h4 y hy
    rw [hat] at h4
    have h5 : (columnsFrom b cols).mapM (fun y => s y.1) = some vs := by rw [← h4, List.mapM_map]; rfl
    have := of_mapped (g := fun y => y.2.id) h5 (fun a ha b hb e => by
      rw [(columnsFrom_mem ha).1, (columnsFrom_mem hb).1] at e; rw [Nat.add_left_cancel e]) y hy
    rw [show Head.ids ⟨(columnsFrom b cols).map (·.2), false, []⟩ = (columnsFrom b cols).map (·.2.id) by
      show (kept _).map _ = _
      rw [hk, List.map_map]; rfl]
    exact this

theorem rows_seen {b : Nat} {cols : List (String × Option Ty)} {n : String} {rows : List Stored} (hT : ∀ rows', x.tables n (.ok rows') → rows' = rows) {l : List Asn}
    (h : Scan.Ev M x o (.table ⟨(columnsFrom b cols).map (·.2), false, []⟩ n "" ((columnsFrom b cols).map (·.1))) (.ok l)) :
    ∃ l', Each (Shows b cols) rows l' ∧ l.Perm l' := by
  obtain ⟨rows', h1, h2⟩ := rows_found h
  exact hT _ h1 ▸ h2

theorem filter_read {h : Head} (hh : h.ordered = false) {i : Scan} {p : Expr} {l' : List Asn} (hs : Scan.Ev M x o (.filter h i p) (.ok l')) :
    ∃ l vs, Scan.Ev M x o i (.ok l) ∧ Each (fun r v => Expr.Ev M x o r p (.ok v)) l vs ∧ l'.length = (held l vs).length := by
  cases hs with
  | filter h1 h2 h3 =>
    obtain ⟨vs, h4, rfl⟩ := keep_ok.1 h2
    rw [Delivered, hh] at h3
    exact ⟨_, vs, h1, h4, by simpa using h3.length_eq⟩

theorem held_nil {α : Type} {l : List α} {vs : List Value} (h : (held l vs).length = 0) : ∀ y ∈ l.zip vs, y.2 ≠ some (.bool true) := by
  intro y hy e
  have : y ∈ (l.zip vs).filter (·.2 = some (.bool true)) := List.mem_filter.2 ⟨hy, by simpa using e⟩
  rw [held, List.length_map, List.length_eq_zero_iff] at h
  rw [h] at this; cases this

/-- 意味: 「行を持つ問い合わせが無い」ことの確認が通るなら、問い合わせの答えには行が無い。 -/
theorem none_breaks (hM : CheckMeant M) {T : Tables} {q : Scan} {rs} (h : Command.Ev M T (noneBreaks q) (.ok rs)) : ∃ p, Scan.Ev M (.mk T []) p q (.ok []) := by
  unfold noneBreaks at h
  cases h with
  | assert h =>
    cases h with
    | rows h1 h2 h3 =>
      cases h1 with
      | project h4 h5 h6 =>
        cases single_ok.1 h4
        cases h5 with
        | cons h7 h8 =>
          cases h8
          cases h7 with
          | cons h9 h10 =>
            cases h10
            rename_i v
            obtain ⟨b, h11, rfl⟩ := not_ok hM rfl exists_sure h9
            obtain ⟨l, p, _, h12, h13⟩ := exists_ok h11
            have h6 : List.Perm _ _ := h6
            obtain rfl := List.perm_singleton.1 h6
            have h2 := each_mapM.1 h2
            cases h2' : ‹List (List Value)› with
            | nil => rw [h2'] at h3; exact absurd h3.length_eq (by simp)
            | cons u us =>
              subst h2'
              cases us with
              | cons => exact h2.2.elim
              | nil =>
                have := List.perm_singleton.1 h3.symm
                cases this
                have h2 := h2.1
                have hb : (Ty.simple "BOOL").sql?.isSome = true := rfl
                have h2 : b = false := by simpa [Asn.vals, Asn.only, Asn.with, Asn.of, Head.ids, Head.cols, kept, new, boolT, hb] using h2
                subst h2
                obtain rfl : l = [] := by simpa using h13
                exact ⟨p, h12⟩

theorem lookups {b : Nat} {cols : List (String × Option Ty)} {ks : List Nat} {kc : List Col} (h : ks.mapM ((columnsFrom b cols).lookup ·) = some kc) :
    Each (fun k c => (k, c) ∈ columnsFrom b cols) ks kc := each_imp (fun _ _ _ _ h => lookup_mem' h) (each_mapM.1 h)

theorem each_two {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} : ∀ {l : List α} {m : List β} {l' : List γ} {m' : List δ}, Each R l m → Each S l' m' →
    Each (fun y z => R y.1 z.1 ∧ S y.2 z.2) (l.zip l') (m.zip m')
  | [], [], _, _, _, _ => by simp [Each]
  | _ :: _, _ :: _, [], [], _, _ => by simp [Each]
  | _ :: _, _ :: _, _ :: _, _ :: _, h, h' => ⟨⟨h.1, h'.1⟩, each_two h.2 h'.2⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _ :: _, _, h | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem params_shown {ps : List Col} {p : Asn} (h : Params o r (ps.map (·, false)) p) : ∀ c ∈ ps, p c.id = r c.id ∧ (r c.id).isSome = true := by
  obtain ⟨vs, h1, rfl⟩ := h
  rw [List.mapM_map] at h1
  intro c hc
  have := of_mapped (g := fun c : Col => c.id) h1 (fun a _ b _ e => by show r a.id = r b.id; rw [show a.id = b.id from e]) c hc
  rw [List.map_map]
  exact this

theorem held_length {α : Type} {P : α → Prop} [DecidablePred P] : ∀ {l : List α} {vs : List Value}, Each (fun a v => (v = some (.bool true) ↔ P a)) l vs →
    (held l vs).length = (l.filter fun a => decide (P a)).length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | a :: l, v :: vs, h => by
    have ih := held_length h.2
    simp only [held, List.length_map] at ih ⊢
    by_cases e : v = some (.bool true)
    · simp [e, h.1.1 e, ih]
    · simp [e, mt h.1.2 e, ih]

theorem filter_each {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q] : ∀ {l : List α} {m : List β}, Each R l m →
    (∀ a ∈ l, ∀ b, R a b → (P a ↔ Q b)) → (l.filter fun a => decide (P a)).length = (m.filter fun a => decide (Q a)).length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | a :: l, b :: m, h, h' => by
    have ih := filter_each h.2 fun a ha => h' a (List.mem_cons_of_mem _ ha)
    have e := h' a List.mem_cons_self b h.1
    by_cases c : P a
    · simp [c, e.1 c, ih]
    · simp [c, mt e.2 c, ih]

/-- What a passed check says of every row of the table: some row that the scan gives for it, on which the condition did not hold. -/
theorem no_row {T : Tables} {n : String} {cols : List (String × Option Ty)} {rows : List Stored} (hT : ∀ rows', T n (.ok rows') → rows' = rows) {e : Expr} {o : Asn}
    (h : Scan.Ev M (.mk T []) o (.filter ⟨(columnsFrom 1 cols).map (·.2), false, []⟩ (.table ⟨(columnsFrom 1 cols).map (·.2), false, []⟩ n "" ((columnsFrom 1 cols).map (·.1))) e)
      (.ok [])) : ∀ s ∈ rows, ∃ a v, Shows 1 cols s a ∧ Expr.Ev M (.mk T []) o a e (.ok v) ∧ v ≠ some (.bool true) := by
  obtain ⟨l, vs, h1, h2, h3⟩ := filter_read rfl h
  obtain ⟨l', h4, h5⟩ := rows_seen (x := .mk T []) hT h1
  intro s hs
  obtain ⟨a, ha, _, hsa⟩ := each_mem h4 s hs
  obtain ⟨v, _, hz, hv⟩ := each_mem h2 a (h5.mem_iff.2 ha)
  exact ⟨a, v, hsa, hv, held_nil h3.symm _ hz⟩

/-- 意味: 行 `r` が、テーブルの行 `s'` の列を持ち、外側の行 `p` が、`s` のキーの列を持つなら、比べる列の値はどれもあり、`=` で等しいことは、テーブルの行の値で言える。 -/
theorem zip_rows {b b' : Nat} {cols cols' : List (String × Option Ty)} {ks ps : List Nat} {kc kd : List Col}
    (hc : Each (fun k c => (k, c) ∈ columnsFrom b cols) ks kc) (hd : Each (fun k c => (k, c) ∈ columnsFrom b' cols') ps kd)
    {s s' : Stored} {a p r : Asn} (hs : Shows b cols s a) (hp : ∀ c ∈ kc, p c.id = a c.id) (hr : Shows b' cols' s' r) :
    (∀ y ∈ kd.zip kc, (r y.1.id).isSome = true ∧ (p y.2.id).isSome = true) ∧
      ((∀ y ∈ kd.zip kc, KeyEqual (r y.1.id) (p y.2.id)) ↔ ∀ k ∈ ps.zip ks, KeyEqual (s' k.1) (s k.2)) := by
  have hz := each_two hd hc
  have to : ∀ y ∈ kd.zip kc, ∀ k : Nat × Nat, (k.1, y.1) ∈ columnsFrom b' cols' ∧ (k.2, y.2) ∈ columnsFrom b cols → r y.1.id = s' k.1 ∧ p y.2.id = s k.2 := fun y hy k h =>
    ⟨(hr _ h.1).1, (hp _ (List.of_mem_zip hy).2).trans (hs _ h.2).1⟩
  refine ⟨fun y hy => ?_, fun h1 k hk => ?_, fun h1 y hy => ?_⟩
  · obtain ⟨k, _, h⟩ := each_left hz y hy
    rw [(to y hy k h).1, (to y hy k h).2]
    exact ⟨(hr _ h.1).2, (hs _ h.2).2⟩
  · obtain ⟨y, hy, _, h⟩ := each_mem hz k hk
    rw [← (to y hy k h).1, ← (to y hy k h).2]
    exact h1 y hy
  · obtain ⟨k, hk, h⟩ := each_left hz y hy
    rw [(to y hy k h).1, (to y hy k h).2]
    exact h1 k hk

theorem zip_mem_swap {α β : Type} {a : α} {b : β} : ∀ {l : List α} {m : List β}, (a, b) ∈ l.zip m → (b, a) ∈ m.zip l
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    rw [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (zip_mem_swap h)

theorem keyEqual_symm {a b : Option Value} : KeyEqual a b → KeyEqual b a := fun ⟨_, _, h1, h2, h3⟩ => ⟨_, _, h2, h1, Core.equal?_symm h3⟩
theorem keyEqual_left {a b : Option Value} : KeyEqual a b → KeyEqual a a := fun ⟨_, _, h1, _, h3⟩ => ⟨_, _, h1, h1, Core.equal?_trans h3 (Core.equal?_symm h3)⟩

end Asked

open Asked

/-- 題名: 主キーの確認が通るなら、そのときのテーブルの行は主キーを守る

意味: 主キーの列のどれにも NULL が無く、すべての列が `=` で等しい 2 行も無い。

変数:
* `M` — 関数の意味
* `T` — 文が読むテーブルの内容
* `n` — テーブル
* `cols` — その列
* `ks` — キーの列の番号
* `q` — 主キーを破る行の問い合わせ
* `rows` — テーブルの行
* `rs` — 文が書くもの -/
theorem key_asked {M : Meaning} (hM : CheckMeant M) {T : Tables} {n : String} {cols : List (String × Option Ty)} {ks : List Nat} {q : Scan} (hq : keyBreaks n cols ks = some q)
    {rows : List Stored} (hT : ∀ rows', T n (.ok rows') → rows' = rows) {rs} (h : Command.Ev M T (noneBreaks q) (.ok rs)) : KeyStands ks rows := by
  classical
  obtain ⟨p, h⟩ := none_breaks hM h
  obtain ⟨kc, hc, h1⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kd, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
  cases h1
  replace hc := lookups hc
  replace hd := lookups hd
  have all := no_row hT h
  have each : ∀ s ∈ rows, ∃ a, Shows 1 cols s a ∧ (∀ k ∈ ks, ∃ d, s k = some (some d)) ∧
      (rows.filter fun s' => decide (∀ k ∈ ks, KeyEqual (s' k) (s k))).length ≤ 1 := by
    intro s hs
    obtain ⟨a, v, ha, h2, hv⟩ := all s hs
    have sure : ∀ e ∈ kc.map (fun c => Expr.call (fn "GoogleSQL:$is_null") boolT [Build.at_ c]), Sure M (.mk T []) p a e := fun e he => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
      obtain ⟨k, _, hk⟩ := each_left hc c hc'
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ha _ hk).2
      exact only_sure (only_isNull hM rfl (only_at ((ha _ hk).1.trans hu)))
    rcases conn_all (abs := true) rfl h2 (fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact sure e he
      · rw [List.mem_singleton.1 he]; exact exists_sure) with ⟨rfl, _⟩ | ⟨_, h3⟩
    · exact absurd rfl hv
    refine ⟨a, ha, fun k hk => ?_, ?_⟩
    · obtain ⟨c, hc', _, h4⟩ := each_mem hc k hk
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ha _ h4).2
      have := only_isNull hM rfl (only_at ((ha _ h4).1.trans hu)) _ (h3 _ (List.mem_append_left _ (List.mem_map_of_mem hc')))
      cases u with
      | none => simp at this
      | some d => exact ⟨d, hu⟩
    · obtain ⟨l, p', h4, h5, h6⟩ := exists_ok (h3 _ (List.mem_append_right _ List.mem_cons_self))
      have hp := params_shown h4
      obtain rfl : l = [] := by simpa using h6
      cases h5 with
      | limit h7 h8 h9 h10 =>
        obtain ⟨-, rfl⟩ := h8
        obtain ⟨-, rfl⟩ := h9
        have few := (h10 : List.Perm _ _).length_eq
        obtain ⟨m, vs, h11, h12, h13⟩ := filter_read rfl h7
        obtain ⟨m', h14, h15⟩ := rows_seen (x := .mk T []) hT h11
        have hv : ∀ r ∈ m, ∃ s' ∈ rows, Shows (1 + cols.length) cols s' r := fun r hr => each_left h14 r (h15.mem_iff.1 hr)
        have h16 := held_length (P := fun r : Asn => ∀ y ∈ kd.zip kc, KeyEqual (r y.1.id) (p' y.2.id)) (each_imp (fun r hr v _ h => by
          obtain ⟨s', _, h17⟩ := hv r hr
          exact same_ok hM (zip_rows hc hd ha (fun c hc => (hp c hc).1) h17).1 h) h12)
        have h18 := h13.trans (h16.trans ((h15.filter _).length_eq.trans (Eq.symm <| filter_each (P := fun s' : Stored => ∀ k ∈ ks, KeyEqual (s' k) (s k)) h14 fun s' _ r h17 => by
          rw [(zip_rows hc hd ha (fun c hc => (hp c hc).1) h17).2]
          rw [show ks.zip ks = ks.map fun k => (k, k) by simpa using List.zip_map' (f := fun k : Nat => k) (g := fun k => k) (l := ks)]
          simp)))
        rw [← h18]
        simp only [List.length_nil, List.length_map, List.length_take, List.length_drop, Option.getD_some] at few
        omega
  refine ⟨fun s hs => let ⟨_, _, h, _⟩ := each s hs; h, List.pairwise_iff_forall_sublist.2 fun {a b} hs e => ?_⟩
  obtain ⟨_, _, _, h2⟩ := each a (hs.subset List.mem_cons_self)
  have l := (hs.filter fun s' => decide (∀ k ∈ ks, KeyEqual (s' k) (a k))).length_le
  have e1 : ∀ k ∈ ks, KeyEqual (a k) (a k) := fun k hk => keyEqual_left (e k hk)
  have e2 : ∀ k ∈ ks, KeyEqual (b k) (a k) := fun k hk => keyEqual_symm (e k hk)
  rw [List.filter_cons_of_pos (by simpa using e1), List.filter_cons_of_pos (by simpa using e2)] at l
  exact absurd (Nat.le_trans l h2) (by simp)

/-- 題名: 外部キーの確認が通るなら、そのときのテーブルの行は外部キーを守る

意味: 外部キーの列のどれも NULL でない行には、指すテーブルに、値の組が `=` で等しい行がある。

変数:
* `M` — 関数の意味
* `T` — 文が読むテーブルの内容
* `n` — 外部キーのあるテーブル
* `cols` — その列
* `ks` — 外部キーの列の番号
* `p` — 指すテーブル
* `pcols` — その列
* `ps` — 指される列の番号
* `q` — 外部キーを破る行の問い合わせ
* `rows` — テーブルの行
* `prows` — 指すテーブルの行を含む並び
* `rs` — 文が書くもの -/
theorem reference_asked {M : Meaning} (hM : CheckMeant M) {T : Tables} {n p : String} {cols pcols : List (String × Option Ty)} {ks ps : List Nat} {q : Scan}
    (hq : refBreaks n cols ks p pcols ps = some q) {rows prows : List Stored} (hT : ∀ rows', T n (.ok rows') → rows' = rows) (hP : ∀ rows', T p (.ok rows') → ∀ r ∈ rows', r ∈ prows) {rs}
    (h : Command.Ev M T (noneBreaks q) (.ok rs)) : RefStands ks ps rows prows := by
  obtain ⟨o, h⟩ := none_breaks hM h
  obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kc, hc, h1⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kd, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
  cases h1
  replace hc := lookups hc
  replace hd := lookups hd
  intro s hs
  obtain ⟨a, v, ha, h2, hv⟩ := no_row hT h s hs
  have null : ∀ c ∈ kc, ∃ k ∈ ks, Only M (.mk T []) o a (.call (fn "GoogleSQL:$is_null") boolT [Build.at_ c]) (.ok (some (.bool (decide (s k = some none))))) := fun c hc' => by
    obtain ⟨k, hk, h3⟩ := each_left hc c hc'
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ha _ h3).2
    refine ⟨k, hk, ?_⟩
    have := only_isNull (M := M) (x := .mk T []) (o := o) (t := boolT) hM rfl (only_at ((ha _ h3).1.trans hu))
    rw [show decide (s k = some none) = u.isNone by rw [show s k = some u from hu]; cases u <;> simp]
    exact this
  have sure : ∀ e ∈ kc.map (fun c => Expr.call (fn "GoogleSQL:$not") boolT [.call (fn "GoogleSQL:$is_null") boolT [Build.at_ c]]), Sure M (.mk T []) o a e := fun e he v h => by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
    obtain ⟨k, _, h3⟩ := null c hc'
    obtain ⟨b, _, rfl⟩ := Asked.not_ok hM rfl (only_sure h3) h
    exact ⟨_, rfl⟩
  rcases conn_all (abs := false) rfl h2 (fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact sure e he
    · rw [List.mem_singleton.1 he]
      intro v h
      obtain ⟨b, _, rfl⟩ := Asked.not_ok hM rfl exists_sure h
      exact ⟨_, rfl⟩) with ⟨_, e, he, h3⟩ | ⟨rfl, _⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
      obtain ⟨k, hk, h4⟩ := null c hc'
      obtain ⟨b, h5, h6⟩ := Asked.not_ok hM rfl (only_sure h4) h3
      have h5 := h4 _ h5
      exact .inl ⟨k, hk, by simpa using (by simp_all : decide (s k = some none) = true)⟩
    · rw [List.mem_singleton.1 he] at h3
      obtain ⟨b, h4, h5⟩ := Asked.not_ok hM rfl exists_sure h3
      obtain ⟨l, o', h6, h7, h8⟩ := exists_ok h4
      have hp := params_shown h6
      obtain ⟨m, vs, h9, h10, h11⟩ := filter_read rfl h7
      obtain ⟨rows', h12', m', h12, h13⟩ := rows_found (x := .mk T []) h9
      have hl : l ≠ [] := by rintro rfl; simp_all
      obtain ⟨⟨r, v⟩, hr⟩ := List.exists_mem_of_length_pos (l := (m.zip vs).filter (·.2 = some (.bool true))) (by
        have := List.length_pos_iff.2 hl
        rwa [h11, held, List.length_map] at this)
      obtain ⟨hr, hv⟩ := List.mem_filter.1 hr
      obtain ⟨s', hs', h14⟩ := each_left h12 r (h13.mem_iff.1 (List.of_mem_zip hr).1)
      obtain ⟨z1, z2⟩ := zip_rows hc hd ha (fun c hc => (hp c hc).1) h14
      refine .inr ⟨s', hP _ h12' _ hs', fun k hk => keyEqual_symm (z2.1 ((same_ok hM z1 (each_zip h10 _ hr)).1 (by simpa using hv)) (k.2, k.1) (zip_mem_swap hk))⟩
  · exact absurd rfl hv

/-- 題名: 列を比べられないキーの確認が通るなら、テーブルには行が無い

変数:
* `M` — 関数の意味
* `T` — 文が読むテーブルの内容
* `n` — テーブル
* `cols` — その列
* `rows` — テーブルの行
* `rs` — 文が書くもの -/
theorem no_rows_asked {M : Meaning} (hM : CheckMeant M) {T : Tables} {n : String} {cols : List (String × Option Ty)} {rows : List Stored} (hT : ∀ rows', T n (.ok rows') → rows' = rows)
    {rs} (h : Command.Ev M T (noneBreaks (anyRow n cols)) (.ok rs)) : rows = [] := by
  obtain ⟨o, h⟩ := none_breaks hM h
  obtain ⟨l, h1, h2⟩ := rows_seen (x := .mk T []) hT h
  rw [List.nil_perm.1 h2] at h1
  cases rows with
  | nil => rfl
  | cons => exact h1.elim

/-! ## The check of a declared key -/

/-- **What it means that the rows keep a declared key.**

意味: 列が `cols` のテーブルの行 `rows` が、宣言されたキー `k` を守ること。`other` は、指すテーブルの列と行。行が無ければ、守っている。 -/
def KeyKept (k : TableKey) (cols : List (String × Option Ty)) (rows : List Stored) (other : String → List (String × Option Ty) → List Stored → Prop) : Prop :=
  rows = [] ∨ ∃ ks, keyPlaces cols k.columns = some ks ∧ match k.refers with
    | none => KeyStands ks rows
    | some (p, cs) => ∃ pcols prows ps, other p pcols prows ∧ keyPlaces pcols cs = some ps ∧ RefStands ks ps rows prows

/-- 題名: 指すテーブルの行のいくつかしか見つけなくても、確認が通るなら、そのときのテーブルの行は、行がすべて在る指すテーブルについて、キーを守る

変数:
* `M` — 関数の意味
* `T` — 確認が読むテーブルの内容
* `s` — 確認を置く所で見えるもの
* `n` — キーのあるテーブルの名前
* `cols` — その列
* `k` — キー
* `c` — 置く確認
* `content` — テーブルの名前から、その行を求めるもの
* `rs` — 文が書くもの -/
theorem check_within {M : Meaning} (hM : CheckMeant M) {T : Tables} {s : Scope} {n : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} (hc : s.checkOf n cols k = some c)
    {content : String → List Stored} (hT : ∀ rows, T n (.ok rows) → rows = content n)
    (hP : ∀ r, k.refers = some r → ∀ rows, T r.1 (.ok rows) → ∀ x ∈ rows, x ∈ content r.1) {rs} (h : Command.Ev M T c (.ok rs)) :
    KeyKept k cols (content n) fun p pcols prows => s.columns? p = some pcols ∧ prows = content p := by
  unfold KeyKept
  unfold Scope.checkOf at hc
  split at hc
  · rename_i hr
    rw [hr]
    cases hc
    generalize hq : Option.bind _ _ = q at h
    cases q with
    | none => exact .inl (no_rows_asked hM hT h)
    | some q =>
      obtain ⟨ks, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
      exact .inr ⟨ks, h1, key_asked hM h2 hT h⟩
  · rename_i p cs hr
    rw [hr]
    obtain ⟨pcols, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    generalize hq : Option.bind _ _ = q at h
    cases q with
    | none => exact .inl (no_rows_asked hM hT h)
    | some q =>
      obtain ⟨ks, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨ps, h2, h3⟩ := Option.bind_eq_some_iff.1 h2
      exact .inr ⟨ks, h1, pcols, _, ps, ⟨hp, rfl⟩, h2, reference_asked hM h3 hT (hP _ hr) h⟩

/-- 題名: 名前と列から作った確認が通るなら、そのときのテーブルの行は、キーを守る

変数:
* `M` — 関数の意味
* `T` — 確認が読むテーブルの内容
* `s` — 確認を置く所で見えるもの
* `n` — キーのあるテーブルの名前
* `cols` — その列
* `k` — キー
* `c` — 置く確認
* `content` — テーブルの名前から、その行を求めるもの
* `rs` — 文が書くもの -/
theorem check_asked {M : Meaning} (hM : CheckMeant M) {T : Tables} {s : Scope} {n : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} (hc : s.checkOf n cols k = some c)
    {content : String → List Stored} (hT : ∀ m ∈ n :: k.refers.toList.map (·.1), ∀ rows, T m (.ok rows) → rows = content m) {rs} (h : Command.Ev M T c (.ok rs)) :
    KeyKept k cols (content n) fun p pcols prows => s.columns? p = some pcols ∧ prows = content p :=
  check_within hM hc (hT _ List.mem_cons_self) (fun r hr rows h x hx => hT _ (by simp [hr]) rows h ▸ hx) h

/-- 題名: 宣言されたキーについて置く確認が通るなら、そのときのテーブルの行は、そのキーを守る

意味: 確認は、文の後に見えるものから作る。キーの列が比べられないときの確認は、行が無いことを求める。

変数:
* `M` — 関数の意味
* `T` — 確認が読むテーブルの内容
* `s` — 確認を置く所で見えるもの
* `t` — キーのあるテーブル
* `k` — 宣言されたキー
* `c` — 置く確認
* `at_` — テーブルの名前と、その行
* `rs` — 文が書くもの -/
theorem declared_key_asked {M : Meaning} (hM : CheckMeant M) {T : Tables} {s : Scope} {t : ScopeTable} {k : TableKey} {c : Command} (hc : s.keyCheck t k = some c)
    {content : String → List Stored} (hT : ∀ n ∈ t.name :: k.refers.toList.map (·.1), ∀ rows, T n (.ok rows) → rows = content n) {rs} (h : Command.Ev M T c (.ok rs)) :
    KeyKept k (t.cols.map fun c => (c.1, some c.2)) (content t.name) fun p pcols prows => s.columns? p = some pcols ∧ prows = content p :=
  check_asked hM hc hT h

/-! ## Equal and the same -/

/-- 題名: キーの列にしてよい型の値では、`=` で等しいことと、同じ値であることが一致する

変数:
* `t` — 列の型
* `d` — 値 -/
theorem key_type_plain {t : SqlType} (ht : t ∈ keyTypes) {d : Datum} (h : d.HasType t) : Value.plain (some d) = true := by
  simp only [keyTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases d <;> first | rfl | exact False.elim h

/-- 題名: キーの列の型が、キーにしてよい型なら、主キーを守る行には、キーの列の値の並びが同じ 2 行が無い

変数:
* `ks` — キーの列の番号
* `rows` — テーブルの行 -/
theorem key_distinct {ks : List Nat} {rows : List (List Value)} (h : KeyStands ks (rows.map store))
    (ht : ∀ r ∈ rows, ∀ k ∈ ks, ∀ d, r[k]? = some (some d) → ∃ t ∈ keyTypes, d.HasType t) : Core.KeyHolds ks rows := by
  have hp : ∀ r ∈ rows, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true := fun r hr k hk => by
    obtain ⟨d, hd⟩ := h.1 _ (List.mem_map_of_mem hr) k hk
    obtain ⟨t, h1, h2⟩ := ht r hr k hk d hd
    exact ⟨_, hd, key_type_plain h1 h2⟩
  refine ⟨hp, List.pairwise_map.2 ((List.pairwise_map.1 h.2).imp_of_mem fun {a b} ha _ h1 e => h1 fun k hk => ?_)⟩
  obtain ⟨v, hv, h2⟩ := hp a ha k hk
  have h3 : a[k]? = b[k]? := List.map_inj_left.1 e k hk
  exact ⟨v, v, hv, h3.symm.trans hv, (Core.equal?_plain h2 h2).2 rfl⟩

end Flowtract.GoogleSql.Tree
