import Flowtract.GoogleSql.Tree.Script.Fit

/-!
# Flowtract.GoogleSql.Tree.GroupingTotal — the row of a grand total, and when it may be missing

`openTotal` keeps the row of an aggregation without keys if there was an input row, and otherwise permits it to be there or not. It asks for a row with
`MIN(1)`, so that nothing has to be counted. Here it is proved that this asks exactly that.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

/-- 意味: 総計の行を残すかどうかの条件が使う関数の名前。 -/
def totalNames : List String := ["GoogleSQL:min", "GoogleSQL:$greater", "GoogleSQL:rand", "GoogleSQL:$less"]

/-- 意味: 総計の行を残すかどうかの条件が使う関数が、外部の処理として宣言されていないこと。 -/
def Decls.TotalsOwn (D : Decls) : Prop := ∀ e ∈ D.externs, e.name ∉ totalNames

theorem Decls.TotalsOwn.extern {D : Decls} (hD : D.TotalsOwn) {m : String} (hm : m ∈ totalNames) (k : Sig) : D.extern? m k = none := by
  rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
  intro e he h
  exact hD e he ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1 ▸ hm)

private def one : Value := some (.int 1)

private theorem ones {x : Ctx} {o : Asn} {M : Meaning} : ∀ {rows : List Asn} {res}, ArgRows.Ev M x o [.lit (.simple "INT64") (.int 1) false 0] rows res ↔ res = .ok (rows.map fun _ => [one]) := by
  have each : ∀ {r : Asn} {res}, Exprs.Ev M x o r [.lit (.simple "INT64") (.int 1) false 0] res ↔ res = .ok [one] := fun {r res} => by
    have hl : Is M x o r (.lit (.simple "INT64") (.int 1) false 0) one := is_lit rfl
    exact exprs_is (each_one hl) res
  intro rows
  induction rows with
  | nil => exact fun {res} => ⟨fun h => by cases h with | nil => rfl | err h _ => simp at h, fun h => h ▸ .nil⟩
  | cons r rs ih =>
    intro res
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases each.1 h1; cases ih.1 h2; rfl
      | err _ h => cases each.1 h
    · rintro rfl
      exact .cons (each.2 rfl) (ih.2 rfl)

private theorem min_ones {used : List (List Value)} (h : ∀ u ∈ used, u = [one]) (w : Core.World) (s : Core.Site) (sh : Core.Shuffle Core.Row) (res) :
    (Core.AggFn.min.run w s sh used).Out res ↔ res = .ok (if used.isEmpty then none else one) := by
  have h1 : Core.extreme (fun a b => a.le b) (Core.firstCol (sh.run used)) = if used.isEmpty then none else one := by
    have hp := sh.perm used
    have hv : ∀ v ∈ Core.sortBy (fun a b : Value => a.le b) (Core.nonNull (Core.firstCol (sh.run used))), v = one := fun v hv => by
      have := (Core.sortBy_perm _ _).mem_iff.1 hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_filter.1 this).1
      rw [h u (hp.mem_iff.1 hu)]; rfl
    unfold Core.extreme
    cases used with
    | nil =>
      have : sh.run [] = [] := List.perm_nil.1 hp
      rw [this]; rfl
    | cons u us =>
      generalize hl : Core.sortBy (fun a b : Value => a.le b) (Core.nonNull (Core.firstCol (sh.run (u :: us)))) = l at hv
      cases l with
      | cons v vs => exact hv v (.head _)
      | nil =>
        exfalso
        have hm : one ∈ Core.nonNull (Core.firstCol (sh.run (u :: us))) := by
          refine List.mem_filter.2 ⟨List.mem_map.2 ⟨u, hp.mem_iff.2 (.head _), ?_⟩, rfl⟩
          rw [h u (.head _)]; rfl
        rw [← (Core.sortBy_perm (fun a b : Value => a.le b) _).mem_iff, hl] at hm
        cases hm
  simp only [Core.AggFn.run, Core.EDen.Out, Core.EDen.pure, h1]
  simp

/-- 題名: 総計の行に添える MIN(1) は、行のあるグループでは 1、行の無いグループでは NULL で、失敗しない

**The group has a row exactly when `MIN(1)` is not NULL.** So the question whether there is a row needs no number of rows.

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `rows` — グループの行
* `res` — 許される結果 -/
theorem totalMark_iff {D : Decls} (hD : D.TotalsOwn) {w : Core.World} {node : String} {x : Ctx} {o : Asn} {rows : List Asn} {res : Except Core.Err Value} :
    Agg.Ev (meaning D w node) x o totalMark rows res ↔ res = .ok (if rows.isEmpty then none else some (.int 1)) := by
  have ho : aggOf "GoogleSQL:min" .int64 = some .min := by decide +kernel
  have agg : ∀ {used : List (List Value)} {res}, (∀ u ∈ used, u = [one]) →
      ((meaning D w node).agg (builtin "min") (.simple "INT64") used res ↔ res = .ok (if used.isEmpty then none else one)) := fun {used res} hu => by
    show (∃ (s : Core.Site) (sh : Core.Shuffle Core.Row), s.node = node ∧ _) ↔ _
    constructor
    · rintro ⟨s, sh, -, h⟩
      rw [show D.extern? (builtin "min").name _ = none from hD.extern (m := "GoogleSQL:min") (by decide) _] at h
      obtain ⟨a, ha, h⟩ := h
      cases ho.symm.trans ha
      exact (min_ones hu ..).1 h
    · intro h
      refine ⟨.top node, default, rfl, ?_⟩
      rw [show D.extern? (builtin "min").name _ = none from hD.extern (m := "GoogleSQL:min") (by decide) _]
      exact ⟨_, ho, (min_ones hu ..).2 h⟩
  have read : ∀ {used}, ReadRows (builtin "min") 1 false "" none [] none (rows.map fun _ => [one]) used →
      (∀ u ∈ used, u = [one]) ∧ used.isEmpty = rows.isEmpty := by
    rintro used ⟨rows', n, hn, -, -, hp, -, h⟩
    cases (show n = none from hn)
    have hp := ReadFrom.bare.1 hp
    have hu : used = rows'.map (·.take 1) := h
    refine ⟨fun u hm => ?_, ?_⟩
    · rw [hu] at hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
      rfl
    · have := hp.length_eq
      rw [hu, Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, List.length_map, this, List.length_map]
  constructor
  · intro h
    unfold totalMark at h
    cases h with
    | err h => cases ones.1 h
    | mk h1 h2 =>
      cases ones.1 h1
      rcases h2 with ⟨used, h3, h4⟩ | ⟨_, _, _, h3, _⟩
      · obtain ⟨h5, h6⟩ := read h3
        rw [(agg h5).1 h4, h6]; rfl
      · rcases h3.1 with h3 | h3 <;> cases h3
  · rintro rfl
    have hu : ∀ u ∈ rows.map fun _ => [one], u = [one] := fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; rfl
    refine .mk (ones.2 rfl) (.inl ⟨_, ⟨rows.map fun _ => [one], none, rfl, nofun, nofun, ReadFrom.bare.2 (.refl _), ?_, ?_⟩, (agg hu).2 ?_⟩)
    · exact List.pairwise_iff_forall_sublist.2 fun _ h => h
    · show _ = List.map (·.take 1) (rows.map fun _ => [one])
      rw [List.map_map]; rfl
    · rw [List.isEmpty_map]; rfl

/-- 題名: 総計の行を残す条件は、MIN(1) が 1 なら必ず TRUE で、NULL なら、TRUE にも、TRUE でない値にもなりうる

**The row of the total stays where there was an input row, and may be there or not where there was none.** The condition never fails.

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `r` — 総計の行
* `c` — MIN(1) の列
* `some` — 入力に行があったこと
* `res` — 許される結果 -/
theorem openKeep_iff {D : Decls} (hD : D.TotalsOwn) {w : Core.World} {node : String} {x : Ctx} {o r : Asn} {c : Col} {there : Bool}
    (hr : r c.id = some (if there then some (.int 1) else none)) {res : Except Core.Err Value} :
    Expr.Ev (meaning D w node) x o r (openKeep c) res ↔ res = .ok (some (.bool true)) ∨ (there = false ∧ res = .ok none) := by
  have callee : ∀ {m}, m ∈ totalNames → scalarCallee D (Build.fn m) = none := fun {m} hm => by
    rw [scalarCallee]
    show (D.extern? m _).bind _ = none
    rw [hD.extern hm]; rfl
  have greater : ∀ v res, (meaning D w node).scalar (builtin "$greater") [] (.simple "BOOL") [v, some (.int 0)] res ↔
      res = (Op.greater true).value w.env [v, some (.int 0)] := fun v res => by
    show (match scalarCallee D (Build.fn "GoogleSQL:$greater") with | some _ => _ | none => _) ↔ _
    rw [callee (by decide)]
    show (∃ op, some (Op.greater true) = some op ∧ _) ↔ _
    simp
  have less : ∀ v w' res, (meaning D w node).scalar (Build.fn "GoogleSQL:$less") [] (.simple "BOOL") [some (.float v), some (.float w')] res ↔ res = .ok (some (.bool (v.lt w'))) := fun v w' res => by
    simp only [meaning, callee (m := "GoogleSQL:$less") (by decide)]
    rw [show freshOf (Build.fn "GoogleSQL:$less").name = none by decide +kernel]
    simp only [show calledFor (Build.fn "GoogleSQL:$less") [] (Ty.simple "BOOL").sql? [some (Core.Datum.float v), some (Core.Datum.float w')].length = some (.fn .lt) from
      (show _ = calledOp "GoogleSQL:$less" [] false (Ty.simple "BOOL").sql? 2 from rfl).trans (by rw [calledOp, show opOf "GoogleSQL:$less" [] = some (.fn .lt) by decide +kernel]; rfl),
      Option.some.injEq, exists_eq_left']
    exact Iff.rfl
  have rand : ∀ res, (meaning D w node).scalar (Build.fn "GoogleSQL:rand") [] (.simple "DOUBLE") [] res → ∃ v, res = .ok (some (.float v)) := fun res h => by
    simp only [meaning, callee (m := "GoogleSQL:rand") (by decide)] at h
    rw [show freshOf (Build.fn "GoogleSQL:rand").name = some .rand by decide +kernel] at h
    obtain ⟨v, hv, rfl⟩ := h
    cases v with
    | none => cases hv
    | some d => cases d <;> first | exact ⟨_, rfl⟩ | cases hv
  have noForm : ∀ m, m = "GoogleSQL:$greater" ∨ m = "GoogleSQL:$less" ∨ m = "GoogleSQL:rand" → ∀ ps rs res, ¬ (meaning D w node).form (Build.fn m) ps rs res := by
    rintro m hm ps rs res ⟨-, hf, -, op, ho, he⟩
    obtain ⟨op', h1, h2⟩ := Option.bind_eq_some_iff.1 ho
    cases h2
    have hp : ps ∈ partsOf m := mem_partsOf.2 (by rw [show opOf m ps = some op from h1]; rfl)
    rcases hm with rfl | rfl | rfl
    · rw [show partsOf "GoogleSQL:$greater" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp
      cases (show opOf "GoogleSQL:$greater" [] = some (.greater true) by decide +kernel).symm.trans h1; exact he
    · rw [show partsOf "GoogleSQL:$less" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp
      cases (show opOf "GoogleSQL:$less" [] = some (.fn .lt) by decide +kernel).symm.trans h1; exact he
    · rw [show freshOf (Build.fn "GoogleSQL:rand").name = some .rand by decide +kernel] at hf; cases hf
  have plain : ∀ {m}, m ∈ totalNames → (meaning D w node).Plain (Build.fn m) := fun {m} hm => by
    refine ⟨fun ⟨_, h⟩ => ?_, fun _ h => h⟩
    rw [callee hm] at h; cases h
  -- The two operands.
  let a : Expr := .call (Build.fn "GoogleSQL:$greater") (.simple "BOOL") [.col c false, .lit (.simple "INT64") (.int 0) false 0]
  have ha : Is (meaning D w node) x o r a (if there then some (.bool true) else none) := fun res => by
    have h0 : Is (meaning D w node) x o r (.lit (.simple "INT64") (.int 0) false 0) (some (.int 0)) := is_lit rfl
    refine (call_is (vs := [if there then one else none, some (.int 0)]) (by decide) (noForm _ (.inl rfl)) (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl) (each_two (is_at hr) h0)).trans ?_
    refine (greater _ res).trans ?_
    cases there <;> exact Iff.rfl
  obtain ⟨half, hh⟩ : ∃ f, (Lit.double 0x3FE0000000000000).value? = some (some (.float f)) := ⟨_, rfl⟩
  have hhalf : half = .ofBits 0x3FE0000000000000 := by cases hh; rfl
  have toss : ∀ res, Expr.Ev (meaning D w node) x o r toss res ↔ ∃ b, res = .ok (some (.bool b)) := fun res => by
    have inner : ∀ res, Expr.Ev (meaning D w node) x o r (.call (Build.fn "GoogleSQL:rand") (.simple "DOUBLE") []) res ↔ (meaning D w node).scalar (Build.fn "GoogleSQL:rand") [] (.simple "DOUBLE") [] res :=
      fun res => call_is (vs := []) (by decide) (noForm _ (.inr (.inr rfl))) (by simp) (show Core.Each _ ([] : List Expr) ([] : List Value) from trivial)
    have hl : Is (meaning D w node) x o r (.lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0) (some (.float half)) := is_lit hh
    unfold Tree.toss
    rw [callEv_iff (by decide) (noForm _ (.inr (.inl rfl))) (by simp [partOf])]
    constructor
    · rintro (⟨vs, h1, h2⟩ | ⟨e, h1, rfl⟩)
      · cases h1 with
        | cons h3 h4 =>
          obtain ⟨u, hu⟩ := rand _ ((inner _).1 h3)
          cases hu
          cases (exprs_is (each_one hl) _).1 h4
          exact ⟨_, (less _ _ _).1 h2⟩
      · obtain ⟨e', h3, h4⟩ := exprs_err.1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl
        · obtain ⟨u, hu⟩ := rand _ ((inner _).1 h4); cases hu
        · cases (hl _).1 h4
    · rintro ⟨b, rfl⟩
      have give : ∀ m, Core.FreshFn.rand.Allows (some (.float m)) = true → m.lt half = b →
          ∃ vs, Exprs.Ev (meaning D w node) x o r [.call (Build.fn "GoogleSQL:rand") (.simple "DOUBLE") [], .lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0] (.ok vs) ∧
            (meaning D w node).scalar (Build.fn "GoogleSQL:$less") [] Build.boolT vs (.ok (some (.bool b))) := fun m hm hb => by
        refine ⟨[some (.float m), some (.float half)], .cons ((inner _).2 ?_) (.cons ((hl _).2 rfl) .nil), (less _ _ _).2 (by rw [hb])⟩
        simp only [meaning, callee (m := "GoogleSQL:rand") (by decide)]
        rw [show freshOf (Build.fn "GoogleSQL:rand").name = some .rand by decide +kernel]
        exact ⟨_, hm, rfl⟩
      refine .inl ?_
      subst hhalf
      cases b
      · exact give (.ofBits 0x3FE0000000000000) (by decide +kernel) (by decide +kernel)
      · exact give (.ofInt 0) (by decide +kernel) (by decide +kernel)
  have quiet : ∀ e ∈ [a, Tree.toss], Calm (meaning D w node) e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨quiet_call (plain (by decide)) ?_, quiet_call (plain (by decide)) ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨quiet_col, quiet_lit⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨quiet_call (plain (by decide)) (by simp), quiet_lit⟩
  show Expr.Ev _ x o r (.call (Build.fn "GoogleSQL:$or") (.simple "BOOL") [a, Tree.toss]) res ↔ _
  have operands : ∀ rs, Operands.Ev (meaning D w node) x o r [a, Tree.toss] rs ↔ ∃ b, rs = [.ok (if there then some (.bool true) else none), .ok (some (.bool b))] := fun rs => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases h2 with
        | cons h2 h3 => cases h3; cases (ha _).1 h1; obtain ⟨b, rfl⟩ := (toss _).1 h2; exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩; exact .cons ((ha _).2 rfl) (.cons ((toss _).2 ⟨b, rfl⟩) .nil)
  constructor
  · intro h
    generalize he : Expr.call (Build.fn "GoogleSQL:$or") (.simple "BOOL") [a, Tree.toss] = e at h
    cases h with
    | call h3 | callErr h3 | callForm h3 => cases he; exact absurd (by decide) h3
    | conn h3 h4 h5 =>
      cases he
      rcases h3 with ⟨h3, -⟩ | ⟨-, rfl⟩
      · exact absurd h3 (by simp [isAnd, Build.fn])
      · obtain ⟨b, rfl⟩ := (operands _).1 h4
        cases there <;> cases b <;> simp_all [Core.OutN]
    | connBad h3 h4 h5 h6 =>
      cases he
      obtain ⟨b, rfl⟩ := (operands _).1 h4
      exfalso
      cases there <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Except.ok.injEq] at h5 <;> rcases h5 with rfl | rfl <;> cases h6
    | first h3 => cases he; simp [Build.fn] at h3
    | caseNo h3 | caseWith h3 | caseErr h3 | ifTrue h3 | ifElse h3 | ifErr h3 | ifBad h3 => cases he <;> simp [Build.fn] at h3
    | early h3 h4 h5 => cases he; exact absurd h5 (quiet _ (List.mem_filter.1 h4).1 _)
    | _ => cases he
  · intro h
    have hf : (isAnd (Build.fn "GoogleSQL:$or") ∧ true = false) ∨ (isOr (Build.fn "GoogleSQL:$or") ∧ true = true) := .inr ⟨rfl, rfl⟩
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact .conn hf ((operands _).2 ⟨true, rfl⟩) (.inr (.inl ⟨by simp, rfl⟩))
    · exact .conn hf ((operands _).2 ⟨false, rfl⟩) (.inr (.inr (.inl ⟨by simp, by simp, rfl⟩)))

/-! ## The row of the total -/

section

variable {M : Meaning} {x : Ctx} {o : Asn}

private theorem no_keys : ∀ {rows : List Asn} {res}, ArgRows.Ev M x o [] rows res ↔ res = .ok (rows.map fun _ => []) := by
  intro rows
  have each : ∀ {r : Asn} {res}, Exprs.Ev M x o r [] res ↔ res = .ok [] := fun {r res} => exprs_is (show Core.Each _ ([] : List Expr) ([] : List Value) from trivial) res
  induction rows with
  | nil => exact fun {res} => ⟨fun h => by cases h with | nil => rfl | err h _ => simp at h, fun h => h ▸ .nil⟩
  | cons r rs ih =>
    intro res
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases each.1 h1; cases ih.1 h2; rfl
      | err _ h => cases each.1 h
    · rintro rfl
      exact .cons (each.2 rfl) (ih.2 rfl)

private theorem aggs_length {rows : List Asn} : ∀ {as : List (Col × Agg)} {vs}, Aggs.Ev M x o as rows (.ok vs) → vs.length = as.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by cases h with | cons _ h => simp [aggs_length h]

private theorem aggs_last {rows : List Asn} {c : Col} {a : Agg} {v : Value} (ha : ∀ res, Agg.Ev M x o a rows res ↔ res = .ok v) : ∀ {as : List (Col × Agg)} {res},
    Aggs.Ev M x o (as ++ [(c, a)]) rows res ↔ (∃ vs, Aggs.Ev M x o as rows (.ok vs) ∧ res = .ok (vs ++ [v])) ∨ ∃ e, Aggs.Ev M x o as rows (.error e) ∧ res = .error e := by
  intro as
  induction as with
  | nil =>
    intro res
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases h2; cases (ha _).1 h1; exact .inl ⟨[], .nil, rfl⟩
      | err h1 h2 => cases List.mem_singleton.1 h1; cases (ha _).1 h2
    · rintro (⟨vs, h, rfl⟩ | ⟨e, h, -⟩)
      · cases h; exact .cons ((ha _).2 rfl) .nil
      · cases h with | err h _ => cases h
  | cons b as ih =>
    intro res
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        rcases ih.1 h2 with ⟨vs, h3, h4⟩ | ⟨e, -, h4⟩
        · cases h4; exact .inl ⟨_, .cons h1 h3, rfl⟩
        · cases h4
      | err h1 h2 =>
        rcases List.mem_append.1 (List.cons_append ▸ h1 : _ ∈ (b :: as) ++ [(c, a)]) with h1 | h1
        · exact .inr ⟨_, .err h1 h2, rfl⟩
        · cases List.mem_singleton.1 h1; cases (ha _).1 h2
    · rintro (⟨vs, h, rfl⟩ | ⟨e, h, rfl⟩)
      · cases h with | cons h1 h2 => exact .cons h1 (ih.2 (.inl ⟨_, h2, rfl⟩))
      · cases h with | err h1 h2 => exact .err (List.mem_append_left _ h1) h2

private theorem of_last : ∀ {ids : List ColId} {vs : List Value} {n : ColId} {v : Value}, vs.length = ids.length → n ∉ ids →
    Asn.of (ids ++ [n]) (vs ++ [v]) n = some v ∧ ∀ i, i ≠ n → Asn.of (ids ++ [n]) (vs ++ [v]) i = Asn.of ids vs i
  | [], [], n, v, _, _ => ⟨by simp [Asn.of], fun i hi => by simp [Asn.of, hi]⟩
  | j :: ids, u :: vs, n, v, hl, hn => by
    simp only [List.mem_cons, not_or] at hn
    obtain ⟨h1, h2⟩ := of_last (v := v) (Nat.succ.inj hl) hn.2
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [List.cons_append, Asn.of, hn.1, ite_false]; exact h1
    · simp only [List.cons_append, Asn.of, h2 i hi]

private theorem above_all : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl max m ∧ ∀ i ∈ l, i ≤ l.foldl max m
  | [], m => ⟨by simp, by simp⟩
  | j :: l, m => by
    obtain ⟨h1, h2⟩ := above_all l (max m j)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h2⟩

/-- 題名: GROUPING SETS の総計は、入力に行があれば必ず 1 行で、入力に行が無ければ、1 行のことも、行の無いこともある

**The union of `GROUPING SETS`, `ROLLUP` and `CUBE` permits for the empty set what an aggregation without keys gives, and, for no input row only, also no row.**
No outcome is lost and none is added: an error is one of the input or of an aggregate that the author wrote, never one of the added column.

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `cols` — 渡す列。どれも集約の列
* `input` — 集約の入力
* `aggs` — 作成者の書いた集約
* `res` — 許される結果 -/
theorem openTotal_iff {D : Decls} (hD : D.TotalsOwn) {w : Core.World} {node : String} {cols : List Col} {input : Scan} {aggs : List (Col × Agg)}
    (hc : ∀ c ∈ cols, c.id ∈ aggs.map (·.1.id)) {res : Except Core.Err (List Asn)} :
    Scan.Ev (meaning D w node) x o (openTotal cols input aggs) res ↔
      (∃ e, res = .error e ∧ (Scan.Ev (meaning D w node) x o input (.error e) ∨
        ∃ rows, Scan.Ev (meaning D w node) x o input (.ok rows) ∧ Aggs.Ev (meaning D w node) x o aggs rows (.error e))) ∨
      ∃ rows vs, Scan.Ev (meaning D w node) x o input (.ok rows) ∧ Aggs.Ev (meaning D w node) x o aggs rows (.ok vs) ∧
        (res = .ok [(Asn.of (aggs.map (·.1.id)) vs).only (⟨cols, false, []⟩ : Head).ids] ∨ (rows = [] ∧ res = .ok [])) := by
  let n : ColId := (aggs.map (·.1.id)).foldl max 0 + 1
  let c : Col := ⟨n, "$grouping", "$some", .simple "INT64"⟩
  have hn : n ∉ aggs.map (·.1.id) := fun h => by have := (above_all (aggs.map (·.1.id)) 0).2 n h; omega
  have hflag : ∀ (rows : List Asn), (if rows.isEmpty then none else some (Core.Datum.int 1) : Value) = if !rows.isEmpty then some (.int 1) else none := fun rows => by
    cases rows <;> rfl
  -- The aggregation with the added column.
  let agg : Scan := .aggregate ⟨cols ++ [c], false, []⟩ input [] (aggs ++ [(c, totalMark)])
  let row (rows : List Asn) (vs : List Value) : Asn :=
    ((Asn.of [] []).with (.of (aggs.map (·.1.id) ++ [n]) (vs ++ [if rows.isEmpty then none else some (.int 1)]))).only ((⟨cols, false, []⟩ : Head).ids ++ [n])
  have zipped : ∀ rows : List Asn, (((rows.zip (rows.map fun _ => ([] : List Value))).filter fun r => r.2 = []).map (·.1)) = rows := fun rows => by
    induction rows with
    | nil => rfl
    | cons r rs ih => simpa using ih
  have ids : (aggs ++ [(c, totalMark)]).map (·.1.id) = aggs.map (·.1.id) ++ [n] := by rw [List.map_append]; rfl
  have head : (⟨cols ++ [c], false, []⟩ : Head).ids = (⟨cols, false, []⟩ : Head).ids ++ [n] := by
    simp only [Head.ids, Head.cols, kept, List.filter_append, List.map_append]; rfl
  have aggOk : ∀ l, Scan.Ev (meaning D w node) x o agg (.ok l) ↔ ∃ rows vs, Scan.Ev (meaning D w node) x o input (.ok rows) ∧
      Aggs.Ev (meaning D w node) x o aggs rows (.ok vs) ∧ l = [row rows vs] := fun l => by
    constructor
    · intro h
      replace h : Scan.Ev (meaning D w node) x o (.aggregate ⟨cols ++ [c], false, []⟩ input [] (aggs ++ [(c, totalMark)])) (.ok l) := h
      cases h with
      | aggregate h1 h2 h3 h4 h5 =>
        cases no_keys.1 h2
        cases (show _ = [[]] from h3)
        cases h4 with
        | cons h6 h7 =>
          cases h7
          rw [zipped] at h6
          rcases (aggs_last fun _ => totalMark_iff hD).1 h6 with ⟨vs, h8, h9⟩ | ⟨e, -, h9⟩
          · cases h9
            refine ⟨_, vs, h1, h8, ?_⟩
            have := List.perm_singleton.1 (show l.Perm _ from h5)
            rw [this, head, ids]; rfl
          · cases h9
    · rintro ⟨rows, vs, h1, h2, rfl⟩
      refine .aggregate h1 (no_keys.2 rfl) (show [[]] = [[]] from rfl) (.cons (vs := vs ++ [if rows.isEmpty then none else some (.int 1)]) ?_ .nil) ?_
      · rw [zipped]; exact (aggs_last fun _ => totalMark_iff hD).2 (.inl ⟨vs, h2, rfl⟩)
      · show List.Perm _ _
        rw [head, ids]; exact .refl _
  have aggError : ∀ e, Scan.Ev (meaning D w node) x o agg (.error e) ↔ Scan.Ev (meaning D w node) x o input (.error e) ∨
      ∃ rows, Scan.Ev (meaning D w node) x o input (.ok rows) ∧ Aggs.Ev (meaning D w node) x o aggs rows (.error e) := fun e => by
    constructor
    · intro h
      replace h : Scan.Ev (meaning D w node) x o (.aggregate ⟨cols ++ [c], false, []⟩ input [] (aggs ++ [(c, totalMark)])) (.error e) := h
      cases h with
      | keyErr _ h => cases no_keys.1 h
      | aggErr h1 h2 h3 h4 =>
        cases no_keys.1 h2
        cases (show _ = [[]] from h3)
        cases h4 with
        | err h5 h6 =>
          cases List.mem_singleton.1 h5
          rw [zipped] at h6
          rcases (aggs_last fun _ => totalMark_iff hD).1 h6 with ⟨vs, -, h9⟩ | ⟨e, h8, h9⟩
          · cases h9
          · cases h9; exact .inr ⟨_, h1, h8⟩
      | input h1 h2 => cases List.mem_singleton.1 h1; exact .inl h2
    · rintro (h | ⟨rows, h1, h2⟩)
      · exact .input (List.mem_singleton.2 rfl) h
      · refine .aggErr h1 (no_keys.2 rfl) (show [[]] = [[]] from rfl) (.err (List.mem_singleton.2 rfl) ?_)
        rw [zipped]; exact (aggs_last fun _ => totalMark_iff hD).2 (.inr ⟨e, h2, rfl⟩)
  -- The condition on the one row.
  have keep : ∀ {rows vs res}, Aggs.Ev (meaning D w node) x o aggs rows (.ok vs) → (Expr.Ev (meaning D w node) x o (row rows vs) (openKeep c) res ↔
      res = .ok (some (.bool true)) ∨ (rows.isEmpty = true ∧ res = .ok none)) := fun {rows vs res} h => by
    have hl : vs.length = (aggs.map (·.1.id)).length := by rw [aggs_length h, List.length_map]
    have hr : row rows vs c.id = some (if !rows.isEmpty then some (.int 1) else none) := by
      simp only [row, Asn.only, Asn.with, c, List.mem_append, List.mem_singleton, or_true, ite_true, (of_last hl hn).1, Option.some_or, hflag]
    rw [openKeep_iff hD hr]
    simp
  have shown : ∀ {rows vs}, Aggs.Ev (meaning D w node) x o aggs rows (.ok vs) →
      (row rows vs).only (⟨cols, false, []⟩ : Head).ids = (Asn.of (aggs.map (·.1.id)) vs).only (⟨cols, false, []⟩ : Head).ids := fun {rows vs} h => by
    have hl : vs.length = (aggs.map (·.1.id)).length := by rw [aggs_length h, List.length_map]
    funext i
    simp only [row, Asn.only, Asn.with]
    split
    · rename_i hi
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
      have : d.id ≠ n := fun e => hn (e ▸ hc d (List.mem_filter.1 hd).1)
      rw [(of_last hl hn).2 _ this, ite_eq_left (List.mem_append_left _ hi)]
      simp [Asn.of, Asn.empty]
    · rfl
  show Scan.Ev _ x o (.filter ⟨cols, false, []⟩ agg (openKeep c)) res ↔ _
  constructor
  · intro h
    cases res with
    | error e =>
      rcases filter_err.1 h with h | ⟨l, h1, r, hr, h2⟩
      · exact .inl ⟨e, rfl, (aggError e).1 h⟩
      · obtain ⟨rows, vs, -, h4, rfl⟩ := (aggOk l).1 h1
        cases List.mem_singleton.1 hr
        rcases (keep h4).1 h2 with h2 | ⟨-, h2⟩ <;> cases h2
    | ok l' =>
      cases h with
      | filter h1 h2 h3 =>
        obtain ⟨rows, vs, h4, h5, rfl⟩ := (aggOk _).1 h1
        refine .inr ⟨rows, vs, h4, h5, ?_⟩
        cases h2 with
        | yes _ h7 =>
          cases h7
          refine .inl (congrArg Except.ok ?_)
          rw [List.perm_singleton.1 (show l'.Perm _ from h3), shown h5]
        | no h6 h7 h8 =>
          cases h8
          rcases (keep h5).1 h6 with h6 | ⟨h6, -⟩
          · cases h6; exact absurd rfl h7
          · exact .inr ⟨List.isEmpty_iff.1 h6, by rw [List.Perm.eq_nil (show l'.Perm [] from h3)]⟩
  · rintro (⟨e, rfl, h⟩ | ⟨rows, vs, h1, h2, h3⟩)
    · exact filter_err.2 (.inl ((aggError e).2 h))
    · have ha := (aggOk _).2 ⟨rows, vs, h1, h2, rfl⟩
      rcases h3 with rfl | ⟨rfl, rfl⟩
      · refine .filter ha (.yes ((keep h2).2 (.inl rfl)) .nil) ?_
        rw [← shown h2]; exact List.Perm.refl _
      · exact .filter ha (.no ((keep h2).2 (.inr ⟨rfl, rfl⟩)) (by simp) .nil) (List.Perm.refl _)

/-- 意味: 総計の行。集約の値 `vs` と、集約の入力から計算しない列の値（`outsideSet`）を、渡す列にそろえたもの。 -/
def totalRow (h : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (calls : List (Col × Col)) (set : List Col) (vs : List Value) : Asn :=
  (((Asn.of (aggs.map (·.1.id)) vs).only (⟨h.all.filter (aggs.map (·.1)).contains, false, []⟩ : Head).ids).with
    (.of ((outsideSet h keys calls set).map (·.1.id)) ((outsideSet h keys calls set).map fun c => c.2.map .int))).only (⟨h.all, false, []⟩ : Head).ids

/-- 題名: キーの無い集合による集約が渡すのは、入力に行があれば必ず総計の 1 行で、入力に行が無ければ、総計の 1 行のことも、行の無いこともある

**What `GROUPING SETS`, `ROLLUP` and `CUBE` deliver for the empty set**, with the keys as NULL and the values of `GROUPING`: `openTotal_iff`, said of the query that the union has for it.

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `h` — 集約の渡す列
* `input` — 集約の入力
* `keys`、`aggs`、`calls` — キー、作成者の書いた集約、`GROUPING` の呼び出し
* `set` — グループ化の集合。キーを含まない
* `res` — 許される結果 -/
theorem groupedTotal_iff {D : Decls} (hD : D.TotalsOwn) {w : Core.World} {node : String} {h : Head} {input : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)}
    {calls : List (Col × Col)} {set : List Col} (hk : ∀ k ∈ keys, k.1 ∉ set) {res : Except Core.Err (List Asn)} :
    Scan.Ev (meaning D w node) x o (groupedBy h input keys aggs calls set) res ↔
      (∃ e, res = .error e ∧ (Scan.Ev (meaning D w node) x o input (.error e) ∨
        ∃ rows, Scan.Ev (meaning D w node) x o input (.ok rows) ∧ Aggs.Ev (meaning D w node) x o aggs rows (.error e))) ∨
      ∃ rows vs, Scan.Ev (meaning D w node) x o input (.ok rows) ∧ Aggs.Ev (meaning D w node) x o aggs rows (.ok vs) ∧
        (res = .ok [totalRow h keys aggs calls set vs] ∨ (rows = [] ∧ res = .ok [])) := by
  have h0 : keys.filter (set.contains ·.1) = [] := List.filter_eq_nil_iff.2 fun k hm => by simpa using hk k hm
  have hs : groupedBy h input keys aggs calls set = .project ⟨h.all, false, []⟩ ((outsideSet h keys calls set).map fun c => (c.1, outsideExpr c))
      (openTotal (h.all.filter (aggs.map (·.1)).contains) input aggs) := by
    unfold groupedBy
    dsimp only
    rw [h0]; rfl
  have hc : ∀ c ∈ h.all.filter (aggs.map (·.1)).contains, c.id ∈ aggs.map (·.1.id) := fun c hm => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 (List.mem_filter.1 hm).2)
    exact List.mem_map_of_mem ha
  have lits : ∀ (l : List (Col × Option Int)) (r : Asn), Core.Each (Is (meaning D w node) x o r) (l.map outsideExpr) (l.map fun c => c.2.map .int) := fun l r => by
    induction l with
    | nil => trivial
    | cons c l ih =>
      refine ⟨?_, ih⟩
      obtain ⟨c, v⟩ := c
      cases v <;> exact is_lit rfl
  have outs : ∀ (r : Asn) (y : Except Core.Err (List Value)), Exprs.Ev (meaning D w node) x o r (((outsideSet h keys calls set).map fun c => (c.1, outsideExpr c)).map (·.2)) y ↔
      y = .ok ((outsideSet h keys calls set).map fun c => c.2.map .int) := fun r y => by
    rw [List.map_map]
    exact exprs_is (lits _ r) y
  have idsEq : ((outsideSet h keys calls set).map fun c => (c.1, outsideExpr c)).map (·.1.id) = (outsideSet h keys calls set).map (·.1.id) := by rw [List.map_map]; rfl
  rw [hs]
  cases res with
  | error e =>
    rw [project_err, openTotal_iff hD hc]
    constructor
    · rintro (h1 | ⟨l, -, r, -, h2⟩)
      · rcases h1 with h1 | ⟨_, _, _, _, h1 | ⟨_, h1⟩⟩
        · exact .inl h1
        · cases h1
        · cases h1
      · cases (outs r _).1 h2
    · rintro (h1 | ⟨_, _, _, _, h1 | ⟨_, h1⟩⟩)
      · exact .inl (.inl h1)
      · cases h1
      · cases h1
  | ok l' =>
    have deliv : ∀ k : List Asn, Delivered ⟨h.all, false, []⟩ k l' ↔ l'.Perm (k.map (Asn.only (⟨h.all, false, []⟩ : Head).ids)) := fun k => Iff.rfl
    constructor
    · intro h1
      cases h1 with
      | project h1 h2 h3 =>
        have h2 := computed_ok.1 h2
        rw [deliv] at h3
        rcases (openTotal_iff hD hc).1 h1 with ⟨_, h4, _⟩ | ⟨rows, vs, h4, h5, h6 | ⟨h7, h6⟩⟩
        · cases h4
        · cases h6
          refine .inr ⟨rows, vs, h4, h5, .inl ?_⟩
          rename_i k
          cases k with
          | cons r k =>
            cases k with
            | nil =>
              obtain ⟨⟨_, h8, h9⟩, -⟩ := h2
              cases (outs _ _).1 h8
              rw [List.perm_singleton.1 h3, h9, idsEq]; rfl
        · cases h6
          rename_i k
          cases k with
          | nil => rw [List.perm_nil.1 h3]; exact .inr ⟨rows, vs, h4, h5, .inr ⟨h7, rfl⟩⟩
    · rintro (⟨_, h1, _⟩ | ⟨rows, vs, h3, h4, h1 | ⟨h5, h1⟩⟩)
      · cases h1
      · cases h1
        refine .project ((openTotal_iff hD hc).2 (.inr ⟨rows, vs, h3, h4, .inl rfl⟩)) (computed_ok.2 (each_one ⟨_, (outs _ _).2 rfl, rfl⟩)) ((deliv _).2 ?_)
        rw [idsEq]; exact .refl _
      · cases h1
        exact .project ((openTotal_iff hD hc).2 (.inr ⟨rows, vs, h3, h4, .inr ⟨h5, rfl⟩⟩)) .nil ((deliv _).2 (.refl _))

end

end Flowtract.GoogleSql.Tree
