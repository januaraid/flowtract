import Flowtract.GoogleSql.Tree.PlainPivot
import Flowtract.GoogleSql.Tree.PlainSample
import Flowtract.GoogleSql.Tree.Script.Simple
import Flowtract.GoogleSql.Tree.RealScan

/-!
# Flowtract.GoogleSql.Tree.Answered — the rows a materialized view gives

BigQuery answers a query on a materialized view with rows it stored, with rows it computes again, or with both. Storing changes two kinds of
values (`Core.Datum.write`): a NULL array becomes an empty one, and the FLOAT64 -0.0 becomes 0.0. So in such a column each value, each time it is read, may be either
one. The query of the view is written here with a column that says so: `IF(RAND() < 0.5, <the value as stored>, <the value>)`.

An array with a NULL element cannot be stored. That is a failure of the computation that makes the view, which is a node of its own (`Stage.cached`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each)

theorem _root_.Flowtract.GoogleSql.Core.Datum.writeElems_asIs {t : SqlType} (ht : t.storedAsIs = true) : ∀ {xs ys : List (Option Core.Datum)},
    Core.Datum.writeElems xs t = some ys → ys = xs
  | [], ys, h => by unfold Core.Datum.writeElems at h; cases h; rfl
  | none :: _, ys, h => by unfold Core.Datum.writeElems at h; cases h
  | some d :: xs, ys, h => by
    unfold Core.Datum.writeElems at h
    rw [Core.Datum.write_asIs d t ht] at h
    cases g : Core.Datum.writeElems xs t with
    | none => rw [g] at h; cases h
    | some zs => rw [g] at h; cases h; rw [Core.Datum.writeElems_asIs ht g]

/-- 意味: 型 `t` の値 `v` を、保存した後に読んだ値。NULL の配列は空の配列に、FLOAT64 の `-0` は `0` になる。保存できない値（NULL の要素を持つ配列）は、そのまま。 -/
def keptAs (t : SqlType) (v : Value) : Value :=
  match v with
  | none => t.writtenNull
  | some d => some ((d.write t).getD d)

/-- `c = 0.0` is TRUE for both zeros.

意味: 列 `c` の値を、保存した後に読んだ値にする式。FLOAT64 の列では `IF(c = 0.0, 0.0, c)`、配列の列では `IFNULL(c, [])`。保存しても変わらない型では「なし」。 -/
def storedCol (c : Col) : Option Expr :=
  let zero : Expr := .lit (.simple "DOUBLE") (.double 0) false 0
  match c.type.sql? with
  | some .float64 => some (.call (builtin "if") c.type [.call (builtin "$equal") boolTy [.col c false, zero], zero, .col c false])
  | some (.array _) => some (.call (builtin "ifnull") c.type [.col c false, .call (builtin "$make_array") c.type []])
  | _ => none

/-- 意味: 保存した値と、計算し直した値の、どちらを読んだかが決まらない列を、`storedCol` で書けること。型が、保存しても変わらないか、FLOAT64 か、
保存しても変わらない型の配列であること。STRUCT の中の配列や FLOAT64 と、FLOAT64 の配列は、書けない。 -/
def answerable : SqlType → Bool
  | .float64 => true
  | .array t => t.storedAsIs
  | t => t.storedAsIs

/-- 意味: 列 `c` の値か、それを保存した後に読んだ値の、どちらかになる式。どちらになるかは決まらない。保存しても変わらない型では「なし」。 -/
def eitherCol (c : Col) : Option Expr := (storedCol c).map fun e => .call (builtin "if") c.type [coin, e, .col c false]

/-- 意味: 出力の列 `cs` のうち、`eitherCol` で書き替える列のための新しい列と、その式。番号は `b` から順に付ける。 -/
def answerCols (b : Nat) : List (String × Col) → List (Col × Expr)
  | [] => []
  | c :: cs => match eitherCol c.2 with
    | none => answerCols b cs
    | some e => (⟨b, "$answered", c.1, c.2.type⟩, e) :: answerCols (b + 1) cs

/-- 意味: `answerCols` の列を、もとの列の代わりに置いた出力の列。 -/
def answerOut (b : Nat) : List (String × Col) → List (String × Col)
  | [] => []
  | c :: cs => match eitherCol c.2 with
    | none => c :: answerOut b cs
    | some _ => (c.1, ⟨b, "$answered", c.1, c.2.type⟩) :: answerOut (b + 1) cs

/-- 意味: 問い合わせの出力の列が、どれも、保存しても値の変わらない型か、`storedCol` で書けない型であること。このとき `Stmt.answered` は文を替えない。 -/
def Stmt.steady (s : Stmt) : Bool := s.output.all fun c => (storedCol c.2).isNone

/-- 意味: マテリアライズドビューの問い合わせ `s` を、読む側が、保存した行と計算し直した行のどちらを受け取ってもよいものにしたもの。保存で変わりうる型の
出力の列を、`eitherCol` の列に替え、結果は値を変えずに渡す。そのような列が無ければ、同じ文。 -/
def Stmt.answered (s : Stmt) : Stmt :=
  if s.steady then s else
    let b := above (s.scan.head.all.map (·.id))
    { asRead := true
      output := answerOut b s.output
      scan := .project ⟨s.scan.head.all ++ (answerCols b s.output).map (·.1), false, []⟩ (answerCols b s.output) s.scan }

/-- 題名: 保存しても変わらない型の列だけのマテリアライズドビューでは、問い合わせは元のままである

変数:
* `s` — マテリアライズドビューの問い合わせ文 -/
theorem Stmt.answered_same {s : Stmt} (h : s.steady = true) : s.answered = s := ite_eq_left h

/-- 意味: `eitherCol` の使う関数の名前。 -/
def answerNames : List String := ["$equal", "ifnull", "$make_array", "if", "$less", "rand"]

variable {D : Decls} {w : Core.World} {node : String} {x : Ctx} {o r : Asn}

set_option maxRecDepth 8000 in
theorem Leaf.equal (h : Extern.leaves D.externs (builtin "$equal") = true) : Leaf D (builtin "$equal") .eq :=
  ⟨leaf_of h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

section
variable (h : ∀ n ∈ answerNames, Extern.leaves D.externs (builtin n) = true)

include h in
private theorem still (n : String) (hn : n ∈ answerNames) {t : Ty} {as : List Expr} (ha : ∀ a ∈ as, ∀ p, ¬ Apart (meaning D w node) a p) :
    ∀ p, ¬ Apart (meaning D w node) (.call (builtin n) t as) p := fun p hp => by
  cases hp with
  | extern h1 => exact nomatch (congrArg Option.isSome (leaf_of (h n hn))).symm.trans h1.2
  | call h1 h2 => exact ha _ (List.mem_filter.1 h1).1 _ h2

include h in
/-- 題名: 書き加えた列の値は、もとの値か、それを保存した後に読んだ値のどちらかであり、どちらもありうる

エラーになることは無い。プロジェクトが、使う関数の名前で外部の処理を宣言していないことを仮定する。宣言していれば、変換が断る。

変数:
* `c` — 出力の列。例: `rate`
* `t` — 列の型。例: FLOAT64
* `v` — 計算した値。例: `-0.0`
* `e` — 書き加えた列の式 -/
theorem eitherCol_ev {c : Col} {t : SqlType} {v : Value} {e : Expr} (ht : c.type.sql? = some t) (he : eitherCol c = some e) (ha : answerable t = true)
    (hr : r c.id = some v) (hv : v.HasType t) {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r e res ↔ res = .ok v ∨ res = .ok (keptAs t v) := by
  have hcol : Settled (meaning D w node) x o r (.col c false) v := col_settled hr
  have stillCol : ∀ p, ¬ Apart (meaning D w node) (.col c false) p := nofun
  have two : ∀ {a b : Expr}, (∀ p, ¬ Apart (meaning D w node) a p) → (∀ p, ¬ Apart (meaning D w node) b p) →
      ∀ q ∈ [a, b], ∀ p, ¬ Apart (meaning D w node) q p := fun ha hb q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ha
    · cases List.mem_singleton.1 hq; exact hb
  -- the value as it is stored
  have key : ∃ e', storedCol c = some e' ∧ Settled (meaning D w node) x o r e' (keptAs t v) ∧ ∀ p, ¬ Apart (meaning D w node) e' p := by
    obtain ⟨e', h1, -⟩ := Option.map_eq_some_iff.1 he
    refine ⟨e', h1, ?_⟩
    unfold storedCol at h1
    rw [ht] at h1
    dsimp only at h1
    split at h1
    · rename_i h2
      cases h2; cases h1
      have hz : Settled (meaning D w node) x o r (.lit (.simple "DOUBLE") (.double 0) false 0) (some (.float (.ofInt 0))) := lit_settled (by decide +kernel)
      have stillEq := still h "$equal" (by decide) (t := boolTy) (two stillCol (b := .lit (.simple "DOUBLE") (.double 0) false 0) nofun)
      have eq : ∀ {u : Value}, Core.Fn.app w.env .eq [v, some (.float (.ofInt 0))] = .ok u →
          Settled (meaning D w node) x o r (.call (builtin "$equal") boolTy [.col c false, .lit (.simple "DOUBLE") (.double 0) false 0]) u := fun hu res => by
        constructor
        · intro hv
          obtain ⟨vs, g1, g2⟩ | ⟨er, -, g1⟩ := leaf_ev (Leaf.equal (h "$equal" (by decide))) hv
          · cases (exprs_settled (es := [_, _]) (vs := [_, _]) ⟨hcol, hz, trivial⟩ _).1 g1
            exact g2.trans hu
          · cases (exprs_settled (es := [_, _]) (vs := [_, _]) ⟨hcol, hz, trivial⟩ _).1 g1
        · rintro rfl
          exact hu ▸ leaf_ok (Leaf.equal (h "$equal" (by decide))) (by rfl) ((exprs_settled (es := [_, _]) (vs := [_, _]) ⟨hcol, hz, trivial⟩ _).2 rfl)
      refine ⟨fun res => ?_, still h "if" (by decide) fun q hq => ?_⟩
      · -- `IF(c = 0.0, 0.0, c)`
        have pick : ∀ {u : Value}, Core.Fn.app w.env .eq [v, some (.float (.ofInt 0))] = .ok u → u.isBoolish = true →
            (keptAs .float64 v = if u = some (.bool true) then some (.float (.ofInt 0)) else v) →
            (Expr.Ev (meaning D w node) x o r (.call (builtin "if") c.type
              [.call (builtin "$equal") boolTy [.col c false, .lit (.simple "DOUBLE") (.double 0) false 0], .lit (.simple "DOUBLE") (.double 0) false 0,
                .col c false]) res ↔ res = .ok (keptAs .float64 v)) := fun {u} hu hb hk => by
          have hq := eq hu
          constructor
          · intro hv
            rcases if_ev rfl hv with ⟨g1, g⟩ | ⟨u', g1, g2, g | g⟩ | ⟨er, rfl, g | ⟨q, hq', s, g, -⟩⟩
            · cases (hq _).1 g1; rw [hk, ite_eq_left rfl]; exact (hz _).1 g
            · cases (hq _).1 g1; rw [hk, ite_eq_right g2]; exact (hcol _).1 g
            · cases (hq _).1 g1; rw [hb] at g; cases g
            · cases (hq _).1 g
            · exact absurd g (two (a := .lit (.simple "DOUBLE") (.double 0) false 0) nofun stillCol q hq' s)
          · rintro rfl
            by_cases g : u = some (.bool true)
            · rw [hk, ite_eq_left g]; exact .ifTrue rfl ((hq _).2 (by rw [g])) ((hz _).2 rfl)
            · rw [hk, ite_eq_right g]; exact .ifElse rfl ((hq _).2 rfl) g ((hcol _).2 rfl)
        cases v with
        | none => exact pick (u := none) rfl rfl (by simp [keptAs, SqlType.writtenNull])
        | some d =>
          cases d with
          | float m =>
            refine pick (u := some (.bool (m.beq (.ofInt 0)))) rfl rfl ?_
            simp only [keptAs, Core.Datum.write, Option.getD_some, Core.plusZero, Option.some.injEq, Core.Datum.bool.injEq]
            split <;> rfl
          | _ => exact (Core.hasType_some.1 hv).elim
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact stillEq
        · exact two (a := .lit (.simple "DOUBLE") (.double 0) false 0) nofun stillCol q hq
    · rename_i u h2
      cases h2; cases h1
      have hm : ∀ res, Expr.Ev (meaning D w node) x o r (.call (builtin "$make_array") c.type []) res ↔ res = .ok (some (.arr [])) := fun res => by
        constructor
        · intro hv
          obtain ⟨vs, g1, g2⟩ | ⟨er, -, g1⟩ := leaf_ev (Leaf.makeArray (h "$make_array" (by decide))) hv
          · cases (exprs_settled (es := []) (vs := []) trivial _).1 g1; exact g2
          · cases (exprs_settled (es := []) (vs := []) trivial _).1 g1
        · rintro rfl
          exact leaf_ok (Leaf.makeArray (h "$make_array" (by decide))) (vs := []) (by rfl) .nil
      have stillAll := two stillCol (still h "$make_array" (by decide) (t := c.type) (as := []) (by intro q hq; cases hq))
      have kept : keptAs (.array u) v = v.or (some (.arr [])) := by
        cases v with
        | none => rfl
        | some d =>
          cases d with
          | arr xs =>
            show some ((Core.Datum.write (.arr xs) (.array u)).getD (.arr xs)) = _
            unfold Core.Datum.write
            cases g : Core.Datum.writeElems xs u with
            | none => rfl
            | some ys => rw [Core.Datum.writeElems_asIs ha g]; rfl
          | _ => exact (Core.hasType_some.1 hv).elim
      refine ⟨fun res => ?_, still h "ifnull" (by decide) stillAll⟩
      rw [kept]
      constructor
      · intro hv
        generalize hn : Expr.call (builtin "ifnull") c.type _ = e at hv
        cases hv with
        | first _ g =>
          cases hn
          cases g with
          | found g => cases (hcol _).1 g; rfl
          | next g g' =>
            cases (hcol _).1 g
            cases g' with
            | found g => exact (hm _).1 g
            | next g _ => cases (hm _).1 g
            | err g => cases (hm _).1 g
          | err g => cases (hcol _).1 g
        | call g _ _ | callErr g _ | callForm g _ _ => cases hn; exact absurd (by decide) g
        | conn g _ _ => cases hn; rcases g with ⟨g, -⟩ | ⟨g, -⟩ <;> (first | unfold isAnd at g | unfold isOr at g) <;> exact absurd g (by decide)
        | connBad g _ _ _ => cases hn; rcases g with g | g <;> (first | unfold isAnd at g | unfold isOr at g) <;> exact absurd g (by decide)
        | ifTrue g _ _ | ifElse g _ _ _ | ifErr g _ | ifBad g _ _ | caseNo g _ | caseWith g _ _ | caseErr g _ => cases hn; try exact absurd g (by decide)
        | early _ g1 g2 _ => cases hn; exact absurd g2 (stillAll _ (List.mem_filter.1 g1).1 _)
        | _ => cases hn
      · rintro rfl
        refine .first (.inr rfl) ?_
        cases v with
        | none => exact .next ((hcol _).2 rfl) (.found ((hm _).2 rfl))
        | some d => exact .found ((hcol _).2 rfl)
    · cases h1
  obtain ⟨e', h1, h2, h3⟩ := key
  rw [eitherCol, h1] at he
  cases he
  have hc : ∀ p, ¬ Apart (meaning D w node) coin p := still h "$less" (by decide)
    (two (still h "rand" (by decide) (by intro q hq; cases hq)) nofun)
  have hcoin : ∀ {res}, Expr.Ev (meaning D w node) x o r coin res ↔ res = .ok (some (.bool true)) ∨ res = .ok (some (.bool false)) :=
    coin_ev (h "$less" (by decide)) (h "rand" (by decide))
  constructor
  · intro hv
    rcases if_ev rfl hv with ⟨-, g⟩ | ⟨u, g1, g2, g | g⟩ | ⟨er, rfl, g | ⟨q, hq, s, g, -⟩⟩
    · exact .inr ((h2 _).1 g)
    · exact .inl ((hcol _).1 g)
    · rcases hcoin.1 g1 with e | e <;> cases e <;> cases g
    · rcases hcoin.1 g with e | e <;> cases e
    · exact absurd g (two h3 stillCol q hq s)
  · rintro (rfl | rfl)
    · exact .ifElse rfl (hcoin.2 (.inr rfl)) (by simp) ((hcol _).2 rfl)
    · exact .ifTrue rfl (hcoin.2 (.inl rfl)) ((h2 _).2 rfl)

/-- 意味: 読んだ行 `us` が、計算した行 `vs` と、列ごとに、同じ値か、それを保存した後に読んだ値であること。`cs` は出力の列。 -/
def EitherRow : List (String × Col) → List Value → List Value → Prop
  | [], [], [] => True
  | c :: cs, v :: vs, u :: us => (u = v ∨ ∃ t, c.2.type.sql? = some t ∧ u = keptAs t v) ∧ EitherRow cs vs us
  | _, _, _ => False

/-- 意味: 行 `r` の出力の列 `cs` に、列の型の値があり、その型が `answerable` であること。 -/
def Answers (cs : List (String × Col)) (r : Asn) : Prop :=
  ∀ c ∈ cs, ∃ t v, c.2.type.sql? = some t ∧ answerable t = true ∧ r c.2.id = some v ∧ v.HasType t

private theorem kept_steady {c : Col} {t : SqlType} (hs : storedCol c = none) (ht : c.type.sql? = some t) (ha : answerable t = true) (v : Value) :
    keptAs t v = v := by
  have h1 : t.storedAsIs = true := by
    unfold storedCol at hs
    rw [ht] at hs
    cases t <;> first | exact ha | exact nomatch hs
  cases v with
  | none => cases t <;> first | rfl | (unfold storedCol at hs; rw [ht] at hs; exact nomatch hs)
  | some d => simp only [keptAs, Core.Datum.write_asIs d t h1, Option.getD_some]

include h in
private theorem no_error {r : Asn} {e : Err} : ∀ {cs : List (String × Col)} (b : Nat), Answers cs r → ¬ Exprs.Ev (meaning D w node) x o r ((answerCols b cs).map (·.2)) (.error e)
  | [], _, _, hv => by cases hv with | err h1 _ => cases h1
  | c :: cs, b, hr, hv => by
    obtain ⟨t, v, g1, g2, g3, g4⟩ := hr c (List.mem_cons_self ..)
    have ih := fun b => no_error (e := e) (cs := cs) b fun c hc => hr c (List.mem_cons_of_mem _ hc)
    unfold answerCols at hv
    split at hv
    · exact ih _ hv
    · rename_i e' he
      cases hv with
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · rcases (eitherCol_ev h g1 he g2 g3 g4).1 h2 with h | h <;> cases h
        · exact ih _ (.err h1 h2)

private theorem of_other {i j : ColId} {is : List ColId} {v : Value} {vs : List Value} {r : Asn} (hj : j ≠ i) :
    (r.with (.of (i :: is) (v :: vs))) j = (r.with (.of is vs)) j := by
  simp only [Asn.with, Asn.of, ite_eq_right hj]

private theorem of_below {j : ColId} {r : Asn} : ∀ {b : Nat} {cs : List (String × Col)} {vs : List Value}, j < b →
    (r.with (.of ((answerCols b cs).map (·.1.id)) vs)) j = r j
  | _, [], vs, _ => by cases vs <;> rfl
  | b, c :: cs, vs, hj => by
    unfold answerCols
    split
    · exact of_below hj
    · cases vs with
      | nil => rfl
      | cons v vs =>
        rw [List.map_cons, of_other (Nat.ne_of_lt hj)]
        exact of_below (Nat.lt_succ_of_lt hj)

include h in
/-- The values of the columns of one row. -/
private theorem row_iff {r : Asn} : ∀ {cs : List (String × Col)} {b : Nat} {us : List Value}, Answers cs r → (∀ c ∈ cs, c.2.id < b) →
    ((∃ vs, Exprs.Ev (meaning D w node) x o r ((answerCols b cs).map (·.2)) (.ok vs) ∧
        (r.with (.of ((answerCols b cs).map (·.1.id)) vs)).vals ((answerOut b cs).map (·.2.id)) = some us) ↔
      ∃ ws, r.vals (cs.map (·.2.id)) = some ws ∧ EitherRow cs ws us)
  | [], b, us, _, _ => by
    constructor
    · rintro ⟨vs, -, h2⟩
      cases h2; exact ⟨[], rfl, trivial⟩
    · rintro ⟨ws, h1, h2⟩
      cases h1
      cases us with
      | nil => exact ⟨[], .nil, rfl⟩
      | cons => exact h2.elim
  | c :: cs, b, us, hr, hb => by
    obtain ⟨t, v, g1, g2, g3, g4⟩ := hr c (List.mem_cons_self ..)
    have hr' : Answers cs r := fun c hc => hr c (List.mem_cons_of_mem _ hc)
    have hcb := hb c (List.mem_cons_self ..)
    have hb' : ∀ c ∈ cs, c.2.id < b := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have right : ∀ {us}, (∃ ws, r.vals ((c :: cs).map (·.2.id)) = some ws ∧ EitherRow (c :: cs) ws us) ↔
        ∃ u us', us = u :: us' ∧ (u = v ∨ u = keptAs t v) ∧ ∃ ws, r.vals (cs.map (·.2.id)) = some ws ∧ EitherRow cs ws us' := by
      intro us
      constructor
      · rintro ⟨ws, h1, h2⟩
        rw [vals_iff] at h1
        cases ws with
        | nil => cases h1
        | cons w0 ws =>
          obtain ⟨h3, h4⟩ := h1
          cases g3.symm.trans h3
          cases us with
          | nil => exact h2.elim
          | cons u us =>
            refine ⟨u, us, rfl, h2.1.imp id ?_, ws, vals_iff.2 h4, h2.2⟩
            rintro ⟨t', h5, h6⟩
            cases g1.symm.trans h5; exact h6
      · rintro ⟨u, us, rfl, h1, ws, h2, h3⟩
        exact ⟨v :: ws, vals_iff.2 ⟨g3, vals_iff.1 h2⟩, h1.imp id fun e => ⟨t, g1, e⟩, h3⟩
    rw [right]
    unfold answerCols answerOut
    cases he : eitherCol c.2 with
    | none =>
      have hk : keptAs t v = v := kept_steady (by unfold eitherCol at he; exact Option.map_eq_none_iff.1 he) g1 g2 v
      simp only [hk, or_self]
      constructor
      · rintro ⟨vs, h1, h2⟩
        rw [vals_iff] at h2
        cases us with
        | nil => cases h2
        | cons u us =>
          obtain ⟨h3, h4⟩ := h2
          rw [of_below hcb, g3] at h3
          cases h3
          exact ⟨v, us, rfl, rfl, (row_iff hr' hb').1 ⟨vs, h1, vals_iff.2 h4⟩⟩
      · rintro ⟨u, us', rfl, rfl, h1⟩
        obtain ⟨vs, h2, h3⟩ := (row_iff hr' hb').2 h1
        exact ⟨vs, h2, vals_iff.2 ⟨(of_below hcb).trans g3, vals_iff.1 h3⟩⟩
    | some e =>
      have hb2 : ∀ c ∈ cs, c.2.id < b + 1 := fun c hc => Nat.lt_succ_of_lt (hb' c hc)
      have tail : ∀ {v0 vs}, (r.with (.of (b :: (answerCols (b + 1) cs).map (·.1.id)) (v0 :: vs))).vals ((answerOut (b + 1) cs).map (·.2.id)) =
          (r.with (.of ((answerCols (b + 1) cs).map (·.1.id)) vs)).vals ((answerOut (b + 1) cs).map (·.2.id)) := fun {v0 vs} =>
        vals_congr fun i hi => of_other (out_ne (k := 0) hb' hi)
      simp only [List.map_cons]
      constructor
      · rintro ⟨vs, h1, h2⟩
        cases h1 with
        | cons h1 h3 =>
          rename_i v0 vs
          rw [vals_iff] at h2
          cases us with
          | nil => cases h2
          | cons u us =>
            obtain ⟨h4, h5⟩ := h2
            have : u = v0 := by simpa [Asn.with, Asn.of] using h4.symm
            subst this
            refine ⟨u, us, rfl, ?_, (row_iff hr' hb2).1 ⟨vs, h3, tail.symm.trans (vals_iff.2 h5)⟩⟩
            exact ((eitherCol_ev h g1 he g2 g3 g4).1 h1).imp Except.ok.inj Except.ok.inj
      · rintro ⟨u, us', rfl, h1, h2⟩
        obtain ⟨vs, h3, h4⟩ := (row_iff hr' hb2).2 h2
        refine ⟨u :: vs, .cons ((eitherCol_ev h g1 he g2 g3 g4).2 (h1.imp (congrArg _) (congrArg _))) h3, vals_iff.2 ⟨?_, vals_iff.1 (tail.trans h4)⟩⟩
        simp [Asn.with, Asn.of]
where
  out_ne : ∀ {cs : List (String × Col)} {b k : Nat} {i : ColId}, (∀ c ∈ cs, c.2.id < b) → i ∈ (answerOut (b + 1 + k) cs).map (·.2.id) → i ≠ b
    | [], _, _, _, _, hi => by cases hi
    | c :: cs, b, k, i, hb, hi => by
      have hb' : ∀ c ∈ cs, c.2.id < b := fun c hc => hb c (List.mem_cons_of_mem _ hc)
      unfold answerOut at hi
      split at hi
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Nat.ne_of_lt (hb c (List.mem_cons_self ..))
        · exact out_ne hb' hi
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Nat.ne_of_gt (by show b < b + 1 + k; omega)
        · exact out_ne (k := k + 1) hb' hi

private theorem each_split {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} : ∀ {l : List α} {n : List γ},
    Each (fun a c => ∃ b, R a b ∧ S b c) l n → ∃ m, Each R l m ∧ Each S m n
  | [], [], _ => ⟨[], trivial, trivial⟩
  | _ :: _, _ :: _, ⟨⟨b, h1, h2⟩, h⟩ => by
    obtain ⟨m, h3, h4⟩ := each_split h
    exact ⟨b :: m, ⟨h1, h3⟩, h2, h4⟩

private theorem computed_iff {cs : List (Col × Expr)} : ∀ {l k : List Asn}, Computed.Ev (meaning D w node) x o cs l (.ok k) ↔
    Each (fun r r' => ∃ vs, Exprs.Ev (meaning D w node) x o r (cs.map (·.2)) (.ok vs) ∧ r.with (.of (cs.map (·.1.id)) vs) = r') l k
  | [], k => by
    constructor
    · intro h; cases h; exact trivial
    · intro h
      cases k with
      | nil => exact .nil
      | cons => exact h.elim
  | r :: l, k => by
    constructor
    · intro h; cases h with | cons h1 h2 => exact ⟨⟨_, h1, rfl⟩, computed_iff.1 h2⟩
    · intro h
      cases k with
      | nil => exact h.elim
      | cons => obtain ⟨⟨vs, h1, rfl⟩, h2⟩ := h; exact .cons h1 (computed_iff.2 h2)

private theorem computed_fails {cs : List (Col × Expr)} {e : Err} : ∀ {l : List Asn}, Computed.Ev (meaning D w node) x o cs l (.error e) →
    ∃ r ∈ l, Exprs.Ev (meaning D w node) x o r (cs.map (·.2)) (.error e)
  | _, .err h1 h2 => ⟨_, h1, h2⟩

private theorem steady_row {r : Asn} : ∀ {cs : List (String × Col)} {ws us : List Value}, (∀ c ∈ cs, storedCol c.2 = none) → Answers cs r →
    r.vals (cs.map (·.2.id)) = some ws → (EitherRow cs ws us ↔ us = ws)
  | [], ws, us, _, _, h => by cases h; cases us <;> simp [EitherRow]
  | c :: cs, ws, us, hs, hr, h => by
    rw [vals_iff] at h
    cases ws with
    | nil => cases h
    | cons w0 ws =>
      obtain ⟨t, v, g1, g2, g3, -⟩ := hr c (List.mem_cons_self ..)
      cases g3.symm.trans h.1
      cases us with
      | nil => simp [EitherRow]
      | cons u us =>
        have ih := steady_row (us := us) (fun c hc => hs c (List.mem_cons_of_mem _ hc)) (fun c hc => hr c (List.mem_cons_of_mem _ hc)) (vals_iff.2 h.2)
        have hk := kept_steady (hs c (List.mem_cons_self ..)) g1 g2 w0
        simp only [EitherRow, ih, List.cons.injEq, g1, Option.some.injEq, exists_eq_left', hk, or_self]

private theorem out_from {i : ColId} : ∀ {b : Nat} {cs : List (String × Col)}, i ∈ (answerOut b cs).map (·.2.id) →
    i ∈ cs.map (·.2.id) ∨ ∃ a ∈ answerCols b cs, a.1.id = i ∧ a.1.type.sql?.isSome = true
  | _, [], h => by cases h
  | b, c :: cs, h => by
    unfold answerOut at h
    unfold answerCols
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · exact (out_from h).imp (List.mem_cons_of_mem _) id
    · rename_i e he
      rcases List.mem_cons.1 h with rfl | h
      · refine .inr ⟨_, List.mem_cons_self .., rfl, ?_⟩
        show c.2.type.sql?.isSome = true
        cases ht : c.2.type.sql? with
        | some => rfl
        | none => unfold eitherCol storedCol at he; rw [ht] at he; cases he
      · exact (out_from h).imp (List.mem_cons_of_mem _) fun ⟨a, h1, h2⟩ => ⟨a, List.mem_cons_of_mem _ h1, h2⟩

variable {T : Tables} {s : Stmt}

include h in
/-- 題名: 書き替えた問い合わせに許される結果は、もとの問い合わせに許される結果の行の、保存で変わりうる値のそれぞれを、そのままにするか、保存した後の値に替えたもののすべてである

どの行のどの列が保存した値であるかは、1 つずつ別に選べる。BigQuery が、保存した行と計算し直した行を合わせて答えるときの値は、この中にある。書き替えたことで
エラーは増えも減りもしない。

述べていないこと: BigQuery が、NULL の配列と FLOAT64 の `-0` のほかは、計算した行のとおりに答えること（信頼境界）。NULL の要素を持つ配列を保存できないこと。これは、
作成と更新の計算が失敗することとして、モデルに別に載る（`Stage.cached`）。

変数:
* `D`、`w`、`node` — 解析木の宣言、世界、ノードの名前
* `T` — 文が読むテーブル
* `s` — マテリアライズドビューの問い合わせ文。例: 商品ごとの平均の値引き率（FLOAT64）
* `res` — 結果（行の並びかエラー） -/
theorem Stmt.answered_ev (hout : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids)
    (hr : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty s.scan (.ok l) → ∀ r ∈ l, Answers s.output r) (res : Except Err (List (List Value))) :
    Stmt.Ev (meaning D w node) T s.answered res ↔ match res with
      | .ok t => ∃ t₀, Stmt.Ev (meaning D w node) T s (.ok t₀) ∧ Each (EitherRow s.output) t₀ t
      | .error e => Stmt.Ev (meaning D w node) T s (.error e) := by
  cases hs : s.steady with
  | true =>
    rw [Stmt.answered_same hs]
    have hc : ∀ c ∈ s.output, storedCol c.2 = none := fun c hc => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hs c hc)
    cases res with
    | error e => exact .rfl
    | ok t =>
      have same : ∀ {t₀ t}, Stmt.Ev (meaning D w node) T s (.ok t₀) → (Each (EitherRow s.output) t₀ t ↔ t = t₀) := by
        rintro t₀ t (⟨h1, h2, h3⟩)
        have key : ∀ ws ∈ t₀, ∃ r, Answers s.output r ∧ r.vals (s.output.map (·.2.id)) = some ws := fun ws hw => by
          obtain ⟨r, h4, h5⟩ := Each.to_mem (Each.flip (mapM_some.1 h2)) ws (h3.mem_iff.1 hw)
          exact ⟨r, hr _ h1 r h4, h5⟩
        clear h3
        revert t
        induction t₀ with
        | nil => intro t; cases t <;> simp [Each]
        | cons ws t₀ ih =>
          intro t
          obtain ⟨r, h4, h5⟩ := key ws (List.mem_cons_self ..)
          cases t with
          | nil => simp [Each]
          | cons us t => simp only [Each, steady_row hc h4 h5, ih fun ws hw => key ws (List.mem_cons_of_mem _ hw), List.cons.injEq]
      exact ⟨fun h1 => ⟨t, h1, (same h1).2 rfl⟩, fun ⟨t₀, h1, h2⟩ => (same h1).1 h2 ▸ h1⟩
  | false =>
    unfold Stmt.answered
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    generalize hb : above (s.scan.head.all.map (·.id)) = b
    have below : ∀ c ∈ s.output, c.2.id < b := fun c hc => hb ▸ above_gt (by
      obtain ⟨d, h1, h2⟩ := List.mem_map.1 (hout c hc)
      exact List.mem_map.2 ⟨d, (List.mem_filter.1 h1).1, h2⟩)
    generalize hh : (⟨s.scan.head.all ++ (answerCols b s.output).map (·.1), false, []⟩ : Head) = hd
    -- every column of the output is one the new scan passes on
    have shown : ∀ i ∈ (answerOut b s.output).map (·.2.id), i ∈ hd.ids := fun i hi => by
      subst hh
      rcases out_from hi with h1 | ⟨a, h1, h2, h3⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
        obtain ⟨d, h2, h3⟩ := List.mem_map.1 (hout c hc)
        obtain ⟨h4, h5⟩ := List.mem_filter.1 h2
        exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_append_left _ h4, h5⟩, h3⟩
      · exact List.mem_map.2 ⟨a.1, List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem h1), h3⟩, h2⟩
    have only : ∀ r : Asn, (r.only hd.ids).vals ((answerOut b s.output).map (·.2.id)) = r.vals ((answerOut b s.output).map (·.2.id)) := fun r =>
      vals_congr fun i hi => by simp only [Asn.only, ite_eq_left (shown i hi)]
    cases res with
    | error e =>
      constructor
      · intro hv
        cases hv with
        | err hv =>
          cases hv with
          | projectErr h1 h2 =>
            obtain ⟨r, h3, h4⟩ := computed_fails h2
            exact (no_error h _ (hr _ h1 r h3) h4).elim
          | input h1 h2 => cases List.mem_singleton.1 h1; exact .err h2
      · intro hv
        cases hv with
        | err hv => exact .err (.input (List.mem_singleton_self _) hv)
    | ok t =>
      -- the rows of the new columns, one by one
      have rows : ∀ {l : List Asn} {us : List (List Value)}, (∀ r ∈ l, Answers s.output r) →
          ((∃ k, Computed.Ev (meaning D w node) (.mk T []) .empty (answerCols b s.output) l (.ok k) ∧
              (k.map (Asn.only hd.ids)).mapM (Asn.vals · ((answerOut b s.output).map (·.2.id))) = some us) ↔
            ∃ ws, l.mapM (Asn.vals · (s.output.map (·.2.id))) = some ws ∧ Each (EitherRow s.output) ws us) := by
        intro l us hl
        constructor
        · rintro ⟨k, h1, h2⟩
          rw [List.mapM_map] at h2
          have h3 := Each.comp (computed_iff.1 h1) (mapM_some.1 h2)
          obtain ⟨ws, h4, h5⟩ := each_split (Each.mono_mem (S := fun r u => ∃ v, r.vals (s.output.map (·.2.id)) = some v ∧ EitherRow s.output v u)
            (fun r hr' u ⟨r', ⟨vs, g1, g2⟩, g3⟩ => (row_iff h (hl r hr') below).1 ⟨vs, g1, by rw [g2]; exact (only r').symm.trans g3⟩) h3)
          exact ⟨ws, mapM_some.2 h4, h5⟩
        · rintro ⟨ws, h1, h2⟩
          obtain ⟨k, h3, h4⟩ := each_split
            (R := fun r r' => ∃ vs, Exprs.Ev (meaning D w node) (.mk T []) .empty r ((answerCols b s.output).map (·.2)) (.ok vs) ∧
              r.with (.of ((answerCols b s.output).map (·.1.id)) vs) = r')
            (S := fun (r' : Asn) (u : List Value) => r'.vals ((answerOut b s.output).map (·.2.id)) = some u)
            (Each.mono_mem (fun r hr' u h' => by
              obtain ⟨vs, g1, g2⟩ := (row_iff h (hl r hr') below).2 h'
              exact ⟨_, ⟨vs, g1, rfl⟩, g2⟩) (Each.comp (mapM_some.1 h1) h2))
          exact ⟨k, computed_iff.2 h3, by rw [List.mapM_map]; exact mapM_some.2 (Each.mono (fun r' u g => (only r').trans g) h4)⟩
      constructor
      · intro hv
        cases hv with
        | rows h1 h2 h3 =>
          cases h1 with
          | project g1 g2 g3 =>
            obtain ⟨us, h4, h5⟩ := mapM_perm_left (delivered_perm g3) h2
            obtain ⟨ws, h6, h7⟩ := (rows (hr _ g1)).1 ⟨_, g2, h5⟩
            obtain ⟨t₀, h8, h9⟩ := perm_back h7 (h3.trans h4).symm
            exact ⟨t₀, .rows g1 h6 h8, h9⟩
      · rintro ⟨t₀, hv, h9⟩
        cases hv with
        | rows g1 h6 h8 =>
          obtain ⟨us, h10, h11⟩ := Each.perm h8 h9
          obtain ⟨k, h12, h13⟩ := (rows (hr _ g1)).2 ⟨_, h6, h11⟩
          exact .rows (.project g1 h12 (by unfold Delivered; split <;> first | rfl | exact .refl _)) h13 h10

end

end Flowtract.GoogleSql.Tree
