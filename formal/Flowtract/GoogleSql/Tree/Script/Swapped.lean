import Flowtract.GoogleSql.Tree.Handed
import Flowtract.GoogleSql.Tree.Script.Listed
import Flowtract.GoogleSql.Tree.Script.Limits
import Flowtract.GoogleSql.Tree.Script.HeldCol
import Flowtract.GoogleSql.Tree.Script.Keyed
import Flowtract.GoogleSql.Core.Merge.Grouped

/-!
# The statements that replace partitions

dbt and Dataform replace the partitions the new rows are of in two statements: one collects the partitions of
the new rows in a variable (dbt with `ARRAY_AGG(DISTINCT … IGNORE NULLS)`, Dataform with `ARRAY(SELECT DISTINCT … WHERE … IS NOT NULL)`), one deletes
the old rows of these partitions and inserts the new rows (a MERGE whose condition is FALSE). What the two do is proved here from the meaning of the
statements, for statements a computable test recognises: `collects_ev` and `swaps_ev`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each SqlType)

/-- 意味: 分割を置き換える文が使う関数の、解析器での名前。 -/
def swapNames : List String :=
  ["GoogleSQL:date", "GoogleSQL:date_trunc", "GoogleSQL:datetime_trunc", "GoogleSQL:timestamp_trunc", "GoogleSQL:$subtract", "GoogleSQL:mod", "GoogleSQL:$in_array",
    "GoogleSQL:array_agg", "GoogleSQL:$is_null", "GoogleSQL:if", "GoogleSQL:range_bucket", "GoogleSQL:generate_array", "GoogleSQL:$not", "GoogleSQL:$in"]

/-- 意味: 呼び出し `f` が、GoogleSQL の関数 `g` を、値の引数 `n` 個で計算するものであること。 -/
def Fn.plays (f : Fn) (parts : List Int) (t : Ty) (n : Nat) (g : Core.Fn) : Bool :=
  swapNames.contains f.name && !lazyNames.contains f.name && (freshOf f.name).isNone && decide (calledFor f parts t.sql? n = some (.fn g))

variable {D : Decls} {w : Core.World} {n : String} {x : Ctx} {o r : Asn}

theorem swap_extern (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {m : String} {k : Sig} (hm : m ∈ swapNames) : D.extern? m k = none := by
  rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
  intro e he h
  exact hD e he ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1 ▸ hm)

/-- What such a call gives is the value of the function on the values of its arguments. -/
theorem plays_value (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {f : Fn} {t : Ty} {as : List Expr} {g : Core.Fn} {v : Value}
    (h : f.plays (as.filterMap partOf) t (valueArgs as).length g = true) (hv : Expr.Ev (meaning D w n) x o r (.call f t as) (.ok v)) :
    ∃ vs, Exprs.Ev (meaning D w n) x o r (valueArgs as) (.ok vs) ∧ g.app w.env vs = .ok v := by
  simp only [Fn.plays, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h2 : f.name ∉ lazyNames := fun hm => by rw [List.contains_iff_mem.2 hm] at h2; cases h2
  have callee : scalarCallee D f = none := by rw [scalarCallee, swap_extern hD h1]; rfl
  have lazy : ∀ {m}, f.name = m → m ∉ lazyNames := fun h => h ▸ h2
  cases hv with
  | call _ h5 h6 =>
    refine ⟨_, h5, ?_⟩
    simp only [meaning, callee, h3] at h6
    obtain ⟨op, h7, h8⟩ := h6
    rw [Exprs.ev_length h5, h4] at h7
    cases h7
    exact h8.symm
  | callForm _ h5 h6 =>
    obtain ⟨-, -, h7, op, h8, h9⟩ := h6
    rw [calledFor, h7] at h4
    rw [called_early h4 h8 h9] at h9
    exact h9.elim
  | conn h5 _ _ => rcases h5 with ⟨h5, -⟩ | ⟨h5, -⟩ <;> exact absurd (by simp_all [isAnd, isOr, lazyNames]) h2
  | ifTrue h5 | ifElse h5 | caseNo h5 | caseWith h5 => exact absurd (by simp [h5, lazyNames]) h2
  | first h5 => exact absurd (by rcases h5 with h5 | h5 <;> simp [h5, lazyNames]) h2

/-! ## The partition of a row -/

/-- 意味: 列の値から、その行の分割を表す値を作る仕方。

* `whole` — 列の値のまま
* `by_ g` — 関数 `g` の値（`DATE(x)` か、`TIMESTAMP_TRUNC(x, MONTH)` のような、時刻の切り捨て）
* `range start step` — `x - MOD(x - start, step)`
* `bucket bounds` — `RANGE_BUCKET(x, GENERATE_ARRAY(…))`。`bounds` は、作った配列の整数 -/
inductive Slicing where
  | whole
  | by_ (g : Core.Fn)
  | range (start step : Int)
  | bucket (bounds : List Int)
  deriving DecidableEq

def minusFn : Core.Fn := .lib (.number .sub)
def modFn : Core.Fn := .lib (.number .mod)
def bucketFn : Core.Fn := .builtin (.twofold (.rangeBucket .int64))
def boundsFn : Core.Fn := .builtin (.arr .generateArray)

/-- 意味: 整数の並びの、配列の値。 -/
def boundsValue (bs : List Int) : Value := some (.arr (bs.map fun b => some (.int b)))

/-- 意味: `GENERATE_ARRAY` に書かれた整数の並びが作る配列。幅が書かれていなければ 1。引数の数が違うか、作れなければ「なし」。 -/
def writtenBounds? : List Int → Option (List Int)
  | [s, e] => Core.ArrFact.steps s e 1
  | [s, e, d] => Core.ArrFact.steps s e d
  | _ => none

/-- 意味: 式が整数の定数なら、その値。 -/
def Expr.int? : Expr → Option Int
  | .lit _ l _ _ => match l.value? with
    | some (some (.int i)) => some i
    | _ => none
  | _ => none

/-- 意味: 値 `v` を持つ行の、分割を表す値。 -/
def Slicing.value (env : Core.Env) : Slicing → Value → Except Err Value
  | .whole, v => .ok v
  | .by_ g, v => g.app env [v]
  | .range s k, v => do
    let a ← minusFn.app env [v, some (.int s)]
    let b ← modFn.app env [a, some (.int k)]
    minusFn.app env [v, b]
  | .bucket bs, v => bucketFn.app env [v, boundsValue bs]

/-- 意味: 式 `e` が、番号 `c` の列の値から、仕方 `k` で分割を表す値を作る式であること。 -/
def Slicing.reads (c : ColId) (k : Slicing) (e : Expr) : Bool :=
  match k, e with
  | .whole, .col d false => d.id == c
  | .by_ g, .call f t (.col d false :: as) => d.id == c && (valueArgs as).isEmpty && f.plays (as.filterMap partOf) t 1 g
  | .range s k, .call f t [.col d false, .call f' t' [.call f'' t'' [.col d' false, .lit _ l _ _], .lit _ l' _ _]] =>
    d.id == c && d'.id == c && decide (l.value? = some (some (.int s))) && decide (l'.value? = some (some (.int k))) && f.plays [] t 2 minusFn && f'.plays [] t' 2 modFn && f''.plays [] t'' 2 minusFn
  | .bucket bs, .call f t [.col d false, .call f' t' as] =>
    d.id == c && f.plays [] t 2 bucketFn && f'.plays [] t' as.length boundsFn && decide ((as.mapM Expr.int?).bind writtenBounds? = some bs)
  | _, _ => false

theorem int?_some {a : Expr} {i : Int} (h : a.int? = some i) : ∃ ty l b f, a = .lit ty l b f ∧ l.value? = some (some (.int i)) := by
  cases a with
  | lit ty l b f =>
    refine ⟨ty, l, b, f, rfl, ?_⟩
    rcases hv : l.value? with _ | _ | d
    · simp [Expr.int?, hv] at h
    · simp [Expr.int?, hv] at h
    · cases d <;> simp [Expr.int?, hv] at h
      rw [h]
  | _ => cases h

theorem ints_ev {M : Meaning} : ∀ {as : List Expr} {is : List Int}, as.mapM Expr.int? = some is → as.filterMap partOf = [] ∧ valueArgs as = as ∧
    ∀ {vs}, Exprs.Ev M x o r as (.ok vs) → vs = is.map fun i => some (.int i)
  | [], _, h => by cases h; exact ⟨rfl, rfl, fun h => by cases h; rfl⟩
  | a :: as, is, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨i, h1, js, h2, rfl⟩ := h
    obtain ⟨e1, e2, e3⟩ := ints_ev h2
    obtain ⟨ty, l, b, f, rfl, hl⟩ := int?_some h1
    have hp : partOf (.lit ty l b f) = none := by cases l <;> first | rfl | (cases hl; done)
    refine ⟨by rw [List.filterMap_cons, hp, e1], by rw [valueArgs, List.filter_cons, hp]; exact congrArg (Expr.lit ty l b f :: ·) e2, fun hv => ?_⟩
    cases hv with | cons h3 h4 =>
    cases h3 with | lit h3 =>
    rw [hl] at h3; cases h3
    rw [e3 h4]; rfl

/-- 補助定理: `GENERATE_ARRAY` の値は、整数の引数では、どの実行でも決まっている。 -/
theorem bounds_app {env : Core.Env} {is bs : List Int} (h : writtenBounds? is = some bs) : boundsFn.app env (is.map fun i => some (.int i)) = .ok (boundsValue bs) := by
  have key : ∀ {vs : List Value}, (Core.BuiltinFn.arr .generateArray).entry.known vs = some (.ok (boundsValue bs)) → boundsFn.app env vs = .ok (boundsValue bs) := fun h => by
    show env.fns.value (.arr .generateArray) _ = _
    unfold Core.Fns.value; rw [h]
  apply key
  show Core.ArrFact.generateArray.spec.entry.known _ = _
  unfold writtenBounds? at h
  split at h
  · simp [Core.Spec.entry, Core.ArrFact.spec, Core.ArrFact.val, Core.ArrFact.generated, h, boundsValue]
  · simp [Core.Spec.entry, Core.ArrFact.spec, Core.ArrFact.val, Core.ArrFact.generated, h, boundsValue]
  · cases h

theorem reads_value (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {c : ColId} {k : Slicing} {e : Expr} {v : Value} (h : k.reads c e = true)
    (hv : Expr.Ev (meaning D w n) x o r e (.ok v)) : ∃ u, r c = some u ∧ k.value w.env u = .ok v := by
  have int : ∀ {i : Int} {ty l b f} {u : Value}, l.value? = some (some (.int i)) → Expr.Ev (meaning D w n) x o r (.lit ty l b f) (.ok u) → u = some (.int i) := fun h1 h => by
    cases h with | lit h => rw [h1] at h; cases h; rfl
  unfold Slicing.reads at h
  split at h
  · cases eq_of_beq h
    cases hv with | col h1 => exact ⟨v, h1, rfl⟩
  · rename_i g f t d as
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases eq_of_beq h1
    have e1 : valueArgs (.col d false :: as) = [.col d false] := congrArg (Expr.col d false :: ·) h2
    have e2 : (Expr.col d false :: as).filterMap partOf = as.filterMap partOf := rfl
    obtain ⟨vs, h4, h5⟩ := plays_value hD (g := g) (by rw [e1, e2]; exact h3) hv
    rw [e1] at h4
    obtain ⟨u, rfl, h6⟩ := exprs_one.1 h4
    cases h6 with | col h6 => exact ⟨u, h6, h5⟩
  · rename_i s k f t d f' t' f'' t'' d' ty l b1 b2 ty' l' b3 b4
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, l1⟩, l2⟩, h3⟩, h4⟩, h5⟩ := h
    have none_ : ∀ {i : Int} {ty l b f}, l.value? = some (some (.int i)) → partOf (.lit ty l b f) = none := fun {i ty l b f} h => by
      cases l <;> first | rfl | (cases h; done)
    have two : ∀ {i : Int} {ty l b f} {a : Expr} {f' : Fn} {t' : Ty} {g : Core.Fn}, l.value? = some (some (.int i)) → partOf a = none → f'.plays [] t' 2 g = true →
        f'.plays ([a, .lit ty l b f].filterMap partOf) t' (valueArgs [a, .lit ty l b f]).length g = true ∧ valueArgs [a, .lit ty l b f] = [a, .lit ty l b f] := fun {i ty l b f a f' t' g} h ha hp => by
      have e : valueArgs [a, Expr.lit ty l b f] = [a, .lit ty l b f] := by simp only [valueArgs, List.filter_cons, ha, none_ h]; rfl
      rw [e]
      simp only [List.filterMap_cons, ha, none_ h, List.filterMap_nil]
      exact ⟨hp, trivial⟩
    obtain ⟨vs, h6, h7⟩ := plays_value hD h3 hv
    cases h6 with | cons h6 h8 =>
    cases h8 with | cons h8 h9 =>
    cases h9
    obtain ⟨vs, h9, h10⟩ := plays_value hD (two l2 rfl h4).1 h8
    rw [(two l2 rfl h4).2] at h9
    cases h9 with | cons h9 h11 =>
    cases h11 with | cons h11 h12 =>
    cases h12
    cases int l2 h11
    obtain ⟨vs, h12, h13⟩ := plays_value hD (two l1 rfl h5).1 h9
    rw [(two l1 rfl h5).2] at h12
    cases h12 with | cons h12 h14 =>
    cases h14 with | cons h14 h15 =>
    cases h15
    cases int l1 h14
    cases h6 with | col h6 =>
    cases h12 with | col h12 =>
    rw [h1] at h6; rw [h2] at h12
    cases h6.symm.trans h12
    refine ⟨_, h6, ?_⟩
    simp only [Slicing.value, h13]
    show (Core.Fn.app w.env modFn _ >>= fun b => _) = _
    rw [h10]
    exact h7
  · rename_i bs f t d f' t' as
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, is, h4, h5⟩ := h
    obtain ⟨e1, e2, e3⟩ := ints_ev (M := meaning D w n) (x := x) (o := o) (r := r) h4
    obtain ⟨vs, h6, h7⟩ := plays_value hD (g := bucketFn) (as := [.col d false, .call f' t' as]) h2 hv
    cases h6 with | cons h6 h8 =>
    obtain ⟨a, rfl, h11⟩ := exprs_one.1 (show Exprs.Ev (meaning D w n) x o r [.call f' t' as] _ from h8)
    obtain ⟨us, h9, h10⟩ := plays_value hD (g := boundsFn) (by rw [e1, e2]; exact h3) h11
    rw [e2] at h9
    rw [e3 h9, bounds_app h5] at h10
    cases h10
    cases h6 with | col h6 => exact ⟨_, h1 ▸ h6, show bucketFn.app w.env [_, boundsValue bs] = _ from h7⟩
  · cases h

/-- `e IN UNNEST(array)` is TRUE exactly where a value of the array is equal to that of `e`. -/
theorem inArray_app {env : Core.Env} {a b v : Value} (h : (Core.Fn.lib (.arr .inArray)).app env [a, b] = .ok v) :
    v = some (.bool true) ↔ ∃ xs, b = some (.arr xs) ∧ ∃ u ∈ xs, Core.equal? a u = some true := by
  rcases b with _ | b
  · cases h; simp
  · by_cases hb : ∃ xs, b = .arr xs
    · obtain ⟨xs, rfl⟩ := hb
      have h : Core.inArray a xs = v := Except.ok.inj h
      rw [← h, Core.inArray_true]; simp
    · cases b <;> first | exact absurd ⟨_, rfl⟩ hb | (cases a <;> cases h <;> simp)

/-! ## The partitions of the new rows -/

/-- 意味: 走査が、テーブル `n` のすべての行を、列の番号ごとに位置 `cells` の値として渡すだけのものであるときの、名前と位置。 -/
def Scan.plainOf? (s : Scan) : Option (String × List (ColId × Fed)) := match s.parts? with
  | some [p] => some (p.table, p.cells)
  | _ => none

theorem plainOf_ev {M : Meaning} {s : Scan} {t : String} {cs : List (ColId × Fed)} {l : List Asn} (h : s.plainOf? = some (t, cs)) (hl : Scan.Ev M x o s (.ok l)) :
    ∃ rows L, x.tables t (.ok rows) ∧ l.Perm L ∧ Each (FedBy cs) rows L := by
  unfold Scan.plainOf? at h
  split at h
  · rename_i p hp
    cases h
    obtain ⟨L, h1, h2⟩ := Scan.parts_ev hp hl
    cases h2 with
    | cons h3 h4 h5 => cases h5; exact ⟨_, _, h3, by simpa using h1, h4⟩
  · cases h

/-- 意味: 配列の値 `u` に、`a` と SQL の `=` で等しい値があること。NULL の配列には無い。 -/
def HoldsSlice (u a : Value) : Prop := ∃ xs, u = some (.arr xs) ∧ ∃ p ∈ xs, Core.equal? a p = some true

/-- 意味: 分割の値 `a` を持つ行と同じ分割に、行 `s` が入ること。行 `s` の分割は、位置 `k` の列の値から仕方 `g` で決まる。NULL は、どの分割とも等しくない。 -/
def SameSlice (env : Core.Env) (g : Slicing) (k : Nat) (a : Value) (s : Stored) : Prop :=
  ∃ v p, s k = some v ∧ g.value env v = .ok p ∧ Core.equal? a p = some true

/-- 意味: 走査が、テーブル `t` の位置 `k` の列から仕方 `g` で作った分割の値を、NULL を除いて重複なく並べた配列を、列 `out` の 1 行として返すものであること。 -/
def Scan.gathers (t : String) (k : Nat) (g : Slicing) (out : ColId) : Scan → Bool
  | .aggregate h i [] [(c, .mk f ty [e] true "IGNORE_NULLS" none [] none)] =>
    h.ids.contains out && c.id == out && f.name == "GoogleSQL:array_agg" && ty.sql?.isSome &&
      (i.plainOf?.any fun p => p.1 == t && p.2.any fun q => decide (p.2.lookup q.1 = some (.at k)) && g.reads q.1 e)
  | _ => false

theorem equal?_null {v : Value} : Core.equal? v none ≠ some true := by
  cases v with
  | none => simp [Core.equal?, Core.equal, Core.cmp, Core.strict2]
  | some d => cases d <;> simp [Core.equal?, Core.equal, Core.cmp, Core.strict2]

theorem slice_args {M : Meaning} {as : List Expr} : ∀ {l : List Asn} {vs : List (List Value)}, ArgRows.Ev M x o as l (.ok vs) → Each (fun a v => Exprs.Ev M x o a as (.ok v)) l vs
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by cases h with | cons h1 h2 => exact ⟨h1, slice_args h2⟩

theorem gathers_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {t : String} {k : Nat} {g : Slicing} {out : ColId} {s : Scan} {l : List Asn}
    (h : s.gathers t k g out = true) (hl : Scan.Ev (meaning D w n) x o s (.ok l)) :
    ∃ a u rows, l = [a] ∧ a out = some u ∧ x.tables t (.ok rows) ∧ (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧
      ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice w.env g k b s := by
  unfold Scan.gathers at h
  split at h
  · rename_i hd i c f ty e
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Option.any_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨t', cs⟩, h5, rfl, ⟨q, _⟩, -, h6, h7⟩ := h
    subst h2
    cases hl with
    | aggregate g1 g2 g3 g4 g5 =>
      simp only [↓reduceIte] at g3
      subst g3
      cases g4 with | cons g4 g6 =>
      cases g6
      cases g4 with | cons g4 g6 =>
      cases g6
      obtain ⟨rows, L, r1, r2, r3⟩ := plainOf_ev h5 g1
      have keys : ∀ {l : List Asn} {kv}, ArgRows.Ev (meaning D w n) x o [] l (.ok kv) → ((l.zip kv).filter fun r => r.2 = []).map (·.1) = l := by
        intro l
        induction l with
        | nil => intro kv h; cases h; rfl
        | cons a l ih =>
          intro kv h
          cases h with | cons h h' =>
          cases h
          simp [ih h']
      rw [keys g2] at g4
      cases g4 with | @mk _ _ _ _ _ _ _ _ _ _ _ vs _ a1 a2 =>
      have a1 := slice_args a1
      rename_i u _
      have one : ∃ a, l = [a] ∧ a c.id = some u := by
        have := List.perm_singleton.1 (delivered_each g5 (.refl _))
        exact ⟨_, this, by simp [Asn.only, h1, Asn.with, Asn.of]⟩
      obtain ⟨a, one1, one2⟩ := one
      -- the values of the rows
      obtain ⟨vs', p1, p2⟩ := each_perm r2.symm a1
      have val : ∀ p, [p] ∈ vs ↔ ∃ s ∈ rows, ∃ v, s k = some v ∧ g.value w.env v = .ok p := fun p => by
        have cell : ∀ {s : Stored} {a : Asn} {v : List Value}, FedBy cs s a → Exprs.Ev (meaning D w n) x o a [e] (.ok v) → ∃ v' p', v = [p'] ∧ s k = some v' ∧ g.value w.env v' = .ok p' :=
          fun hs he => by
            obtain ⟨p', rfl, he'⟩ := exprs_one.1 he
            obtain ⟨v', b1, b2⟩ := reads_value hD h7 he'
            exact ⟨v', p', rfl, ((hs _ _ h6).symm.trans b1), b2⟩
        rw [← p2.mem_iff]
        have both : Each (fun s v => ∃ v' p', v = [p'] ∧ s k = some v' ∧ g.value w.env v' = .ok p') rows vs' :=
          fed_trans (P := FedBy cs) (Q := fun a v => Exprs.Ev (meaning D w n) x o a [e] (.ok v)) (R := fun s v => ∃ v' p', v = [p'] ∧ s k = some v' ∧ g.value w.env v' = .ok p')
            (fun _ _ _ hs he => cell hs he) r3 p1
        constructor
        · intro hp
          obtain ⟨s, hs, -, v', p', e1, e2, e3⟩ := each_mem (Each.flip both) _ hp
          cases e1; exact ⟨s, hs, v', e2, e3⟩
        · rintro ⟨s, hs, v, e2, e3⟩
          obtain ⟨v1, hv1, -, v', p', rfl, e4, e5⟩ := each_mem both _ hs
          rw [e2] at e4; cases e4
          rw [e3] at e5; cases e5
          exact hv1
      have width : ∀ v ∈ vs, ∃ p, v = [p] := fun v hv => by
        obtain ⟨a, -, -, he⟩ := each_mem (Each.flip a1) _ hv
        obtain ⟨p, rfl, -⟩ := exprs_one.1 he
        exact ⟨p, rfl⟩
      refine ⟨a, u, rows, one1, one2, r1, ?_⟩
      rcases a2 with ⟨used, a2, a3⟩ | ⟨_, _, _, ⟨a2, -⟩, -⟩
      · obtain ⟨vs1, m, c1, -, -, c2, -, c3⟩ := a2
        cases c1
        have c2 := ReadFrom.bare.1 c2
        have take : vs1.map (·.take 1) = vs1 := by
          conv => rhs; rw [← List.map_id vs1]
          exact List.map_congr_left fun v hv => by obtain ⟨p, rfl⟩ := width v (c2.mem_iff.1 hv); rfl
        have c3 : used = Core.distinctRows (vs1.filter fun r => (r.headD none).isSome) := by
          rw [c3]
          show Core.distinctRows (withoutNulls (nullsRead f "IGNORE_NULLS" none) (vs1.map (·.take 1))) = _
          rw [take, show nullsRead f "IGNORE_NULLS" none = "IGNORE_NULLS" by simp [nullsRead]]
          rfl
        have mem : ∀ r ∈ used, ∃ p, r = [some p] ∧ [some p] ∈ vs := fun r hr => by
          have := Core.distinctRows_mem _ _ (Nat.le_refl _) _ (c3 ▸ hr)
          obtain ⟨i1, i2⟩ := List.mem_filter.1 this
          have i1 := c2.mem_iff.1 i1
          obtain ⟨p, rfl⟩ := width r i1
          cases p with
          | none => cases i2
          | some p => exact ⟨p, rfl, i1⟩
        have found : ∀ b, (∃ r ∈ used, Core.equal? b (r.headD none) = some true) ↔ ∃ s ∈ rows, SameSlice w.env g k b s := fun b => by
          constructor
          · rintro ⟨r, hr, hb⟩
            obtain ⟨p, rfl, hp⟩ := mem r hr
            obtain ⟨s, hs, v, e1, e2⟩ := (val _).1 hp
            exact ⟨s, hs, v, _, e1, e2, hb⟩
          · rintro ⟨s, hs, v, p, e1, e2, hb⟩
            have hp := (val p).2 ⟨s, hs, v, e1, e2⟩
            cases p with
            | none => exact absurd hb equal?_null
            | some p =>
              obtain ⟨p', q1, q2⟩ := Core.equal?_distinct (rows := vs1.filter fun r => (r.headD none).isSome) (List.mem_filter.2 ⟨c2.mem_iff.2 hp, rfl⟩) hb
              exact ⟨[p'], c3 ▸ q1, q2⟩
        obtain ⟨site, sh, -, a3⟩ := a3
        rw [swap_extern hD (by rw [h3]; decide)] at a3
        obtain ⟨ag, a4, a5⟩ := a3
        obtain ⟨ty', hty⟩ := Option.isSome_iff_exists.1 h4
        rw [hty, h3] at a4
        cases (show some ag = some Core.AggFn.arrayAgg from a4.symm)
        simp only [Core.AggFn.run, Core.Shuffle.still_run] at a5
        split at a5
        · rename_i hy
          rcases a5 with ⟨_, _, a5⟩ | ⟨-, a5⟩
          · cases a5
          · cases a5
            refine ⟨.inl rfl, fun b => ?_⟩
            rw [← found, List.isEmpty_iff.1 hy]
            constructor
            · rintro ⟨_, h, _⟩; cases h
            · rintro ⟨_, h, _⟩; cases h
        · by_cases hz : Core.InInt64 (Core.firstCol used).length <;> simp only [hz, ↓reduceIte] at a5
          · rcases a5 with ⟨_, _, a5⟩ | ⟨-, a5⟩
            · cases a5
            · cases a5
              refine ⟨.inr ⟨_, rfl, fun hm => ?_⟩, fun b => ?_⟩
              · obtain ⟨r, hr, e1⟩ := List.mem_map.1 hm
                obtain ⟨p, rfl, -⟩ := mem r hr
                cases e1
              · rw [← found]
                constructor
                · rintro ⟨_, e1, p, hp, hb⟩
                  cases e1
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
                  exact ⟨r, hr, hb⟩
                · rintro ⟨r, hr, hb⟩
                  exact ⟨_, rfl, _, List.mem_map_of_mem hr, hb⟩
          · rcases a5 with ⟨_, _, a5⟩ | ⟨a5, -⟩ <;> cases a5
      · rcases a2 with a2 | a2 <;> cases a2
  · cases h

/-- 意味: `Scan.gathers` のとおりの走査か、その列 `out` を、何も計算せずに選ぶだけの走査であること。 -/
def Scan.collected (t : String) (k : Nat) (g : Slicing) (out : ColId) (s : Scan) : Bool := s.gathers t k g out || match s with
  | .project h [] i => h.ids.contains out && i.gathers t k g out
  | _ => false

theorem collected_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {t : String} {k : Nat} {g : Slicing} {out : ColId} {s : Scan} {l : List Asn}
    (h : s.collected t k g out = true) (hl : Scan.Ev (meaning D w n) x o s (.ok l)) :
    ∃ a u rows, l = [a] ∧ a out = some u ∧ x.tables t (.ok rows) ∧ (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧
      ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice w.env g k b s := by
  unfold Scan.collected at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact gathers_ev hD h hl
  · split at h
    · rename_i hd i
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      cases hl with
      | project h1 h2 h3 =>
        obtain ⟨a, u, rows, rfl, h4, h5⟩ := gathers_ev hD h.2 h1
        cases h2 with | cons h2 h6 =>
        cases h6
        cases h2
        exact ⟨_, u, rows, List.perm_singleton.1 (delivered_each h3 (.refl _)), by simp [Asn.only, h.1, Asn.with, Asn.of, h4, Asn.empty], h5⟩
    · cases h

/-- 意味: 1 列を計算するだけの走査 `s` が、`c` の列に式 `e` の値を持つ行を、走査 `i` の行ごとに 1 つずつ返すものであるときの、`e` と `i`。 -/
def Scan.column? (c : ColId) : Scan → Option (Expr × Scan)
  | .project h [(d, e)] i => if d.id = c ∧ c ∈ h.ids then some (e, i) else none
  | _ => none

theorem column_ev {M : Meaning} {c : ColId} {s i : Scan} {e : Expr} {l : List Asn} (h : s.column? c = some (e, i)) (hl : Scan.Ev M x o s (.ok l))
    {P : Asn → Prop} (hi : ∀ l, Scan.Ev M x o i (.ok l) → ∃ r, l = [r] ∧ P r) : ∃ r v a, P r ∧ Expr.Ev M x o r e (.ok v) ∧ l = [a] ∧ a c = some v := by
  unfold Scan.column? at h
  split at h
  · split at h
    · rename_i hd d e' i' hc
      cases h
      obtain ⟨rfl, hc⟩ := hc
      cases hl with
      | project h1 h2 h3 =>
        obtain ⟨r, rfl, hr⟩ := hi _ h1
        cases h2 with | cons h2 h4 =>
        cases h4
        obtain ⟨v, rfl, h5⟩ := exprs_one.1 h2
        refine ⟨r, v, _, hr, h5, List.perm_singleton.1 (delivered_each h3 (.refl _)), ?_⟩
        simp [Asn.only, hc, Asn.with, Asn.of]
    · cases h
  · cases h

theorem scalar_ev {M : Meaning} {t : Ty} {ps : List (Col × Bool)} {s : Scan} {v : Value} (hv : Expr.Ev M x o r (.subquery t "SCALAR" ps none s) (.ok v)) :
    (∃ p, Scan.Ev M x p s (.ok []) ∧ v = none) ∨ ∃ p a, Scan.Ev M x p s (.ok [a]) ∧ a.vals s.head.ids = some [v] := by
  generalize hk : "SCALAR" = kind at hv
  cases hv with
  | scalarNone _ h => exact .inl ⟨_, h, rfl⟩
  | scalarOne _ h h' => exact .inr ⟨_, _, h, h'⟩
  | _ => exact absurd hk (by decide)

/-! ### `ARRAY(SELECT DISTINCT e FROM t WHERE e IS NOT NULL)` -/

/-- 意味: 走査が、テーブル `t` の行のうち、式 `e` も条件の式も、位置 `k` の列から仕方 `g` で作る分割の値で、それが NULL でないものだけを残すものであること。 -/
def Scan.divided (t : String) (k : Nat) (g : Slicing) (e : Expr) : Scan → Bool
  | .filter _ i (.call f ty [.call f' ty' [e']]) =>
    f.plays [] ty 1 .not && f'.plays [] ty' 1 .isNull && (partOf e').isNone &&
      (i.plainOf?.any fun p => p.1 == t && p.2.any fun q => decide (p.2.lookup q.1 = some (.at k)) && g.reads q.1 e && g.reads q.1 e')
  | _ => false

/-- 意味: 走査の列 `y` の値を計算する式と、その式を計算する行の走査。計算していない列なら、列そのもの。 -/
def Scan.given (y : Col) : Scan → Expr × Scan
  | .project h [(d, e)] i => if d.id = y.id ∧ y.id ∈ h.ids then (e, i) else (.col y false, .project h [(d, e)] i)
  | s => (.col y false, s)

/-- 意味: 走査が、テーブル `t` の位置 `k` の列から仕方 `g` で作った分割の値を、NULL を除いて重複なく、列 `out` に 1 行に 1 つずつ返すものであること。 -/
def Scan.lists (t : String) (k : Nat) (g : Slicing) (out : ColId) : Scan → Bool
  | .aggregate h i [(c, .col y false)] [] => h.ids.contains out && c.id == out && (i.given y).2.divided t k g (i.given y).1
  | _ => false

theorem one_arg {M : Meaning} {e : Expr} {vs : List Value} (hp : partOf e = none) (h : Exprs.Ev M x o r (valueArgs [e]) (.ok vs)) : ∃ v, vs = [v] ∧ Expr.Ev M x o r e (.ok v) :=
  exprs_one.1 (by rwa [show valueArgs [e] = [e] by simp [valueArgs, hp]] at h)

theorem divided_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {t : String} {k : Nat} {g : Slicing} {e : Expr} {s : Scan} {l : List Asn}
    (h : s.divided t k g e = true) (hl : Scan.Ev (meaning D w n) x o s (.ok l)) :
    ∃ rows, x.tables t (.ok rows) ∧ (∀ a ∈ l, ∀ v, Expr.Ev (meaning D w n) x o a e (.ok v) → v ≠ none ∧ ∃ s ∈ rows, ∃ u, s k = some u ∧ g.value w.env u = .ok v) ∧
      ∀ s ∈ rows, ∀ u p, s k = some u → g.value w.env u = .ok (some p) → ∃ a ∈ l, ∀ v, Expr.Ev (meaning D w n) x o a e (.ok v) → v = some p := by
  unfold Scan.divided at h
  split at h
  rotate_left
  · cases h
  rename_i hd i f ty f' ty' e'
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, List.any_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨t', cs⟩, h4, rfl, ⟨q, _⟩, -, ⟨h5, h6⟩, h7⟩ := h
  cases hl with | @filter _ _ _ _ _ base kept _ g1 g2 g3 =>
  obtain ⟨rows, L, r1, r2, r3⟩ := plainOf_ev h4 g1
  obtain ⟨vs, k1, rfl⟩ := keep_ok.1 g2
  -- the condition asks the value of the partition
  have test : ∀ {a v}, Expr.Ev (meaning D w n) x o a (.call f ty [.call f' ty' [e']]) (.ok v) → ∃ u p, a q = some u ∧ g.value w.env u = .ok p ∧ (v = some (.bool true) ↔ p ≠ none) := fun hv => by
    obtain ⟨us, a1, a2⟩ := plays_value hD (g := .not) (as := [.call f' ty' [e']]) h1 hv
    obtain ⟨b, rfl, a3⟩ := one_arg rfl a1
    obtain ⟨us, a4, a5⟩ := plays_value hD (g := .isNull) (as := [e']) (by simpa [valueArgs, h3] using h2) a3
    obtain ⟨p, rfl, a6⟩ := one_arg h3 a4
    obtain ⟨u, a7, a8⟩ := reads_value hD h7 a6
    refine ⟨u, p, a7, a8, ?_⟩
    cases p <;> cases a5 <;> cases a2 <;> simp
  have fed : ∀ a ∈ base, ∃ s ∈ rows, FedBy cs s a := fun a ha => by
    obtain ⟨s, hs, -, h⟩ := each_mem (Each.flip r3) a (r2.mem_iff.1 ha); exact ⟨s, hs, h⟩
  have back : ∀ s ∈ rows, ∃ a ∈ base, FedBy cs s a := fun s hs => by
    obtain ⟨a, ha, -, h⟩ := each_mem r3 s hs; exact ⟨a, r2.mem_iff.2 ha, h⟩
  have out := delivered_each g3 (.refl _)
  refine ⟨rows, r1, fun a ha v hv => ?_, fun s hs u p hu hp => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (out.mem_iff.1 ha)
    unfold held at hb
    obtain ⟨⟨b', v'⟩, hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨hb, hv'⟩ := List.mem_filter.1 hb'
    obtain ⟨u, p, c1, c2, c3⟩ := test (each_zip k1 _ hb)
    obtain ⟨u', c4, c5⟩ := reads_value hD h6 hv
    have c4 : (if q ∈ hd.ids then b' q else none) = some u' := c4
    split at c4
    · cases c1.symm.trans c4
      cases c2.symm.trans c5
      obtain ⟨s, hs, hf⟩ := fed b' (List.of_mem_zip hb).1
      exact ⟨c3.1 (by simpa using hv'), s, hs, u, (hf _ _ h5).symm.trans c1, c2⟩
    · cases c4
  · obtain ⟨b, hb, hf⟩ := back s hs
    obtain ⟨v', -, hz, hv'⟩ := each_mem k1 b hb
    obtain ⟨u', p', c1, c2, c3⟩ := test hv'
    cases ((hf _ _ h5).symm.trans c1).symm.trans hu
    cases c2.symm.trans hp
    refine ⟨b.only hd.ids, out.mem_iff.2 (List.mem_map_of_mem (List.mem_map.2 ⟨(b, v'), List.mem_filter.2 ⟨hz, by simpa using c3.2 nofun⟩, rfl⟩)), fun v hv => ?_⟩
    obtain ⟨u'', c4, c5⟩ := reads_value hD h6 hv
    have c4 : (if q ∈ hd.ids then b q else none) = some u'' := c4
    split at c4
    · cases c1.symm.trans c4
      cases c2.symm.trans c5
      rfl
    · cases c4

theorem given_ev {M : Meaning} {y : Col} {s : Scan} {l : List Asn} (hl : Scan.Ev M x o s (.ok l)) (hy : ∀ a ∈ l, ∃ v, a y.id = some v) : ∃ l', Scan.Ev M x o (s.given y).2 (.ok l') ∧
    (∀ a ∈ l, ∀ v, a y.id = some v → ∃ a' ∈ l', Expr.Ev M x o a' (s.given y).1 (.ok v)) ∧ (∀ a' ∈ l', ∃ a ∈ l, ∃ v, a y.id = some v ∧ Expr.Ev M x o a' (s.given y).1 (.ok v)) := by
  have plain : ∃ l', Scan.Ev M x o s (.ok l') ∧ (∀ a ∈ l, ∀ v, a y.id = some v → ∃ a' ∈ l', Expr.Ev M x o a' (.col y false) (.ok v)) ∧
      (∀ a' ∈ l', ∃ a ∈ l, ∃ v, a y.id = some v ∧ Expr.Ev M x o a' (.col y false) (.ok v)) :=
    ⟨l, hl, fun a ha v hv => ⟨a, ha, .col hv⟩, fun a ha => have ⟨v, hv⟩ := hy a ha; ⟨a, ha, v, hv, .col hv⟩⟩
  unfold Scan.given
  split
  · rename_i h d e i
    split
    · rename_i hc
      cases hl with | project g1 g2 g3 =>
      rename_i l1 l2
      have out := delivered_each g3 (.refl _)
      have both : Each (fun r a => ∃ v, Expr.Ev M x o r e (.ok v) ∧ a y.id = some v) l1 (l2.map (Asn.only h.ids)) := by
        clear out g3 g1
        induction l1 generalizing l2 with
        | nil => cases g2; trivial
        | cons r l1 ih =>
          cases g2 with | cons g2 g4 =>
          obtain ⟨v, rfl, g5⟩ := exprs_one.1 g2
          exact ⟨⟨v, g5, by simp [Asn.only, hc.2, Asn.with, Asn.of, hc.1]⟩, ih g4⟩
      refine ⟨l1, g1, fun a ha v hv => ?_, fun r hr => ?_⟩
      · obtain ⟨r, hr, -, v', h1, h2⟩ := each_mem (Each.flip both) a (out.mem_iff.1 ha)
        cases h2.symm.trans hv
        exact ⟨r, hr, h1⟩
      · obtain ⟨a, ha, -, v, h1, h2⟩ := each_mem both r hr
        exact ⟨a, out.mem_iff.2 ha, v, h2, h1⟩
    · exact plain
  · exact plain

theorem lists_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {t : String} {k : Nat} {g : Slicing} {out : ColId} {s : Scan} {l : List Asn} {vs : List Value}
    (h : s.lists t k g out = true) (hl : Scan.Ev (meaning D w n) x o s (.ok l)) (hv : l.mapM (Asn.vals · [out]) = some (vs.map fun v => [v])) :
    ∃ rows, x.tables t (.ok rows) ∧ none ∉ vs ∧ ∀ b, HoldsSlice (some (.arr vs)) b ↔ ∃ s ∈ rows, SameSlice w.env g k b s := by
  unfold Scan.lists at h
  split at h
  rotate_left
  · cases h
  rename_i hd i c y
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨h1, rfl⟩, h2⟩ := h
  cases hl with | @aggregate _ _ _ _ _ _ li kv ks gs _ g1 g2 g3 g4 g5 =>
  have g2 := slice_args g2
  obtain ⟨lj, j1, j2, j3⟩ := given_ev (y := y) g1 fun a ha => by
    obtain ⟨u, -, -, h⟩ := each_mem g2 a ha
    obtain ⟨v, -, h⟩ := exprs_one.1 h
    cases h with | col h => exact ⟨v, h⟩
  obtain ⟨rows, r1, r2, r3⟩ := divided_ev hD h2 j1
  obtain ⟨-, g3⟩ : ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv := by simpa using g3
  have keys : ∀ v, [v] ∈ kv ↔ ∃ a ∈ li, a y.id = some v := fun v => by
    constructor
    · intro hm
      obtain ⟨a, ha, -, h⟩ := each_mem (Each.flip g2) _ hm
      obtain ⟨v', e, h⟩ := exprs_one.1 h
      cases e
      cases h with | col h => exact ⟨a, ha, h⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨u, hu, -, h'⟩ := each_mem g2 a ha
      obtain ⟨v', rfl, h2'⟩ := exprs_one.1 h'
      cases h2' with | col h2' => cases h2'.symm.trans h; exact hu
  have made : ∀ {ks : List (List Value)} {gs : List Asn}, Groups.Ev (meaning D w n) x o [c.id] [] (li.zip kv) ks (.ok gs) → Each (fun k a => a = (Asn.of [c.id] k).with (.of [] [])) ks gs := by
    intro ks
    induction ks with
    | nil => intro gs h; cases h; trivial
    | cons k ks ih =>
      intro gs h
      cases h with | cons h h' =>
      cases h
      exact ⟨rfl, ih h'⟩
  have made := made g4
  have out := delivered_each g5 (.refl _)
  have mem : ∀ v, v ∈ vs ↔ ∃ a ∈ li, a y.id = some v := fun v => by
    rw [← keys, ← g3]
    have hv := each_mapM.1 hv
    constructor
    · intro hm
      obtain ⟨a, ha, -, h⟩ := each_mem (Each.flip hv) [v] (List.mem_map_of_mem hm)
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 (out.mem_iff.1 ha)
      obtain ⟨k', hk, -, rfl⟩ := each_mem (Each.flip made) a' ha'
      obtain ⟨a0, -, -, h0⟩ := each_mem (Each.flip g2) k' ((g3 _).1 hk)
      obtain ⟨v', rfl, -⟩ := exprs_one.1 h0
      simp [Asn.vals, Asn.only, h1, Asn.with, Asn.of, Asn.empty] at h
      exact h ▸ hk
    · intro hk
      obtain ⟨a, ha, -, rfl⟩ := each_mem made _ hk
      obtain ⟨u, hu, -, h⟩ := each_mem hv _ (out.mem_iff.2 (List.mem_map_of_mem ha))
      obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hu
      simp [Asn.vals, Asn.only, h1, Asn.with, Asn.of, Asn.empty] at h
      exact h ▸ hv'
  refine ⟨rows, r1, fun hm => ?_, fun b => ?_⟩
  · obtain ⟨a, ha, h⟩ := (mem _).1 hm
    obtain ⟨a', ha', h'⟩ := j2 a ha _ h
    exact (r2 a' ha' _ h').1 rfl
  · constructor
    · rintro ⟨_, e, p, hp, hb⟩
      cases e
      obtain ⟨a, ha, h⟩ := (mem _).1 hp
      obtain ⟨a', ha', h'⟩ := j2 a ha _ h
      obtain ⟨-, s, hs, u, h3, h4⟩ := r2 a' ha' _ h'
      exact ⟨s, hs, u, p, h3, h4, hb⟩
    · rintro ⟨s, hs, u, p, h3, h4, hb⟩
      cases p with
      | none => exact absurd hb equal?_null
      | some p =>
        obtain ⟨a', ha', h5⟩ := r3 s hs u p h3 h4
        obtain ⟨a, ha, v, h6, h7⟩ := j3 a' ha'
        cases h5 _ h7
        exact ⟨vs, rfl, _, (mem _).2 ⟨a, ha, h6⟩, hb⟩

/-- 意味: 問い合わせが、テーブル `t` の新しい行の分割（位置 `k` の列から仕方 `g` で作る値）を集めた配列を、変数に入れる形（`heldValue`）で 1 行で返すものであること。集め方は、`ARRAY_AGG` による dbt の形か、`ARRAY(SELECT DISTINCT …)` による Dataform の形。集めたものが NULL なら、NULL か、空の配列。 -/
def Stmt.collects (t : String) (k : Nat) (g : Slicing) (q : Stmt) : Bool := match q.output with
  | [(_, out)] =>
    (match q.scan.column? out.id with
      | some (e, i) => (match e.heldCol? with
        | some a => (match i.column? a.id with
          | some (.getField _ (.col c false) 0, i) =>
            (match i.column? c.id with
              | some (.subquery _ "SCALAR" [] none s, .singleRow _) =>
                (match s.head.ids with
                  | [m] => (match s.column? m with
                    | some (.makeStruct _ [.col u false], s') => s'.collected t k g u.id
                    | _ => false)
                  | _ => false)
              | _ => false)
          | some (.subquery _ "ARRAY" [] none s, .singleRow _) =>
            (match s.head.ids with
              | [m] => s.lists t k g m
              | _ => false)
          | _ => false)
        | none => false)
      | none => false)
  | _ => false

/-- 意味: 変数の値 `v` が、分割の配列 `u` を持つこと。 -/
def Holder (v u : Value) : Prop := v = some (.struct [u]) ∨ v = none ∧ u = none

/-- 意味: `T` のテーブル `t` の行の分割を、もれなく集めた配列であること。 -/
def Gathered (E : Core.Env) (T : Tables) (t : String) (k : Nat) (g : Slicing) (u : Value) : Prop :=
  ∃ rows, T t (.ok rows) ∧ (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧ ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice E g k b s

theorem gathered_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {t : String} {k : Nat} {g : Slicing} {i i' : Scan} {a : ColId} {ty : Ty} {c : Col} {l : List Asn}
    (hc' : i.column? a = some (.getField ty (.col c false) 0, i'))
    (h : (match i'.column? c.id with
      | some (.subquery _ "SCALAR" [] none s, .singleRow _) =>
        (match s.head.ids with
          | [m] => (match s.column? m with
            | some (.makeStruct _ [.col u false], s') => s'.collected t k g u.id
            | _ => false)
          | _ => false)
      | _ => false) = true)
    (hl : Scan.Ev (meaning D w n) (.mk T []) .empty i (.ok l)) : ∃ r, l = [r] ∧ ∃ u, r a = some u ∧ Gathered w.env T t k g u := by
  split at h
  rotate_left
  · cases h
  rename_i _ s _ hc''
  split at h
  rotate_left
  · cases h
  rename_i m hm
  split at h
  rotate_left
  · cases h
  rename_i _ u0 s' hs
  -- the array
  have inner : ∀ {p l}, Scan.Ev (meaning D w n) (.mk T []) p s (.ok l) → ∃ a u rows, l = [a] ∧ a.vals s.head.ids = some [some (.struct [u])] ∧ T t (.ok rows) ∧
      (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧ ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice w.env g k b s := fun hl => by
    obtain ⟨r, v, a, ⟨u, rows, p1, p2⟩, p3, p4, p5⟩ := column_ev hs hl
      (P := fun a => ∃ u rows, a u0.id = some u ∧ T t (.ok rows) ∧ (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧ ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice w.env g k b s)
      fun l hl => by obtain ⟨a, u, rows, p1, p2⟩ := collected_ev hD h hl; exact ⟨a, p1, u, rows, p2⟩
    cases p3 with | makeStruct p3 =>
    obtain ⟨v, rfl, p6⟩ := exprs_one.1 p3
    cases p6 with | col p6 =>
    cases p1.symm.trans p6
    exact ⟨a, u, rows, p4, by rw [hm]; simp [Asn.vals, p5], p2⟩
  obtain ⟨r, v, a1, ⟨u, p1, p2⟩, p3, rfl, p5⟩ := column_ev hc' hl (P := fun r => ∃ u, r c.id = some (some (.struct [u])) ∧ Gathered w.env T t k g u) fun l hl => by
    obtain ⟨r, v, a1, -, p3, rfl, p5⟩ := column_ev hc'' hl (P := fun _ => True) fun l hl => by cases (single_ok.1 hl); exact ⟨_, rfl, trivial⟩
    rcases scalar_ev p3 with ⟨_, p3, -⟩ | ⟨_, _, p3, p4⟩
    · obtain ⟨_, _, _, p6, _⟩ := inner p3; cases p6
    · obtain ⟨_, u, rows, p6, p7, p8⟩ := inner p3
      cases p6
      cases p7.symm.trans p4
      exact ⟨a1, rfl, u, p5, rows, p8⟩
  cases p3 with
  | getField p3 p4 =>
    cases p3 with | col p3 =>
    cases p1.symm.trans p3
    cases p4
    exact ⟨a1, rfl, _, p5, p2⟩
  | getNull p3 =>
    cases p3 with | col p3 =>
    cases p1.symm.trans p3

theorem listed_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {t : String} {k : Nat} {g : Slicing} {i : Scan} {a : ColId} {ty : Ty} {s : Scan} {hd : Head} {l : List Asn}
    (hc : i.column? a = some (.subquery ty "ARRAY" [] none s, .singleRow hd)) (h : (match s.head.ids with | [m] => s.lists t k g m | _ => false) = true)
    (hl : Scan.Ev (meaning D w n) (.mk T []) .empty i (.ok l)) : ∃ r, l = [r] ∧ ∃ u, r a = some u ∧ Gathered w.env T t k g u := by
  split at h
  rotate_left
  · cases h
  rename_i m hm
  obtain ⟨r, v, a1, -, p3, rfl, p5⟩ := column_ev hc hl (P := fun _ => True) fun l hl => by cases (single_ok.1 hl); exact ⟨_, rfl, trivial⟩
  generalize he : Expr.subquery ty "ARRAY" [] none s = e at p3
  cases p3 with
  | array _ p3 p4 =>
    cases he
    rw [hm] at p4
    obtain ⟨rows, p6, p7, p8⟩ := lists_ev hD h p3 p4
    exact ⟨a1, rfl, _, p5, rows, p6, .inr ⟨_, rfl, p7⟩, p8⟩
  | _ => simp at he

theorem collects_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {t : String} {k : Nat} {g : Slicing} {q : Stmt} {res : List (List Value)}
    (h : q.collects t k g = true) (hq : Stmt.Ev (meaning D w n) T q (.ok res)) :
    ∃ v u rows, res = [[v]] ∧ Holder v u ∧ T t (.ok rows) ∧ (u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs) ∧
      ∀ b, HoldsSlice u b ↔ ∃ s ∈ rows, SameSlice w.env g k b s := by
  unfold Stmt.collects at h
  split at h
  rotate_left
  · cases h
  rename_i _ out ho
  split at h
  rotate_left
  · cases h
  rename_i e i hc
  split at h
  rotate_left
  · cases h
  rename_i a ha
  obtain ⟨et, rfl⟩ := heldCol_eq ha
  cases hq with | rows e1 e2 e3 =>
  have held : ∀ {l}, Scan.Ev (meaning D w n) (.mk T []) .empty i (.ok l) → ∃ r, l = [r] ∧ ∃ u, r a.id = some u ∧ Gathered w.env T t k g u := by
    clear e1 e2 e3
    intro l hl
    split at h
    · exact gathered_ev hD (by assumption) h hl
    · exact listed_ev hD (by assumption) h hl
    · cases h
  obtain ⟨r, v, a0, ⟨u, p1, p2⟩, p3, rfl, p5⟩ := column_ev hc e1 (P := fun r => ∃ u, r a.id = some u ∧ Gathered w.env T t k g u) fun l hl => held hl
  obtain ⟨rows, p2⟩ := p2
  have null : ∀ v, Expr.Ev (meaning D w n) (.mk T []) .empty r (.call (Build.fn "GoogleSQL:$is_null") Build.boolT [.col a false]) (.ok v) → v = some (.bool u.isNone) := fun _ hv => by
    obtain ⟨vs, q1, q2⟩ := plays_value hD (g := .isNull) (as := [.col a false]) (show (Build.fn "GoogleSQL:$is_null").plays [] Build.boolT 1 .isNull = true by decide +kernel) hv
    obtain ⟨v, rfl, q3⟩ := exprs_one.1 q1
    cases q3 with | col q3 =>
    cases p1.symm.trans q3
    cases q2; rfl
  have res1 : res = [[v]] := by
    rw [ho] at e2
    simp [Asn.vals, p5] at e2
    subst e2
    exact List.perm_singleton.1 e3
  obtain ⟨p6, p7, p8⟩ := p2
  rcases heldCol_ev p1 null p3 with ⟨rfl, -⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨_, u, rows, res1, .inl rfl, p6, p7, p8⟩
  · exact ⟨_, none, rows, res1, .inr ⟨rfl, rfl⟩, p6, p7, p8⟩
  · exact ⟨_, some (.arr []), rows, res1, .inl rfl, p6, .inr ⟨[], rfl, nofun⟩, fun b => Iff.trans ⟨(by rintro ⟨_, e, _, hp, -⟩; cases e; cases hp), (by rintro ⟨_, e, -⟩; cases e)⟩ (p8 b)⟩

/-! ## The MERGE that replaces them -/

/-- 意味: 式 `e` が、位置 `k` の列の値から仕方 `g` で作った分割が、変数 `p` の配列にあることを調べるものであること。`cs` は、列の番号ごとの位置。 -/
def Expr.asksHeld (cs : List (ColId × Fed)) (k : Nat) (g : Slicing) (p : String) : Expr → Bool
  | .call f t [e, .getField _ (.subquery _ "SCALAR" [] none s) 0] =>
    f.plays ([e].filterMap partOf) t 2 (.lib (.arr .inArray)) && (partOf e).isNone &&
      (match s.plainOf?, s.head.ids with
        | some (n, ps), [i] => n == p && decide (ps.lookup i = some (.at 0))
        | _, _ => false) &&
      cs.any fun q => decide (cs.lookup q.1 = some (.at k)) && g.reads q.1 e
  | _ => false

theorem asksHeld_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {cs : List (ColId × Fed)} {k : Nat} {g : Slicing} {p : String} {e : Expr}
    {pv u v : Value} {s : Stored} (h : e.asksHeld cs k g p = true) (hT : ∀ l, T p (.ok l) → l = [store [pv]]) (hu : Holder pv u)
    (hr : ∀ i c, cs.lookup i = some c → r i = c.of s) (hv : Expr.Ev (meaning D w n) (.mk T []) o r e (.ok v)) :
    ∃ a b, s k = some a ∧ g.value w.env a = .ok b ∧ (v = some (.bool true) ↔ HoldsSlice u b) := by
  unfold Expr.asksHeld at h
  split at h
  rotate_left
  · cases h
  rename_i f t e' t1 t2 s'
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, q, -, h4, h5⟩ := h
  have e1 : valueArgs [e', .getField t1 (.subquery t2 "SCALAR" [] none s') 0] = [e', .getField t1 (.subquery t2 "SCALAR" [] none s') 0] := by
    simp only [valueArgs, List.filter_cons, h2]; rfl
  obtain ⟨vs, h6, h7⟩ := plays_value hD (g := .lib (.arr .inArray)) (by rw [e1]; simp only [List.filterMap_cons, partOf, List.filterMap_nil] at h1 ⊢; exact h1) hv
  rw [e1] at h6
  cases h6 with | cons h6 h8 =>
  obtain ⟨v2, rfl, h9⟩ := exprs_one.1 h8
  obtain ⟨a, h10, h11⟩ := reads_value hD h5 h6
  rw [hr _ _ h4] at h10
  refine ⟨a, _, h10, h11, ?_⟩
  split at h3
  rotate_left
  · cases h3
  rename_i n' ps i hp hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  obtain ⟨rfl, h3⟩ := h3
  -- the value of the variable
  have sub : ∀ {v}, Expr.Ev (meaning D w n) (.mk T []) o r (.subquery t2 "SCALAR" [] none s') (.ok v) → v = pv := fun hv => by
    rcases scalar_ev hv with ⟨_, q1, -⟩ | ⟨_, a, q1, q2⟩
    · obtain ⟨rows, L, q3, q4, q5⟩ := plainOf_ev hp q1
      cases hT _ q3
      cases q4.nil_eq
      exact q5.elim
    · obtain ⟨rows, L, q3, q4, q5⟩ := plainOf_ev hp q1
      cases hT _ q3
      cases List.perm_singleton.1 q4.symm
      have := q5.1 _ _ h3
      rw [hi] at q2
      simp only [Asn.vals, List.mapM_cons, List.mapM_nil, this] at q2
      exact (List.cons.inj (Option.some.inj q2)).1.symm
  have arr : v2 = u := by
    cases h9 with
    | getField q1 q2 =>
      rcases hu with hu | ⟨hu, -⟩
      · cases (sub q1).trans hu; cases q2; rfl
      · cases (sub q1).trans hu
    | getNull q1 =>
      rcases hu with hu | ⟨-, hu⟩
      · cases (sub q1).trans hu
      · exact hu.symm
  subst arr
  exact inArray_app h7

/-- 意味: 行 `s` の分割が、配列 `u` にあること。 -/
def Struck (env : Core.Env) (g : Slicing) (k : Nat) (u : Value) (s : Stored) : Prop := ∃ a b, s k = some a ∧ g.value env a = .ok b ∧ HoldsSlice u b

/-- 意味: 行を消す条件 `e` が、行の分割が変数 `p` の配列にあることを求めるものであること。`narrowed` が真なら、AND でほかの条件が続いてもよい。 -/
def Expr.strikes (narrowed : Bool) (cs : List (ColId × Fed)) (k : Nat) (g : Slicing) (p : String) (e : Expr) : Bool :=
  e.asksHeld cs k g p || narrowed && match e with
    | .call f _ (a :: _) => f.name == "GoogleSQL:$and" && a.asksHeld cs k g p
    | _ => false

theorem strikes_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {cs : List (ColId × Fed)} {k : Nat} {g : Slicing} {p : String} {narrowed : Bool} {e : Expr}
    {pv u v : Value} {s : Stored} (h : e.strikes narrowed cs k g p = true) (hT : ∀ l, T p (.ok l) → l = [store [pv]]) (hu : Holder pv u)
    (hr : ∀ i c, cs.lookup i = some c → r i = c.of s) (hv : Expr.Ev (meaning D w n) (.mk T []) o r e (.ok v)) :
    (v = some (.bool true) → Struck w.env g k u s) ∧ (narrowed = false → Struck w.env g k u s → v = some (.bool true)) := by
  have asks : ∀ {e v}, e.asksHeld cs k g p = true → Expr.Ev (meaning D w n) (.mk T []) o r e (.ok v) → (v = some (.bool true) ↔ Struck w.env g k u s) := fun h hv => by
    obtain ⟨x1, x2, e1, e2, e3⟩ := asksHeld_ev hD h hT hu hr hv
    rw [e3]
    exact ⟨fun h => ⟨x1, x2, e1, e2, h⟩, fun ⟨y1, y2, f1, f2, f3⟩ => by
      cases e1.symm.trans f1; cases e2.symm.trans f2; exact f3⟩
  unfold Expr.strikes at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨(asks h hv).1, fun _ => (asks h hv).2⟩
  · obtain ⟨rfl, h⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨fun ht => ?_, nofun⟩
    split at h
    rotate_left
    · cases h
    rename_i f ty a as
    simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    rcases and_inv h.1 hv with ⟨rs, h1, h2⟩ | ⟨_, h1⟩
    · cases h1 with | cons h1 h3 =>
      cases (and_allTrue h2).1 ht _ List.mem_cons_self
      exact (asks h.2 h1).1 rfl
    · cases h1

/-- 意味: 式の並びが、位置 `is` の列を、順に 1 つずつ読むものであること。 -/
def readsWhole (cs : List (ColId × Fed)) (is : List Nat) (es : List Expr) : Bool :=
  decide ((es.map fun | .col d false => cs.lookup d.id | _ => none) = is.map fun i => some (Fed.at i))

/-- 意味: 行 `s` の、位置 `is` の列の値の並びが `v` であること。 -/
def RowAt (is : List Nat) (s : Stored) (v : List Value) : Prop := is.mapM s = some v

/-- 意味: 文が、テーブル `t` の `m` 個の列を持つ行のうち、分割（位置 `k` の列から仕方 `g` で作る値）が変数 `p` の配列にあるものをすべて（`narrowed` が真なら、そのうち、AND で続くほかの条件も満たすものだけを）消し、テーブル `temp` のすべての行を、列を `order` の位置の順に並べて加えるだけの MERGE であること。 -/
def Dml.swaps (narrowed : Bool) (t : Target) (temp p : String) (m : Nat) (order : List Nat) (k : Nat) (g : Slicing) : Dml → Bool
  | .merge s (.lit _ l _ _) [⟨.target, c, none⟩, ⟨.source, .lit _ l' _ _, some es⟩] =>
    decide (l.value? = some (some (.bool false))) && decide (l'.value? = some (some (.bool true))) &&
      (match t.scan.plainOf?, s.plainOf? with
        | some (n, ts), some (n', ss) => n == t.name && n' == temp && readsWhole ts (List.range m) (t.ids.map fun i => .col ⟨i, "", "", .simple ""⟩ false) && readsWhole ss order es &&
            c.strikes narrowed ts k g p && (ts.all fun q => !s.head.ids.contains q.1) &&
            ss.all fun q => !t.scan.head.ids.contains q.1 && s.head.ids.contains q.1
        | _, _ => false)
  | _ => false

/-- A list in pairs with another splits as the other is filtered. -/
theorem each_sift {α β : Type} {R : α → β → Prop} {q : β → Bool} : ∀ {l : List α} {m : List β}, Each R l m →
    ∃ a b, l.Perm (a ++ b) ∧ Each R a (m.filter q) ∧ ∀ x ∈ b, ∃ y ∈ m, q y = false ∧ R x y
  | [], [], _ => ⟨[], [], .refl _, trivial, nofun⟩
  | x :: l, y :: m, ⟨h1, h2⟩ => by
    obtain ⟨a, b, h3, h4, h5⟩ := each_sift (q := q) h2
    cases hq : q y with
    | true => exact ⟨x :: a, b, h3.cons x, by rw [List.filter_cons, hq]; exact ⟨h1, h4⟩, fun z hz => have ⟨y, h6, h7⟩ := h5 z hz; ⟨y, List.mem_cons_of_mem _ h6, h7⟩⟩
    | false =>
      refine ⟨a, x :: b, (h3.cons x).trans List.perm_middle.symm, by rw [List.filter_cons, hq]; exact h4, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, List.mem_cons_self, hq, h1⟩
      · have ⟨y, h6, h7⟩ := h5 z hz; exact ⟨y, List.mem_cons_of_mem _ h6, h7⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem readsWhole_vals {cs : List (ColId × Fed)} {s : Stored} {a : Asn} (ha : ∀ i c, cs.lookup i = some c → a i = c.of s) : ∀ {is : List Nat} {ids : List ColId} {vs : List Value},
    (ids.map fun i => cs.lookup i) = is.map (fun i => some (Fed.at i)) → a.vals ids = some vs → is.mapM s = some vs
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h
  | i :: is, d :: ids, vs, h, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    unfold Asn.vals at hv
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv ⊢
    obtain ⟨v, h1, vs', h2, rfl⟩ := hv
    exact ⟨v, (ha _ _ h.1).symm.trans h1, vs', readsWhole_vals ha h.2 h2, rfl⟩

theorem readsWhole_exprs {M : Meaning} {cs : List (ColId × Fed)} {s : Stored} {a : Asn} (ha : ∀ i c, cs.lookup i = some c → a i = c.of s) : ∀ {is : List Nat} {es : List Expr}
    {vs : List Value}, (es.map fun | .col d false => cs.lookup d.id | _ => none) = is.map (fun i => some (Fed.at i)) → Exprs.Ev M x o a es (.ok vs) → is.mapM s = some vs
  | [], [], _, _, h => by cases h; rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h
  | i :: is, e :: es, vs, h, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases hv with | cons h1 h2 =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    have h3 := h.1
    split at h3
    · cases h1 with | col h1 => exact ⟨_, (ha _ _ h3).symm.trans h1, _, readsWhole_exprs ha h.2 h2, rfl⟩
    · cases h3

/-- **What the MERGE leaves**: all new rows, and the old rows but some of the partitions named in the variable — but all of them, if the condition asks nothing more. -/
theorem swaps_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {t : Target} {temp p : String} {m k : Nat} {order : List Nat} {g : Slicing} {narrowed : Bool} {d : Dml}
    {pv u : Value} {res : List (List Value)} (h : d.swaps narrowed t temp p m order k g = true) (hT : ∀ l, T p (.ok l) → l = [store [pv]]) (hu : Holder pv u)
    (hd : Dml.Ev (meaning D w n) (.mk T []) t d (.ok res)) :
    ∃ old new left gone kept added, T t.name (.ok old) ∧ T temp (.ok new) ∧ res.Perm (kept ++ added) ∧ old.Perm (left ++ gone) ∧
      (∀ s ∈ gone, Struck w.env g k u s) ∧ (narrowed = false → ∀ s ∈ left, ¬ Struck w.env g k u s) ∧
      Each (RowAt (List.range m)) left kept ∧ Each (RowAt order) new added := by
  unfold Dml.swaps at h
  split at h
  rotate_left
  · cases h
  rename_i s ty l b f c ty' l' b' f' es
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hl'⟩, h⟩ := h
  split at h
  rotate_left
  · cases h
  rename_i tn cs n' ss' ht hs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_true, readsWhole, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have free : ∀ {h : Head} {i : ColId}, h.ids.contains i = false → nullRow h i = none := fun hi => of_absent fun hm => by
    rw [List.contains_iff_mem.2 hm] at hi; cases hi
  cases hd with
  | @merge _ _ _ ts ss hits js ns ws old' rows a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
  obtain ⟨old, L, o1, o2, o3⟩ := plainOf_ev ht a1
  obtain ⟨sl, a3, rfl⟩ := a3
  obtain ⟨new, K, n1, n2, n3⟩ := plainOf_ev hs a3
  -- the rows of both sides, in the order in which the statement met them
  obtain ⟨old1, o4, o5⟩ := each_perm o2 (Each.flip o3)
  have o4 := Each.flip o4
  obtain ⟨new1, n4, n5⟩ := each_perm n2 (Each.flip n3)
  have n4 : Each (fun (b : Asn) (s : Stored) => ∀ i c, ss'.lookup i = some c → (nullRow t.scan.head).with b i = c.of s) (sl.map (Asn.only s.head.ids)) new1 := by
    refine Each.map_left.1 (fed_mono (fun {b s'} hb i c hi => ?_) n4)
    have hm := h5 _ (fed_found hi)
    rw [Asn.with, free hm.1, Option.or_none, Asn.only, ite_eq_left (List.contains_iff_mem.1 hm.2)]
    exact hb i c hi
  generalize sl.map (Asn.only s.head.ids) = ss at *
  -- no pair matches
  have none_ : ∀ bs ∈ hits, bs.any id = false ∧ ∀ i : Nat, bs[i]? ≠ some true := fun bs hb => by
    obtain ⟨r, -, -, hr⟩ := each_mem (Each.flip a4) _ hb
    have : ∀ {ss : List Asn} {bs : List Bool}, OnEach.Ev (meaning D w n) (.mk T []) .empty (some (.lit ty l b f)) r ss (.ok bs) → ∀ b ∈ bs, b = false := by
      intro ss
      induction ss with
      | nil => intro bs h; cases h; simp
      | cons s ss ih =>
        intro bs h
        cases h with | cons h h' =>
        cases h with | lit h =>
        rw [hl] at h; cases h
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · decide
        · exact ih h' b hb
    have := this hr
    refine ⟨by simpa [List.any_eq_false] using this, fun i hi => ?_⟩
    cases this _ (List.mem_of_getElem? hi)
  have len := Core.Each.length a4
  let left (a : Asn × Nat) : Joined Nat := ⟨some a.2, .target, a.1.with (nullRow s.head)⟩
  let right (b : Asn) : Joined Nat := ⟨none, .source, (nullRow t.scan.head).with b⟩
  have shape : joined t.scan.head s.head ts.zipIdx ss hits = ts.zipIdx.map left ++ ss.map right := by
    unfold joined
    congr 1
    · have : ∀ {l : List (Asn × Nat)} {hs : List (List Bool)}, l.length = hs.length → (∀ bs ∈ hs, bs.any id = false) →
          ((l.zip hs).flatMap fun a => if a.2.any id then ((ss.zip a.2).filter (·.2)).map fun b => (⟨some a.1.2, .both, a.1.1.with b.1⟩ : Joined Nat)
            else [⟨some a.1.2, .target, a.1.1.with (nullRow s.head)⟩]) = l.map left := by
        intro l
        induction l with
        | nil => intro hs _ _; rfl
        | cons a l ih =>
          intro hs h1 h2
          cases hs with
          | nil => cases h1
          | cons b hs =>
            rw [List.zip_cons_cons, List.flatMap_cons, ih (by simpa using h1) fun bs hb => h2 _ (List.mem_cons_of_mem _ hb), h2 b List.mem_cons_self]
            rfl
      exact this (by simpa using len) fun bs hb => (none_ bs hb).1
    · rw [List.filter_eq_self.2 fun b _ => by simpa using fun bs hb => (none_ bs hb).2 b.2]
      conv => rhs; rw [← List.zipIdx_map_fst 0 ss, List.map_map]
      rfl
  rw [shape] at a5
  subst a5
  obtain ⟨m1, m2, rfl, c1, c2⟩ := fed_append a6
  have l1 := Core.Each.length c1
  -- which clause applies to a row of the table
  have cond : ∀ {a : Asn × Nat} {q : Nat} {s' : Stored}, FedBy cs s' a.1 → Chosen.Ev (meaning D w n) (.mk T []) (left a).row
      (clausesFor .target [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩]) (.ok q) → (q = 0 ∨ q = 1) ∧ (q ≠ 0 → Struck w.env g k u s') ∧ (narrowed = false → q = 0 → ¬ Struck w.env g k u s') := by
    intro a q s' ha hq
    have row : ∀ i c, cs.lookup i = some c → (left a).row i = c.of s' := fun i c hi => by
      show Asn.with a.1 (nullRow s.head) i = _
      rw [Asn.with, free (h4 _ (fed_found hi)), Option.none_or]; exact ha i c hi
    rw [show clausesFor .target [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩] = [(1, ⟨.target, c, none⟩)] from rfl] at hq
    cases hq with
    | hit hq => exact ⟨.inr rfl, fun _ => (strikes_ev hD h3 hT hu row hq).1 rfl, nofun⟩
    | miss hq hv hr =>
      cases hr
      exact ⟨.inl rfl, fun h => absurd rfl h, fun hn _ hs => hv ((strikes_ev hD h3 hT hu row hq).2 hn hs)⟩
  -- a source row is written
  have write : ∀ {b : Asn} {q : Nat}, Chosen.Ev (meaning D w n) (.mk T []) (right b).row (clausesFor .source [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩]) (.ok q) → q = 2 := by
    intro b q hq
    rw [show clausesFor .source [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩] = [(2, ⟨.source, .lit ty' l' b' f', some es⟩)] from rfl] at hq
    cases hq with
    | hit hq => rfl
    | miss hq hv hr =>
      cases hq with | lit hq =>
      rw [hl'] at hq; cases hq; exact absurd rfl hv
  obtain ⟨w1, w2, rfl, d1, d2⟩ := fed_append (a := (ts.zipIdx.map left).zip m1) (b := (ss.map right).zip m2) (by rw [← List.zip_append (by simpa using l1)]; exact a7)
  have gone : w1.filterMap id = [] := List.filterMap_eq_nil_iff.2 fun v hv => by
    obtain ⟨⟨j, q⟩, hp, -, hw⟩ := each_mem (Each.flip d1) _ hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    have hq := each_zip c1 _ hp
    obtain ⟨s', -, -, hs'⟩ := each_mem (Each.flip o4) a.1 (by have := List.mem_map_of_mem (f := Prod.fst) ha; rwa [List.zipIdx_map_fst] at this)
    have := (cond hs' hq).1
    have hw : Wrote (meaning D w n) (.mk T []) _ (left a).row q v := hw
    rcases this with rfl | rfl <;> exact hw
  have news : Each (RowAt order) new1 (w2.filterMap id) := by
    have : ∀ {ss : List Asn} {new1 : List Stored} {m2 : List Nat} {w2 : List (Option (List Value))},
        Each (fun (b : Asn) (s : Stored) => ∀ i c, ss'.lookup i = some c → (nullRow t.scan.head).with b i = c.of s) ss new1 →
        Each (fun j q => Chosen.Ev (meaning D w n) (.mk T []) j.row (clausesFor j.side [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩]) (.ok q)) (ss.map right) m2 →
        Each (fun p v => Wrote (meaning D w n) (.mk T []) [⟨.target, c, none⟩, ⟨.source, .lit ty' l' b' f', some es⟩] p.1.row p.2 v) ((ss.map right).zip m2) w2 →
        Each (RowAt order) new1 (w2.filterMap id) := by
      intro ss
      induction ss with
      | nil =>
        intro new1 m2 w2 e1 e2 e3
        cases new1 with
        | cons => exact e1.elim
        | nil =>
          cases w2 with
          | nil => trivial
          | cons => exact e3.elim
      | cons b ss ih =>
        intro new1 m2 w2 e1 e2 e3
        cases new1 with
        | nil => exact e1.elim
        | cons s' new1 =>
        cases m2 with
        | nil => exact e2.elim
        | cons q m2 =>
        cases w2 with
        | nil => exact e3.elim
        | cons v w2 =>
        cases write e2.1
        obtain ⟨vs, rfl, hv⟩ := (show ∃ vs, v = some vs ∧ Exprs.Ev (meaning D w n) (.mk T []) .empty (right b).row es (.ok vs) from e3.1)
        exact ⟨readsWhole_exprs e1.1 h2 hv, ih e1.2 e2.2 e3.2⟩
    exact this n4 c2 d2
  -- the rows that stay
  have pairs : Each (fun (s' : Stored) (a : Asn × Nat) => FedBy cs s' a.1 ∧ a ∈ ts.zipIdx) old1 ts.zipIdx := by
    have : Each (fun (s' : Stored) (a : Asn × Nat) => FedBy cs s' a.1) old1 ts.zipIdx := Each.map_right.2 (by rw [List.zipIdx_map_fst]; exact o4)
    exact Each.with_mem this
  have same : ∀ {a a' : Asn × Nat}, a ∈ ts.zipIdx → a' ∈ ts.zipIdx → a'.2 = a.2 → a' = a := fun {a a'} ha ha' e1 => by
    have e2 := List.mem_zipIdx_iff_getElem?.1 ha'
    have e3 := List.mem_zipIdx_iff_getElem?.1 ha
    rw [e1, e3] at e2
    exact Prod.ext (Option.some.inj e2).symm e1
  obtain ⟨stay, gone', o6, s1, s2⟩ := each_sift (q := fun a => ((ts.zipIdx.map left ++ ss.map right).zip (m1 ++ m2)).all fun p => decide (p.1.target = some a.2 → p.2 = 0)) pairs
  have kept1 : Each (RowAt (List.range m)) stay old' := by
    refine fed_trans (P := fun (s' : Stored) (a : Asn) => FedBy cs s' a) (Q := fun r v => r.vals t.ids = some v) (fun s' r v hs' hv => ?_) (Each.map_right.1 (fed_mono (fun h => h.1) s1)) a10
    exact readsWhole_vals hs' (by simpa [Function.comp_def] using h1) hv
  obtain ⟨added, k3, k4⟩ := each_perm n5.symm news
  refine ⟨old, new, stay, gone', old', added, o1, n1, ?_, o5.symm.trans o6, fun s' hs => ?_, fun hn s' hs => ?_, kept1, k3⟩
  · rw [List.filterMap_append, gone, List.nil_append] at a11
    exact a11.trans (List.Perm.append (.refl _) k4.symm)
  · obtain ⟨a, -, hq, hs', ha⟩ := s2 s' hs
    obtain ⟨⟨j, q⟩, hp, hq⟩ := List.all_eq_false.1 hq
    simp only [decide_eq_true_eq, Classical.not_imp] at hq
    have hc := each_zip a6 _ hp
    rcases List.mem_append.1 (List.of_mem_zip hp).1 with hm | hm
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hm
      cases same ha ha' (Option.some.inj hq.1)
      exact (cond hs' hc).2.1 hq.2
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hm
      cases hq.1
  · obtain ⟨a, hm, -, hs', ha⟩ := each_mem s1 s' hs
    have hall := List.all_eq_true.1 (List.mem_filter.1 hm).2
    obtain ⟨q, -, hz, hc⟩ := each_mem a6 (left a) (List.mem_append_left _ (List.mem_map_of_mem ha))
    exact (cond hs' hc).2.2 hn (by simpa [left] using hall _ hz)
end Flowtract.GoogleSql.Tree
