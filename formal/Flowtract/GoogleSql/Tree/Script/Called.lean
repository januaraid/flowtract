import Flowtract.GoogleSql.Tree.WithDirect

/-!
# Flowtract.GoogleSql.Tree.Script.Called — the body of a function on the values of its arguments

A temporary function has parameters and a body. A call computes the arguments, each once, and then the body on a row that has their
values in the columns of the parameters (`FunDef.Ev`). `Expr.fill` writes the arguments at the places of the parameters instead. It has every outcome of
the call if an argument that can fail stands at a place that is always computed (`fill_to`, `fill_err`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning}

/-- 意味: スクリプトの関数の定義。引数ごとの列、結果の型、引数をその列として読む本体。 -/
structure FunDef where
  params : List Col
  type : Ty
  body : Expr

/-- 意味: 関数を引数の値 `vs` で呼んだ結果。引数の列に `vs` を入れた 1 行の上で、本体を計算した結果で、テーブルもほかの列も見えない。 -/
def FunDef.Ev (M : Meaning) (d : FunDef) (vs : List Value) (res : Except Err Value) : Prop :=
  vs.length = d.params.length ∧ Expr.Ev M (.mk (fun _ _ => False) []) .empty (.of (d.params.map (·.id)) vs) d.body res

/-- 意味: 列 `c` に決めた式。 -/
def given (σ : List (Col × Expr)) (c : Col) : Option Expr := (σ.find? fun w => w.1 = c).map (·.2)

mutual
/-- 意味: 問い合わせを含まず、いまの行の列は `σ` にあるものだけを読む式であること。 -/
def Expr.sealed (σ : List (Col × Expr)) : Expr → Bool
  | .lit .. => true
  | .col c k => !k && (given σ c).isSome
  | .call _ _ as => Exprs.sealed σ as
  | .cast _ a _ => a.sealed σ
  | .makeStruct _ as => Exprs.sealed σ as
  | .getField _ a _ => a.sealed σ
  | .withExpr _ _ _ b => b.sealed σ
  | .subquery .. => false
def Exprs.sealed (σ : List (Col × Expr)) : List Expr → Bool
  | [] => true
  | a :: as => a.sealed σ && Exprs.sealed σ as
end

mutual
/-- 意味: 列を読む所に、`σ` が決めた式を置いたもの。 -/
def Expr.fill (σ : List (Col × Expr)) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c k => (given σ c).getD (.col c k)
  | .call f t as => .call f t (Exprs.fill σ as)
  | .cast t a s => .cast t (a.fill σ) s
  | .makeStruct t as => .makeStruct t (Exprs.fill σ as)
  | .getField t a i => .getField t (a.fill σ) i
  | .withExpr t vs a b => .withExpr t (Columns.fill σ vs) (a.fill σ) (b.fill σ)
  | .subquery t k ps i s => .subquery t k ps i s
def Exprs.fill (σ : List (Col × Expr)) : List Expr → List Expr
  | [] => []
  | a :: as => a.fill σ :: Exprs.fill σ as
def Columns.fill (σ : List (Col × Expr)) : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.fill σ) :: Columns.fill σ as
end

theorem given_mem {σ : List (Col × Expr)} {c : Col} {e : Expr} (h : given σ c = some e) : (c, e) ∈ σ := by
  simp only [given, Option.map_eq_some_iff] at h
  obtain ⟨w, h1, rfl⟩ := h
  have h2 := List.find?_some h1
  simp only [decide_eq_true_eq] at h2
  subst h2
  exact List.mem_of_find?_eq_some h1

variable {σ : List (Col × Expr)} {x y : Ctx} {o r o' r' : Asn}

theorem withExpr_part (t : Ty) (vs : List (Col × Expr)) (a : Expr) (vs' : List (Col × Expr)) (a' : Expr) {b b' : Expr} (h : Expr.To M x o r y o' r' b b') :
    Expr.To M x o r y o' r' (.withExpr t vs a b) (.withExpr t vs' a' b') := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with | withExpr h1 => exact .withExpr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | withExpr h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .withExpr h5, h6⟩

mutual
/-- 意味: 置いた式のそれぞれに、列に入れた値が許されるなら、式を置いたものにも、元の式に許される結果がすべて許される。 -/
theorem Expr.fill_to (h : ∀ c e, given σ c = some e → Expr.To M x o r y o' r' (.col c false) e) :
    ∀ e : Expr, e.sealed σ = true → Expr.To M x o r y o' r' e (e.fill σ)
  | .lit t l b i, _ => by
    simp only [Expr.fill]
    refine ⟨rfl, rfl, fun h => ?_, ?_⟩
    · cases h with | lit h => exact .lit h
    · rintro e ⟨p, h, -⟩; cases h
  | .col c k, hp => by
    simp only [Expr.sealed, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hp
    simp only [Expr.fill, he, Option.getD_some]; exact h c e he
  | .call f t as, hp => by simp only [Expr.sealed] at hp; simp only [Expr.fill]; exact call_to f t (Exprs.fill_to h as hp)
  | .cast t a s, hp => by simp only [Expr.sealed] at hp; simp only [Expr.fill]; exact cast_to t s (Expr.fill_to h a hp)
  | .makeStruct t as, hp => by simp only [Expr.sealed] at hp; simp only [Expr.fill]; exact makeStruct_to t (Exprs.fill_to h as hp)
  | .getField t a i, hp => by simp only [Expr.sealed] at hp; simp only [Expr.fill]; exact getField_to t i (Expr.fill_to h a hp)
  | .withExpr t vs a b, hp => by simp only [Expr.sealed] at hp; simp only [Expr.fill]; exact withExpr_part t vs a _ _ (Expr.fill_to h b hp)
  | .subquery .., hp => by simp [Expr.sealed] at hp
theorem Exprs.fill_to (h : ∀ c e, given σ c = some e → Expr.To M x o r y o' r' (.col c false) e) :
    ∀ as : List Expr, Exprs.sealed σ as = true → Each (Expr.To M x o r y o' r') as (Exprs.fill σ as)
  | [], _ => by simp only [Exprs.fill]; trivial
  | a :: as, hp => by
    simp only [Exprs.sealed, Bool.and_eq_true] at hp; simp only [Exprs.fill]
    exact ⟨Expr.fill_to h a hp.1, Exprs.fill_to h as hp.2⟩
end

theorem Exprs.fill_eq : ∀ as : List Expr, Exprs.fill σ as = as.map (Expr.fill σ)
  | [] => by simp only [Exprs.fill, List.map_nil]
  | a :: as => by simp only [Exprs.fill, List.map_cons, Exprs.fill_eq as]

/-- 意味: 置く式がどれも、列と同じ型の、普通の値の式であること。 -/
def Fitted (σ : List (Col × Expr)) : Prop := ∀ w ∈ σ, w.2.type = w.1.type ∧ partOf w.2 = none

theorem Expr.fill_part (hf : Fitted σ) (e : Expr) : partOf (e.fill σ) = partOf e := by
  cases e with
  | col c k =>
    simp only [Expr.fill]
    cases h : given σ c with
    | none => rfl
    | some a => exact (hf _ (given_mem h)).2
  | _ => simp only [Expr.fill, partOf]

theorem Expr.fill_type (hf : Fitted σ) (e : Expr) : (e.fill σ).type = e.type := by
  cases e with
  | col c k =>
    simp only [Expr.fill]
    cases h : given σ c with
    | none => rfl
    | some a => exact (hf _ (given_mem h)).1
  | _ => simp only [Expr.fill, Expr.type]

theorem Exprs.fill_mem (hf : Fitted σ) {as : List Expr} {b : Expr} (hb : b ∈ as) (hp : partOf b = none) : b.fill σ ∈ valueArgs (Exprs.fill σ as) := by
  rw [Exprs.fill_eq]
  exact List.mem_filter.2 ⟨List.mem_map_of_mem hb, by simp [Expr.fill_part hf, hp]⟩

mutual
/-- 意味: 必ず計算される所に置いた式が失敗しうるなら、全体も、同じエラーで失敗しうる。 -/
theorem Expr.fill_err (hf : Fitted σ) {c : Col} {a : Expr} (hc : given σ c = some a) {er : Err} (h0 : Expr.Ev M x o r a (.error er)) :
    ∀ e : Expr, e.needs c = true → Expr.Ev M x o r (e.fill σ) (.error er)
  | .lit .., h => by simp [Expr.needs] at h
  | .subquery .., h => by simp [Expr.needs] at h
  | .col d k, h => by
    simp only [Expr.needs, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Expr.fill, hc, Option.getD_some]; exact h0
  | .call f t as, h => by
    simp only [Expr.needs, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Exprs.fill_err hf hc h0 as h.2
    simp only [Expr.fill]
    exact .callErr (Fn.ordinary_name h.1) (.err (Exprs.fill_mem hf hb (Expr.needs_part h1)) h2)
  | .cast t b s, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .castErr (Expr.fill_err hf hc h0 b h)
  | .getField t b i, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .getErr (Expr.fill_err hf hc h0 b h)
  | .withExpr t vs a b, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .withExpr (Expr.fill_err hf hc h0 b h)
  | .makeStruct t as, h => by
    simp only [Expr.needs] at h
    obtain ⟨b, hb, -, h2⟩ := Exprs.fill_err hf hc h0 as h
    simp only [Expr.fill]
    exact .makeErr (.err (by rw [Exprs.fill_eq]; exact List.mem_map_of_mem hb) h2)
theorem Exprs.fill_err (hf : Fitted σ) {c : Col} {a : Expr} (hc : given σ c = some a) {er : Err} (h0 : Expr.Ev M x o r a (.error er)) :
    ∀ as : List Expr, Expr.needsOne c as = true → ∃ b ∈ as, b.needs c = true ∧ Expr.Ev M x o r (b.fill σ) (.error er)
  | [], h => by simp [Expr.needsOne] at h
  | a :: as, h => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a, List.mem_cons_self, h1, Expr.fill_err hf hc h0 a h1⟩
    · obtain ⟨b, hb, h3⟩ := Exprs.fill_err hf hc h0 as h2
      exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩
end

mutual
/-- 意味: 必ず計算される所に置いた式の中の、ほかの計算を待たずに計算される部分は、全体の中でもそうである。 -/
theorem Expr.fill_apart (hf : Fitted σ) {c : Col} {a p : Expr} (hc : given σ c = some a) (h0 : Apart M a p) :
    ∀ e : Expr, e.needs c = true → Apart M (e.fill σ) p
  | .lit .., h => by simp [Expr.needs] at h
  | .subquery .., h => by simp [Expr.needs] at h
  | .col d k, h => by
    simp only [Expr.needs, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Expr.fill, hc, Option.getD_some]; exact h0
  | .call f t as, h => by
    simp only [Expr.needs, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Exprs.fill_apart hf hc h0 as h.2
    simp only [Expr.fill]
    exact .call (Exprs.fill_mem hf hb (Expr.needs_part h1)) h2
  | .cast t b s, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .cast (Expr.fill_apart hf hc h0 b h)
  | .getField t b i, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .getField (Expr.fill_apart hf hc h0 b h)
  | .withExpr t vs a b, h => by simp only [Expr.needs] at h; simp only [Expr.fill]; exact .withExpr (Expr.fill_apart hf hc h0 b h)
  | .makeStruct t as, h => by
    simp only [Expr.needs] at h
    obtain ⟨b, hb, -, h2⟩ := Exprs.fill_apart hf hc h0 as h
    simp only [Expr.fill]
    exact .makeStruct (by rw [Exprs.fill_eq]; exact List.mem_map_of_mem hb) h2
theorem Exprs.fill_apart (hf : Fitted σ) {c : Col} {a p : Expr} (hc : given σ c = some a) (h0 : Apart M a p) :
    ∀ as : List Expr, Expr.needsOne c as = true → ∃ b ∈ as, b.needs c = true ∧ Apart M (b.fill σ) p
  | [], h => by simp [Expr.needsOne] at h
  | a :: as, h => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a, List.mem_cons_self, h1, Expr.fill_apart hf hc h0 a h1⟩
    · obtain ⟨b, hb, h3⟩ := Exprs.fill_apart hf hc h0 as h2
      exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩
end

/-- 意味: 引数の列 `ps` に式 `cs` を置くこと。列の番号は重ならない。 -/
theorem given_zip : ∀ {ps : List Col} {cs : List Expr} {vs : List Value}, (ps.map (·.id)).Nodup → Exprs.Ev M y o' r' cs (.ok vs) →
    ∀ c e, given (ps.zip cs) c = some e → ∃ v, Asn.of (ps.map (·.id)) vs c.id = some v ∧ Expr.Ev M y o' r' e (.ok v)
  | [], _, _, _, _, _, _, h => by simp [given] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [given] at h
  | p :: ps, a :: cs, _, hn, hv, c, e, h => by
    cases hv with
    | cons h1 h2 =>
      rw [List.map_cons, List.nodup_cons] at hn
      by_cases hc : p = c
      · subst hc
        simp only [given, List.zip_cons_cons, List.find?_cons, decide_true, Option.map_some, Option.some.injEq] at h
        subst h; exact ⟨_, by simp [Asn.of], h1⟩
      · have h' : given (ps.zip cs) c = some e := by simpa [given, List.find?_cons, hc] using h
        obtain ⟨v, h3, h4⟩ := given_zip hn.2 h2 c e h'
        have : c.id ≠ p.id := fun e => hn.1 (e ▸ List.mem_map_of_mem (List.of_mem_zip (given_mem h')).1)
        exact ⟨v, by simpa [Asn.of, this] using h3, h4⟩

/-- 題名: 引数を本体の中に置いた式には、引数を計算してから本体を計算した結果が、すべて許される

変数:
* `d` — 関数
* `cs` — 引数
* `vs` — 引数の値
* `res` — 本体の結果 -/
theorem FunDef.Ev.filled {d : FunDef} {cs : List Expr} {vs : List Value} {res : Except Err Value} (h : d.Ev M vs res) (hv : Exprs.Ev M y o' r' cs (.ok vs))
    (hn : (d.params.map (·.id)).Nodup) (hf : Fitted (d.params.zip cs)) (hp : d.body.sealed (d.params.zip cs) = true) :
    Expr.Ev M y o' r' (d.body.fill (d.params.zip cs)) res := by
  refine (Expr.fill_to (fun c e he => ?_) d.body hp).ev h.2
  obtain ⟨v, h1, h2⟩ := given_zip hn hv c e he
  have := hf _ (given_mem he)
  refine ⟨this.1.symm, this.2.symm, fun h3 => ?_, ?_⟩
  · cases h3 with
    | col h3 => rw [h1] at h3; cases h3; exact h2
  · rintro _ ⟨_, h3, -⟩; cases h3

/-- 意味: 式の中の、ほかの計算を待たずに計算される部分が失敗しうるなら、式も、同じエラーで失敗しうる。 -/
theorem Apart.fails {a p : Expr} {e : Err} (h : Apart M a p) (hp : Expr.Ev M x o r p (.error e)) : Expr.Ev M x o r a (.error e) := by
  induction h with
  | sub | extern => exact hp
  | operand hk _ ih => exact .inErr hk (ih hp)
  | call hm h1 ih =>
    rename_i f t as a p
    by_cases hn : f.name ∈ lazyNames
    · exact .early hn hm h1 hp
    · exact .callErr hn (.err hm (ih hp))
  | cast _ ih => exact .castErr (ih hp)
  | makeStruct hm _ ih => exact .makeErr (.err hm (ih hp))
  | getField _ ih => exact .getErr (ih hp)
  | withExpr _ ih => exact .withExpr (ih hp)

end Flowtract.GoogleSql.Tree
