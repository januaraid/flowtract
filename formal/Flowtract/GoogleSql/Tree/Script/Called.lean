import Flowtract.GoogleSql.Tree.WithQuery
import Flowtract.GoogleSql.Tree.Equal

/-!
# Flowtract.GoogleSql.Tree.Script.Called — the body of a function on the values of its arguments

A temporary function has parameters and a body. A call computes the arguments, each once, and then the body on a row that has their
values in the columns of the parameters (`FunDef.Ev`). The statement Flowtract reads has the arguments at the places of the parameters instead, which
`Expr.becomes` checks, also inside the subquery a `WITH` in the body is rewritten to. It has every outcome of the call (`FunDef.Ev.filled`) if an argument
that can fail stands at a place that is always computed (`Expr.becomes_needs`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning}

/-- 意味: スクリプトの関数の定義。引数ごとの列、結果の型、引数をその列として読む本体。 -/
structure FunDef where
  params : List Col
  type : Ty
  body : Expr

/-- The order, the arguments first and then the body, is a choice of this model: the documentation says nothing of the order, of how often an argument is computed, nor of
one the body does not read. With the rule of an ordinary call the error of every argument is permitted, also of one that is not read.

意味: 関数を引数の値 `vs` で呼んだ結果。引数の列に `vs` を入れた 1 行の上で、本体を計算した結果で、テーブルもほかの列も見えない。引数を先に計算してから本体を計算するという順は、
このモデルが決めたもので、BigQuery の文書には書かれていない。 -/
def FunDef.Ev (M : Meaning) (d : FunDef) (vs : List Value) (res : Except Err Value) : Prop :=
  vs.length = d.params.length ∧ Expr.Ev M (.mk (fun _ _ => False) []) .empty (.of (d.params.map (·.id)) vs) d.body res

/-- 意味: 式 `q` が読む引数の位置。 -/
def FunDef.places (d : FunDef) (q : Expr) : List Nat := (List.range d.params.length).filter fun i => (d.params[i]?).any fun c => decide (c.id ∈ q.reads)

/-- 意味: 関数の本体に、式とは別に計算される部分があり、それが、位置 `is` の引数だけを読むこと。 -/
def FunDef.Hides (M : Meaning) (d : FunDef) (is : List Nat) : Prop := ∃ q, Apart M d.body q ∧ is = d.places q

/-- **A part of the body that is computed apart fails without the rest of the call.** It needs the arguments it reads only.

意味: 本体の中の、位置 `is` の引数だけを読む、別に計算される部分が、その引数の値 `vs` の上で、エラー `e` になりうること。 -/
def FunDef.Hidden (M : Meaning) (d : FunDef) (is : List Nat) (vs : List Value) (e : Err) : Prop := ∃ q, Apart M d.body q ∧ is = d.places q ∧ vs.length = is.length ∧
  Expr.Ev M (.mk (fun _ _ => False) []) .empty (.of (is.filterMap fun i => (d.params[i]?).map (·.id)) vs) q (.error e)

/-- 意味: 列 `c` に決めた式。 -/
def given (σ : List (Col × Expr)) (c : Col) : Option Expr := (σ.find? fun w => w.1 = c).map (·.2)

theorem given_mem {σ : List (Col × Expr)} {c : Col} {e : Expr} (h : given σ c = some e) : (c, e) ∈ σ := by
  simp only [given, Option.map_eq_some_iff] at h
  obtain ⟨w, h1, rfl⟩ := h
  have h2 := List.find?_some h1
  simp only [decide_eq_true_eq] at h2
  subst h2
  exact List.mem_of_find?_eq_some h1

/-! ## The arguments at the places of the parameters -/

/-- 意味: 列を読む所に置く式。`true` は、外側の問い合わせの列。「なし」の列は、読んではならない。 -/
abbrev Filler := Col → Bool → Option Expr

/-- 意味: 関数の本体の、引数の列に置く式。 -/
def Filler.of (σ : List (Col × Expr)) : Filler := fun c k => if k then none else given σ c

/-- 意味: 列 `ps` を受け取る副問い合わせの中で、列を読む所に置く式。中の行の列は、そのまま残す。 -/
def Filler.inner (ρ : Filler) (ps : List (Col × Bool)) : Filler := fun c k =>
  if k then (ps.find? fun p => p.1 = c).bind fun p => (ρ p.1 p.2).map (·.inward []) else some (.col c false)

/-- 意味: 副問い合わせが、列 `ps` の代わりに列 `qs` を受け取ってよいこと。置く式は、`qs` のほかの列を読まず、`qs` の列はどれも、置く式の 1 つである。 -/
def Filler.handed (ρ : Filler) (ps qs : List (Col × Bool)) : Bool :=
  decide (ps.map (·.1.id)).Nodup && decide (qs.map (·.1.id)).Nodup &&
    ps.all (fun c => (ρ c.1 c.2).any fun e => (e.free []).all fun d => qs.contains d) &&
    qs.all fun d => ps.any fun c => match ρ c.1 c.2 with
      | some (.col e k) => decide (e = d.1) && decide (k = d.2)
      | _ => false

mutual
/-- 意味: 式 `b` が、式 `a` の列を読む所に `ρ` の式を置いたものであることの検査。`WITH` の意味を持つ式に添えた、変数と結果の式の写し（計算には使わない）は、比べない。`n` は深さの上限。
問い合わせのうちで中を調べるのは、`WITH` を書き直した、1 行の上の計算だけである。 -/
def Expr.becomes : Nat → Filler → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, _, .lit t l e i, b => Expr.same (n + 1) (.lit t l e i) b
  | n + 1, ρ, .col c k, b => (ρ c k).any fun e => Expr.same (n + 1) e b
  | n + 1, ρ, .call f t as, .call g u bs => f = g && t = u && sameAll (Expr.becomes n ρ) as bs
  | n + 1, ρ, .cast t a s, .cast u b q => t = u && s = q && Expr.becomes n ρ a b
  | n + 1, ρ, .makeStruct t as, .makeStruct u bs => t = u && sameAll (Expr.becomes n ρ) as bs
  | n + 1, ρ, .getField t a i, .getField u b k => t = u && i = k && Expr.becomes n ρ a b
  | n + 1, ρ, .withExpr t _ _ a, .withExpr u _ _ b => t = u && Expr.becomes n ρ a b
  | n + 1, ρ, .subquery t k ps none s, .subquery u l qs none q => t = u && k = l && ρ.handed ps qs && Scan.becomes n (ρ.inner ps) s q
  | _ + 1, _, _, _ => false
/-- 意味: 1 行の上の計算についての、同じ検査。 -/
def Scan.becomes : Nat → Filler → Scan → Scan → Bool
  | 0, _, _, _ => false
  | _ + 1, _, .singleRow h, .singleRow g => h = g
  | n + 1, ρ, .project h cs i, .project g ds j => h = g && sameAll (fun c d => c.1 = d.1 && Expr.becomes n ρ c.2 d.2) cs ds && Scan.becomes n ρ i j
  | _ + 1, _, _, _ => false
end

variable {σ : List (Col × Expr)} {ρ : Filler} {x y : Ctx} {o r o' r' p p' : Asn}

theorem withExpr_part (t : Ty) (vs : List (Col × Expr)) (a : Expr) (vs' : List (Col × Expr)) (a' : Expr) {b b' : Expr} (h : Expr.To M x o r y o' r' b b') :
    Expr.To M x o r y o' r' (.withExpr t vs a b) (.withExpr t vs' a' b') := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with | withExpr h1 => exact .withExpr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | withExpr h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .withExpr h5, h6⟩

/-- The value of a column handed to a subquery. -/
theorem params_value : ∀ {ps : List (Col × Bool)} {p : Asn}, Params o r ps p → (ps.map (·.1.id)).Nodup → ∀ c ∈ ps, ∃ v, p c.1.id = some v ∧ readFrom o r c = some v
  | [], _, _, _, _, hc => by cases hc
  | d :: ps, _, ⟨vs, h, rfl⟩, hn, c, hc => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, ws, h2, rfl⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨v, by simp [Asn.of], h1⟩
    · obtain ⟨u, h3, h4⟩ := params_value ⟨ws, h2, rfl⟩ hn.2 c hc
      have : c.1.id ≠ d.1.id := fun e => hn.1 (e ▸ List.mem_map_of_mem hc)
      exact ⟨u, by simpa [Asn.of, this] using h3, h4⟩

theorem nodup_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | c :: l, hn, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | h1 <;> rcases List.mem_cons.1 hb with rfl | h2
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem h2) hn.1
    · exact absurd (e ▸ List.mem_map_of_mem h1) hn.1
    · exact nodup_inj hn.2 h1 h2 e

/-- 意味: 置く式には、列に入れた値が許されること。 -/
def Filler.Right (M : Meaning) (x : Ctx) (o r : Asn) (y : Ctx) (o' r' : Asn) (ρ : Filler) : Prop := ∀ c k e, ρ c k = some e → Expr.To M x o r y o' r' (.col c k) e

/-- What a subquery receives in the place of what it received. -/
theorem Filler.Right.handed (h : ρ.Right M x o r y o' r') {ps qs : List (Col × Bool)} (hq : ρ.handed ps qs = true) (hp : Params o r ps p) :
    ∃ p', Params o' r' qs p' ∧ ∀ q, (ρ.inner ps).Right M x p q y p' q := by
  simp only [Filler.handed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true, List.any_eq_true] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
  obtain ⟨p', h5, h6, -⟩ := params_exist (o := o') (r := r') qs (fun d hd => by
    obtain ⟨c, hc, h7⟩ := h4 d hd
    split at h7
    · rename_i e k he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      obtain ⟨v, -, h8⟩ := params_value hp h1 c hc
      have h9 : Expr.Ev M x o r (.col c.1 c.2) (.ok v) := by
        unfold readFrom at h8
        cases h : c.2 with
        | true => rw [h] at h8; exact .outer h8
        | false => rw [h] at h8; exact .col h8
      have h10 := (h _ _ _ he).ev h9
      unfold readFrom
      cases hk : d.2 with
      | true => rw [hk] at h10; cases h10 with | outer h11 => simp [h11]
      | false => rw [hk] at h10; cases h10 with | col h11 => simp [h11]
    · cases h7) fun c hc d hd e => by rw [nodup_inj h2 hc hd e]
  refine ⟨p', h5, fun q c k e he => ?_⟩
  cases k with
  | false =>
    simp only [Filler.inner, Bool.false_eq_true, ite_false, Option.some.injEq] at he
    subst he
    refine ⟨rfl, rfl, fun h7 => ?_, ?_⟩
    · cases h7 with | col h7 => exact .col h7
    · rintro _ ⟨_, h7, -⟩; cases h7
  | true =>
    simp only [Filler.inner, ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨c', h7, a, h8, rfl⟩ := he
    have h9 := List.find?_some h7
    simp only [decide_eq_true_eq] at h9
    subst h9
    have hc := List.mem_of_find?_eq_some h7
    obtain ⟨a', h10, h11⟩ := h3 c' hc
    rw [h8] at h10; cases h10
    have h12 := (Expr.inward_read (M := M) (x := y) (bound := []) (o := o') (r := r') (p := p') (q := q) a
      fun d hd => by simpa [readFrom] using h6 d (by simpa using h11 d hd)).1
    have h13 := h _ _ _ h8
    refine ⟨h13.type.trans h12.type, h13.part.trans h12.part, fun h14 => ?_, ?_⟩
    · cases h14 with
      | outer h14 =>
        obtain ⟨v, h15, h16⟩ := params_value hp h1 c' hc
        rw [h15] at h14; cases h14
        refine h12.ev (h13.ev ?_)
        unfold readFrom at h16
        cases h : c'.2 with
        | true => rw [h] at h16; exact .outer h16
        | false => rw [h] at h16; exact .col h16
    · rintro _ ⟨_, h14, -⟩; cases h14

theorem subquery_into (t : Ty) (k : String) {ps qs : List (Col × Bool)} {s s' : Scan} (hh : s.head = s'.head)
    (h : ∀ p, Params o r ps p → ∃ p', Params o' r' qs p' ∧ ∀ res, Scan.Ev M x p s res → Scan.Ev M y p' s' res) :
    Expr.To M x o r y o' r' (.subquery t k ps none s) (.subquery t k qs none s') := by
  have ev : ∀ {res}, Expr.Ev M x o r (.subquery t k ps none s) res → Expr.Ev M y o' r' (.subquery t k qs none s') res := by
    intro res hv
    cases hv with
    | «exists» h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .exists h3 (h4 _ h2)
    | scalarNone h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarNone h3 (h4 _ h2)
    | scalarOne h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarOne h3 (h4 _ h2) (hh ▸ hv)
    | scalarMany h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarMany h3 (h4 _ h2)
    | array h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .array h3 (h4 _ h2) (hh ▸ hv)
    | arrayMany h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .arrayMany h3 (h4 _ h2) hv
    | subErr h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .subErr h3 (h4 _ h2)
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | sub => exact ⟨_, .sub, ev h2⟩

theorem sameAll_each {α : Type} {f : α → α → Bool} {R : α → α → Prop} (h : ∀ a b, f a b = true → R a b) : ∀ as bs : List α, sameAll f as bs = true → Each R as bs
  | [], [], _ => trivial
  | a :: as, b :: bs, h1 => by
    simp only [sameAll, Bool.and_eq_true] at h1
    exact ⟨h a b h1.1, sameAll_each h as bs h1.2⟩
  | [], _ :: _, h1 | _ :: _, [], h1 => by cases h1

theorem sameAll_mem {α : Type} {f : α → α → Bool} : ∀ {as bs : List α}, sameAll f as bs = true → ∀ a ∈ as, ∃ b ∈ bs, f a b = true
  | [], _, _, _, ha => by cases ha
  | _ :: _, [], h1, _, _ => by cases h1
  | a :: as, b :: bs, h1, c, hc => by
    simp only [sameAll, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨b, List.mem_cons_self, h1.1⟩
    · obtain ⟨d, h2, h3⟩ := sameAll_mem h1.2 c hc; exact ⟨d, List.mem_cons_of_mem _ h2, h3⟩

theorem computed_to {cs ds : List (Col × Expr)} (hc : cs.map (·.1.id) = ds.map (·.1.id)) (h : ∀ q, Each (Expr.To M x p q y p' q) (cs.map (·.2)) (ds.map (·.2))) :
    ∀ {l res}, Computed.Ev M x p cs l res → Computed.Ev M y p' ds l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by rw [hc]; exact .cons (h1.to (h _)) (computed_to hc h h2)
  | _, _, .err h1 h2 => .err h1 (h2.to (h _))

theorem Scan.becomes_head {n : Nat} {ρ : Filler} {s t : Scan} (h : Scan.becomes n ρ s t = true) : s.head = t.head := by
  unfold Scan.becomes at h
  split at h
  · contradiction
  · simpa [Scan.head] using h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  · cases h

theorem becomes_to : ∀ n : Nat,
    (∀ {ρ : Filler} {o r o' r' : Asn} (a b : Expr), ρ.Right M x o r y o' r' → Expr.becomes n ρ a b = true → Expr.To M x o r y o' r' a b) ∧
    ∀ {ρ : Filler} {p p' : Asn} (s t : Scan), (∀ q, ρ.Right M x p q y p' q) → Scan.becomes n ρ s t = true →
      ∀ res, Scan.Ev M x p s res → Scan.Ev M y p' t res
  | 0 => ⟨fun _ _ _ h => by simp [Expr.becomes] at h, fun _ _ _ h => by simp [Scan.becomes] at h⟩
  | n + 1 => by
    have ih := becomes_to n
    constructor
    · intro ρ o r o' r' a b hr h
      unfold Expr.becomes at h
      split at h
      all_goals try cases ‹n + 1 = _ + 1›
      · contradiction
      · rw [← Expr.same_eq _ _ _ h]
        refine ⟨rfl, rfl, fun h => ?_, ?_⟩
        · cases h with | lit h => exact .lit h
        · rintro e ⟨p, h, -⟩; cases h
      · obtain ⟨e, h1, h2⟩ := (Option.any_eq_true ..).1 h
        rw [← Expr.same_eq _ _ _ h2]; exact hr _ _ _ h1
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact call_to _ _ (sameAll_each (fun a b => ih.1 a b hr) _ _ h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact cast_to _ _ (ih.1 _ _ hr h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h; exact makeStruct_to _ (sameAll_each (fun a b => ih.1 a b hr) _ _ h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact getField_to _ _ (ih.1 _ _ hr h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h; exact withExpr_part _ _ _ _ _ (ih.1 _ _ hr h)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        exact subquery_into _ _ (Scan.becomes_head h2) fun p hp => by
          obtain ⟨p', h3, h4⟩ := hr.handed h1 hp
          exact ⟨p', h3, ih.2 _ _ h4 h2⟩
      · cases h
    · intro ρ p p' s t hr h
      unfold Scan.becomes at h
      split at h
      all_goals try cases ‹n + 1 = _ + 1›
      · contradiction
      · simp only [decide_eq_true_eq] at h
        subst h; intro res h1; cases h1 with | singleRow => exact .singleRow | input hm _ => simp [Scan.inputs] at hm
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        rename_i cs i ds j
        have h3 := ih.2 _ _ hr h2
        have h4 : ∀ q, Each (fun c d : Col × Expr => c.1 = d.1 ∧ Expr.To M x p q y p' q c.2 d.2) cs ds := fun q =>
          sameAll_each (fun c d h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, ih.1 _ _ (hr q) h.2⟩) _ _ h1
        have h5 : cs.map (·.1.id) = ds.map (·.1.id) := by
          have := h4 .empty
          clear h4 h1
          induction cs generalizing ds with
          | nil => cases ds with | nil => rfl | cons => exact this.elim
          | cons c cs ih => cases ds with
            | nil => exact this.elim
            | cons d ds => simp only [List.map_cons, this.1.1, ih _ this.2]
        have h6 : ∀ q, Each (Expr.To M x p q y p' q) (cs.map (·.2)) (ds.map (·.2)) := fun q => by
          have := h4 q
          clear h4 h1 h5
          induction cs generalizing ds with
          | nil => cases ds with | nil => trivial | cons => exact this.elim
          | cons c cs ih => cases ds with
            | nil => exact this.elim
            | cons d ds => exact ⟨this.1.2, ih _ this.2⟩
        intro res h7
        cases h7 with
        | project h8 h9 h10 => exact .project (h3 _ h8) (computed_to h5 h6 h9) h10
        | projectErr h8 h9 => exact .projectErr (h3 _ h8) (computed_to h5 h6 h9)
        | input hm h8 =>
          simp only [Scan.inputs, List.mem_singleton] at hm
          subst hm; exact .input List.mem_cons_self (h3 _ h8)
      · cases h

/-- 意味: 置く式がどれも、列と同じ型の、普通の値の式であること。 -/
def Fitted (σ : List (Col × Expr)) : Prop := ∀ w ∈ σ, w.2.type = w.1.type ∧ partOf w.2 = none

theorem Expr.becomes_shape {n : Nat} {a b : Expr} (hf : Fitted σ) (h : Expr.becomes n (.of σ) a b = true) : b.type = a.type ∧ partOf b = partOf a := by
  unfold Expr.becomes at h
  split at h
  · contradiction
  · rw [← Expr.same_eq _ _ _ h]; exact ⟨rfl, rfl⟩
  · obtain ⟨e, h1, h2⟩ := (Option.any_eq_true ..).1 h
    rw [← Expr.same_eq _ _ _ h2]
    unfold Filler.of at h1
    split at h1
    · cases h1
    · exact hf _ (given_mem h1)
  all_goals first
    | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨by simp only [Expr.type, h], rfl⟩)
    | cases h

theorem Expr.becomes_mem {n : Nat} {bs : List Expr} {a b : Expr} (hf : Fitted σ) (hb : b ∈ bs) (hp : partOf a = none)
    (h : Expr.becomes n (.of σ) a b = true) : b ∈ valueArgs bs :=
  List.mem_filter.2 ⟨hb, by simp [(Expr.becomes_shape hf h).2, hp]⟩

theorem Expr.needsOne_mem {c : Col} : ∀ {as : List Expr}, Expr.needsOne c as = true → ∃ a ∈ as, a.needs c = true
  | [], h => by simp [Expr.needsOne] at h
  | a :: as, h => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h3⟩ := Expr.needsOne_mem h2; exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩

/-- 意味: 必ず計算される所に置いた式が失敗しうるなら全体も同じエラーで失敗しうること、置いた式の中の、ほかの計算を待たずに計算される部分が全体の中でもそうであること。 -/
theorem Expr.becomes_needs (hf : Fitted σ) {c : Col} {e : Expr} (hc : given σ c = some e) : ∀ (n : Nat) (a b : Expr), a.needs c = true → Expr.becomes n (.of σ) a b = true →
    (∀ er, Expr.Ev M x o r e (.error er) → Expr.Ev M x o r b (.error er)) ∧ ∀ p, Apart M e p → Apart M b p
  | 0, _, _, _, h => by simp [Expr.becomes] at h
  | n + 1, a, b, hn, h => by
    have ih := Expr.becomes_needs hf hc n
    unfold Expr.becomes at h
    split at h
    all_goals try cases ‹n + 1 = _ + 1›
    · contradiction
    · simp [Expr.needs] at hn
    · simp only [Expr.needs, decide_eq_true_eq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      simp only [Filler.of, Bool.false_eq_true, ite_false, hc, Option.any_some] at h
      rw [← Expr.same_eq _ _ _ h]; exact ⟨fun _ => id, fun _ => id⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs, Bool.and_eq_true] at hn
      obtain ⟨a', ha, h1⟩ := Expr.needsOne_mem hn.2
      obtain ⟨b', hb, h2⟩ := sameAll_mem h a' ha
      have h3 := ih a' b' h1 h2
      have h4 := Expr.becomes_mem hf hb (Expr.needs_part h1) h2
      exact ⟨fun er h5 => .callErr (Fn.ordinary_name hn.1) (.err h4 (h3.1 er h5)), fun p h5 => .call h4 (h3.2 p h5)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs] at hn
      have h3 := ih _ _ hn h
      exact ⟨fun er h5 => .castErr (h3.1 er h5), fun p h5 => .cast (h3.2 p h5)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Expr.needs] at hn
      obtain ⟨a', ha, h1⟩ := Expr.needsOne_mem hn
      obtain ⟨b', hb, h2⟩ := sameAll_mem h a' ha
      have h3 := ih a' b' h1 h2
      exact ⟨fun er h5 => .makeErr (.err hb (h3.1 er h5)), fun p h5 => .makeStruct hb (h3.2 p h5)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs] at hn
      have h3 := ih _ _ hn h
      exact ⟨fun er h5 => .getErr (h3.1 er h5), fun p h5 => .getField (h3.2 p h5)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Expr.needs] at hn
      have h3 := ih _ _ hn h
      exact ⟨fun er h5 => .withExpr (h3.1 er h5), fun p h5 => .withExpr (h3.2 p h5)⟩
    · simp [Expr.needs] at hn
    · cases h

theorem Expr.needsOne_only {c : Col} : ∀ {as : List Expr}, Expr.needsOne c as = true → ∀ a ∈ as, c.id ∈ a.reads → a.needs c = true
  | [], h, _, _, _ => by simp [Expr.needsOne] at h
  | b :: as, h, a, ha, hr => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact absurd (mem_readsAll.2 ⟨a, ha, hr⟩) h2
    · exact absurd hr h1
    · exact Expr.needsOne_only h2 a ha hr

/-- **An argument that fails lets the part of the body that reads it fail**, if it is read once and that place is always computed: then the place is in this part.

意味: 必ず計算される所でちょうど 1 度読む列を、別に計算される部分が読むなら、その列に置いた式の失敗は、全体の中の、別に計算される部分の失敗としても許されること。 -/
theorem Expr.becomes_inside [hM : M.Whole] (hf : Fitted σ) {c : Col} {e : Expr} (hc : given σ c = some e) {q : Expr} (hq : c.id ∈ q.reads) {er : Err}
    (he : Expr.Ev M x o r e (.error er)) : ∀ (n : Nat) (a b : Expr), a.needs c = true → Apart M a q → Expr.becomes n (.of σ) a b = true →
    ∃ q', Apart M b q' ∧ Expr.Ev M x o r q' (.error er)
  | 0, _, _, _, _, h => by simp [Expr.becomes] at h
  | n + 1, a, b, hn, ha, h => by
    have ih := Expr.becomes_inside hf hc hq he n
    have whole := (Expr.becomes_needs (M := M) (x := x) (o := o) (r := r) hf hc _ _ _ hn h).1 _ he
    unfold Expr.becomes at h
    split at h
    all_goals try cases ‹n + 1 = _ + 1›
    · contradiction
    · cases ha
    · cases ha
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs, Bool.and_eq_true] at hn
      cases ha with
      | extern h1 => exact ⟨_, .extern h1, whole⟩
      | inside h1 => exact (hM.inside _ _ h1).elim
      | call h1 h2 =>
        have h3 := (List.mem_filter.1 h1).1
        have h4 := Expr.needsOne_only hn.2 _ h3 (h2.reads _ hq)
        obtain ⟨b', hb, h5⟩ := sameAll_mem h _ h3
        obtain ⟨q', h6, h7⟩ := ih _ _ h4 h2 h5
        exact ⟨q', .call (Expr.becomes_mem hf hb (Expr.needs_part h4) h5) h6, h7⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs] at hn; cases ha with | cast h1 => obtain ⟨q', h6, h7⟩ := ih _ _ hn h1 h; exact ⟨q', .cast h6, h7⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Expr.needs] at hn
      cases ha with
      | makeStruct h3 h2 =>
        obtain ⟨b', hb, h5⟩ := sameAll_mem h _ h3
        obtain ⟨q', h6, h7⟩ := ih _ _ (Expr.needsOne_only hn _ h3 (h2.reads _ hq)) h2 h5
        exact ⟨q', .makeStruct hb h6, h7⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp only [Expr.needs] at hn; cases ha with | getField h1 => obtain ⟨q', h6, h7⟩ := ih _ _ hn h1 h; exact ⟨q', .getField h6, h7⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Expr.needs] at hn; cases ha with | withExpr h1 => obtain ⟨q', h6, h7⟩ := ih _ _ hn h1 h; exact ⟨q', .withExpr h6, h7⟩
    · simp [Expr.needs] at hn
    · cases h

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
* `res` — 本体の結果
* `b` — 引数を本体の中に置いた式 -/
theorem FunDef.Ev.filled {d : FunDef} {cs : List Expr} {vs : List Value} {res : Except Err Value} {n : Nat} {b : Expr} (h : d.Ev M vs res) (hv : Exprs.Ev M y o' r' cs (.ok vs))
    (hn : (d.params.map (·.id)).Nodup) (hf : Fitted (d.params.zip cs)) (hb : Expr.becomes n (.of (d.params.zip cs)) d.body b = true) :
    Expr.Ev M y o' r' b res := by
  refine ((becomes_to n).1 _ _ (fun c k e he => ?_) hb).ev h.2
  unfold Filler.of at he
  split at he
  · cases he
  · rename_i hk
    obtain rfl : k = false := by simpa using hk
    obtain ⟨v, h1, h2⟩ := given_zip hn hv c e he
    have := hf _ (given_mem he)
    refine ⟨this.1.symm, this.2.symm, fun h3 => ?_, ?_⟩
    · cases h3 with
      | col h3 => rw [h1] at h3; cases h3; exact h2
    · rintro _ ⟨_, h3, -⟩; cases h3

theorem zip_at {ps : List Col} {cs : List Expr} (hn : (ps.map (·.id)).Nodup) {c p : Col} {e a : Expr} {i : Nat} (h : (c, e) ∈ ps.zip cs) (hp : ps[i]? = some p) (ha : cs[i]? = some a)
    (hc : c.id = p.id) : c = p ∧ e = a := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  rw [List.getElem?_zip_eq_some] at hj
  have h1 : (ps.map (·.id))[i]? = (ps.map (·.id))[j]? := by simp only [List.getElem?_map, hp, hj.1, Option.map_some, hc]
  have h2 : i < (ps.map (·.id)).length := by simpa using (List.getElem?_eq_some_iff.1 hp).1
  obtain rfl := (List.Nodup.getElem?_inj h2 hn).1 h1
  rw [hp] at hj; rw [ha] at hj
  exact ⟨(Option.some.inj hj.1).symm, (Option.some.inj hj.2).symm⟩

/-- 意味: 位置 `is` の引数だけに値があるとき、列に入れた値は、置いた式の値である。 -/
theorem given_places {ps : List Col} {cs : List Expr} (hn : (ps.map (·.id)).Nodup) (hl : cs.length = ps.length) : ∀ {is : List Nat} {vs : List Value},
    Exprs.Ev M y o' r' (is.filterMap (cs[·]?)) (.ok vs) → ∀ c e v, (c, e) ∈ ps.zip cs → Asn.of (is.filterMap fun i => (ps[i]?).map (·.id)) vs c.id = some v → Expr.Ev M y o' r' e (.ok v)
  | [], _, _, _, _, _, _, h => by simp [Asn.of, Asn.empty] at h
  | i :: is, vs, hv, c, e, v, hm, h => by
    rw [List.filterMap_cons] at hv h
    cases ha : cs[i]? with
    | none =>
      have hp : ps[i]? = none := by rw [List.getElem?_eq_none_iff] at ha ⊢; omega
      rw [ha] at hv; rw [hp] at h
      exact given_places hn hl hv c e v hm h
    | some a =>
      obtain ⟨p, hp⟩ : ∃ p, ps[i]? = some p := by
        have := (List.getElem?_eq_some_iff.1 ha).1
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ha] at hv; rw [hp] at h
      cases hv with
      | cons h1 h2 =>
        simp only [Option.map_some, Asn.of] at h
        split at h
        · rename_i hc
          cases h
          exact (zip_at hn hm hp ha hc).2 ▸ h1
        · exact given_places hn hl h2 c e v hm h

/-- 題名: 引数を本体の中に置いた式には、本体の中の、別に計算される部分の失敗が、同じように許される

変数:
* `d` — 関数
* `cs` — 引数
* `is` — その部分が読む引数の位置
* `vs` — その引数の値
* `b` — 引数を本体の中に置いた式 -/
theorem FunDef.Hidden.filled {d : FunDef} {cs : List Expr} {is : List Nat} {vs : List Value} {e : Err} {n : Nat} {b : Expr} (h : d.Hidden M is vs e)
    (hv : Exprs.Ev M y o' r' (is.filterMap (cs[·]?)) (.ok vs)) (hl : cs.length = d.params.length)
    (hn : (d.params.map (·.id)).Nodup) (hf : Fitted (d.params.zip cs)) (hb : Expr.becomes n (.of (d.params.zip cs)) d.body b = true) :
    ∃ q, Apart M b q ∧ Expr.Ev M y o' r' q (.error e) := by
  obtain ⟨q, h1, -, -, h2⟩ := h
  refine ((becomes_to n).1 _ _ (fun c k e he => ?_) hb).apart ⟨q, h1, h2⟩
  unfold Filler.of at he
  split at he
  · cases he
  · rename_i hk
    obtain rfl : k = false := by simpa using hk
    have := hf _ (given_mem he)
    refine ⟨this.1.symm, this.2.symm, fun h3 => ?_, ?_⟩
    · cases h3 with | col h3 => exact given_places hn hl hv _ _ _ (given_mem he) h3
    · rintro _ ⟨_, h3, -⟩; cases h3

/-- 意味: 式の中の、ほかの計算を待たずに計算される部分が失敗しうるなら、式も、同じエラーで失敗しうる。 -/
theorem Apart.fails {a p : Expr} {e : Err} [hM : M.Whole] (h : Apart M a p) (hp : Expr.Ev M x o r p (.error e)) : Expr.Ev M x o r a (.error e) := by
  induction h with
  | sub | extern => exact hp
  | inside h => exact (hM.inside _ _ h).elim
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
