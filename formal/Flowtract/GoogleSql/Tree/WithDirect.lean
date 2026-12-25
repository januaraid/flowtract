import Flowtract.GoogleSql.Tree.WithExpr
import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.WithDirect — a variable may be replaced by its expression

`With.Ev` says what `WITH(a AS …, b AS …, result)` means, on the rows of the tree: the variables are computed once, in their order, and each is
seen by what follows it and by nothing else. So a column of the rows around the expression never becomes a variable, whatever numbers the two have.

* `direct_sound`: what this meaning permits, the expression without variables (`Expr.direct`) permits.
* `direct_only`: and it permits nothing else, except that of several errors another one can be the outcome.
* `Expr.inward_to`: an expression that is handed into the subquery of `withQuery` has the outcomes it had outside, if no variable has the number of a
  column of the rows around it. The analyzer numbers the columns of a statement so, and `Script.inlineCall` the columns of a body it puts in.

The calls of temporary functions rest on these theorems too: such a call becomes a `WITH` expression.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning} {x : Ctx} {o r : Asn} {w : Col × Expr}

/-! ## The meaning of WITH -/

/-- 意味: 行に、変数 `c` の値 `v` を足したもの。同じ番号の列があれば、`v` に代わる。 -/
def Asn.set (r : Asn) (c : Col) (v : Value) : Asn := r.with (.of [c.id] [v])

theorem Asn.set_same (r : Asn) (c : Col) (v : Value) : r.set c v c.id = some v := by simp [Asn.set, Asn.with, Asn.of]

theorem Asn.set_other {c : Col} {v : Value} {i : ColId} (h : i ≠ c.id) : r.set c v i = r i := by simp [Asn.set, Asn.with, Asn.of, Asn.empty, h]

/-- 意味: `WITH(変数 …, 式)` に許される結果。変数を順に 1 度ずつ計算し、後の変数と式だけが、その値を見る。変数の計算が失敗すれば、全体が失敗する。 -/
inductive With.Ev (M : Meaning) (x : Ctx) (o : Asn) : Asn → List (Col × Expr) → Expr → Except Err Value → Prop
  | result {r e res} : Expr.Ev M x o r e res → With.Ev M x o r [] e res
  | var {r w vs e v res} : Expr.Ev M x o r w.2 (.ok v) → With.Ev M x o (r.set w.1 v) vs e res → With.Ev M x o r (w :: vs) e res
  | err {r w vs e er} : Expr.Ev M x o r w.2 (.error er) → With.Ev M x o r (w :: vs) e (.error er)

/-- 意味: どの変数にも、計算される行の上で、何かの結果（値かエラー）があること。 -/
def With.Total (M : Meaning) (x : Ctx) (o : Asn) : Asn → List (Col × Expr) → Prop
  | _, [] => True
  | r, w :: vs => (∃ q, Expr.Ev M x o r w.2 q) ∧ ∀ v, Expr.Ev M x o r w.2 (.ok v) → With.Total M x o (r.set w.1 v) vs

/-! ## Rows that give the same values -/

theorem lit_to {o' r' : Asn} (t : Ty) (l : Lit) (b : Bool) (i : Int) : Expr.To M x o r x o' r' (.lit t l b i) (.lit t l b i) := by
  refine ⟨rfl, rfl, fun h => ?_, ?_⟩
  · cases h with
    | lit h => exact .lit h
  · rintro e ⟨p, h, -⟩; cases h

theorem col_to {o' r' : Asn} {c : Col} {k k' : Bool} (h : (if k then o c.id else r c.id) = if k' then o' c.id else r' c.id) :
    Expr.To M x o r x o' r' (.col c k) (.col c k') := by
  refine ⟨rfl, rfl, fun h1 => ?_, ?_⟩
  · cases h1 with
    | col h1 => cases k' with
      | false => exact .col ((show r c.id = r' c.id from h).symm.trans h1)
      | true => exact .outer ((show r c.id = o' c.id from h).symm.trans h1)
    | outer h1 => cases k' with
      | false => exact .col ((show o c.id = r' c.id from h).symm.trans h1)
      | true => exact .outer ((show o c.id = o' c.id from h).symm.trans h1)
  · rintro e ⟨p, h, -⟩; cases h

theorem subquery_to {o' r' : Asn} (t : Ty) (k : String) {ps ps' : List (Col × Bool)} {i i' : Option Expr} (s : Scan)
    (hps : ∀ {p}, Params o r ps p → Params o' r' ps' p) (hi : OptSame (Expr.To M x o r x o' r') i i') :
    Expr.To M x o r x o' r' (.subquery t k ps i s) (.subquery t k ps' i' s) := by
  have ev : ∀ {res}, Expr.Ev M x o r (.subquery t k ps i s) res → Expr.Ev M x o' r' (.subquery t k ps' i' s) res := by
    intro res h
    cases h with
    | «exists» h1 h2 => cases i' with
      | none => exact .exists (hps h1) h2
      | some _ => exact hi.elim
    | scalarNone h1 h2 => cases i' with
      | none => exact .scalarNone (hps h1) h2
      | some _ => exact hi.elim
    | scalarOne h1 h2 h3 => cases i' with
      | none => exact .scalarOne (hps h1) h2 h3
      | some _ => exact hi.elim
    | scalarMany h1 h2 => cases i' with
      | none => exact .scalarMany (hps h1) h2
      | some _ => exact hi.elim
    | array h1 h2 h3 => cases i' with
      | none => exact .array (hps h1) h2 h3
      | some _ => exact hi.elim
    | arrayMany h1 h2 h3 => cases i' with
      | none => exact .arrayMany (hps h1) h2 h3
      | some _ => exact hi.elim
    | «in» hk h0 h1 h2 h3 => cases i' with
      | some _ => exact .in hk (Expr.To.ev hi h0) (hps h1) h2 h3
      | none => exact hi.elim
    | inNone hk h0 h1 h2 => cases i' with
      | some _ => exact .inNone hk (Expr.To.ev hi h0) (hps h1) h2
      | none => exact hi.elim
    | inErr hk h0 => cases i' with
      | some _ => exact .inErr hk (Expr.To.ev hi h0)
      | none => exact hi.elim
    | subErr h1 h2 => exact .subErr (hps h1) h2
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | sub => exact ⟨_, .sub, ev h2⟩
  | operand h0 h1 => cases i' with
    | none => exact hi.elim
    | some _ => obtain ⟨p', h5, h6⟩ := Expr.To.apart hi ⟨p, h1, h2⟩; exact ⟨p', .operand h0 h5, h6⟩

/-! ## Putting one expression in -/

mutual
theorem Expr.put_unread : ∀ e : Expr, w.1.id ∉ e.reads → e.put w = e
  | .lit .., _ => by simp only [Expr.put]
  | .col d k, h => by
    simp only [Expr.put]
    refine ite_eq_right fun hd => ?_
    obtain ⟨rfl, rfl⟩ := hd
    exact h (by simp [Expr.reads])
  | .call f t as, h => by simp only [Expr.reads] at h; simp only [Expr.put, Expr.puts_unread as h]
  | .cast t b s, h => by simp only [Expr.reads] at h; simp only [Expr.put, Expr.put_unread b h]
  | .makeStruct t as, h => by simp only [Expr.reads] at h; simp only [Expr.put, Expr.puts_unread as h]
  | .getField t b i, h => by simp only [Expr.reads] at h; simp only [Expr.put, Expr.put_unread b h]
  | .withExpr t vs a b, h => by simp only [Expr.reads] at h; simp only [Expr.put, Expr.put_unread b h]
  | .subquery t k ps none s, _ => by simp only [Expr.put]
  | .subquery t k ps (some b) s, h => by
    simp only [Expr.reads, List.mem_append, not_or] at h
    simp only [Expr.put, Expr.put_unread b h.2]
theorem Expr.puts_unread : ∀ as : List Expr, w.1.id ∉ Expr.readsAll as → Expr.puts w as = as
  | [], _ => by simp only [Expr.puts]
  | a :: as, h => by
    simp only [Expr.readsAll, List.mem_append, not_or] at h
    simp only [Expr.puts, Expr.put_unread a h.1, Expr.puts_unread as h.2]
end

theorem Expr.puts_eq : ∀ as : List Expr, Expr.puts w as = as.map (Expr.put w)
  | [] => by simp only [Expr.puts, List.map_nil]
  | a :: as => by simp only [Expr.puts, List.map_cons, Expr.puts_eq as]

theorem Expr.put_var : (Expr.col w.1 false).put w = w.2 := by simp [Expr.put]

theorem Expr.put_type (ht : w.2.type = w.1.type) (e : Expr) : (e.put w).type = e.type := by
  cases e with
  | col d k =>
    by_cases hd : d = w.1 ∧ k = false
    · obtain ⟨rfl, rfl⟩ := hd; rw [Expr.put_var]; exact ht
    · simp only [Expr.put]; rw [ite_eq_right hd]
  | subquery t k ps i s => cases i <;> simp only [Expr.put, Expr.type]
  | _ => simp only [Expr.put, Expr.type]

theorem Expr.put_part (hp : partOf w.2 = none) (e : Expr) : partOf (e.put w) = partOf e := by
  cases e with
  | col d k =>
    by_cases hd : d = w.1 ∧ k = false
    · obtain ⟨rfl, rfl⟩ := hd; rw [Expr.put_var]; exact hp
    · simp only [Expr.put]; rw [ite_eq_right hd]
  | subquery t k ps i s => cases i <;> simp only [Expr.put, partOf]
  | _ => simp only [Expr.put, partOf]

theorem valueArgs_puts (hp : partOf w.2 = none) (as : List Expr) : valueArgs (Expr.puts w as) = Expr.puts w (valueArgs as) := by
  rw [Expr.puts_eq, Expr.puts_eq]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [valueArgs, List.map_cons, List.filter_cons, Expr.put_part hp a] at ih ⊢
    split
    · rw [List.map_cons, ih]
    · exact ih

theorem parts_puts (hp : partOf w.2 = none) (as : List Expr) : (Expr.puts w as).filterMap partOf = as.filterMap partOf := by
  rw [Expr.puts_eq]
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.filterMap_cons, Expr.put_part hp a, ih]

mutual
/-- 意味: 行 `r'` の上で `w.2` に、行 `r` の変数 `w.1` に許される結果がすべて許され、ほかの列の値が同じなら、`w.2` を置いた式にも、元の式に許される結果が
すべて許される。逆向きも同じ。 -/
theorem Expr.put_to {r' : Asn} (hs : ∀ i, i ≠ w.1.id → r i = r' i) (h0 : Expr.To M x o r x o r' (.col w.1 false) w.2) :
    ∀ e : Expr, e.loose w.1 = true → Expr.To M x o r x o r' e (e.put w) ∧
      (Expr.To M x o r' x o r w.2 (.col w.1 false) → Expr.To M x o r' x o r (e.put w) e)
  | .lit t l b i, _ => by simp only [Expr.put]; exact ⟨lit_to t l b i, fun _ => lit_to t l b i⟩
  | .col d k, h => by
    by_cases hd : d = w.1 ∧ k = false
    · obtain ⟨rfl, rfl⟩ := hd
      rw [Expr.put_var]; exact ⟨h0, id⟩
    · rw [show (Expr.col d k).put w = .col d k by simp only [Expr.put]; exact ite_eq_right hd]
      cases k with
      | true => exact ⟨col_to rfl, fun _ => col_to rfl⟩
      | false =>
        have hn : d.id ≠ w.1.id := by
          simp only [Expr.loose, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
          exact h.resolve_right fun h => hd ⟨h, rfl⟩
        exact ⟨col_to (hs _ hn), fun _ => col_to (hs _ hn).symm⟩
  | .call f t as, h => by
    simp only [Expr.loose] at h; simp only [Expr.put]
    have h1 := Expr.puts_to hs h0 as h
    exact ⟨call_to f t h1.1, fun b => call_to f t (h1.2 b)⟩
  | .cast t b s, h => by
    simp only [Expr.loose] at h; simp only [Expr.put]
    have h1 := Expr.put_to hs h0 b h
    exact ⟨cast_to t s h1.1, fun b => cast_to t s (h1.2 b)⟩
  | .makeStruct t as, h => by
    simp only [Expr.loose] at h; simp only [Expr.put]
    have h1 := Expr.puts_to hs h0 as h
    exact ⟨makeStruct_to t h1.1, fun b => makeStruct_to t (h1.2 b)⟩
  | .getField t b i, h => by
    simp only [Expr.loose] at h; simp only [Expr.put]
    have h1 := Expr.put_to hs h0 b h
    exact ⟨getField_to t i h1.1, fun b => getField_to t i (h1.2 b)⟩
  | .withExpr t vs a b, h => by
    simp only [Expr.loose] at h; simp only [Expr.put]
    have h1 := Expr.put_to hs h0 b h
    exact ⟨withExpr_to t vs a h1.1, fun b => withExpr_to t vs a (h1.2 b)⟩
  | .subquery t k ps none s, h => by
    simp only [Expr.loose, decide_eq_true_eq] at h; simp only [Expr.put]
    have hr : Asn.Same ((ps.filter (!·.2)).map (·.1.id)) r r' := fun i hi => hs i fun e => h (e ▸ hi)
    exact ⟨subquery_to t k s (·.on hr) trivial, fun _ => subquery_to t k s (·.on hr.symm) trivial⟩
  | .subquery t k ps (some b) s, h => by
    simp only [Expr.loose, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [Expr.put]
    have hr : Asn.Same ((ps.filter (!·.2)).map (·.1.id)) r r' := fun i hi => hs i fun e => h.1 (e ▸ hi)
    have h1 := Expr.put_to hs h0 b h.2
    exact ⟨subquery_to t k s (·.on hr) h1.1, fun b => subquery_to t k s (·.on hr.symm) (h1.2 b)⟩
theorem Expr.puts_to {r' : Asn} (hs : ∀ i, i ≠ w.1.id → r i = r' i) (h0 : Expr.To M x o r x o r' (.col w.1 false) w.2) :
    ∀ as : List Expr, Expr.loosen w.1 as = true → Each (Expr.To M x o r x o r') as (Expr.puts w as) ∧
      (Expr.To M x o r' x o r w.2 (.col w.1 false) → Each (Expr.To M x o r' x o r) (Expr.puts w as) as)
  | [], _ => by simp only [Expr.puts]; exact ⟨trivial, fun _ => trivial⟩
  | a :: as, h => by
    simp only [Expr.loosen, Bool.and_eq_true] at h
    have h1 := Expr.put_to hs h0 a h.1
    have h2 := Expr.puts_to hs h0 as h.2
    simp only [Expr.puts]
    exact ⟨⟨h1.1, h2.1⟩, fun b => ⟨h1.2 b, h2.2 b⟩⟩
end

/-! ## A place that is always computed -/

theorem Expr.needs_part {c : Col} {a : Expr} (h : a.needs c = true) : partOf a = none := by
  cases a with
  | lit => simp [Expr.needs] at h
  | subquery t k ps i s => cases i <;> rfl
  | _ => rfl

theorem Expr.needsOne_valueArgs {c : Col} : ∀ {as : List Expr}, Expr.needsOne c as = true → Expr.needsOne c (valueArgs as) = true
  | [], h => h
  | a :: as, h => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hp : partOf a with
    | some n =>
      rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [Expr.needs_part h1] at hp; cases hp
      · rw [show valueArgs (a :: as) = valueArgs as by simp [valueArgs, hp]]; exact Expr.needsOne_valueArgs h2
    | none =>
      rw [show valueArgs (a :: as) = a :: valueArgs as by simp [valueArgs, hp]]
      simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact h.imp (fun h => ⟨h.1, fun hi => h.2 (valueArgs_reads hi)⟩) fun h => ⟨h.1, Expr.needsOne_valueArgs h.2⟩

theorem Fn.ordinary_name {f : Fn} {parts : List Int} (h : f.ordinary parts = true) : f.name ∉ lazyNames := by
  simp only [Fn.ordinary, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

mutual
/-- 意味: 必ず計算される所に置いた式が失敗しうるなら、全体も、同じエラーで失敗しうる。 -/
theorem Expr.put_err {er : Err} (hp : partOf w.2 = none) (h0 : Expr.Ev M x o r w.2 (.error er)) :
    ∀ e : Expr, e.needs w.1 = true → Expr.Ev M x o r (e.put w) (.error er)
  | .lit .., h => by simp [Expr.needs] at h
  | .subquery .., h => by simp [Expr.needs] at h
  | .col d k, h => by
    simp only [Expr.needs, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Expr.put_var]; exact h0
  | .call f t as, h => by
    simp only [Expr.needs, Bool.and_eq_true] at h
    obtain ⟨b, hb, h1, h2⟩ := Expr.puts_err hp h0 as h.2
    simp only [Expr.put]
    refine .callErr (Fn.ordinary_name h.1) (.err ?_ h2)
    rw [valueArgs_puts hp, Expr.puts_eq]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hb, by simp [Expr.needs_part h1]⟩)
  | .cast t b s, h => by simp only [Expr.needs] at h; simp only [Expr.put]; exact .castErr (Expr.put_err hp h0 b h)
  | .getField t b i, h => by simp only [Expr.needs] at h; simp only [Expr.put]; exact .getErr (Expr.put_err hp h0 b h)
  | .withExpr t vs a b, h => by simp only [Expr.needs] at h; simp only [Expr.put]; exact .withExpr (Expr.put_err hp h0 b h)
  | .makeStruct t as, h => by
    simp only [Expr.needs] at h
    obtain ⟨b, hb, -, h2⟩ := Expr.puts_err hp h0 as h
    simp only [Expr.put]
    exact .makeErr (.err (by rw [Expr.puts_eq]; exact List.mem_map_of_mem hb) h2)
theorem Expr.puts_err {er : Err} (hp : partOf w.2 = none) (h0 : Expr.Ev M x o r w.2 (.error er)) :
    ∀ as : List Expr, Expr.needsOne w.1 as = true → ∃ b ∈ as, b.needs w.1 = true ∧ Expr.Ev M x o r (b.put w) (.error er)
  | [], h => by simp [Expr.needsOne] at h
  | a :: as, h => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a, List.mem_cons_self, h1, Expr.put_err hp h0 a h1⟩
    · obtain ⟨b, hb, h3⟩ := Expr.puts_err hp h0 as h2
      exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩
end

/-- 意味: 式 `w.2` を置いた式の結果が、`w.2` の値を変数に入れて計算した結果であること。または、`w.2` が失敗しえて、結果もエラーであること。 -/
def Expr.Back (M : Meaning) (x : Ctx) (o r : Asn) (w : Col × Expr) (e : Expr) (res : Except Err Value) : Prop :=
  (∃ v, Expr.Ev M x o r w.2 (.ok v) ∧ Expr.Ev M x o (r.set w.1 v) e res) ∨ ∃ e1 e2, Expr.Ev M x o r w.2 (.error e1) ∧ res = .error e2

theorem Exprs.put_back (hq : ∃ q, Expr.Ev M x o r w.2 q) : ∀ {as : List Expr},
    (∀ b ∈ as, b.needs w.1 = true → ∀ res, Expr.Ev M x o r (b.put w) res → Expr.Back M x o r w b res) → Expr.needsOne w.1 as = true →
    ∀ res, Exprs.Ev M x o r (Expr.puts w as) res →
      (∃ v, Expr.Ev M x o r w.2 (.ok v) ∧ Exprs.Ev M x o (r.set w.1 v) as res) ∨ ∃ e1 e2, Expr.Ev M x o r w.2 (.error e1) ∧ res = .error e2
  | [], _, h, _, _ => by simp [Expr.needsOne] at h
  | b :: bs, ih, h, res, hv => by
    simp only [Expr.needsOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Expr.puts] at hv
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Expr.puts_unread bs h2] at hv
      have hon : ∀ v, Asn.Same (Expr.readsAll bs) r (r.set w.1 v) := fun v i hi => (Asn.set_other fun e => h2 (e ▸ hi)).symm
      cases hv with
      | cons h3 h4 =>
        rcases ih b List.mem_cons_self h1 _ h3 with ⟨v, h5, h6⟩ | ⟨_, _, _, h6⟩
        · exact .inl ⟨v, h5, .cons h6 (h4.on (hon v))⟩
        · cases h6
      | err h3 h4 =>
        rcases List.mem_cons.1 h3 with rfl | h3
        · rcases ih b List.mem_cons_self h1 _ h4 with ⟨v, h5, h6⟩ | ⟨e1, _, h5, _⟩
          · exact .inl ⟨v, h5, .err List.mem_cons_self h6⟩
          · exact .inr ⟨e1, _, h5, rfl⟩
        · obtain ⟨q, hq⟩ := hq
          cases q with
          | ok v => exact .inl ⟨v, hq, .err (List.mem_cons_of_mem _ h3) (h4.on (same_all (hon v) _ h3))⟩
          | error e => exact .inr ⟨e, _, hq, rfl⟩
    · rw [Expr.put_unread b h1] at hv
      have hon : ∀ v, Asn.Same b.reads r (r.set w.1 v) := fun v i hi => (Asn.set_other fun e => h1 (e ▸ hi)).symm
      have rest := Exprs.put_back hq (fun c hc => ih c (List.mem_cons_of_mem _ hc)) h2
      cases hv with
      | cons h3 h4 =>
        rcases rest _ h4 with ⟨v, h5, h6⟩ | ⟨_, _, _, h6⟩
        · exact .inl ⟨v, h5, .cons (h3.on (hon v)) h6⟩
        · cases h6
      | err h3 h4 =>
        rcases List.mem_cons.1 h3 with rfl | h3
        · obtain ⟨q, hq⟩ := hq
          cases q with
          | ok v => exact .inl ⟨v, hq, .err List.mem_cons_self (h4.on (hon v))⟩
          | error e => exact .inr ⟨e, _, hq, rfl⟩
        · rcases rest _ (.err h3 h4) with ⟨v, h5, h6⟩ | ⟨e1, _, h5, _⟩
          · cases h6 with
            | err h7 h8 => exact .inl ⟨v, h5, .err (List.mem_cons_of_mem _ h7) h8⟩
          · exact .inr ⟨e1, _, h5, rfl⟩

mutual
/-- 意味: 必ず計算される所で 1 度だけ読む変数に式を置いても、許される結果は増えない。ただし、失敗するときのエラーの種類は、別のものになりうる。 -/
theorem Expr.put_back (hf : ∀ f parts rs res, Fn.ordinary f parts = true → ¬ M.form f parts rs res) (ht : w.2.type = w.1.type) (hp : partOf w.2 = none)
    (hq : ∃ q, Expr.Ev M x o r w.2 q) : ∀ e : Expr, e.needs w.1 = true → ∀ res, Expr.Ev M x o r (e.put w) res → Expr.Back M x o r w e res
  | .lit .., h, _, _ => by simp [Expr.needs] at h
  | .subquery .., h, _, _ => by simp [Expr.needs] at h
  | .col d k, h, res, hv => by
    simp only [Expr.needs, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Expr.put_var] at hv
    cases res with
    | ok v => exact .inl ⟨v, hv, .col (Asn.set_same r w.1 v)⟩
    | error e => exact .inr ⟨e, e, hv, rfl⟩
  | .cast t b s, h, res, hv => by
    simp only [Expr.needs] at h; simp only [Expr.put] at hv
    have ih := Expr.put_back hf ht hp hq b h
    cases hv with
    | cast h1 h2 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .cast h4 (by rwa [Expr.put_type ht b] at h2)⟩
      · cases h4
    | castErr h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | h4
      · exact .inl ⟨v, h3, .castErr h4⟩
      · exact .inr h4
  | .getField t b i, h, res, hv => by
    simp only [Expr.needs] at h; simp only [Expr.put] at hv
    have ih := Expr.put_back hf ht hp hq b h
    cases hv with
    | getField h1 h2 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .getField h4 h2⟩
      · cases h4
    | getNull h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .getNull h4⟩
      · cases h4
    | getBad h1 h2 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .getBad h4 h2⟩
      · cases h4
    | getErr h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | h4
      · exact .inl ⟨v, h3, .getErr h4⟩
      · exact .inr h4
  | .withExpr t vs a b, h, res, hv => by
    simp only [Expr.needs] at h; simp only [Expr.put] at hv
    cases hv with
    | withExpr h1 =>
      rcases Expr.put_back hf ht hp hq b h _ h1 with ⟨v, h3, h4⟩ | h4
      · exact .inl ⟨v, h3, .withExpr h4⟩
      · exact .inr h4
  | .makeStruct t as, h, res, hv => by
    simp only [Expr.needs] at h; simp only [Expr.put] at hv
    have ih := Exprs.put_back hq (Expr.puts_back hf ht hp hq as) h
    cases hv with
    | makeStruct h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .makeStruct h4⟩
      · cases h4
    | makeErr h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨e1, _, h3, _⟩
      · exact .inl ⟨v, h3, .makeErr h4⟩
      · exact .inr ⟨e1, _, h3, rfl⟩
  | .call f t as, h, res, hv => by
    simp only [Expr.needs, Bool.and_eq_true] at h; simp only [Expr.put] at hv
    have hn := Fn.ordinary_name h.1
    have ih := Exprs.put_back (as := valueArgs as) hq (fun b hb => Expr.puts_back hf ht hp hq as b (List.mem_filter.1 hb).1) (Expr.needsOne_valueArgs h.2)
    rw [← valueArgs_puts hp] at ih
    have hr := parts_puts hp as
    -- the list has to be a variable: the rules of IF and CASE name its members
    generalize Expr.puts w as = l at hv ih hr
    cases hv with
    | call _ h1 h2 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨_, _, _, h4⟩
      · exact .inl ⟨v, h3, .call hn h4 (hr ▸ h2)⟩
      · cases h4
    | callErr _ h1 =>
      rcases ih _ h1 with ⟨v, h3, h4⟩ | ⟨e1, _, h3, _⟩
      · exact .inl ⟨v, h3, .callErr hn h4⟩
      · exact .inr ⟨e1, _, h3, rfl⟩
    | callForm _ _ h1 => rw [hr] at h1; exact absurd h1 (hf _ _ _ _ h.1)
    | conn h1 => rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd (by rw [show f.name = _ from h1]; simp [lazyNames]) hn
    | connBad h1 => rcases h1 with h1 | h1 <;> exact absurd (by rw [show f.name = _ from h1]; simp [lazyNames]) hn
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact absurd (by rw [h1]; simp [lazyNames]) hn
    | first h1 => rcases h1 with h1 | h1 <;> exact absurd (by rw [h1]; simp [lazyNames]) hn
    | early h1 => exact absurd h1 hn
theorem Expr.puts_back (hf : ∀ f parts rs res, Fn.ordinary f parts = true → ¬ M.form f parts rs res) (ht : w.2.type = w.1.type) (hp : partOf w.2 = none)
    (hq : ∃ q, Expr.Ev M x o r w.2 q) :
    ∀ as : List Expr, ∀ b ∈ as, b.needs w.1 = true → ∀ res, Expr.Ev M x o r (b.put w) res → Expr.Back M x o r w b res
  | [], _, hb => by cases hb
  | a :: as, b, hb => (List.mem_cons.1 hb).elim (fun e => e ▸ Expr.put_back hf ht hp hq a) (Expr.puts_back hf ht hp hq as b)
end

/-! ## Values that cannot fail -/

theorem Expr.still_ok {a : Expr} {q} (hs : a.still = true) (h : Expr.Ev M x o r a q) : ∃ v, q = .ok v := by
  cases a with
  | lit => cases h; exact ⟨_, rfl⟩
  | col => cases h <;> exact ⟨_, rfl⟩
  | _ => simp [Expr.still] at hs

theorem Expr.still_only {a : Expr} {q q'} (hs : a.still = true) (h : Expr.Ev M x o r a q) (h' : Expr.Ev M x o r a q') : q = q' := by
  cases a with
  | lit => cases h with
    | lit h1 => cases h' with
      | lit h2 => rw [h1] at h2; cases h2; rfl
  | col c k => cases h with
    | col h1 => cases h' with
      | col h2 => rw [h1] at h2; cases h2; rfl
    | outer h1 => cases h' with
      | outer h2 => rw [h1] at h2; cases h2; rfl
  | _ => simp [Expr.still] at hs

theorem Expr.still_apart {a p : Expr} (hs : a.still = true) : ¬ Apart M a p := by
  intro h
  cases a with
  | lit | col => cases h
  | _ => simp [Expr.still] at hs

/-! ## All variables -/

theorem Expr.fits_iff {e : Expr} : e.fits w = true ↔
    w.2.type = w.1.type ∧ partOf w.2 = none ∧ e.loose w.1 = true ∧ (w.2.still = true ∨ e.needs w.1 = true) := by
  simp [Expr.fits, and_assoc]

theorem direct_cons {vs : List (Col × Expr)} {e b : Expr} (h : Expr.direct (w :: vs) e = some b) :
    ∃ b1, Expr.direct vs e = some b1 ∧ b1.fits w = true ∧ b = b1.put w := by
  simp only [Expr.direct] at h
  obtain ⟨b1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · cases h2; exact ⟨b1, h1, ‹_›, rfl⟩
  · cases h2

/-- **Nothing that WITH permits is lost.**

題名: 変数を順に計算する `WITH` に許される結果は、変数の所に式を直接置いたものにも、すべて許される

変数:
* `vs` — 変数と、その式
* `e` — `WITH` の結果の式
* `b` — 変数の所に式を置いたもの
* `res` — 値かエラー -/
theorem direct_sound : ∀ {vs : List (Col × Expr)} {e b : Expr} {r : Asn} {res}, Expr.direct vs e = some b → With.Ev M x o r vs e res → Expr.Ev M x o r b res
  | [], _, _, _, _, h, hv => by
    simp only [Expr.direct, Option.some.injEq] at h
    subst h
    cases hv with
    | result h => exact h
  | w :: vs, e, b, r, res, h, hv => by
    obtain ⟨b1, h1, h2, rfl⟩ := direct_cons h
    obtain ⟨ht, hp, hl, hw⟩ := Expr.fits_iff.1 h2
    cases hv with
    | var h3 h4 =>
      rename_i v
      refine (Expr.put_to (r := r.set w.1 v) (r' := r) (fun i hi => Asn.set_other hi) ⟨ht.symm, hp.symm, fun h5 => ?_, ?_⟩ b1 hl).1.ev (direct_sound h1 h4)
      · cases h5 with
        | col h5 => rw [Asn.set_same] at h5; cases h5; exact h3
      · rintro e ⟨p, h5, -⟩; cases h5
    | err h3 =>
      rcases hw with hw | hw
      · obtain ⟨_, h4⟩ := Expr.still_ok hw h3; cases h4
      · exact Expr.put_err hp h3 b1 hw

/-- **Nothing is added.**

題名: 変数の所に式を直接置いたものに許される結果は、変数を順に計算する `WITH` にも許される。ただし、失敗するときのエラーの種類は、別のものになりうる

変数:
* `vs` — 変数と、その式
* `e` — `WITH` の結果の式
* `b` — 変数の所に式を置いたもの
* `res` — 値かエラー -/
theorem direct_only (hf : ∀ f parts rs res, Fn.ordinary f parts = true → ¬ M.form f parts rs res) :
    ∀ {vs : List (Col × Expr)} {e b : Expr} {r : Asn} {res}, Expr.direct vs e = some b → With.Total M x o r vs → Expr.Ev M x o r b res →
      ∃ res', With.Ev M x o r vs e res' ∧ (res' = res ∨ ∃ e1 e2, res' = .error e1 ∧ res = .error e2)
  | [], _, _, _, _, h, _, hv => by
    simp only [Expr.direct, Option.some.injEq] at h
    subst h
    exact ⟨_, .result hv, .inl rfl⟩
  | w :: vs, e, b, r, res, h, hq, hv => by
    obtain ⟨b1, h1, h2, rfl⟩ := direct_cons h
    obtain ⟨ht, hp, hl, hw⟩ := Expr.fits_iff.1 h2
    obtain ⟨hq, hn⟩ := hq
    rcases hw with hw | hw
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨v, rfl⟩ := Expr.still_ok hw hq
      have to : Expr.To M x o (r.set w.1 v) x o r (.col w.1 false) w.2 := by
        refine ⟨ht.symm, hp.symm, fun h5 => ?_, ?_⟩
        · cases h5 with
          | col h5 => rw [Asn.set_same] at h5; cases h5; exact hq
        · rintro e ⟨p, h5, -⟩; cases h5
      have back : Expr.To M x o r x o (r.set w.1 v) w.2 (.col w.1 false) := by
        refine ⟨ht, hp, fun h5 => ?_, ?_⟩
        · rw [← Expr.still_only hw hq h5]; exact .col (Asn.set_same r w.1 v)
        · rintro e ⟨p, h5, -⟩; exact (Expr.still_apart hw h5).elim
      obtain ⟨res', h6, h7⟩ := direct_only hf h1 (hn v hq) (((Expr.put_to (r := r.set w.1 v) (r' := r) (fun i hi => Asn.set_other hi) to b1 hl).2 back).ev hv)
      exact ⟨res', .var hq h6, h7⟩
    · rcases Expr.put_back hf ht hp hq b1 hw _ hv with ⟨v, h3, h4⟩ | ⟨e1, e2, h3, rfl⟩
      · obtain ⟨res', h6, h7⟩ := direct_only hf h1 (hn v h3) h4
        exact ⟨res', .var h3 h6, h7⟩
      · exact ⟨_, .err h3, .inr ⟨e1, e2, rfl, rfl⟩⟩

/-- 題名: 副問い合わせを使わずに書いた `WITH` は、変数を順に計算する意味の結果を、すべて許す

変数:
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `b` — 変数の所に式を置いたもの
* `res` — 値かエラー -/
theorem withExpr_direct {t : Ty} {vs : List (Col × Expr)} {e b : Expr} {res} (ht : e.type = t) (h : Expr.direct vs e = some b)
    (hv : With.Ev M x o r vs e res) : Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  have hb : withBody t vs e = b := by simp only [withBody, ite_eq_left ht, h]
  rw [hb]
  exact .withExpr (direct_sound h hv)

/-- 題名: 引数のエラーが値を妨げない関数は、変数の所に式を直接置くときに除かれている

`direct_only` の前提が、パイプラインの問い合わせを読む関数の意味（`meaning`）について成り立つことを示す。

変数:
* `D` — 宣言
* `W` — 世界
* `n` — ノードの名前 -/
theorem meaning_ordinary {D : Decls} {W : Core.World} {n : String} (f : Fn) (parts : List Int) (rs : List (Except Err Value)) (res : Except Err Value)
    (h : Fn.ordinary f parts = true) : ¬ (meaning D W n).form f parts rs res := by
  rintro ⟨-, -, -, op, h1, h2⟩
  simp only [Fn.ordinary, Bool.and_eq_true] at h
  have h3 := h.2
  rw [h1] at h3
  cases op <;> first | exact False.elim h2 | exact absurd h3 Bool.false_ne_true

/-! ## An expression inside the subquery -/

section
variable {bound : List ColId} {p q : Asn}

theorem inward_value (hq : ∀ i ∈ bound, q i = r i) (hb : ∀ i ∈ bound, p i = o i) {c : Col} {k : Bool}
    (h : c.id ∉ bound → p c.id = if k then o c.id else r c.id) :
    (if (k || !bound.contains c.id) = true then p c.id else q c.id) = if k then o c.id else r c.id := by
  by_cases hc : c.id ∈ bound
  · cases k <;> simp [hc, hq _ hc, hb _ hc]
  · have h1 := h hc
    cases k <;> simpa [hc] using h1

theorem Params.inward {ps : List (Col × Bool)}
    (h : ∀ c ∈ ps, (if (c.2 || !bound.contains c.1.id) = true then p c.1.id else q c.1.id) = if c.2 then o c.1.id else r c.1.id) (u : Asn) :
    Params p q (ps.map fun c => (c.1, c.2 || !bound.contains c.1.id)) u ↔ Params o r ps u := by
  have h1 : (ps.map fun c => (c.1, c.2 || !bound.contains c.1.id)).map (·.1.id) = ps.map (·.1.id) := by rw [List.map_map]; rfl
  have h2 : (ps.map fun c => (c.1, c.2 || !bound.contains c.1.id)).mapM (fun c => if c.2 then p c.1.id else q c.1.id) =
      ps.mapM fun c => if c.2 then o c.1.id else r c.1.id := by
    clear h1
    induction ps with
    | nil => rfl
    | cons c ps ih =>
      rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
      simp only [h c List.mem_cons_self]
  unfold Params
  rw [h1, h2]

mutual
/-- **Handing an expression into the subquery captures nothing**, if no variable has the number of a column around it.

題名: `WITH` の式を副問い合わせの中に移しても、変数の番号が外側の列の番号と重ならなければ、許される結果は変わらない

`hq` は、中の行が変数に外と同じ値を持つこと、`hb` は、外側の問い合わせの列に変数と同じ番号のものが無いこと、最後の前提は、変数でない列の値が
パラメータとして渡っていることである。番号が重なると、`hq` か `hb` が成り立たない。

変数:
* `bound` — 変数の番号
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行と、変数の値
* `p` — 副問い合わせに渡る値
* `q` — 副問い合わせの中の行
* `a` — 式 -/
theorem Expr.inward_to (hq : ∀ i ∈ bound, q i = r i) (hb : ∀ i ∈ bound, p i = o i) :
    ∀ a : Expr, (∀ c ∈ a.free bound, p c.1.id = if c.2 then o c.1.id else r c.1.id) →
      Expr.To M x o r x p q a (a.inward bound) ∧ Expr.To M x p q x o r (a.inward bound) a
  | .lit t l b i, _ => by simp only [Expr.inward]; exact ⟨lit_to t l b i, lit_to t l b i⟩
  | .col c k, h => by
    simp only [Expr.inward]
    have hv := inward_value hq hb (c := c) (k := k) fun hc => h (c, k) (by simp [Expr.free, hc])
    exact ⟨col_to hv.symm, col_to hv⟩
  | .call f t as, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have h1 := Expr.inwardAll_to hq hb as h
    exact ⟨call_to f t h1.1, call_to f t h1.2⟩
  | .makeStruct t as, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have h1 := Expr.inwardAll_to hq hb as h
    exact ⟨makeStruct_to t h1.1, makeStruct_to t h1.2⟩
  | .cast t a s, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have h1 := Expr.inward_to hq hb a h
    exact ⟨cast_to t s h1.1, cast_to t s h1.2⟩
  | .getField t a i, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have h1 := Expr.inward_to hq hb a h
    exact ⟨getField_to t i h1.1, getField_to t i h1.2⟩
  | .withExpr t vs a b, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have h1 := Expr.inward_to hq hb b h
    exact ⟨withExpr_to t vs a h1.1, withExpr_to t vs a h1.2⟩
  | .subquery t k ps none s, h => by
    simp only [Expr.free] at h; simp only [Expr.inward]
    have hv := Params.inward (bound := bound) (o := o) (r := r) (p := p) (q := q) (ps := ps) fun c hc => inward_value hq hb fun hn => h c (List.mem_filter.2 ⟨hc, by simpa using hn⟩)
    exact ⟨subquery_to t k s (hv _).2 trivial, subquery_to t k s (hv _).1 trivial⟩
  | .subquery t k ps (some a) s, h => by
    simp only [Expr.free, List.mem_append] at h; simp only [Expr.inward]
    have hv := Params.inward (bound := bound) (o := o) (r := r) (p := p) (q := q) (ps := ps) fun c hc => inward_value hq hb fun hn => h c (.inl (List.mem_filter.2 ⟨hc, by simpa using hn⟩))
    have h1 := Expr.inward_to hq hb a fun c hc => h c (.inr hc)
    exact ⟨subquery_to t k s (hv _).2 h1.1, subquery_to t k s (hv _).1 h1.2⟩
theorem Expr.inwardAll_to (hq : ∀ i ∈ bound, q i = r i) (hb : ∀ i ∈ bound, p i = o i) :
    ∀ as : List Expr, (∀ c ∈ Expr.freeAll bound as, p c.1.id = if c.2 then o c.1.id else r c.1.id) →
      Each (Expr.To M x o r x p q) as (Expr.inwardAll bound as) ∧ Each (Expr.To M x p q x o r) (Expr.inwardAll bound as) as
  | [], _ => by simp only [Expr.inwardAll]; exact ⟨trivial, trivial⟩
  | a :: as, h => by
    simp only [Expr.freeAll, List.mem_append] at h
    have h1 := Expr.inward_to hq hb a fun c hc => h c (.inl hc)
    have h2 := Expr.inwardAll_to hq hb as fun c hc => h c (.inr hc)
    simp only [Expr.inwardAll]
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

end

end Flowtract.GoogleSql.Tree
