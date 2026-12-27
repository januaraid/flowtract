import Flowtract.GoogleSql.Tree.WithDirect

/-!
# Flowtract.GoogleSql.Tree.WithQuery — the subquery that stands for a `WITH` expression

`withQuery_sound`: whatever `With.Ev`, the meaning of `WITH(a AS …, …, result)`, permits, the subquery of `withQuery` permits. With `withExpr_direct`
this holds for both forms of `withBody`: `withExpr_sound`.

The premises on the numbers of the columns: a variable has a number of its own, which no column around the expression has, and the columns that the
expression reads from around it have values. The analyzer numbers the columns of a statement so; that it does is not checked here.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {M : Meaning} {x : Ctx} {o r p : Asn}

/-- The value of a column that an expression reads. -/
def readFrom (o r : Asn) (c : Col × Bool) : Option Value := if c.2 then o c.1.id else r c.1.id

mutual
theorem Expr.free_iff {bound : List ColId} {c : Col × Bool} : ∀ a : Expr, c ∈ a.free bound ↔ c ∈ a.free [] ∧ c.1.id ∉ bound
  | .lit .. => by simp [Expr.free]
  | .col d k => by
    by_cases h : d.id ∈ bound
    · simp only [Expr.free, List.contains_iff_mem, h, ite_true, List.not_mem_nil, ite_false, List.mem_singleton, false_iff]
      rintro ⟨rfl, h1⟩; exact h1 h
    · simp only [Expr.free, List.contains_iff_mem, h, List.not_mem_nil, ite_false, List.mem_singleton]
      exact ⟨fun h1 => ⟨h1, h1 ▸ h⟩, (·.1)⟩
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.free]; exact Expr.freeAll_iff as
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.free]; exact Expr.free_iff a
  | .withExpr _ _ _ b => by simp only [Expr.free]; exact Expr.free_iff b
  | .subquery _ _ ps none _ => by
    simp only [Expr.free, List.mem_filter, List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, List.not_mem_nil, not_false_eq_true, and_true]
  | .subquery _ _ ps (some a) _ => by
    have h := Expr.free_iff (bound := bound) (c := c) a
    simp only [Expr.free]
    rw [List.mem_append, List.mem_append, h, or_and_right]
    refine or_congr ?_ Iff.rfl
    simp only [List.mem_filter, List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, List.not_mem_nil,
      not_false_eq_true, and_true]
theorem Expr.freeAll_iff {bound : List ColId} {c : Col × Bool} : ∀ as : List Expr, c ∈ Expr.freeAll bound as ↔ c ∈ Expr.freeAll [] as ∧ c.1.id ∉ bound
  | [] => by simp only [Expr.freeAll, List.not_mem_nil, false_and]
  | a :: as => by
    simp only [Expr.freeAll]
    rw [List.mem_append, List.mem_append, Expr.free_iff a, Expr.freeAll_iff as, or_and_right]
end

theorem Asn.of_none {i : ColId} : ∀ (cs : List ColId) (vs : List Value), i ∉ cs → Asn.of cs vs i = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [Asn.of, h.1, ite_false]
    exact Asn.of_none cs vs h.2

/-- The parameters of a subquery exist if every column has a value, and one number stands for one value. -/
theorem params_exist : ∀ (ps : List (Col × Bool)), (∀ c ∈ ps, (readFrom o r c).isSome) →
    (∀ c ∈ ps, ∀ d ∈ ps, c.1.id = d.1.id → readFrom o r c = readFrom o r d) →
    ∃ p, Params o r ps p ∧ (∀ c ∈ ps, p c.1.id = readFrom o r c) ∧ ∀ i ∉ ps.map (·.1.id), p i = none
  | [], _, _ => ⟨.empty, ⟨[], rfl, rfl⟩, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | c :: ps, h, h1 => by
    obtain ⟨p, ⟨vs, h2, h3⟩, h4, -⟩ := params_exist ps (fun d hd => h d (List.mem_cons_of_mem _ hd))
      fun d hd e he => h1 d (List.mem_cons_of_mem _ hd) e (List.mem_cons_of_mem _ he)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h c List.mem_cons_self)
    refine ⟨.of ((c :: ps).map (·.1.id)) (v :: vs), ⟨v :: vs, ?_, rfl⟩, fun d hd => ?_, fun i hi => Asn.of_none _ _ hi⟩
    · rw [List.mapM_cons, h2, show (if c.2 then o c.1.id else r c.1.id) = some v from hv]; rfl
    · by_cases e : d.1.id = c.1.id
      · rw [h1 d hd c List.mem_cons_self e, hv]; simp [Asn.of, e]
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd rfl e
        · rw [← h4 d hd, h3]; simp [Asn.of, e]

/-- Columns whose types have value semantics. -/
def AllValued (cs : List Col) : Prop := ∀ c ∈ cs, c.type.sql?.isSome = true

theorem AllValued.ids {cs : List Col} (h : AllValued cs) : (⟨cs, false, []⟩ : Head).ids = cs.map (·.id) := by
  simp only [Head.ids, Head.cols, kept, List.filter_eq_self.2 h]

/-- One more column computed on the one row. -/
theorem project_one {s : Scan} {q : Asn} {c : Col} {cs : List Col} {a : Expr} {v : Value} (hk : AllValued cs) (h : Scan.Ev M x p s (.ok [q])) (ha : Expr.Ev M x p q a (.ok v)) :
    Scan.Ev M x p (.project ⟨cs, false, []⟩ [(c, a)] s) (.ok [Asn.only (cs.map (·.id)) (q.set c v)]) :=
  .project h (.cons (.cons ha .nil) .nil) (by simp [Delivered, Asn.set, hk.ids])

theorem project_error {s : Scan} {q : Asn} {c : Col} {cs : List Col} {a : Expr} {e : Err} (h : Scan.Ev M x p s (.ok [q])) (ha : Expr.Ev M x p q a (.error e)) :
    Scan.Ev M x p (.project ⟨cs, false, []⟩ [(c, a)] s) (.error e) :=
  .projectErr h (.err List.mem_cons_self (.err List.mem_cons_self ha))

theorem variables_error {e : Err} : ∀ (vs : List (Col × Expr)) (done : List Col) {s : Scan}, Scan.Ev M x p s (.error e) →
    Scan.Ev M x p (variables done s vs).2 (.error e)
  | [], _, _, h => h
  | (_, _) :: vs, _, _, h => variables_error vs _ (.input List.mem_cons_self h)

theorem variables_cols : ∀ (vs : List (Col × Expr)) (done : List Col) (s : Scan), (variables done s vs).1 = done ++ vs.map (·.1)
  | [], _, _ => by simp [variables]
  | (c, _) :: vs, done, s => by simp [variables, variables_cols vs]

/-- 題名: 変数を順に計算した 1 行の走査は、`WITH` の意味のとおりに変数の値を持つ行を許し、途中の変数の計算が失敗するなら、その失敗を許す

変数:
* `vs` — まだ計算していない変数と、その式
* `done` — もう計算した変数
* `s` — ここまでの走査
* `q` — ここまでの行
* `e` — 結果の式
* `res` — 値かエラー
* `p` — 副問い合わせに渡る値 -/
theorem variables_sound : ∀ {vs : List (Col × Expr)} {done : List Col} {s : Scan} {q r : Asn} {e : Expr} {res : Except Err Value},
    AllValued (done ++ vs.map (·.1)) → Scan.Ev M x p s (.ok [q]) → (∀ i ∈ done.map (·.id), q i = r i) →
    ((done ++ vs.map (·.1)).map (·.id)).Nodup →
    (∀ i ∈ (done ++ vs.map (·.1)).map (·.id), p i = o i) →
    (∀ c ∈ Expr.freeAll (done.map (·.id)) (vs.map (·.2)) ++ e.free (done.map (·.id)),
      c.1.id ∉ (vs.map (·.1)).map (·.id) → p c.1.id = readFrom o r c) →
    (∀ i ∈ (vs.map (·.1)).map (·.id), r i = none ∧ o i = none) →
    With.Ev M x o r vs e res →
    (∃ er, res = .error er ∧ Scan.Ev M x p (variables done s vs).2 (.error er)) ∨
      ∃ q', Scan.Ev M x p (variables done s vs).2 (.ok [q']) ∧ Expr.Ev M x p q' (e.inward ((variables done s vs).1.map (·.id))) res
  | [], done, s, q, r, e, res, _, hs, hq, _, hp, hf, _, hv => by
    cases hv with
    | result hv =>
      refine .inr ⟨q, hs, (Expr.inward_to hq (fun i hi => hp i (by simpa using hi)) e fun c hc => ?_).1.ev hv⟩
      exact hf c (List.mem_append_right _ hc) (by simp)
  | (c, a) :: vs, done, s, q, r, e, res, hk, hs, hq, hn, hp, hf, h0, hv => by
    have to := (Expr.inward_to (M := M) (x := x) (o := o) hq (fun i hi => hp i (by rw [List.map_append]; exact List.mem_append_left _ hi)) a fun d hd => by
      by_cases h1 : d.1.id ∈ (((c, a) :: vs).map (·.1)).map (·.id)
      · have h2 := h0 _ h1
        rw [hp _ (by rw [List.map_append]; exact List.mem_append_right _ h1), h2.1, h2.2]; simp
      · exact hf d (List.mem_append_left _ (by simp only [List.map_cons, Expr.freeAll]; exact List.mem_append_left _ hd)) h1).1
    have hc : c.id ∉ done.map (·.id) := fun h1 => by
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ h1 c.id (by simp) rfl
    cases hv with
    | err hv => exact .inl ⟨_, rfl, variables_error vs _ (project_error hs (to.ev hv))⟩
    | var hv hw =>
      rename_i v
      have hn' : ((done ++ [c] ++ vs.map (·.1)).map (·.id)).Nodup := by simpa using hn
      have hk' : AllValued (done ++ [c] ++ vs.map (·.1)) := by simpa using hk
      refine variables_sound (vs := vs) (done := done ++ [c]) hk' (project_one (fun d hd => hk' d (List.mem_append_left _ hd)) hs (to.ev hv)) (fun i hi => ?_) hn' (fun i hi => hp i (by simpa using hi))
        (fun d hd h1 => ?_) (fun i hi => ?_) hw
      · rw [Asn.only, ite_eq_left hi]
        by_cases e : i = c.id
        · subst e; rw [Asn.set_same, Asn.set_same]
        · rw [Asn.set_other e, Asn.set_other e]
          exact hq i (by simpa [e] using hi)
      · have h2 : d.1.id ∉ (done ++ [c]).map (·.id) ∧ d ∈ Expr.freeAll (done.map (·.id)) (((c, a) :: vs).map (·.2)) ++ e.free (done.map (·.id)) := by
          rw [List.mem_append, Expr.freeAll_iff, Expr.free_iff, ← or_and_right] at hd
          refine ⟨hd.2, ?_⟩
          have h3 : d.1.id ∉ done.map (·.id) := fun h3 => hd.2 (by rw [List.map_append]; exact List.mem_append_left _ h3)
          rw [List.mem_append, Expr.freeAll_iff, Expr.free_iff, ← or_and_right]
          refine ⟨hd.1.imp_left fun h4 => ?_, h3⟩
          simp only [List.map_cons, Expr.freeAll]; exact List.mem_append_right _ h4
        have h3 : d.1.id ≠ c.id := fun h3 => h2.1 (by simp [h3])
        rw [hf d h2.2 (by simpa [h3] using h1)]
        unfold readFrom; rw [Asn.set_other h3]
      · have h2 : i ≠ c.id := fun h2 => by
          rw [List.append_assoc, List.map_append, List.nodup_append] at hn'
          have := hn'.2.1
          simp only [List.singleton_append, List.map_cons, List.nodup_cons] at this
          exact this.1 (h2 ▸ hi)
        rw [Asn.set_other h2]; exact h0 i (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hi)

/-- **The subquery loses nothing.**

題名: `WITH` を、変数を順に計算する 1 行の副問い合わせとして書いても、`WITH` の意味が許す結果は、すべて許される

前提は、値を扱える型であること、変数の番号が互いに違い、まわりの行のどの列とも違うこと、`WITH` が外から読む列に値があること、同じ番号の列が同じ値を持つことである。

変数:
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行
* `res` — 値かエラー -/
theorem withQuery_sound {t : Ty} {vs : List (Col × Expr)} {e : Expr} {res : Except Err Value}
    (hk : AllValued (vs.map (·.1))) (ht : t.sql?.isSome = true) (hn : (vs.map (·.1.id)).Nodup) (h0 : ∀ i ∈ vs.map (·.1.id), r i = none ∧ o i = none)
    (hs : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), (readFrom o r c).isSome)
    (hc : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)),
      ∀ d ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), c.1.id = d.1.id → readFrom o r c = readFrom o r d)
    (hv : With.Ev M x o r vs e res) : Expr.Ev M x o r (withQuery t vs e) res := by
  have hids : (vs.map (·.1)).map (·.id) = vs.map (·.1.id) := by rw [List.map_map]; rfl
  obtain ⟨p, hp, h1, h2⟩ := params_exist (o := o) (r := r) ((Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id))).eraseDups)
    (fun c hc => hs c (List.mem_eraseDups.1 hc)) fun c h d h' => hc c (List.mem_eraseDups.1 h) d (List.mem_eraseDups.1 h')
  have h3 := variables_sound (M := M) (x := x) (o := o) (p := p) (vs := vs) (done := []) (s := .singleRow ⟨[], false, []⟩) (q := .empty) (r := r) (e := e) (res := res)
    (by simpa using hk) .singleRow (fun i hi => absurd hi (by simp)) (by simpa [hids] using hn)
    (fun i hi => by
      rw [List.nil_append, hids] at hi
      rw [(h0 i hi).2]
      refine h2 i fun h4 => ?_
      obtain ⟨c, h5, rfl⟩ := List.mem_map.1 h4
      rw [List.mem_eraseDups, List.mem_append, Expr.freeAll_iff, Expr.free_iff, ← or_and_right] at h5
      exact h5.2 hi)
    (fun c h4 h5 => h1 c (List.mem_eraseDups.2 (by
      rw [hids] at h5
      rw [List.mem_append, Expr.freeAll_iff, Expr.free_iff, ← or_and_right] at h4 ⊢
      exact ⟨h4.1, h5⟩)))
    (fun i hi => h0 i (hids ▸ hi)) hv
  unfold withQuery
  rcases h3 with ⟨er, rfl, h3⟩ | ⟨q, h3, h4⟩
  · exact .subErr hp (.input List.mem_cons_self h3)
  · cases res with
    | error er => exact .subErr hp (project_error h3 h4)
    | ok v =>
      have hr : AllValued [(⟨(vs.map (·.1.id)).foldl max 0 + 1, "$with_expr", "$result", t⟩ : Col)] := fun c hc => by
        cases List.mem_singleton.1 hc; exact ht
      refine .scalarOne hp (project_one hr h3 h4) ?_
      simp only [Scan.head, hr.ids]
      simp only [Asn.vals, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Asn.only, List.mem_singleton, ite_true]
      rw [Asn.set_same]; rfl

/-- 題名: 式の `WITH` は、どちらの形に書き直しても、変数を順に計算する意味の結果を、すべて許す

変数:
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行
* `res` — 値かエラー -/
theorem withExpr_sound {t : Ty} {vs : List (Col × Expr)} {e : Expr} {res : Except Err Value}
    (hk : AllValued (vs.map (·.1))) (ht : t.sql?.isSome = true) (hn : (vs.map (·.1.id)).Nodup) (h0 : ∀ i ∈ vs.map (·.1.id), r i = none ∧ o i = none)
    (hs : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), (readFrom o r c).isSome)
    (hc : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)),
      ∀ d ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), c.1.id = d.1.id → readFrom o r c = readFrom o r d)
    (hv : With.Ev M x o r vs e res) : Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  refine .withExpr ?_
  unfold withBody
  split
  · next b h =>
    split at h
    · exact direct_sound h hv
    · cases h
  · exact withQuery_sound hk ht hn h0 hs hc hv

/-- 意味: 行 `r` の上で変数 `vs` を順に 1 度ずつ計算でき、そのすべての値を足した行が `r'` であること。 -/
def With.Bound (M : Meaning) (x : Ctx) (o : Asn) : Asn → List (Col × Expr) → Asn → Prop
  | r, [], r' => r' = r
  | r, w :: vs, r' => ∃ v, Expr.Ev M x o r w.2 (.ok v) ∧ With.Bound M x o (r.set w.1 v) vs r'

theorem With.Bound.fails {e : Expr} {a : Col × Expr} {er : Err} {r' : Asn} {post : List (Col × Expr)} : ∀ {pre : List (Col × Expr)} {r : Asn},
    With.Bound M x o r pre r' → Expr.Ev M x o r' a.2 (.error er) → With.Ev M x o r (pre ++ a :: post) e (.error er)
  | [], _, h, ha => by cases h; exact .err ha
  | _ :: _, _, ⟨_, h1, h2⟩, ha => .var h1 (h2.fails ha)

theorem With.Bound.gives {e : Expr} {res : Except Err Value} {r' : Asn} : ∀ {vs : List (Col × Expr)} {r : Asn},
    With.Bound M x o r vs r' → Expr.Ev M x o r' e res → With.Ev M x o r vs e res
  | [], _, h, he => by cases h; exact .result he
  | _ :: _, _, ⟨_, h1, h2⟩, he => .var h1 (h2.gives he)

/-- **No failure of an argument is lost, and every argument has one value for all its uses.**

題名: 式の `WITH` では、変数の 1 つの計算が失敗しうるなら、結果の式がその変数を読まなくても、選ばれない分岐だけで読んでも、その失敗が許される結果に入る。変数がどれも計算できるなら、結果の式を、変数ごとに 1 つに決めた値の上で計算したものが、許される結果に入る

変数:
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行 -/
theorem withExpr_arguments {t : Ty} {vs : List (Col × Expr)} {e : Expr}
    (hk : AllValued (vs.map (·.1))) (ht : t.sql?.isSome = true) (hn : (vs.map (·.1.id)).Nodup) (h0 : ∀ i ∈ vs.map (·.1.id), r i = none ∧ o i = none)
    (hs : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), (readFrom o r c).isSome)
    (hc : ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)),
      ∀ d ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), c.1.id = d.1.id → readFrom o r c = readFrom o r d) :
    (∀ pre a post r' er, vs = pre ++ a :: post → With.Bound M x o r pre r' → Expr.Ev M x o r' a.2 (.error er) →
      Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) (.error er)) ∧
    ∀ r' res, With.Bound M x o r vs r' → Expr.Ev M x o r' e res → Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  refine ⟨fun pre a post r' er h h1 h2 => withExpr_sound hk ht hn h0 hs hc ?_, fun r' res h1 h2 => withExpr_sound hk ht hn h0 hs hc (h1.gives h2)⟩
  rw [h]; exact h1.fails h2

end Flowtract.GoogleSql.Tree
