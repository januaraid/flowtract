import Flowtract.GoogleSql.Core.Order
import Flowtract.GoogleSql.Core.Operands

/-!
# Flowtract.GoogleSql.Core.Exact — pipelines whose result is fixed, and pipelines that cannot fail

Two properties hold for part of the SQL only, and for that part they are computed from the form of the plan:

* `Closure.fixed` — **the result is fixed**: no operator of the plan lets the engine choose (no LIMIT, no window function, no
  external call, no ANY_VALUE, MIN, MAX or array of a group). Then two runs without a possible error give the same rows, up
  to their order (`Closure.fixed_run`);
* `Rel.uses` — **what a plan calls**: if no expression calls a function whose value two environments give differently, the run in the one
  is the run in the other (`Closure.run_uses`);
* `Closure.total` — **no run can fail**: every expression is computed for all values of its types, no size is measured, and no
  array is written. Then, on inputs of the declared types, no error is possible (`Closure.total_run`).

Nothing is said about SQL outside: a run there may be as good, but it has to be proved.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 行を見る順序によって値の変わらない集計関数。COUNT、COUNT(DISTINCT)、SUM。 -/
def AggFn.fixed : AggFn → Bool
  | .countStar | .count | .countDistinct | .sum => true
  | _ => false

/-- 意味: エンジンの選択によって結果の行が変わる処理が、計画に無いこと。LIMIT、ウィンドウ関数、UNNEST、式の中のサブクエリ、外部の
呼び出し、行を見る順序で値の変わりうる集計を含まない。 -/
def Rel.fixed : Rel → Bool
  | .scan _ | .values .. => true
  | .filter _ q | .project _ q | .distinct q => q.fixed
  | .join _ _ _ _ l r | .union l r => l.fixed && r.fixed
  | .agg _ aggs q => aggs.all (·.fn.fixed) && q.fixed
  | _ => false

/-- 意味: 計画が、型の合うどの値の上でも計算できる式と、失敗しない処理だけからなること。 -/
def Rel.total : Rel → Bool
  | .scan _ | .values .. => true
  | .filter p q => p.static && q.total
  | .project es q => es.all (·.static) && q.total
  | .distinct q => q.total
  | .join _ _ _ on l r => on.static && l.total && r.total
  | .union l r => l.total && r.total
  | _ => false

/-! ## The rows are fixed -/

theorem eraseDups_perm {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (h : xs.Perm ys) : xs.eraseDups.Perm ys.eraseDups :=
  (List.perm_ext_iff_of_nodup (nodup_eraseDups _ _ (Nat.le_refl _)) (nodup_eraseDups _ _ (Nat.le_refl _))).2 fun a => by
    rw [List.mem_eraseDups, List.mem_eraseDups]; exact h.mem_iff

theorem Den.leftRows_perm {outer : Bool} {wr : Nat} {a : Row} {bs bs' : List Row} (h : bs.Perm bs') :
    (Den.leftRows outer wr a bs).Perm (Den.leftRows outer wr a bs') := by
  unfold Den.leftRows
  rw [h.isEmpty_eq]
  split
  · exact .refl _
  · exact h.map _

theorem AggFn.fixed_run {w w' : World} {s s' : Site} {ord ord' : Shuffle Row} {rows rows' : List Row} {a : AggFn} (ha : a.fixed = true)
    (h : rows.Perm rows') : a.run w s ord rows = a.run w' s' ord' rows' := by
  cases a <;> simp only [AggFn.fixed, Bool.false_eq_true] at ha <;> simp only [AggFn.run]
  · rw [h.length_eq]
  · exact congrArg _ ((firstCol_perm h).filter _).length_eq
  · exact congrArg _ (eraseDups_perm_length (((firstCol_perm h).filter _).map _))
  · exact sumDen_perm (firstCol_perm h)

theorem Den.keptGroups_perm {γ : Type} {keys : List CellFn} {rows rows' : List Row} (h : rows.Perm rows') {f : Row × List Row → γ}
    (hf : ∀ k g g', g.Perm g' → f (k, g) = f (k, g')) : ((Den.keptGroups keys rows).map f).Perm ((Den.keptGroups keys rows').map f) := by
  unfold Den.keptGroups
  split
  · exact .of_eq (by simp only [List.map_cons, List.map_nil, hf _ _ _ h])
  · unfold Den.groups Den.keysOf
    rw [List.map_map, List.map_map]
    refine ((@eraseDups_perm _ instBEqOfDecidableEq _ _ _ (h.map _)).map _).trans (.of_eq (List.map_congr_left fun k _ => ?_))
    exact hf _ _ _ (h.filter _)

section
variable {w w' : World} {db db' : Database}

/-- **Two evaluations of a fixed plan without a possible error give the same rows**, up to their order. -/
theorem Rel.fixed_rows (hw : w.env = w'.env) (hdb : db.BagEq db') : ∀ (q : Rel), q.fixed = true → ∀ (ch ch' : Choice) (s s' : Site) (o : Row),
    (q.den w db ch s o.full).errs = [] → (q.den w' db' ch' s' o.full).errs = [] →
      (q.den w db ch s o.full).rows.Perm (q.den w' db' ch' s' o.full).rows
  | .scan n, _, ch, ch', s, s', o, h, h' => by
    have hn := hdb n
    unfold Rel.den at h h' ⊢
    cases e : db n <;> cases e' : db' n <;> simp only [e, e'] at hn h h' ⊢
    · exact .refl _
    · exact (((ch.here.order 0).perm _).trans hn).trans ((ch'.here.order 0).perm _).symm
  | .values _ _, _, _, _, _, _, _, _, _ => .refl _
  | .filter p q, hq, ch, ch', s, s', o, h, h' => by
    obtain ⟨h1, h2⟩ := Rel.filter_rows h
    obtain ⟨h1', h2'⟩ := Rel.filter_rows h'
    rw [h2, h2', hw]
    exact (Rel.fixed_rows hw hdb q hq _ _ _ _ _ h1 h1').filter _
  | .project es q, hq, ch, ch', s, s', o, h, h' => by
    obtain ⟨h1, h2⟩ := Rel.project_rows h
    obtain ⟨h1', h2'⟩ := Rel.project_rows h'
    rw [h2, h2', hw]
    exact (Rel.fixed_rows hw hdb q hq _ _ _ _ _ h1 h1').map _
  | .distinct q, hq, ch, ch', s, s', o, h, h' =>
    eraseDups_perm (Rel.fixed_rows hw hdb q hq (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o h h')
  | .union l r, hq, ch, ch', s, s', o, h, h' => by
    simp only [Rel.fixed, Bool.and_eq_true] at hq
    simp only [Rel.den, Den.union, List.append_eq_nil_iff] at h h' ⊢
    exact (Rel.fixed_rows hw hdb l hq.1 _ _ _ _ _ h.1 h'.1).append (Rel.fixed_rows hw hdb r hq.2 _ _ _ _ _ h.2 h'.2)
  | .join k wl wr on l r, hq, ch, ch', s, s', o, h, h' => by
    simp only [Rel.fixed, Bool.and_eq_true] at hq
    have hg := Rel.den_good w db (.join k wl wr on l r) ch s o h
    have hg' := Rel.den_good w' db' (.join k wl wr on l r) ch' s' o h'
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h h' hg hg' ⊢
    have pl := Rel.fixed_rows hw hdb l hq.1 _ _ _ _ _ h.1.1 h'.1.1
    have pr := Rel.fixed_rows hw hdb r hq.2 _ _ _ _ _ h.1.2 h'.1.2
    simp only [Den.settle_rows, hg, hg', ↓reduceIte]
    rw [← hw]
    refine .append (.trans (pl.flatMap_right _) (Den.flatMap_perm fun a _ => Den.leftRows_perm (pr.filter _))) ?_
    split
    · refine .map _ (.trans (pr.filter _) (.of_eq (List.filter_congr fun b _ => ?_)))
      exact pl.all_eq
    · exact .refl _
  | .agg keys aggs q, hq, ch, ch', s, s', o, h, h' => by
    simp only [Rel.fixed, Bool.and_eq_true, List.all_eq_true] at hq
    obtain ⟨h1, -, h2⟩ := Rel.agg_rows h
    obtain ⟨h1', -, h2'⟩ := Rel.agg_rows h'
    -- the values of the aggregates, for one choice and one number of the group
    let vals (g : List Row) : List Value := aggs.map fun a =>
      (a.fn.run w s default (g.map (rowOf (exprsOf w.env o.full a.args)))).val
    have key : ∀ {v : World} {c : Choice} {t : Site}, w.env = v.env → ∀ i (g : List Row),
        ((aggSpec v aggs c t o.full).kept i g).map (·.val) = vals g := by
      intro v c t hv i g
      simp only [Den.AggSpec.kept, aggSpec, List.map_map, vals]
      apply List.ext_getElem? ; intro j
      simp only [List.getElem?_map, List.getElem?_zipIdx]
      cases hj : aggs[j]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_apply, ← hv]
        rw [AggFn.fixed_run (hq.1 a (List.mem_of_getElem? hj)) (.refl _)]
    have rows : ∀ {v : World} {c : Choice} {t : Site} {gs : List (Row × List Row)}, w.env = v.env →
        (gs.zipIdx.map fun x => x.1.1 ++ ((aggSpec v aggs c t o.full).kept x.2 x.1.2).map (·.val)) = gs.map fun g => g.1 ++ vals g.2 := by
      intro v c t gs hv
      simp only [key hv]
      rw [show (fun x : (Row × List Row) × Nat => x.1.1 ++ vals x.1.2) = (fun g : Row × List Row => g.1 ++ vals g.2) ∘ Prod.fst from rfl,
        ← List.map_map, List.zipIdx_map_fst]
    rw [h2, h2', rows rfl, rows hw, ← hw]
    refine Den.keptGroups_perm (Rel.fixed_rows hw hdb q hq.2 _ _ _ _ _ h1 h1') fun k g g' hp => ?_
    simp only [vals]
    congr 1
    exact List.map_congr_left fun a ha => by rw [AggFn.fixed_run (hq.1 a ha) (hp.map _)]

/-- **A total plan has nothing left to prove for normal execution.** -/
theorem Rel.total_risks {D : Decls} : ∀ (q : Rel), q.total = true → ∀ (ch : Choice) (s : Site) (o : Cells), q.Risks D w db ch s o
  | .scan _, _, _, _, _ | .values .., _, _, _, _ => trivial
  | .filter p q, h, ch, s, o => by
    simp only [Rel.total, Bool.and_eq_true] at h
    exact ⟨Rel.total_risks q h.2 _ _ _, exprsSafe_static (by simpa using h.1)⟩
  | .project es q, h, ch, s, o => by
    simp only [Rel.total, Bool.and_eq_true] at h
    exact ⟨Rel.total_risks q h.2 _ _ _, exprsSafe_static h.1⟩
  | .distinct q, h, _, _, _ => Rel.total_risks q h _ _ _
  | .join k wl wr on l r, h, ch, s, o => by
    simp only [Rel.total, Bool.and_eq_true] at h
    exact ⟨Rel.total_risks l h.1.2 _ _ _, Rel.total_risks r h.2 _ _ _, exprsSafe_static (by simpa using h.1.1)⟩
  | .union l r, h, ch, s, o => by
    simp only [Rel.total, Bool.and_eq_true] at h
    exact ⟨Rel.total_risks l h.1 _ _ _, Rel.total_risks r h.2 _ _ _⟩

end

/-! ### Plans that do not look at the environment -/

/-- 意味: 計画の中のどこかの式が、`p` の成り立つ関数を呼び出していること。サブクエリの中も含む。 -/
def Rel.uses (p : Fn → Bool) : Rel → Bool
  | .scan _ | .values .. => false
  | .filter e q | .unnest e _ q => e.uses p || q.uses p
  | .project es q => Expr.usesAny p es || q.uses p
  | .join _ _ _ on l r => on.uses p || (l.uses p || r.uses p)
  | .agg keys aggs q => Expr.usesAny p keys || (aggs.any (fun a => Expr.usesAny p a.args) || q.uses p)
  | .window part order _ args q => Expr.usesAny p part || (Expr.usesAny p (order.map (·.1)) || (Expr.usesAny p args || q.uses p))
  | .union l r => l.uses p || r.uses p
  | .recur _ b st => b.uses p || st.uses p
  | .distinct q | .rowwise _ _ _ _ q | .table _ _ q => q.uses p
  | .limit order _ q => Expr.usesAny p (order.map (·.1)) || q.uses p
  | .apply _ _ sub q => sub.uses p || q.uses p
  | .call _ _ args q => Expr.usesAny p args || q.uses p

section
variable {p : Fn → Bool} {env env' : Env}

theorem exprsOf_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env') (o : Cells) :
    ∀ es : List Expr, Expr.usesAny p es = false → exprsOf env o es = exprsOf env' o es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.usesAny, Bool.or_eq_false_iff] at h
    have h1 : (fun c => e.eval env o c) = fun c => e.eval env' o c := funext fun c => Expr.eval_uses H o c e h.1
    change (fun c => e.eval env o c) :: exprsOf env o es = (fun c => e.eval env' o c) :: exprsOf env' o es
    rw [h1, exprsOf_uses H o es h.2]

theorem aggSpec_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env') (x : Site → Callee → Args → Except Err Table) {aggs : List AggCall}
    (h : ∀ a ∈ aggs, Expr.usesAny p a.args = false) (ch : Choice) (s : Site) (o : Cells) :
    aggSpec ⟨env, x⟩ aggs ch s o = aggSpec ⟨env', x⟩ aggs ch s o := by
  unfold aggSpec
  refine List.map_congr_left fun a ha => ?_
  refine Prod.ext (exprsOf_uses H o _ (h _ (List.fst_mem_of_mem_zipIdx ha))) ?_
  exact funext fun i => funext fun rows => AggFn.run_same (w := ⟨env', x⟩) (w' := ⟨env, x⟩) rfl

theorem Rel.hollow_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env') (x : Site → Callee → Args → Except Err Table) :
    ∀ q : Rel, q.uses p = false → ∀ (ch : Choice) (s : Site) (o : Cells), q.hollow ⟨env, x⟩ ch s o = q.hollow ⟨env', x⟩ ch s o
  | .filter e q, h, ch, s, o => by
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.hollow, q.hollow_uses H x h.2]
    exact List.filter_congr fun c _ => by rw [Expr.eval_uses H o c e h.1]
  | .project es q, h, ch, s, o => by
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.hollow, q.hollow_uses H x h.2, exprsOf_uses H o es h.1]
  | .distinct q, h, ch, s, o => by simp only [Rel.hollow, q.hollow_uses H x h]
  | .limit _ _ q, h, ch, s, o => by
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.hollow, q.hollow_uses H x h.2]
  | .union l r, h, ch, s, o => by
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.hollow, l.hollow_uses H x h.1, r.hollow_uses H x h.2]
  | .agg [] aggs q, h, ch, s, o => by
    simp only [Rel.uses, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    simp only [Rel.hollow, q.hollow_uses H x h.2.2, aggSpec_uses H x h.2.1]
  | .agg (_ :: _) _ _, _, _, _, _ | .scan _, _, _, _, _ | .values _ _, _, _, _, _ | .join _ _ _ _ _ _, _, _, _, _
  | .window _ _ _ _ _, _, _, _, _ | .unnest _ _ _, _, _, _, _ | .apply _ _ _ _, _, _, _, _ | .call _ _ _ _, _, _, _, _
  | .rowwise _ _ _ _ _, _, _, _, _ | .table _ _ _, _, _, _, _ | .recur _ _ _, _, _, _, _ => by simp only [Rel.hollow]

/-- **A plan depends on the environment through the functions it calls only.** -/
theorem Rel.den_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env')
    (x : Site → Callee → Args → Except Err Table) (db : Database) (q : Rel) : q.uses p = false →
    ∀ (ch : Choice) (s : Site) (o : Cells), q.den ⟨env, x⟩ db ch s o = q.den ⟨env', x⟩ db ch s o := by
  have one : ∀ {e : Expr}, e.uses p = false → ∀ o : Cells, e.eval env o = e.eval env' o :=
    fun {e} h o => funext fun c => Expr.eval_uses H o c e h
  induction q generalizing db with
  | scan n => exact fun _ _ _ _ => rfl
  | values ts rows => exact fun _ _ _ _ => rfl
  | filter e q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, one h.1, ih _ h.2]
  | unnest e b q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, one h.1, ih _ h.2]
  | project es q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, exprsOf_uses H o es h.1, ih _ h.2]
  | join k wl wr on l r ihl ihr =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, one h.1, ihl _ h.2.1, ihr _ h.2.2]
  | agg keys aggs q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    simp only [Rel.den, exprsOf_uses H o keys h.1, aggSpec_uses H x h.2.1, ih _ h.2.2]
  | window part order f args q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    have hf : winRun ⟨env, x⟩ f ch s = winRun ⟨env', x⟩ f ch s := by
      funext j rows i
      unfold winRun
      cases f with
      | whole a => exact AggFn.run_same (w := ⟨env', x⟩) (w' := ⟨env, x⟩) rfl
      | frame a _ _ _ => exact AggFn.run_same (w := ⟨env', x⟩) (w' := ⟨env, x⟩) rfl
      | _ => rfl
    simp only [Rel.den, exprsOf_uses H o part h.1, exprsOf_uses H o _ h.2.1, exprsOf_uses H o args h.2.2.1, hf, ih _ h.2.2.2]
  | union l r ihl ihr =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, ihl _ h.1, ihr _ h.2]
  | distinct q ih => intro h ch s o; simp only [Rel.den, ih _ h]
  | limit order n q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, exprsOf_uses H o _ h.1, ih _ h.2]
  | apply k n sub q ihs ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, subGone, Rel.hollow_uses H x sub h.1, ihs _ h.1, ih _ h.2]
  | call f consts args q ih =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, exprsOf_uses H o args h.1, ih _ h.2]
    rfl
  | rowwise f consts is n q ih => intro h ch s o; simp only [Rel.den, ih _ h]; rfl
  | table f consts q ih => intro h ch s o; simp only [Rel.den, ih _ h]; rfl
  | recur d b st ihb ihs =>
    intro h ch s o
    simp only [Rel.uses, Bool.or_eq_false_iff] at h
    simp only [Rel.den, ihb _ h.1]
    exact congrArg _ (funext fun i => funext fun t => ihs _ h.2 _ _ _)

theorem Rel.answer_uses {E E' : RunWorld} (H : ∀ (n : String) (f : Fn), p f = false → f.app (E.env n) = f.app (E'.env n))
    (hx : E.ext = E'.ext) {q : Rel} (h : (q.push []).uses p = false) (cols : Delivery) (n : String) (db : Database) (ch : Choice) (node : String) :
    q.answer cols (E.at n) db ch node = q.answer cols (E'.at n) db ch node := by
  have : q.run (E.at n) db ch node = q.run (E'.at n) db ch node := by
    change (q.push []).den ⟨E.env n, E.ext⟩ db ch (.top node) [] = (q.push []).den ⟨E'.env n, E'.ext⟩ db ch (.top node) []
    rw [hx]
    exact Rel.den_uses (H n) _ db _ h _ _ _
  unfold Rel.answer
  rw [this]

end

namespace Closure

/-- 意味: テーブルのどのノードの計画も `p` を満たすこと。ビューの問い合わせは、読む側の計画に入れて調べる。 -/
def eachPlan (p : Rel → Bool) : Views → Closure → Bool
  | _, [] => true
  | vs, (n, .view q _) :: rest => eachPlan p ((n, vs.plan q) :: vs) rest
  | vs, (_, .result q _) :: rest => p ((vs.plan q).push []) && eachPlan p vs rest

/-- 意味: 対象を作るために評価するどの計画も `p` を満たすこと。対象がビューなら、その計画だけである。 -/
def plans (p : Rel → Bool) (nodes : Closure) (target : String) : Bool :=
  if nodes.all (·.2.isView) then ((views [] nodes).lookup target).all fun q => p (q.push []) else eachPlan p [] nodes

/-- 意味: パイプラインの結果の行が、エンジンの選択によって変わらない形であること。形だけから計算する。 -/
def fixed (nodes : Closure) (target : String) : Bool := plans Rel.fixed nodes target

/-- 意味: パイプラインのどの実行も失敗しない形であること。どの計画も失敗しない処理だけからなり、大きさを測らず、配列の列も FLOAT64 の列も
書き込まず、対象がパイプラインの中にある。形だけから計算する。 -/
def total (nodes : Closure) (target : String) : Bool :=
  plans Rel.total nodes target && (sizes nodes target).isEmpty && nodes.asIs &&
    if nodes.all (·.2.isView) then ((views [] nodes).lookup target).isSome else hasTable nodes target

variable {E E' : RunWorld}

theorem _root_.Flowtract.GoogleSql.Core.Rel.fixed_answer {w w' : World} {db db' : Database} {q : Rel} {cols : Delivery} {ch ch' : Choice} {n : String}
    (hw : w.env = w'.env) (hdb : db.BagEq db') (hq : (q.push []).fixed = true) (h : (q.answer cols w db ch n).errs = [])
    (h' : (q.answer cols w' db' ch' n).errs = []) : (q.answer cols w db ch n).rows.Perm (q.answer cols w' db' ch' n).rows :=
  (Rel.fixed_rows hw hdb _ hq _ _ _ _ [] (Rel.answer_errs.1 h).1 (Rel.answer_errs.1 h').1).filterMap _

theorem _root_.Flowtract.GoogleSql.Core.Database.BagEq.set_perm {db db' : Database} (h : db.BagEq db') (n : String) {t t' : Table} (ht : t.Perm t') :
    (db.set n t).BagEq (db'.set n t') := fun m => by
  have := h m
  unfold Database.set
  by_cases e : m = n
  · simp only [e, ↓reduceIte]; exact ht
  · simpa only [e, ↓reduceIte] using this

theorem runNodes_fixed (hE : E.env = E'.env) : ∀ (nodes : Closure) (vs : Views) (st st' : Nat → Step) {db db' : Database},
    eachPlan Rel.fixed vs nodes = true → db.BagEq db' → (runNodes E vs nodes st db).errs = [] → (runNodes E' vs nodes st' db').errs = [] →
      (runNodes E vs nodes st db).db.BagEq (runNodes E' vs nodes st' db').db
  | [], _, _, _, _, _, _, hd, _, _ => hd
  | (n, .view q _) :: rest, vs, st, st', _, _, hf, hd, h, h' => runNodes_fixed hE rest _ _ _ hf hd h h'
  | (n, .result q cols) :: rest, vs, st, st', db, db', hf, hd, h, h' => by
    simp only [eachPlan, Bool.and_eq_true] at hf
    have first : ∀ {E : RunWorld} {st : Nat → Step} {db : Database}, (runNodes E vs ((n, .result q cols) :: rest) st db).errs = [] →
        ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs = [] := by
      intro E st db h
      unfold runNodes at h
      simp only at h
      split at h
      · exact (List.append_eq_nil_iff.1 h).1
      · exact h
    have h1 := first h
    have h1' := first h'
    have hq : ((cols.pick db (vs.plan q)).push []).fixed = true :=
      Delivery.picked (P := fun p => (p.push []).fixed = true) hf.1 fun g _ => by obtain ⟨f, _ | b⟩ := g <;> rfl
    have e := Delivery.pick_bag hd cols (vs.plan q)
    rw [e] at h1 hq
    have p := Rel.fixed_answer (w := E.at n) (w' := E'.at n) (congrFun hE n) hd hq h1 h1'
    unfold runNodes at h h' ⊢
    simp only [e, Rel.answer_good h1, Rel.answer_good h1', h1, h1', ↓reduceIte, List.nil_append] at h h' ⊢
    exact runNodes_fixed hE rest vs _ _ hf.2
      (hd.set_perm n ((((st 0).stored.perm _).trans p).trans ((st' 0).stored.perm _).symm)) h h'

/-- 題名: 結果がエンジンの選択によらない形のパイプラインでは、エラーの起こりえない 2 回の実行の結果は、行の順序を除いて同じである

**The result is fixed**, for a form that is computed. The two runs may differ in every choice of the engine, in the order in
which the input rows are listed and in the outcomes of external calls (there are none in the plan); the days are the same.

2 回の実行で同じなのは、ノードごとの日付と、入力テーブルの行（重複の数を含む）である。並べ方は違ってよい。

述べていないこと: 実行が失敗しないこと（`total_run` か、要件の証明が述べる）。この形でない SQL の結果が、1 つに決まらないこと。

変数:
* `nodes` — パイプラインのノードの並び。例: `stg.orders`、`mart.valid_orders`
* `target` — 対象のテーブルの名前。例: `mart.valid_orders`
* `E`、`E'` — 2 回の実行の日付と、外部の処理の答え
* `db`、`db'` — 2 回の実行の入力テーブル。例: 同じ 3 行を、別の順に並べたもの
* `st`、`st'` — 2 回の実行での、エンジンの選択 -/
theorem fixed_run {nodes : Closure} {target : String} (hf : nodes.fixed target = true) (hE : E.env = E'.env) {db db' : Database}
    (hd : db.BagEq db') {st st' : Nat → Step} (h : (run E nodes target st db).errs = []) (h' : (run E' nodes target st' db').errs = []) :
    (run E nodes target st db).rows.Perm (run E' nodes target st' db').rows := by
  unfold fixed plans at hf
  unfold run at h h' ⊢
  split at hf
  · rename_i hv
    simp only [hv, ↓reduceIte] at h h' ⊢
    cases hl : (views [] nodes).lookup target with
    | none => exact .refl _
    | some q =>
      simp only [hl, Option.all_some] at h h' hf ⊢
      exact (((st 0).stored.perm _).trans (Rel.fixed_answer (congrFun hE target) hd hf h h')).trans ((st' 0).stored.perm _).symm
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h h' ⊢
    split
    · rename_i ht
      simp only [ht, ↓reduceIte] at h h'
      cases e : (runNodes E [] nodes st db).db target with
      | none => simp only [e] at h; exact absurd h (noTable_ne _)
      | some t => cases e' : (runNodes E' [] nodes st' db').db target with
        | none => simp only [e'] at h'; exact absurd h' (noTable_ne _)
        | some t' =>
          simp only [e, e'] at h h' ⊢
          have := runNodes_fixed hE nodes [] st st' hf hd h h' target
          simpa only [e, e'] using this
    · exact .refl _

/-! ### Pipelines that do not look at the environment -/

section
variable {p : Fn → Bool}

theorem runNodes_uses (H : ∀ (n : String) (f : Fn), p f = false → f.app (E.env n) = f.app (E'.env n)) (hx : E.ext = E'.ext) :
    ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), eachPlan (fun q => !q.uses p) vs nodes = true →
      runNodes E vs nodes st db = runNodes E' vs nodes st db
  | [], _, _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, _, h => runNodes_uses H hx rest _ _ _ h
  | (n, .result q cols) :: rest, vs, st, db, h => by
    simp only [eachPlan, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := fun (st : Nat → Step) (db : Database) => runNodes_uses H hx rest vs st db h.2
    have hq : ((cols.pick db (vs.plan q)).push []).uses p = false :=
      Delivery.picked (P := fun x => (x.push []).uses p = false) h.1 fun g _ => by obtain ⟨f, _ | b⟩ := g <;> rfl
    simp only [runNodes, Rel.answer_uses H hx hq, ih]

/-- 題名: 値の違いうる関数をどの計画も呼び出さないなら、環境の違う 2 回の実行は、同じ入力と同じ選択のもとで、まったく同じ結果になる

**A run depends on the environment through the functions the plans call only.**

変数:
* `p` — 2 つの環境で値の違いうる関数。例: 現在の時刻、値を定めきっていない組み込み関数
* `nodes`、`target` — パイプラインのノードの並びと、対象の名前
* `H` — `p` の成り立たない関数の値は、どのノードでも、2 つの環境で同じである
* `hx` — 外部の処理の答えは同じである -/
theorem run_uses {nodes : Closure} {target : String} (h : nodes.plans (fun q => !q.uses p) target = true)
    (H : ∀ (n : String) (f : Fn), p f = false → f.app (E.env n) = f.app (E'.env n)) (hx : E.ext = E'.ext) (st : Nat → Step) (db : Database) :
    run E nodes target st db = run E' nodes target st db := by
  unfold plans at h
  unfold run
  split at h
  · rename_i hv
    simp only [hv, ↓reduceIte]
    cases hl : (views [] nodes).lookup target with
    | none => rfl
    | some q =>
      simp only [hl, Option.all_some, Bool.not_eq_true'] at h
      simp only [Rel.answer_uses H hx h]
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte, runNodes_uses H hx nodes [] st db h]

end

theorem steps_total : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}, eachPlan Rel.total vs nodes = true →
    Steps E (fun _ => True) D vs nodes db
  | [], _, _, _, _ => trivial
  | (_, .view ..) :: rest, _, _, _, h => steps_total rest h
  | (_, .result ..) :: rest, _, _, _, h => by
    simp only [eachPlan, Bool.and_eq_true] at h
    exact fun ch => ⟨Delivery.picked (P := fun p => (p.push []).Risks _ _ _ ch _ _) (Rel.total_risks _ h.1 _ _ _)
      fun g _ => by obtain ⟨f, _ | b⟩ := g <;> exact trivial, fun _ t _ => steps_total rest h.2⟩

/-- 題名: 失敗しない形のパイプラインは、宣言どおりの型の入力なら、どの実行でもエラーが起こりえず、必ず成功する

**No run can fail**, for a form that is computed. Neither a premise of the author nor one on the capacity of the
environment is used.

述べていないこと: この形でない SQL が失敗すること。

変数:
* `D` — 入力テーブルの型と契約の宣言
* `nodes` — パイプラインのノードの並び。例: `mart.valid_orders` の 1 ノード
* `target` — 対象のテーブルの名前。例: `mart.valid_orders`
* `E` — 日付と、外部の処理の答え
* `db` — 入力テーブル
* `st` — エンジンの選択 -/
theorem total_run {D : Decls} {nodes : Closure} {target : String} (hw : WellTyped D nodes) (h : nodes.total target = true)
    (hE : E.Conforms D.contracts) {db : Database} (hf : D.Fits db) (st : Nat → Step) :
    (run E nodes target st db).errs = [] ∧ (run E nodes target st db).ok = true := by
  simp only [total, plans, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hs : NoSize (run E nodes target st db).errs := sizes_enough.1 (by simp [h2])
  suffices (run E nodes target st db).errs = [] from ⟨this, run_good st this⟩
  split at h1
  · rename_i hv
    simp only [hv, ↓reduceIte, Option.isSome_iff_exists] at h4
    obtain ⟨q, hq⟩ := h4
    simp only [hq, Option.all_some] at h1
    unfold run at hs ⊢
    simp only [hv, ↓reduceIte, hq, Rel.answer_asIs (deliveryOf_asIs h3)] at hs ⊢
    obtain ⟨ts, ht⟩ := views_typed nodes hw.types (vs := []) (by simp) hv _ _ hq
    exact Rel.run_errs (hE target) hf ht (Rel.total_risks _ h1 _ _ _) hs
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h4
    unfold run at hs ⊢
    simp only [hv, Bool.false_eq_true, ↓reduceIte, h4] at hs ⊢
    have key : NoSize (runNodes E [] nodes st db).errs := by
      split at hs
      · exact hs
      · exact fun k hk => hs k (size_mem_noTable.2 hk)
    have he := (runNodes_steps nodes st hE hf hw.types ((steps_total nodes h1).stored h3) key).1
    cases e : (runNodes E [] nodes st db).db target with
    | some t => exact he
    | none => exact absurd e (runNodes_target nodes [] st db (runNodes_good _ _ _ _ he) (.inl h4))
where
  views_typed : ∀ (nodes : Closure) {D : Decls} {vs : Views}, typed D vs nodes = true → (∀ n q, vs.lookup n = some q → ∃ ts, q.type? D [] = some ts) →
      nodes.all (·.2.isView) = true → ∀ n q, (views vs nodes).lookup n = some q → ∃ ts, q.type? D [] = some ts
    | [], _, _, _, h, _ => h
    | (_, .result ..) :: _, _, _, _, _, hv => by simp [Node.isView] at hv
    | (m, .view q cols) :: rest, D, vs, ht, h, hv => by
      simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
      simp only [List.all_cons, Bool.and_eq_true] at hv
      refine views_typed rest ht.2 (fun n p hp => ?_) hv.2
      rw [List.lookup_cons] at hp
      split at hp
      · cases hp; exact ⟨_, ht.1⟩
      · exact h n p hp

end Closure

end Flowtract.GoogleSql.Core
