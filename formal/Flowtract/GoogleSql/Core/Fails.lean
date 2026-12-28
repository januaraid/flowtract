import Flowtract.GoogleSql.Core.Operands
import Flowtract.GoogleSql.Core.Written

/-!
# Flowtract.GoogleSql.Core.Fails — why a run as written has no result

`Closure.written` evaluates every condition where the query has it. Its `errs` also hold errors an engine may meet
earlier, for example on a row a condition drops. Here are only the errors that **are** the failure: an expression that
has no value on a row that reaches it, a sum outside its range, an external call that fails. Each has its place, in
the plan as it is written (`Closure.writtenPlan`).

* `Closure.failures_told` — a run that has a result has no entry; a run without one has an entry, unless a part computed beside
  its expression failed (`Closure.partsDone`).
* `Closure.faults_err` — the errors of the expressions without a value, found the same way in the run itself, are errors of that run.
* `Closure.failures_place` — an entry with an expression is raised by it on a row that the operator reads in the written order.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Expressions -/

mutual
/-- **Why an expression has no value.**

意味: 行 `c` の上で式が値を持たないとき、その原因になったエラーと、それを起こす部分式の位置。値を持つ式では空。`Expr.raised` と違い、
AND や OR の中で、結果に要らなかったオペランドのエラーは挙げない。 -/
def Expr.fails (env : Env) (out c : Cells) : Expr → List Raised
  | .col i => (cellAt c i).errs.map (([], ·))
  | .outer i => (cellAt out i).errs.map (([], ·))
  | .lit _ _ => []
  | .call f as => Expr.failsList env out c 0 as ++
      let ds := Expr.evalList env out c as
      if ds.all (·.ok) then ownRaised (.call (f.app env) ds) ds else []
  | .safe f as => Expr.failsList env out c 0 as ++
      let ds := Expr.evalList env out c as
      if ds.all (·.ok) then ownRaised (.safeCall (f.app env) ds) ds else []
  | .conn b es => if (EDen.conn b (Expr.evalList env out c es)).ok then [] else Expr.failsConn env out c 0 es
  | .ite q a b =>
    let d := q.eval env out c
    (q.fails env out c).map (Raised.under 0) ++
      if !d.ok then [] else if !d.val.isBoolish then [([0], .typeMismatch)]
      else if d.val.isTrue then (a.fails env out c).map (Raised.under 1) else (b.fails env out c).map (Raised.under 2)
  | .ifNull a b =>
    let d := a.eval env out c
    (a.fails env out c).map (Raised.under 0) ++
      if d.ok ∧ d.val = none then (b.fails env out c).map (Raised.under 1) else []
def Expr.failsList (env : Env) (out c : Cells) (i : Nat) : List Expr → List Raised
  | [] => []
  | e :: es => (e.fails env out c).map (Raised.under i) ++ Expr.failsList env out c (i + 1) es
def Expr.failsConn (env : Env) (out c : Cells) (i : Nat) : List Expr → List Raised
  | [] => []
  | e :: es => (e.fails env out c).map (Raised.under i) ++
      (if (e.eval env out c).val.isBoolish then [] else [([i], .typeMismatch)]) ++ Expr.failsConn env out c (i + 1) es
end

mutual
theorem Expr.fails_raised (env : Env) (out c : Cells) : ∀ e : Expr, e.fails env out c ⊆ e.raised env out c
  | .col _ | .outer _ | .lit _ _ => fun _ h => h
  | .call f as => by
    unfold Expr.fails Expr.raised
    refine List.append_subset.2 ⟨fun _ h => List.mem_append_left _ (Expr.failsList_raised env out c 0 as h), ?_⟩
    simp only; split
    · exact fun _ h => List.mem_append_right _ h
    · exact List.nil_subset _
  | .safe f as => by
    unfold Expr.fails Expr.raised
    refine List.append_subset.2 ⟨fun _ h => List.mem_append_left _ (Expr.failsList_raised env out c 0 as h), ?_⟩
    simp only; split
    · exact fun _ h => List.mem_append_right _ h
    · exact List.nil_subset _
  | .conn b es => by
    unfold Expr.fails Expr.raised
    split
    · exact List.nil_subset _
    · exact Expr.failsConn_raised env out c 0 es
  | .ite q a b => by
    unfold Expr.fails Expr.raised
    have h1 := q.fails_raised env out c; have h2 := a.fails_raised env out c; have h3 := b.fails_raised env out c
    refine List.append_subset.2 ⟨fun _ h => List.mem_append_left _ (List.map_subset _ h1 h), fun _ h => List.mem_append_right _ ?_⟩
    generalize q.eval env out c = d at *
    cases h4 : d.ok <;> cases h5 : d.val.isBoolish <;> cases h6 : d.val.isTrue <;> simp only [h4, h5, h6, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      first | exact h | exact List.map_subset _ h2 h | exact List.map_subset _ h3 h
  | .ifNull a b => by
    unfold Expr.fails Expr.raised
    have h1 := a.fails_raised env out c; have h2 := b.fails_raised env out c
    refine List.append_subset.2 ⟨fun _ h => List.mem_append_left _ (List.map_subset _ h1 h), fun _ h => List.mem_append_right _ ?_⟩
    split at h
    · rename_i h4; rw [ite_eq_left h4]; exact List.map_subset _ h2 h
    · cases h
theorem Expr.failsList_raised (env : Env) (out c : Cells) : ∀ (i : Nat) (es : List Expr),
    Expr.failsList env out c i es ⊆ Expr.raisedList env out c i es
  | _, [] => fun _ h => h
  | i, e :: es => by
    unfold Expr.failsList Expr.raisedList
    exact List.append_subset.2 ⟨fun _ h => List.mem_append_left _ (List.map_subset _ (e.fails_raised env out c) h),
      fun _ h => List.mem_append_right _ (Expr.failsList_raised env out c (i + 1) es h)⟩
theorem Expr.failsConn_raised (env : Env) (out c : Cells) : ∀ (i : Nat) (es : List Expr),
    Expr.failsConn env out c i es ⊆ Expr.raisedConn env out c i es
  | _, [] => fun _ h => h
  | i, e :: es => by
    unfold Expr.failsConn Expr.raisedConn
    refine List.append_subset.2 ⟨List.append_subset.2 ⟨fun _ h => ?_, fun _ h => ?_⟩, fun _ h => ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.map_subset _ (e.fails_raised env out c) h))
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ (Expr.failsConn_raised env out c (i + 1) es h)
end

theorem ownRaised_nil {f : List Value → Except Err Value} {as : List EDen} (h : as.all (·.ok) = true) :
    ownRaised (.call f as) as = [] ↔ (EDen.call f as).ok = true := by
  unfold ownRaised EDen.call EDen.ofRes
  simp only [h, ↓reduceIte]
  cases f (as.map (·.val)) <;> simp

theorem ofRes_not {errs : List Err} {r : Except Err Value} : (EDen.ofRes errs false r).ok = false := rfl

mutual
/-- **An expression has no value on a full row exactly if `Expr.fails` says why.** -/
theorem Expr.fails_nil (env : Env) (o r : Row) : ∀ e : Expr,
    e.fails env o.full r.full = [] ↔ (e.eval env o.full r.full).ok = true
  | .col i => by
    unfold Expr.fails Expr.eval cellAt
    simp only [Row.full, List.getElem?_map]
    cases r[i]? <;> simp [EDen.pure]
  | .outer i => by
    unfold Expr.fails Expr.eval cellAt
    simp only [Row.full, List.getElem?_map]
    cases o[i]? <;> simp [EDen.pure]
  | .lit _ _ => by unfold Expr.fails Expr.eval; simp [EDen.pure]
  | .call f as => by
    unfold Expr.fails Expr.eval
    rw [List.append_eq_nil_iff, Expr.failsList_nil env o r 0 as]
    by_cases h : (Expr.evalList env o.full r.full as).all (·.ok) = true
    · simp only [h, ↓reduceIte, true_and]; exact ownRaised_nil h
    · simp [h, EDen.call, EDen.ofRes]
  | .safe f as => by
    unfold Expr.fails Expr.eval
    rw [List.append_eq_nil_iff, Expr.failsList_nil env o r 0 as]
    by_cases h : (Expr.evalList env o.full r.full as).all (·.ok) = true
    · simp only [h, ↓reduceIte, true_and]; exact ownRaised_nil h
    · simp [h, EDen.safeCall, EDen.call, EDen.ofRes]
  | .conn b es => by
    unfold Expr.fails Expr.eval
    by_cases h : (EDen.conn b (Expr.evalList env o.full r.full es)).ok = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false]
      intro hn
      have hc := (Expr.failsConn_nil env o r 0 es).1 hn
      refine h ?_
      -- every operand has a value that is a truth value or NULL
      unfold EDen.conn
      simp only
      split
      · rfl
      · rename_i h1
        split
        · rename_i h2
          obtain ⟨d, hm, h2⟩ := List.any_eq_true.1 h2
          simp [(hc d hm).1] at h2
        · split
          · rfl
          · rename_i h3
            rw [ite_eq_left]
            refine List.all_eq_true.2 fun d hm => ?_
            simp only [List.any_eq_true, not_exists, not_and, EDen.is] at h1 h3
            have a1 := h1 d hm; have a3 := h3 d hm
            simp only [(hc d hm).1, Bool.true_and, decide_eq_true_eq] at a1 a3
            simp only [EDen.is, (hc d hm).1, Bool.true_and, decide_eq_true_eq]
            exact ((boolish_cases (hc d hm).2 b).resolve_left a3).resolve_left a1
  | .ite q a b => by
    rw [Expr.fails, Expr.eval, EDen.ite]
    have h1 := q.fails_nil env o r; have h2 := a.fails_nil env o r; have h3 := b.fails_nil env o r
    generalize q.eval env o.full r.full = d at *
    cases hd : d.ok <;> cases d.val.isBoolish <;> cases d.val.isTrue <;> simp_all
  | .ifNull a b => by
    rw [Expr.fails, Expr.eval, EDen.ifNull]
    have h1 := a.fails_nil env o r; have h2 := b.fails_nil env o r
    generalize a.eval env o.full r.full = d at *
    cases hd : d.ok <;> by_cases hn : d.val = none <;> simp_all
theorem Expr.failsList_nil (env : Env) (o r : Row) : ∀ (i : Nat) (es : List Expr),
    Expr.failsList env o.full r.full i es = [] ↔ (Expr.evalList env o.full r.full es).all (·.ok) = true
  | _, [] => by unfold Expr.failsList Expr.evalList; simp
  | i, e :: es => by
    unfold Expr.failsList Expr.evalList
    simp [e.fails_nil env o r, Expr.failsList_nil env o r (i + 1) es]
theorem Expr.failsConn_nil (env : Env) (o r : Row) : ∀ (i : Nat) (es : List Expr),
    Expr.failsConn env o.full r.full i es = [] ↔
      ∀ d ∈ Expr.evalList env o.full r.full es, d.ok = true ∧ d.val.isBoolish = true
  | _, [] => by unfold Expr.failsConn Expr.evalList; simp
  | i, e :: es => by
    unfold Expr.failsConn Expr.evalList
    simp [e.fails_nil env o r, Expr.failsConn_nil env o r (i + 1) es, and_assoc]
end

/-! ## Queries -/

/-- 意味: 書かれたとおりの評価で、演算が式を計算する行。結合では、左右の行の組。入力が値を持たなければ「なし」。 -/
def Rel.inputRows (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) : Rel → Option (List Row)
  | .scan _ | .values .. => some []
  | .filter p q => ofDen (q.den w db (ch.kid 0) (s.under p.drops) out)
  | .join k _ _ _ l r => (ofDen (l.den w db (ch.kid 0) (s.left k) out)).bind fun xs =>
      (ofDen (r.den w db (ch.kid 1) (s.right k) out)).map (Den.pairs xs)
  | .union l r => (ofDen (l.den w db (ch.kid 0) (s.at 0) out)).bind fun xs =>
      (ofDen (r.den w db (ch.kid 1) (s.at 1) out)).map (xs ++ ·)
  | .unnest _ outer q => ofDen (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) out)
  | .project _ q | .agg _ _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q
  | .apply _ _ _ q | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q | .recur _ q _ => ofDen (q.den w db (ch.kid 0) (s.at 0) out)
where
  ofDen (d : Den) : Option (List Row) := if d.ok then some d.rows else none

/-- The errors of the results without a value. -/
def EDen.lost (ds : List EDen) : List Err := (ds.filter (!·.ok)).flatMap (·.errs)

/-- 意味: 再帰の繰り返しが結果を持たない原因。初めて結果を持たない回のエラーのすべてか、上限の回数で終わらないこと。繰り返しが終わるなら空。
回の中のどの式の失敗かまでは、分けない。 -/
def Den.lostRounds (d : Bool) (step : Nat → List Row → Den) : Nat → Nat → List Row → List Row → List Err
  | 0, _, _, new => if new.isEmpty then [] else [.iterations]
  | left + 1, i, seen, new => if new.isEmpty then [] else
      let x := step i new
      if x.ok then Den.lostRounds d step left (i + 1) (seen ++ Den.fresh d seen x.rows) (Den.fresh d seen x.rows) else x.errs

theorem Den.lostRounds_nil {d : Bool} {step : Nat → List Row → Den} (hs : ∀ i t, (step i t).errs = [] → (step i t).ok = true) :
    ∀ {f i : Nat} {seen new : List Row}, Den.lostRounds d step f i seen new = [] ↔ (Den.rounds d step f i seen new).ok = true := by
  intro f
  induction f with
  | zero => intro i seen new; cases new <;> simp [Den.lostRounds, Den.rounds]
  | succ f ih =>
    intro i seen new
    by_cases hn : new = []
    · subst hn; simp [Den.lostRounds, Den.rounds_empty]
    · have he : new.isEmpty = false := by cases new with | nil => exact absurd rfl hn | cons => rfl
      rw [Den.rounds_some hn, Den.turn_ok]
      simp only [Den.lostRounds, he, Bool.false_eq_true, ↓reduceIte]
      cases ho : (step i new).ok with
      | true => simp only [↓reduceIte, Bool.true_and]; exact ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, iff_false]
        exact fun h => by rw [hs _ _ h] at ho; cases ho

/-- 意味: 演算の式がどれも値を持つときに、演算そのもの（合計、窓関数、外部のテーブル関数など）が結果を持たない原因のエラー。
`rows` は、演算の入力の行。 -/
def Rel.ownLost (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (rows : List Row) : Rel → List Err
  | .scan n => if (db n).isSome then [] else [.unknownTable]
  | .agg keys aggs _ => (Den.keptGroups (exprsOf w.env out keys) rows).zipIdx.flatMap fun x =>
      EDen.lost ((aggSpec w aggs ch s out).kept x.2 x.1.2)
  | .window part order f args _ => EDen.lost ((Den.windowOf (rowOf (exprsOf w.env out part))
      (rowOf (exprsOf w.env out (order.map (·.1)))) (order.map (·.2)) (fun j => ch.here.order (2 * j))
      (fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env out args))) i) id rows).map (·.2))
  | .rowwise f consts is _ _ => rows.zipIdx.flatMap fun x => Den.extErrs (extRun w f consts s x.2 [Den.argRow is x.1])
  | .table f consts _ => Den.extErrs (tableRun w f consts ch s 0 rows)
  | .recur d _ st => Den.lostRounds d (Rel.roundOf w db st ch s out) iterationLimit 0 (Den.fresh d [] rows) (Den.fresh d [] rows)
  | _ => []

/-- 意味: 集計の演算で、ある式が値を持たない行があるときにも言える、集計そのものの失敗の原因のエラー。どの行でもグループの鍵が値を持ち、
そのグループのどの行でもその集計の引数が値を持つのに、集計（合計など）が結果を持たないもの。 -/
def Rel.aggLost (w : World) (ch : Choice) (s : Site) (out : Cells) (rows : List Row) : Rel → List Err
  | .agg keys aggs _ => if rows.all (rowOk (exprsOf w.env out keys)) then
      (Den.keptGroups (exprsOf w.env out keys) rows).zipIdx.flatMap fun x =>
        EDen.lost (Den.AggSpec.kept ((aggSpec w aggs ch s out).filter fun a => x.1.2.all (rowOk a.1)) x.2 x.1.2)
    else []
  | _ => []

/-- The expressions `es` without a value on the rows. -/
def exprFails (path : List Nat) (env : Env) (out : Cells) (es : List Expr) (rows : List Row) : List Cause :=
  rows.flatMap fun r => es.zipIdx.flatMap fun e => (e.1.fails env out r.full).map fun x => ⟨path, some e.2, x.1, r.full, x.2⟩

/-- 意味: 1 つの演算が結果を持たない原因。入力 `rows` が「なし」なら、原因はこの演算より前にあるので、空。値を持たない式があるときは、
それに加えて、引数がすべて値を持つ集計の失敗（`Rel.aggLost`）を挙げる。 -/
def Rel.failsHere (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (path : List Nat) (q : Rel) : List Cause :=
  match q.inputRows w db ch s out with
  | none => []
  | some rows => match exprFails path w.env out q.exprs rows with
    | [] => (firsts (q.ownLost w db ch s out rows)).map fun e => ⟨path, none, [], [], e⟩
    | xs => xs ++ (firsts (q.aggLost w ch s out rows)).map fun e => ⟨path, none, [], [], e⟩

/-- **Why the evaluation as written of a query has no result.**

意味: 問い合わせを書かれたとおりに評価したとき、結果を持たない原因になったエラーと、その場所。結果を持つなら空。条件が除く行の上で、
早い評価でだけ起こりうるエラーは、挙げない。式とは別に計算する部分（副問い合わせと、行ごとの外部の処理）そのものの失敗も挙げない。
`rev` は、根からの位置を逆順に並べたもの。 -/
def Rel.failures (w : World) (db : Database) : Rel → Choice → Site → Cells → List Nat → List Cause
  | .scan n, ch, s, out, rev => (Rel.scan n).failsHere w db ch s out rev.reverse
  | .values .., _, _, _, _ => []
  | .filter p q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.under p.drops) out (0 :: rev) ++ (Rel.filter p q).failsHere w db ch s out rev.reverse
  | .join k wl wr on l r, ch, s, out, rev =>
    l.failures w db (ch.kid 0) (s.left k) out (0 :: rev) ++ r.failures w db (ch.kid 1) (s.right k) out (1 :: rev) ++
      (Rel.join k wl wr on l r).failsHere w db ch s out rev.reverse
  | .union l r, ch, s, out, rev => l.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ r.failures w db (ch.kid 1) (s.at 1) out (1 :: rev)
  | .project es q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.project es q).failsHere w db ch s out rev.reverse
  | .agg keys aggs q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.agg keys aggs q).failsHere w db ch s out rev.reverse
  | .window part order f args q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.window part order f args q).failsHere w db ch s out rev.reverse
  | .unnest e o q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) ((s.at 0).under (!o)) out (0 :: rev) ++ (Rel.unnest e o q).failsHere w db ch s out rev.reverse
  | .limit order n q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.limit order n q).failsHere w db ch s out rev.reverse
  | .rowwise f consts is n q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.rowwise f consts is n q).failsHere w db ch s out rev.reverse
  | .table f consts q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.table f consts q).failsHere w db ch s out rev.reverse
  | .recur d b st, ch, s, out, rev =>
    b.failures w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ (Rel.recur d b st).failsHere w db ch s out rev.reverse
  | .distinct q, ch, s, out, rev | .apply _ _ _ q, ch, s, out, rev | .call _ _ _ q, ch, s, out, rev =>
    q.failures w db (ch.kid 0) (s.at 0) out (0 :: rev)

section
variable {w : World} {db : Database}

theorem firsts_nil {es : List Err} : firsts es = [] ↔ es = [] := by cases es <;> simp [firsts]

theorem exprFails_nil {path : List Nat} {env : Env} {o : Row} {es : List Expr} {rows : List Row} :
    exprFails path env o.full es rows = [] ↔ rows.all (rowOk (exprsOf env o.full es)) = true := by
  simp only [exprFails, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, Expr.fails_nil, List.all_eq_true, rowOk, exprsOf,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun r => forall_congr' fun _ => ⟨fun h e he => ?_, fun h e he => h _ (List.fst_mem_of_mem_zipIdx he)⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
  exact h (e, i) (List.mem_zipIdx_iff_getElem?.2 hi)

/-- 意味: 演算が、式とは別に計算される部分（副問い合わせか、行ごとの外部の処理）であること。 -/
def Rel.isPart : Rel → Bool
  | .apply .. | .call .. => true
  | _ => false

theorem failsHere_nil {ch : Choice} {s : Site} {o : Row} {path : List Nat} {q : Rel} {rows : List Row}
    (h : q.inputRows w db ch s o.full = some rows) : q.failsHere w db ch s o.full path = [] ↔
      rows.all (rowOk (exprsOf w.env o.full q.exprs)) = true ∧ q.ownLost w db ch s o.full rows = [] := by
  unfold Rel.failsHere
  simp only [h]
  rw [← exprFails_nil (path := path)]
  split
  · rename_i h1; simp [h1, firsts_nil]
  · rename_i h1; exact ⟨fun h => absurd (List.append_eq_nil_iff.1 h).1 h1, fun h => absurd h.1 h1⟩

theorem EDen.lost_nil {ds : List EDen} (hg : ∀ d ∈ ds, d.Good) : EDen.lost ds = [] ↔ ds.all (·.ok) = true := by
  simp only [EDen.lost, List.flatMap_eq_nil_iff, List.mem_filter, Bool.not_eq_true', and_imp, List.all_eq_true]
  refine forall_congr' fun d => forall_congr' fun hd => ⟨fun h => ?_, fun h h' => by rw [h] at h'; cases h'⟩
  cases hk : d.ok with
  | true => rfl
  | false => exact absurd (hg d hd (h hk)) (by simp [hk])

/-- **An aggregate listed beside a failing expression has itself no result**: the keys have a value on every row, its
arguments have one on every row of the group, and the error is one of its own evaluation. -/
theorem aggLost_of {ch : Choice} {s : Site} {out : Cells} {rows : List Row} {keys : List Expr} {aggs : List AggCall} {q : Rel}
    {e : Err} (h : e ∈ (Rel.agg keys aggs q).aggLost w ch s out rows) : rows.all (rowOk (exprsOf w.env out keys)) = true ∧
      ∃ g i, (g, i) ∈ (Den.keptGroups (exprsOf w.env out keys) rows).zipIdx ∧ ∃ a ∈ aggSpec w aggs ch s out,
        g.2.all (rowOk a.1) = true ∧ (a.2 i (g.2.map (rowOf a.1))).ok = false ∧ e ∈ (a.2 i (g.2.map (rowOf a.1))).errs := by
  by_cases hk : rows.all (rowOk (exprsOf w.env out keys)) = true
  · simp only [Rel.aggLost, hk, ↓reduceIte, List.mem_flatMap, EDen.lost, Den.AggSpec.kept, List.mem_filter, List.mem_map] at h
    obtain ⟨⟨g, i⟩, hg, d, ⟨⟨a, ⟨ha, hr⟩, rfl⟩, hd⟩, he⟩ := h
    exact ⟨hk, g, i, hg, a, ha, hr, by simpa using hd, he⟩
  · simp only [Rel.aggLost, hk, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h

theorem inputRows_ofDen {d : Den} {rows : List Row} (h : Rel.inputRows.ofDen d = some rows) : d.ok = true ∧ d.rows = rows := by
  unfold Rel.inputRows.ofDen at h
  split at h
  · rename_i h'; exact ⟨h', Option.some.inj h⟩
  · cases h

theorem inputRows_two {d d' : Den} {f : List Row → List Row → List Row} {rows : List Row}
    (h : ((Rel.inputRows.ofDen d).bind fun xs => (Rel.inputRows.ofDen d').map (f xs)) = some rows) :
    d.ok = true ∧ d'.ok = true ∧ f d.rows d'.rows = rows := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, hx, ys, hy, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := inputRows_ofDen hx
  obtain ⟨h2, rfl⟩ := inputRows_ofDen hy
  exact ⟨h1, h2, rfl⟩

theorem ready_iff {fs : List CellFn} {d : Den} (h : d.ok = true) : d.ready fs = true ↔ d.rows.all (rowOk fs) = true := by
  simp [Den.ready, h]

/-- Where the inputs have a result, an operator has one exactly if its expressions have a value on every row and nothing it
computes from them is lost. -/
theorem Rel.here_ok {ch : Choice} {s : Site} {o : Row} {rows : List Row} : ∀ {q : Rel}, q.isPart = false →
    q.inputRows w db ch s o.full = some rows → ((q.den w db ch s o.full).ok = true ↔
      rows.all (rowOk (exprsOf w.env o.full q.exprs)) = true ∧ q.ownLost w db ch s o.full rows = [])
  | .scan n, _, h => by
    cases h
    simp only [Rel.den, Rel.ownLost]
    cases db n <;> simp
  | .values .., _, h => by simp [Rel.den, Rel.ownLost, Rel.exprs, exprsOf, rowOk]
  | .filter p q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.filter, h1, ready_iff h1, Rel.exprs, exprsOf, Rel.ownLost]
  | .project es q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.project, h1, ready_iff h1, Rel.exprs, Rel.ownLost]
  | .join k wl wr on l r, _, h => by
    obtain ⟨h1, h2, rfl⟩ := inputRows_two h
    simp [Rel.den, Den.join, h1, h2, Rel.exprs, exprsOf, Rel.ownLost, rowOk]
  | .union l r, _, h => by
    obtain ⟨h1, h2, rfl⟩ := inputRows_two h
    simp [Rel.den, Den.union, h1, h2, Rel.exprs, exprsOf, Rel.ownLost, rowOk]
  | .distinct q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.distinct, h1, Rel.exprs, exprsOf, Rel.ownLost, rowOk]
  | .unnest e outer q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.unnest, h1, ready_iff h1, Rel.exprs, exprsOf, Rel.ownLost]
  | .limit order n q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.limit, h1, ready_iff h1, Rel.exprs, Rel.ownLost]
  | .rowwise f consts is n q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.rowwise, h1, Rel.exprs, exprsOf, Rel.ownLost, rowOk]
  | .table f consts q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    simp [Rel.den, Den.table, h1, Rel.exprs, exprsOf, Rel.ownLost, rowOk]
  | .recur d b st, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    have hl := Den.lostRounds_nil (d := d) (step := Rel.roundOf w db st ch s o.full) (fun _ _ => st.den_good w _ _ _ o)
      (f := iterationLimit) (i := 0) (seen := Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) o.full).rows)
      (new := Den.fresh d [] (b.den w db (ch.kid 0) (s.at 0) o.full).rows)
    have ha : (b.den w db (ch.kid 0) (s.at 0) o.full).rows.all (rowOk (exprsOf w.env o.full (Rel.recur d b st).exprs)) = true :=
      List.all_eq_true.2 fun _ _ => rfl
    rw [Rel.den, Den.recur, Den.turn_ok, h1, Bool.true_and]
    exact ⟨fun h => ⟨ha, hl.2 h⟩, fun h => hl.1 h.2⟩
  | .agg keys aggs q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    have he : exprsOf w.env o.full (Rel.agg keys aggs q).exprs =
        exprsOf w.env o.full keys ++ (aggSpec w aggs ch s o.full).args := by simp [aggSpec_args, Rel.exprs, exprsOf]
    have hl : ∀ (i : Nat) (g : List Row), EDen.lost ((aggSpec w aggs ch s o.full).kept i g) = [] ↔
        ((aggSpec w aggs ch s o.full).kept i g).all (·.ok) = true := fun i g => EDen.lost_nil fun d hd => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact AggFn.run_good _ _ _ _ _
    rw [he, ← ready_iff h1]
    simp only [Rel.den, Den.agg, Rel.ownLost, List.flatMap_eq_nil_iff, hl]
    cases (q.den w db (ch.kid 0) (s.at 0) o.full).ready (exprsOf w.env o.full keys ++ (aggSpec w aggs ch s o.full).args)
    · simp [Den.settle]
    · simp [h1, Den.settle, Function.comp_def]
  | .window part order f args q, _, h => by
    obtain ⟨h1, rfl⟩ := inputRows_ofDen h
    have he : exprsOf w.env o.full (Rel.window part order f args q).exprs = exprsOf w.env o.full part ++
        exprsOf w.env o.full (order.map (·.1)) ++ exprsOf w.env o.full args := by simp [Rel.exprs, exprsOf]
    rw [he, ← ready_iff h1]
    simp only [Rel.den, Den.window, Rel.ownLost]
    rw [EDen.lost_nil fun d hd => ?_]
    · cases (q.den w db (ch.kid 0) (s.at 0) o.full).ready (exprsOf w.env o.full part ++
        exprsOf w.env o.full (order.map (·.1)) ++ exprsOf w.env o.full args)
      · simp [Den.settle]
      · simp [h1, Den.settle]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      simp only [Den.windowOf, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, _, _, _, rfl⟩ := hx
      exact WinFn.run_good _ _ _ _ _ _

/-- An operator that is no part of an expression, with its inputs `ok`: it has a result exactly if nothing is listed for it. -/
theorem Rel.here_iff {ch : Choice} {s : Site} {o : Row} {path : List Nat} {q : Rel} (hq : q.isPart = false)
    (h : (q.inputRows w db ch s o.full).isSome = true) :
    q.failsHere w db ch s o.full path = [] ↔ (q.den w db ch s o.full).ok = true := by
  obtain ⟨rows, h⟩ := Option.isSome_iff_exists.1 h
  rw [failsHere_nil h, Rel.here_ok hq h]

theorem inputRows_ok {d : Den} : (Rel.inputRows.ofDen d).isSome = d.ok := by
  unfold Rel.inputRows.ofDen; cases d.ok <;> rfl

/-- Nothing is listed for a query that has a result; and one without an entry has a result, if every part computed beside
its expression has one. -/
def Rel.Told (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (o : Row) (rev : List Nat) : Prop :=
  ((q.den w db ch s o.full).ok = true → q.failures w db ch s o.full rev = []) ∧
    (q.failures w db ch s o.full rev = [] → q.partsDone w db ch s o.full = true → (q.den w db ch s o.full).ok = true)

theorem told_one {below here : List Cause} {d r : Den} {pd : Bool} (h : (d.ok = true → below = []) ∧ (below = [] → pd = true → d.ok = true))
    (h2 : d.ok = true → (here = [] ↔ r.ok = true)) (h3 : r.ok = true → d.ok = true) :
    (r.ok = true → below ++ here = []) ∧ (below ++ here = [] → pd = true → r.ok = true) := by
  simp only [List.append_eq_nil_iff]
  exact ⟨fun hr => ⟨h.1 (h3 hr), (h2 (h3 hr)).2 hr⟩, fun hn hp => (h2 (h.2 hn.1 hp)).1 hn.2⟩

theorem told_two {x y here : List Cause} {d d' r : Den} {pd pd' : Bool} (h : (d.ok = true → x = []) ∧ (x = [] → pd = true → d.ok = true))
    (h' : (d'.ok = true → y = []) ∧ (y = [] → pd' = true → d'.ok = true))
    (h2 : d.ok = true → d'.ok = true → (here = [] ↔ r.ok = true)) (h3 : r.ok = true → d.ok = true ∧ d'.ok = true) :
    (r.ok = true → x ++ y ++ here = []) ∧ (x ++ y ++ here = [] → (pd && pd') = true → r.ok = true) := by
  simp only [List.append_eq_nil_iff, Bool.and_eq_true]
  exact ⟨fun hr => ⟨⟨h.1 (h3 hr).1, h'.1 (h3 hr).2⟩, (h2 (h3 hr).1 (h3 hr).2).2 hr⟩,
    fun hn hp => (h2 (h.2 hn.1.1 hp.1) (h'.2 hn.1.2 hp.2)).1 hn.2⟩

theorem two_some {d d' : Den} {f : List Row → List Row → List Row} (h : d.ok = true) (h' : d'.ok = true) :
    ((Rel.inputRows.ofDen d).bind fun xs => (Rel.inputRows.ofDen d').map (f xs)).isSome = true := by
  simp [Rel.inputRows.ofDen, h, h']

theorem append_ok {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {d : Den}
    (h : (Den.append one more part place d).ok = true) : d.ok = true := by
  simp only [Den.append, Den.settle_ok, Bool.and_eq_true] at h; exact h.2

theorem before_ok {q : Rel} {ch : Choice} {s : Site} {out : Cells} (h : (q.den w db ch s out).ok = true) :
    q.beforePart w db ch s out = true := by
  unfold Rel.beforePart
  split
  · split
    · simp only [Rel.den, Den.project, Den.settle_ok, Bool.and_eq_true] at h; exact h.2
    · exact h
  · exact h

theorem Rel.told : ∀ (q : Rel) (ch : Choice) (s : Site) (o : Row) (rev : List Nat), q.Told w db ch s o rev
  | .scan n, ch, s, o, rev => by
    have := Rel.here_iff (w := w) (db := db) (ch := ch) (s := s) (o := o) (path := rev.reverse) (q := .scan n) rfl rfl
    exact ⟨this.2, fun h _ => this.1 h⟩
  | .values .., _, _, _, _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | .filter p q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.filter, Den.settle_ok, Bool.and_eq_true] at h; exact h.2
  | .project es q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.project, Den.settle_ok, Bool.and_eq_true] at h; exact h.2
  | .agg keys aggs q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.agg, Den.settle_ok, Bool.and_eq_true] at h; exact h.1.2
  | .window part order f args q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.window, Den.settle_ok, Bool.and_eq_true] at h; exact h.1.2
  | .unnest e outer q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.unnest, Den.settle_ok, Bool.and_eq_true] at h; exact h.2
  | .limit order n q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.limit, Den.settle_ok, Bool.and_eq_true] at h; exact h.2
  | .rowwise f consts is n q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.rowwise, Bool.and_eq_true] at h; exact h.1
  | .table f consts q, ch, s, o, rev => told_one (Rel.told q _ _ o _) (fun h => Rel.here_iff rfl (inputRows_ok.trans h))
      fun h => by simp only [Rel.den, Den.table, Bool.and_eq_true] at h; exact h.1
  | .join k wl wr on l r, ch, s, o, rev => told_two (Rel.told l _ _ o _) (Rel.told r _ _ o _) (fun h h' => Rel.here_iff rfl (two_some h h'))
      fun h => by simp only [Rel.den, Den.join, Bool.and_eq_true] at h; exact h.1
  | .union l r, ch, s, o, rev => by
    have h1 := Rel.told l (ch.kid 0) (s.at 0) o (0 :: rev)
    have h2 := Rel.told r (ch.kid 1) (s.at 1) o (1 :: rev)
    have hd : ((Rel.union l r).den w db ch s o.full).ok = true ↔
        (l.den w db (ch.kid 0) (s.at 0) o.full).ok = true ∧ (r.den w db (ch.kid 1) (s.at 1) o.full).ok = true := by
      simp [Rel.den, Den.union]
    refine ⟨fun h => List.append_eq_nil_iff.2 ⟨h1.1 (hd.1 h).1, h2.1 (hd.1 h).2⟩, fun h hp => ?_⟩
    simp only [Rel.partsDone, Bool.and_eq_true] at hp
    exact hd.2 ⟨h1.2 (List.append_eq_nil_iff.1 h).1 hp.1, h2.2 (List.append_eq_nil_iff.1 h).2 hp.2⟩
  | .distinct q, ch, s, o, rev => Rel.told q _ _ o _
  | .recur d b st, ch, s, o, rev => by
    have ih := told_one (Rel.told b (ch.kid 0) (s.at 0) o (0 :: rev))
      (fun h => Rel.here_iff (q := .recur d b st) (ch := ch) (path := rev.reverse) rfl (inputRows_ok.trans h))
      fun h => Den.recur_base_ok (by rw [Rel.den] at h; exact h)
    refine ⟨ih.1, fun h hp => ih.2 h ?_⟩
    simp only [Rel.partsDone, Bool.and_eq_true] at hp
    exact hp.1
  | .apply k n sub q, ch, s, o, rev => by
    have ih := Rel.told q (ch.kid 0) (s.at 0) o (0 :: rev)
    refine ⟨fun h => ih.1 (by rw [Rel.den, Den.apply] at h; dsimp only at h; exact append_ok (d := q.den w db (ch.kid 0) (s.at 0) o.full) h), fun h hp => ?_⟩
    simp only [Rel.partsDone, Bool.and_eq_true] at hp
    simpa [before_ok (ih.2 h hp.1)] using hp.2
  | .call f consts args q, ch, s, o, rev => by
    have ih := Rel.told q (ch.kid 0) (s.at 0) o (0 :: rev)
    refine ⟨fun h => ih.1 (by rw [Rel.den, Den.call] at h; dsimp only at h; exact append_ok (d := q.den w db (ch.kid 0) (s.at 0) o.full) h), fun h hp => ?_⟩
    simp only [Rel.partsDone, Bool.and_eq_true] at hp
    simpa [before_ok (ih.2 h hp.1)] using hp.2

/-! ## The place -/

/-- 意味: 問い合わせの全体でのエンジンの選択が `ch` のときの、位置 `path` の演算の選択。 -/
def Choice.along (ch : Choice) (path : List Nat) : Choice := path.foldl Choice.kid ch

/-- 意味: 問い合わせの計算の場所が `s` のときの、その `j` 番目の入力の計算の場所。条件と結合の下では、行の一部しか要らないことを印す。 -/
def Rel.siteKid : Rel → Site → Nat → Site
  | .filter p _, s, _ => s.under p.drops
  | .join k .., s, 0 => s.left k
  | .join k .., s, _ => s.right k
  | .unnest _ o _, s, _ => (s.at 0).under (!o)
  | _, s, j => s.at j

/-- 意味: 問い合わせの計算の場所が `s` のときの、その中の位置 `path` の演算の計算の場所。その位置に演算が無ければ、行き着いたところまでの場所。 -/
def Rel.siteAt : Rel → Site → List Nat → Site
  | _, s, [] => s
  | q, s, j :: path => match q.kids[j]? with
    | some k => k.siteAt (q.siteKid s j) path
    | none => s

/-- **What an entry with an expression is**: as `Rel.Places`, and more: the row is one the operator reads in the written
order, and the expression has no value on it.

意味: `c` が、問い合わせ `q` の中の演算と、その何番目かの式を指すとき、その演算の入力は書かれた順の評価で結果を持ち、`c.row` はその入力の
行の 1 つで、その行の上で式が値を持たない原因の 1 つが、`c.sub` の位置のエラー `c.err` であること。その評価でのエンジンの選択と計算の場所は、`q` のものが `ch` と `s` のときの、その演算のものである。演算があるテーブルの行をそのまま読む
なら、`c.row` はそのテーブルの行である。 -/
def Rel.FailsAt (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (q : Rel) (rev : List Nat) (c : Cause) : Prop :=
  ∀ i, c.expr = some i → ∃ path op e, c.path = rev.reverse ++ path ∧ q.at path = some op ∧ op.exprs[i]? = some e ∧
    (c.sub, c.err) ∈ e.fails w.env out c.row ∧
    (∃ rows, op.inputRows w db (ch.along path) (q.siteAt s path) out = some rows ∧ ∃ r ∈ rows, c.row = r.full) ∧
    ∀ n, op.source = some n → ∃ t, db n = some t ∧ ∃ r ∈ t, c.row = r.full

theorem Rel.FailsAt.kid {ch : Choice} {s : Site} {out : Cells} {q k : Rel} {j : Nat} {rev : List Nat} {c : Cause}
    (h : k.FailsAt w db (ch.kid j) (q.siteKid s j) out (j :: rev) c) (hk : q.kids[j]? = some k) : q.FailsAt w db ch s out rev c := fun i hi => by
  obtain ⟨path, op, e, h1, h2, h3⟩ := h i hi
  exact ⟨j :: path, op, e, by simp [h1], by simp [Rel.at, hk, h2], by simpa only [Rel.siteAt, hk, Choice.along, List.foldl_cons] using h3⟩

theorem source_rows {q : Rel} {ch : Choice} {s : Site} {out : Cells} {rows : List Row} (h : q.inputRows w db ch s out = some rows)
    {n : String} (hn : q.source = some n) {r : Row} (hr : r ∈ rows) : ∃ t, db n = some t ∧ ∃ r' ∈ t, r.full = r'.full := by
  cases q
  case filter | project =>
    obtain ⟨-, rfl⟩ := inputRows_ofDen h
    exact Rel.rowsOf_reach hn (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
  all_goals cases hn

theorem failsHere_at {q : Rel} {ch : Choice} {s : Site} {out : Cells} {rev : List Nat} :
    ∀ c ∈ q.failsHere w db ch s out rev.reverse, q.FailsAt w db ch s out rev c := by
  intro c hc i hi
  unfold Rel.failsHere at hc
  split at hc
  · cases hc
  · rename_i rows hrows
    split at hc
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc; cases hi
    · rcases List.mem_append.1 hc with hc | hc
      rotate_left
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc; cases hi
      simp only [exprFails, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨r, hr, ⟨e, k⟩, he, x, hx, rfl⟩ := hc
      cases hi
      exact ⟨[], q, e, by simp, rfl, List.mem_zipIdx_iff_getElem?.1 he, hx, ⟨rows, hrows, r, hr, rfl⟩,
        fun n hn => source_rows hrows hn hr⟩

theorem Rel.failures_at (out : Cells) (q : Rel) : ∀ (ch : Choice) (s : Site) (rev : List Nat),
    ∀ c ∈ q.failures w db ch s out rev, q.FailsAt w db ch s out rev c := by
  induction q <;> intro ch s rev c hc <;> unfold Rel.failures at hc
  case scan => exact failsHere_at c hc
  case values => cases hc
  case join ih1 ih2 =>
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact (ih1 _ _ _ c hc).kid rfl
    · exact (ih2 _ _ _ c hc).kid rfl
    · exact failsHere_at c hc
  case union ih1 ih2 =>
    rcases List.mem_append.1 hc with hc | hc
    · exact (ih1 _ _ _ c hc).kid rfl
    · exact (ih2 _ _ _ c hc).kid rfl
  case apply ih => exact (ih _ _ _ c hc).kid rfl
  case distinct ih | call ih => exact (ih _ _ _ c hc).kid rfl
  case recur ih _ =>
    rcases List.mem_append.1 hc with hc | hc
    · exact (ih _ _ _ c hc).kid rfl
    · exact failsHere_at c hc
  all_goals
    rename_i ih
    rcases List.mem_append.1 hc with hc | hc
    · exact (ih _ _ _ c hc).kid rfl
    · exact failsHere_at c hc

end

/-! ## A run of the pipeline -/

/-- 意味: 文を書かれたとおりに評価したとき、結果を持たない原因。問い合わせの行を書き込めないとき（配列の要素が NULL のとき）を含む。 -/
def Rel.answerFailures (cols : Delivery) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : List NodeCause :=
  (q.failures w db ch (.top node) [] [] ++
    let d := q.den w db ch (.top node) []
    if d.ok && !(d.deliver cols).ok then [(⟨[], none, [], [], .nullElement⟩ : Cause)] else []).map (⟨node, ·⟩)

namespace Closure

/-- 意味: ノードを書かれたとおりに順に実行して、初めて結果を持たないノードでの、その原因の一覧。 -/
def nodeFailures (E : RunWorld) : Views → Closure → (Nat → Step) → Database → List NodeCause
  | _, [], _, _ => []
  | vs, (n, .view q _) :: rest, st, db => nodeFailures E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    let d := (cols.pick db (vs.plan q)).writtenAnswer cols (E.at n) db (st 0).choice n
    if d.ok then nodeFailures E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
    else (cols.pick db (vs.plan q)).answerFailures cols (E.at n) db (st 0).choice n

/-- **Why a run as written fails.**

意味: 書かれたとおりの実行（`Closure.written`）が失敗する原因になったエラーと、その場所の一覧。実行が成功するなら空。場所は、
書かれたとおりの実行計画（`Closure.writtenPlan`）の中の位置である。`Closure.causes` と違い、早い評価でだけ起こりうるエラーは入らない。

例: `SELECT DIV(10, x) + (9223372036854775807 + y) FROM t WHERE y = 0` を、行 `(0, 0)` と `(3, 1)` について実行するとき、
0 による除算は入り、WHERE が除く行 `(3, 1)` の上の桁あふれは入らない。 -/
def failures (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : List NodeCause :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => q.answerFailures (nodes.deliveryOf target) (E.at target) db (st 0).choice target
    | none => []
  else if hasTable nodes target then nodeFailures E [] nodes st db
  else []

end Closure

theorem Rel.partsDone_of {w : World} {db : Database} : ∀ {q : Rel} (ch : Choice) (s : Site) (out : Cells), q.apart = false →
    q.partsDone w db ch s out = true
  | .scan _, _, _, _, _ | .values .., _, _, _, _ => rfl
  | .filter _ q, _, _, _, h | .project _ q, _, _, _, h | .agg _ _ q, _, _, _, h | .window _ _ _ _ q, _, _, _, h
  | .unnest _ _ q, _, _, _, h | .distinct q, _, _, _, h | .limit _ _ q, _, _, _, h | .rowwise _ _ _ _ q, _, _, _, h
  | .table _ _ q, _, _, _, h => Rel.partsDone_of (q := q) _ _ _ h
  | .join _ _ _ _ l r, _, _, _, h | .union l r, _, _, _, h => by
    simp only [Rel.apart, Bool.or_eq_false_iff] at h
    simp only [Rel.partsDone, Rel.partsDone_of _ _ _ h.1, Rel.partsDone_of _ _ _ h.2, Bool.and_self]
  | .recur _ b st, _, _, _, h => by
    simp only [Rel.apart, Bool.or_eq_false_iff] at h
    simp only [Rel.partsDone, Rel.partsDone_of _ _ _ h.1, h.2, Bool.not_false, Bool.true_or, Bool.and_self]

theorem Rel.answer_told {cols : Delivery} {w : World} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    ((q.writtenAnswer cols w db ch node).ok = true → q.answerFailures cols w db ch node = []) ∧
    (q.answerFailures cols w db ch node = [] → (!q.apart || q.partsDone w db ch (.top node) []) = true →
      (q.writtenAnswer cols w db ch node).ok = true) := by
  obtain ⟨h1, h2⟩ := Rel.told (w := w) (db := db) q ch (.top node) [] []
  simp only [Rel.answerFailures, List.map_eq_nil_iff, List.append_eq_nil_iff, Rel.writtenAnswer]
  constructor
  · intro h
    have hd : (q.den w db ch (.top node) []).ok = true := by simp only [Den.deliver, Bool.and_eq_true] at h; exact h.1
    exact ⟨h1 hd, by simp [h]⟩
  · intro h hp
    have hp' : q.partsDone w db ch (.top node) [] = true := by
      cases ha : q.apart
      · exact Rel.partsDone_of _ _ _ ha
      · simpa [ha] using hp
    have := h.2
    simp only [show (q.den w db ch (.top node) []).ok = true from h2 h.1 hp', Bool.true_and] at this
    simpa using this

namespace Closure

theorem nodeFailures_told {E : RunWorld} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    ((writtenNodes E vs nodes st db).ok = true → nodeFailures E vs nodes st db = []) ∧
      (nodeFailures E vs nodes st db = [] → partsDoneNodes E vs nodes st db = true → (writtenNodes E vs nodes st db).ok = true)
  | [], _, _, _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | (n, .view q _) :: rest, vs, st, db => nodeFailures_told rest _ _ _
  | (n, .result q cols) :: rest, vs, st, db => by
    unfold writtenNodes nodeFailures partsDoneNodes
    have h := Rel.answer_told (cols := cols) (w := E.at n) (db := db) (ch := (st 0).choice) (node := n) (q := cols.pick db (vs.plan q))
    cases hd : ((cols.pick db (vs.plan q)).writtenAnswer cols (E.at n) db (st 0).choice n).ok with
    | true =>
      have ih := nodeFailures_told (E := E) rest vs (fun i => st (i + 1))
        (db.set n ((st 0).stored.run ((cols.pick db (vs.plan q)).writtenAnswer cols (E.at n) db (st 0).choice n).rows))
      simp only [hd, ↓reduceIte, Bool.and_eq_true]
      exact ⟨ih.1, fun h1 h2 => ih.2 h1 h2.2⟩
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.and_true, false_implies, true_and] at h ⊢
      exact fun h1 h2 => h h1 h2

theorem writtenNodes_target {E : RunWorld} {target : String} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    (writtenNodes E vs nodes st db).ok = true → hasTable nodes target = true ∨ (db target).isSome = true →
      ((writtenNodes E vs nodes st db).db target).isSome = true
  | [], _, _, _, _, h => h.elim (fun h => nomatch h) id
  | (n, .view q _) :: rest, vs, st, db, hk, h => writtenNodes_target rest _ _ _ hk (by simpa [hasTable, Node.isView] using h)
  | (n, .result q cols) :: rest, vs, st, db, hk, h => by
    unfold writtenNodes at hk ⊢
    simp only at hk ⊢
    split at hk
    · rename_i hd
      simp only [hd, ↓reduceIte]
      refine writtenNodes_target rest _ _ _ hk ?_
      by_cases hn : n = target
      · exact .inr (by simp [Database.set, hn])
      · rcases h with h | h
        · exact .inl (by simpa [hasTable, hn] using h)
        · exact .inr (by simpa [Database.set, Ne.symm hn] using h)
    · cases hk

/-- 題名: 書かれたとおりの実行の失敗の原因が挙がるのは、その実行が失敗するときだけであり、式とは別に計算する部分がどれも値を持つなら、失敗には必ず原因が挙がる

**The list tells the failure of the run as written**: it is empty for a run that has a result; and a run without a
result has an entry, unless a subquery or an external call inside an expression failed (`partsDone`).

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が 0 の行が 1 つ -/
theorem failures_told (E : RunWorld) {nodes : Closure} {target : String} (ht : HasTarget nodes target) (st : Nat → Step) (db : Database) :
    ((written E nodes target st db).ok = true → failures E nodes target st db = []) ∧
      (failures E nodes target st db = [] → partsDone E nodes target st db = true → (written E nodes target st db).ok = true) := by
  unfold HasTarget at ht
  unfold written failures partsDone
  split at ht
  · rename_i h1
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ht
    simpa only [h1, ↓reduceIte, hq] using Rel.answer_told
  · rename_i h1
    simp only [h1, ht, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h2, h3⟩ := nodeFailures_told (E := E) nodes [] st db
    constructor
    · intro h
      refine h2 ?_
      split at h
      · exact h
      · cases h
    · intro h hp
      have hk := h3 h hp
      obtain ⟨t, h4⟩ := Option.isSome_iff_exists.1 (writtenNodes_target nodes [] st db hk (.inl ht))
      simp only [h4, hk]

section
variable {E : RunWorld}

theorem answerFailures_at {cols : Delivery} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    ∀ c ∈ q.answerFailures cols (E.at node) db ch node, c.node = node ∧ q.FailsAt (E.at node) db ch (.top node) [] [] c.at_ := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact Rel.failures_at _ _ _ _ _ x hx
  · simp only at hx
    split at hx
    · cases List.mem_singleton.1 hx; exact fun i hi => nomatch hi
    · cases hx

/-- A statement that is not run computes no expression, so none is named. -/
theorem pickFailures_at {cols : Delivery} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    ∀ c ∈ (cols.pick db q).answerFailures cols (E.at node) db ch node, c.node = node ∧ q.FailsAt (E.at node) db ch (.top node) [] [] c.at_ :=
  Delivery.picked (P := fun p => ∀ c ∈ p.answerFailures cols (E.at node) db ch node, c.node = node ∧ q.FailsAt (E.at node) db ch (.top node) [] [] c.at_)
    answerFailures_at fun g _ c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      refine ⟨rfl, fun i hi => ?_⟩
      have : x.expr = none := by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨f, _ | b⟩ := g
          · cases hx
          · simp only [Gate.idle, Rel.failures, Rel.failsHere, Rel.inputRows, exprFails, List.flatMap_nil, List.mem_map] at hx
            obtain ⟨e, -, rfl⟩ := hx; rfl
        · simp only at hx
          split at hx
          · cases List.mem_singleton.1 hx; rfl
          · cases hx
      exact nomatch this.symm.trans hi

/-- 意味: パイプラインの 1 回の実行で、ノード `node` の問い合わせに使うエンジンの選択の番号。ノードの並びの中の位置（0 から数える）。ノードがどれも論理ビューなら、
問い合わせは対象のもの 1 つだけなので、0。 -/
def turn (nodes : Closure) (node : String) : Nat := if nodes.all (·.2.isView) then 0 else (nodes.takeWhile (·.1 ≠ node)).length

/-- 意味: 入力が `db` の、書かれたとおりの実行で、ノード `node` より前のノードがどれも成功し、その後のテーブルの状態が `db'` であること。 -/
def Reached (E : RunWorld) (nodes : Closure) (st : Nat → Step) (db : Database) (node : String) (db' : Database) : Prop :=
  ∃ errs, writtenNodes E [] (nodes.takeWhile (·.1 ≠ node)) st db = ⟨db', true, errs⟩

theorem nodeFailures_at : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), (nodes.map (·.1)).Nodup →
    ∀ c ∈ nodeFailures E vs nodes st db, c.node ∈ nodes.map (·.1) ∧ ∃ p db' errs, writtenPlan.go c.node vs nodes = some p ∧
      p.FailsAt (E.at c.node) db' (st (nodes.takeWhile (·.1 ≠ c.node)).length).choice (.top c.node) [] [] c.at_ ∧ writtenNodes E vs (nodes.takeWhile (·.1 ≠ c.node)) st db = ⟨db', true, errs⟩ ∧ ∀ n, n ∉ nodes.map (·.1) → db' n = db n
  | [], _, _, _, _, c, hc => nomatch hc
  | (n, .view q cols) :: rest, vs, st, db, hd, c, hc => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    obtain ⟨hm, p, db', errs, h1, h2, h0, h3⟩ := nodeFailures_at rest _ _ _ hd c hc
    have hne : n ≠ c.node := fun e => hn (e ▸ hm)
    exact ⟨List.mem_cons_of_mem _ hm, p, db', errs, by unfold writtenPlan.go; rw [ite_eq_right hne]; exact h1, by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; exact h2,
      by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; unfold writtenNodes; exact h0,
      fun m hm => h3 m fun h => hm (List.mem_cons_of_mem _ h)⟩
  | (n, .result q cols) :: rest, vs, st, db, hd, c, hc => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    unfold nodeFailures at hc
    simp only at hc
    split at hc
    · rename_i hok
      obtain ⟨hm, p, db', errs, h1, h2, h0, h3⟩ := nodeFailures_at rest _ _ _ hd c hc
      have hne : n ≠ c.node := fun e => hn (e ▸ hm)
      refine ⟨List.mem_cons_of_mem _ hm, p, db', _, by unfold writtenPlan.go; rw [ite_eq_right hne]; exact h1, by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; exact h2,
        by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; unfold writtenNodes; simp only [hok, ↓reduceIte, h0]; rfl, fun m hm => ?_⟩
      rw [h3 m fun h => hm (List.mem_cons_of_mem _ h)]
      have : m ≠ n := fun e => hm (e ▸ List.mem_cons_self)
      simp [Database.set, this]
    · obtain ⟨e, h⟩ := pickFailures_at c hc
      exact ⟨by simp [e], _, db, [], by unfold writtenPlan.go; rw [ite_eq_left e.symm], by rw [List.takeWhile_cons_of_neg (by simp [e]), e]; exact h, by rw [List.takeWhile_cons_of_neg (by simp [e])]; rfl, fun _ _ => rfl⟩

/-- Views leave the tables as they are. -/
theorem writtenNodes_views : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), nodes.all (·.2.isView) = true → writtenNodes E vs nodes st db = ⟨db, true, []⟩
  | [], _, _, _, _ => rfl
  | (_, .view _ _) :: rest, _, _, _, h => writtenNodes_views rest _ _ _ (by simpa [Node.isView] using h)
  | (_, .result _ _) :: _, _, _, _, h => by simp [Node.isView] at h

/-- 意味: 行 `c` の上で式 `e` を評価するとき、位置 `sub` の部分式がエラー `err` を起こしうること。 -/
def _root_.Flowtract.GoogleSql.Core.Expr.Raises (env : Env) (out c : Cells) (e : Expr) (sub : List Nat) (err : Err) : Prop :=
  (sub, err) ∈ e.raised env out c

/-- 題名: 書かれたとおりの実行の失敗の原因として挙げた式は、その演算が書かれた順の評価で読む行の上で、値を持たず、挙げたエラーを起こす

**A listed failure is an expression of the query as written that has no value on a row its operator reads in the written
order.** A row that a condition below the operator drops is none of them. Where the operator reads a table as it is, the
row is one of that table; for a table no node writes, one of the input.

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が 0 の行が 1 つ
* `c` — 挙げた場所。例: `mart.valid_orders` の射影の 2 番目の式と、その行
* `db'` — 書かれたとおりの実行で、`c.node` より前のノードがどれも成功して終わったときの、テーブルの状態。例: 入力のまま
* `p` — 条件を書かれた位置に置いた、ノード `c.node` の実行計画
* `rows` — その演算が、その実行で、計画の中のその位置（`Rel.siteAt`）で読む行 -/
theorem failures_place (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database)
    (hd : (nodes.map (·.1)).Nodup) : ∀ c ∈ failures E nodes target st db, c.at_.expr ≠ none →
    ∃ (p op : Rel) (e : Expr) (db' : Database), Reached E nodes st db c.node db' ∧ writtenPlan nodes c.node = some p ∧
      placeIn (some p) c.at_ = some (op, e) ∧
      Expr.Raises (E.env c.node) [] c.at_.row e c.at_.sub c.at_.err ∧ (e.eval (E.env c.node) [] c.at_.row).ok = false ∧
      (∃ rows, op.inputRows (E.at c.node) db' ((st (turn nodes c.node)).choice.along c.at_.path) (p.siteAt (.top c.node) c.at_.path) [] = some rows ∧ ∃ r ∈ rows, c.at_.row = r.full) ∧
      (∀ n, op.source = some n → ∃ t, db' n = some t ∧ ∃ r ∈ t, c.at_.row = r.full) ∧
      ∀ n, n ∉ nodes.map (·.1) → db' n = db n := by
  intro c hc hx
  have key : ∃ p db' errs, writtenPlan nodes c.node = some p ∧ p.FailsAt (E.at c.node) db' (st (turn nodes c.node)).choice (.top c.node) [] [] c.at_ ∧ writtenNodes E [] (nodes.takeWhile (·.1 ≠ c.node)) st db = ⟨db', true, errs⟩ ∧
      ∀ n, n ∉ nodes.map (·.1) → db' n = db n := by
    unfold failures at hc
    split at hc
    · rename_i hall
      split at hc
      · rename_i q hq
        obtain ⟨e, h⟩ := answerFailures_at c hc
        exact ⟨_, db, [], e ▸ plan_views hd rfl hq, by rw [turn, ite_eq_left hall, e]; exact h, writtenNodes_views _ _ _ _ (List.all_eq_true.2 fun x hx => List.all_eq_true.1 hall x ((List.takeWhile_sublist _).subset hx)), fun _ _ => rfl⟩
      · cases hc
    · rename_i hall
      split at hc
      · rw [turn, ite_eq_right hall]
        exact (nodeFailures_at nodes [] st db hd c hc).2
      · cases hc
  obtain ⟨p, db', errs, h1, h2, h0, h3⟩ := key
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨path, op, e, h4, h5, h6, h7, h8, h9⟩ := h2 i hi
  simp only [List.reverse_nil, List.nil_append] at h4
  refine ⟨p, op, e, db', ⟨errs, h0⟩, h1, by simp [placeIn, h4, h5, hi, h6], Expr.fails_raised _ _ _ e h7, ?_, by rw [h4]; exact h8, h9, h3⟩
  obtain ⟨_, _, r, _, hr⟩ := h8
  rw [hr] at h7 ⊢
  exact Bool.eq_false_iff.2 fun hk => List.ne_nil_of_mem h7 ((Expr.fails_nil (E.env c.node) [] r e).2 hk)

end

end Closure

/-! ## The failures of a run are errors of it -/

section
variable {w : World} {db : Database}

theorem failsHere_err {q : Rel} {ch : Choice} {s : Site} {out : Cells} {path : List Nat} {c : Cause}
    (hc : c ∈ q.failsHere w db ch s out path) (hx : c.expr.isSome = true) :
    ∃ rows, q.inputRows w db ch s out = some rows ∧ c.err ∈ errsOn (exprsOf w.env out q.exprs) (rows.map Row.full) := by
  unfold Rel.failsHere at hc
  split at hc
  · cases hc
  · rename_i rows hrows
    refine ⟨rows, hrows, ?_⟩
    split at hc
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc; cases hx
    · rcases List.mem_append.1 hc with hc | hc
      rotate_left
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc; cases hx
      simp only [exprFails, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨r, hr, e, he, x, hf, rfl⟩ := hc
      simp only [errsOn, exprsOf, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨e.1, List.fst_mem_of_mem_zipIdx he, rfl⟩,
        e.1.raised_errs w.env out r.full ▸ List.mem_map_of_mem (e.1.fails_raised w.env out r.full hf)⟩

theorem errsOn_mono {fs : List CellFn} {xs ys : List Cells} (h : xs ⊆ ys) : errsOn fs xs ⊆ errsOn fs ys := fun _ he =>
  let ⟨c, hc, h'⟩ := List.mem_flatMap.1 he
  List.mem_flatMap.2 ⟨c, h hc, h'⟩

theorem rows_reach (d : Den) : d.rows.map Row.full ⊆ d.reach := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

/-- **What fails an expression in the written order is an error of the evaluation.** -/
theorem Rel.failures_err (q : Rel) : ∀ (ch : Choice) (s : Site) (out : Cells) (rev : List Nat),
    ∀ c ∈ q.failures w db ch s out rev, c.expr.isSome = true → c.err ∈ (q.den w db ch s out).errs := by
  induction q <;> intro ch s out rev c hc hx <;> unfold Rel.failures at hc
  case values => cases hc
  case scan =>
    obtain ⟨rows, h, he⟩ := failsHere_err hc hx
    simp [Rel.exprs, exprsOf, errsOn] at he
  case apply ih => have := ih _ _ _ _ c hc hx; simp [Rel.den, Den.apply, Den.append, this]
  case distinct ih | call ih => have := ih _ _ _ _ c hc hx; simp [Rel.den, Den.distinct, Den.call, Den.append, this]
  case union ih1 ih2 =>
    rcases List.mem_append.1 hc with hc | hc
    · have := ih1 _ _ _ _ c hc hx; simp [Rel.den, Den.union, this]
    · have := ih2 _ _ _ _ c hc hx; simp [Rel.den, Den.union, this]
  case join k wl wr on l r ih1 ih2 =>
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · have := ih1 _ _ _ _ c hc hx; simp [Rel.den, Den.join, this]
    · have := ih2 _ _ _ _ c hc hx; simp [Rel.den, Den.join, this]
    · obtain ⟨rows, h, he⟩ := failsHere_err hc hx
      obtain ⟨-, -, rfl⟩ := inputRows_two h
      simp only [Rel.den, Den.join, List.mem_append]
      refine .inr (errsOn_mono (fun y hy => List.mem_append_left _ (List.mem_append_left _ ?_)) he)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      simp only [Den.pairs, List.mem_flatMap, List.mem_map] at hz ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact ⟨_, rows_reach _ (List.mem_map_of_mem ha), _, rows_reach _ (List.mem_map_of_mem hb), by simp [Row.full]⟩
  case recur ih _ =>
    rcases List.mem_append.1 hc with hc | hc
    · rw [Rel.den]; exact Den.recur_errs_base (ih _ _ _ _ c hc hx)
    · obtain ⟨rows, h, he⟩ := failsHere_err hc hx
      simp [Rel.exprs, exprsOf, errsOn] at he
  all_goals
    rename_i ih
    rcases List.mem_append.1 hc with hc | hc
    · have := ih _ _ _ _ c hc hx
      simp [Rel.den, Den.filter, Den.project, Den.agg, Den.window, Den.unnest, Den.limit, Den.rowwise, Den.table, this]
    · obtain ⟨rows, h, he⟩ := failsHere_err hc hx
      obtain ⟨-, rfl⟩ := inputRows_ofDen h
      have he := errsOn_mono (rows_reach _) he
      first
        | (simp [Rel.exprs, exprsOf, errsOn] at he; done)
        | (simp only [Rel.den, Den.filter, Den.project, Den.unnest, Den.limit, Den.settle_errs, List.mem_append]; exact .inr he)
        | (simp only [Rel.den, Den.agg, Den.settle_errs, aggSpec_args, List.mem_append]
           exact .inl (.inl (.inr (by simpa [Rel.exprs, exprsOf] using he))))
        | (simp only [Rel.den, Den.window, Den.settle_errs, List.mem_append]
           exact .inl (.inl (.inr (by simpa [Rel.exprs, exprsOf] using he))))

end

/-- 意味: 文の実行（条件を置き直した計画での評価）で、値を持たない式のエラー。早い評価でだけ起こりうるエラーは含まない。 -/
def Rel.answerFaults (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : List Err :=
  (((q.push []).failures w db ch (.top node) [] []).filter (·.expr.isSome)).map (·.err)

theorem Rel.answerFaults_err {cols : Delivery} {w : World} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    q.answerFaults w db ch node ⊆ (q.answer cols w db ch node).errs := by
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  obtain ⟨hc, hx⟩ := List.mem_filter.1 hc
  exact List.mem_append_left _ (Rel.failures_err _ _ _ _ _ c hc hx)

namespace Closure

/-- 意味: ノードを順に実行して、初めて結果を持たないノードでの、値を持たない式のエラー。 -/
def nodeFaults (E : RunWorld) : Views → Closure → (Nat → Step) → Database → List Err
  | _, [], _, _ => []
  | vs, (n, .view q _) :: rest, st, db => nodeFaults E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    let d := (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n
    if d.ok then nodeFaults E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
    else (cols.pick db (vs.plan q)).answerFaults (E.at n) db (st 0).choice n

/-- Much cheaper to compute than all the errors of the run, which are also those on every row an engine may meet early.

意味: 実行が失敗するときの、値を持たない式のエラーの一覧。実行のエラー（`Run.errs`）の一部である（`faults_err`）。 -/
def faults (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : List Err :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => q.answerFaults (E.at target) db (st 0).choice target
    | none => []
  else if hasTable nodes target then nodeFaults E [] nodes st db
  else []

theorem nodeFaults_err {E : RunWorld} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    nodeFaults E vs nodes st db ⊆ (runNodes E vs nodes st db).errs
  | [], _, _, _ => fun _ h => nomatch h
  | (_, .view ..) :: rest, _, _, _ => nodeFaults_err rest _ _ _
  | (n, .result q cols) :: rest, vs, st, db => by
    unfold nodeFaults runNodes
    simp only
    split
    · exact fun _ h => List.mem_append_right _ (nodeFaults_err rest _ _ _ h)
    · exact Rel.answerFaults_err

/-- 題名: 実行の失敗の原因として計算した、値を持たない式のエラーは、どれも、その実行で起こりうるエラーである

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が 0 の行が 1 つ -/
theorem faults_err (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) :
    faults E nodes target st db ⊆ (run E nodes target st db).errs := by
  unfold faults run
  split
  · split
    · rename_i q hq
      simp only [hq]
      exact Rel.answerFaults_err
    · exact fun _ h => nomatch h
  · split
    · have := nodeFaults_err (E := E) nodes [] st db
      simp only
      split
      · exact this
      · exact fun _ h => subset_noTable _ (this h)
    · exact fun _ h => nomatch h

end Closure

end Flowtract.GoogleSql.Core
