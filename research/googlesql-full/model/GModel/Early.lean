import GModel.Laws

/-!
# What an engine may evaluate early, and that the model permits its errors

`Rel.den_sound` says that success is possible where no error is permitted. It does not say
that enough errors are permitted: a model without any error would satisfy it. This file
states the other half against a reference that does not mention `Den.drop` or `Den.lone`.

**The reference** (`Rel.Meets`, `Rel.Fault`): an engine may evaluate an expression as early as
the columns it reads exist. It may move a SELECT expression or a condition below the filters,
joins, windows, aggregations, UNNEST and LIMIT it stands on. The documentation does not
exclude this; it calls the order of the clauses only "typically completed". A row met early
is a list of cells, `none` for a column that does not exist yet (`Rel.Meets`); an expression
on it evaluates the parts that can be evaluated (`Expr.part`).

**The theorem** (`Rel.wide`): if such an early evaluation meets an error, the model permits a
failure. The only premise is that the column numbers written at the joins are right
(`Rel.Widths`). It is a statement about this reference; that BigQuery does nothing beyond it
is a trust boundary. One thing beyond it: an engine that derives `DIV(1, b.k) > 0` from
`a.k = b.k AND DIV(1, a.k) > 0`.

**Not covered**, all open obligations:

* aggregates and windows computed on rows a condition later drops. The model computes them for
  rows a WHERE, HAVING or QUALIFY drops, apart from the kept rows (`Choice.late`,
  `Den.late_any`), but **not for rows a join condition drops**;
* an expression outside a subquery that meets a row the subquery drops: **the model does not
  permit its error**;
* subqueries evaluated for a row that a condition drops: the model permits their errors.

`GModel.Moments` states one reference for all of these; `Cases/Holes.lean` has the two holes.
-/

namespace GModel

abbrev Cells := List (Option Val)

/-- `r` has the values `c` already has, and as many columns. -/
inductive Covers : Cells → Row → Prop
  | nil : Covers [] []
  | cons {c : Option Val} {v : Val} {cs : Cells} {r : Row} :
      (∀ u, c = some u → u = v) → Covers cs r → Covers (c :: cs) (v :: r)

theorem Covers.full : ∀ r : Row, Covers (r.map some) r
  | [] => .nil
  | _ :: r => .cons (fun _ h => (Option.some.inj h).symm) (full r)

theorem Covers.none_of : ∀ {n : Nat} {r : Row}, r.length = n → Covers (List.replicate n none) r
  | 0, [], _ => .nil
  | _ + 1, _ :: _, h => .cons (fun _ h => nomatch h) (none_of (Nat.succ.inj h))

theorem Covers.append {c c' : Cells} {r r' : Row} (h : Covers c r) (h' : Covers c' r') :
    Covers (c ++ c') (r ++ r') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem Covers.get {c : Cells} {r : Row} (h : Covers c r) : ∀ (i : Nat) {v : Val}, c.getD i none = some v →
    r[i]? = some v := by
  induction h with
  | nil => intro i v h; simp at h
  | cons h _ ih =>
    intro i v hv
    cases i with
    | zero => simp at hv; simp [h v hv]
    | succ i => simpa using ih i (by simpa using hv)

/-- AND and OR when an operand cannot be evaluated yet: only the deciding value counts. -/
def EDen.connPart (abs : Bool) (a b : EDen) : EDen :=
  if a.ok && b.ok then .conn abs a b
  else if (a.ok ∧ a.val = .bool abs) ∨ (b.ok ∧ b.val = .bool abs) then ⟨.bool abs, true, a.errs ++ b.errs⟩
  else ⟨.null, false, a.errs ++ b.errs⟩

mutual
/-- An expression on a partial row: what can be evaluated of it. `ok = false` without an
error: it cannot be evaluated yet. A branch of a conditional expression is evaluated only
when the condition has chosen it, as documented. -/
def Expr.part (w : World) (c : Cells) : Expr → EDen
  | .col i =>
    match c.getD i none with
    | some v => .pure v
    | none => ⟨.null, false, []⟩
  | .lit v => .pure v
  | .call f as => .call (f.app w) (Expr.partList w c as)
  | .safe f as => .safeCall (f.app w) (Expr.partList w c as)
  | .and a b => .connPart false (a.part w c) (b.part w c)
  | .or a b => .connPart true (a.part w c) (b.part w c)
  | .ite q a b => .ite (q.part w c) (a.part w c) (b.part w c)
  | .ifNull a b => .ifNull (a.part w c) (b.part w c)
def Expr.partList (w : World) (c : Cells) : List Expr → List EDen
  | [] => []
  | a :: as => a.part w c :: Expr.partList w c as
end

/-- `d'`, on a partial row, has no error and no other value than `d`. -/
def EDen.Le (d' d : EDen) : Prop := d'.errs = [] ∧ (d'.ok = true → d'.val = d.val)

theorem EDen.call_errs {f : List Val → Except Err Val} {as : List EDen} (h : (EDen.call f as).errs = []) :
    ∀ a ∈ as, a.errs = [] := by
  unfold EDen.call EDen.ofRes at h
  have : as.flatMap (·.errs) = [] := by
    split at h
    · split at h
      · exact h
      · simp at h
    · exact h
  exact List.flatMap_eq_nil_iff.1 this

theorem EDen.call_le {f : List Val → Except Err Val} {as' as : List EDen} (hg : ∀ a ∈ as, a.Good)
    (h : (EDen.call f as).errs = []) (hle : ∀ a' ∈ as', a'.errs = [])
    (hv : as'.all (·.ok) = true → as'.map (·.val) = as.map (·.val)) : (EDen.call f as').Le (EDen.call f as) := by
  have he := EDen.call_errs h
  have hok : as.all (·.ok) = true := List.all_eq_true.2 fun a ha => hg a ha (he a ha)
  have he' : as'.flatMap (·.errs) = [] := List.flatMap_eq_nil_iff.2 hle
  have hea : as.flatMap (·.errs) = [] := List.flatMap_eq_nil_iff.2 he
  unfold EDen.call EDen.ofRes at *
  by_cases h' : as'.all (·.ok) = true
  · simp only [h', hok, ↓reduceIte, hv h'] at *
    cases hf : f (as.map (·.val)) with
    | ok v => exact ⟨he', fun _ => rfl⟩
    | error e => simp [hf] at h
  · simp only [h', Bool.false_eq_true, ↓reduceIte]
    exact ⟨he', fun h => nomatch h⟩

theorem EDen.conn_le (abs : Bool) {a' b' a b : EDen} (ha : a.Good) (hb : b.Good)
    (iha : a.errs = [] → a'.Le a) (ihb : b.errs = [] → b'.Le b) (h : (EDen.conn abs a b).errs = []) :
    (EDen.connPart abs a' b').Le (EDen.conn abs a b) := by
  have h0 := h
  simp only [EDen.conn, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 : (a.val.isBoolish && b.val.isBoolish) = true := by
    cases hb : a.val.isBoolish && b.val.isBoolish
    · simp [hb] at h3
    · rfl
  obtain ⟨ea, va⟩ := iha h1
  obtain ⟨eb, vb⟩ := ihb h2
  have oa := ha h1
  have ob := hb h2
  unfold EDen.connPart
  split
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    have := va hok.1
    have := vb hok.2
    have : EDen.conn abs a' b' = EDen.conn abs a b := by
      cases a; cases b; cases a'; cases b'; simp_all
    rw [this]; exact ⟨h0, fun _ => rfl⟩
  · split
    · rename_i hd
      refine ⟨by simp [ea, eb], fun _ => ?_⟩
      have hd : a.val = .bool abs ∨ b.val = .bool abs :=
        hd.imp (fun h => (va h.1).symm.trans h.2) fun h => (vb h.1).symm.trans h.2
      simp [EDen.conn, oa, ob, h3, hd]
    · exact ⟨by simp [ea, eb], fun h => nomatch h⟩

theorem EDen.ite_le {q' a' b' q a b : EDen} (gq : q.Good) (hq : q.errs = [] → q'.Le q)
    (ha : a.errs = [] → a'.Le a) (hb : b.errs = [] → b'.Le b) (he : (EDen.ite q a b).errs = []) :
    (EDen.ite q' a' b').Le (EDen.ite q a b) := by
  unfold EDen.ite EDen.Good EDen.Le at *
  cases ho : q.ok
  · simp only [ho, Bool.not_false, ↓reduceIte] at he; simp [gq he] at ho
  · cases hB : q.val.isBoolish
    · simp [ho, hB] at he
    · cases hT : q.val.isTrue <;> simp only [ho, hB, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.append_eq_nil_iff] at he ⊢
      all_goals
        obtain ⟨e1, v1⟩ := hq he.1
        cases ho' : q'.ok
        · simp [e1]
        · simp only [v1 ho', hB, hT, e1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          first | exact hb he.2 | exact ha he.2

theorem EDen.ifNull_le {a' b' a b : EDen} (ga : a.Good)
    (ha : a.errs = [] → a'.Le a) (hb : b.errs = [] → b'.Le b) (he : (EDen.ifNull a b).errs = []) :
    (EDen.ifNull a' b').Le (EDen.ifNull a b) := by
  unfold EDen.ifNull EDen.Good EDen.Le at *
  cases ho : a.ok
  · simp only [ho, Bool.not_false, ↓reduceIte] at he; simp [ga he] at ho
  · by_cases hn : a.val = .null <;> simp only [ho, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.append_eq_nil_iff] at he ⊢
    · obtain ⟨e1, v1⟩ := ha he.1
      cases ho' : a'.ok
      · simp [e1, ho']
      · simp only [v1 ho', hn, e1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact hb he.2
    · obtain ⟨e1, v1⟩ := ha he
      cases ho' : a'.ok
      · simp [e1, ho']
      · simp [v1 ho', hn, e1]

mutual
/-- **What is evaluated early is evaluated later too**: where an expression has no possible
error on a row, no part of it has one while columns of the row are still missing. -/
theorem Expr.part_le (w : World) {c : Cells} {r : Row} (h : Covers c r) : ∀ e : Expr,
    (e.den w r).errs = [] → (e.part w c).Le (e.den w r)
  | .col i, _ => by
    unfold Expr.part
    split
    · rename_i v hv
      exact ⟨rfl, fun _ => by simp [Expr.den, h.get i hv]⟩
    · exact ⟨rfl, fun h => nomatch h⟩
  | .lit _, _ => ⟨rfl, fun _ => rfl⟩
  | .call f as, he => by
    unfold Expr.part Expr.den at *
    have := Expr.partList_le w h as (EDen.call_errs he)
    exact EDen.call_le (Expr.denList_good w r as) he this.1 this.2
  | .safe f as, he => by
    unfold Expr.part Expr.den EDen.safeCall at *
    have := Expr.partList_le w h as (EDen.call_errs he)
    exact EDen.call_le (Expr.denList_good w r as) he this.1 this.2
  | .and a b, he => by
    unfold Expr.part Expr.den at *
    exact EDen.conn_le _ (a.den_good w r) (b.den_good w r) (a.part_le w h) (b.part_le w h) he
  | .or a b, he => by
    unfold Expr.part Expr.den at *
    exact EDen.conn_le _ (a.den_good w r) (b.den_good w r) (a.part_le w h) (b.part_le w h) he
  | .ite q a b, he => by
    unfold Expr.part Expr.den at *
    exact EDen.ite_le (q.den_good w r) (q.part_le w h) (a.part_le w h) (b.part_le w h) he
  | .ifNull a b, he => by
    unfold Expr.part Expr.den at *
    exact EDen.ifNull_le (a.den_good w r) (a.part_le w h) (b.part_le w h) he
theorem Expr.partList_le (w : World) {c : Cells} {r : Row} (h : Covers c r) : ∀ es : List Expr,
    (∀ a ∈ Expr.denList w r es, a.errs = []) → (∀ a' ∈ Expr.partList w c es, a'.errs = []) ∧
      ((Expr.partList w c es).all (·.ok) = true →
        (Expr.partList w c es).map (·.val) = (Expr.denList w r es).map (·.val))
  | [], _ => ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | e :: es, he => by
    simp only [Expr.denList, List.mem_cons, forall_eq_or_imp] at he
    have h1 := e.part_le w h he.1
    have h2 := Expr.partList_le w h es he.2
    simp only [Expr.partList, Expr.denList, List.mem_cons, forall_eq_or_imp, List.all_cons, Bool.and_eq_true,
      List.map_cons]
    exact ⟨⟨h1.1, h2.1⟩, fun ho => by rw [h1.2 ho.1, h2.2 ho.2]⟩
end

/-! ## The reference -/

/-- The value of an expression as a cell: absent while it cannot be evaluated. -/
def EDen.cell (d : EDen) : Option Val := if d.ok then some d.val else none

/-- **The rows an expression above `q` may be evaluated on**, `none` for the columns that do
not exist yet when it is evaluated. One rule per way to evaluate it early. -/
inductive Rel.Meets (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Cells → Prop
  | result {q p out r} : r ∈ (q.den w ch db p out).rows → Meets w ch db q p out (r.map some)
  /-- Before the filter. -/
  | filter {e q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.filter e q) p out c
  | project {es q p out c} : Meets w ch db q (0 :: p) out c →
      Meets w ch db (.project es q) p out (es.map fun e => (e.part w (out.map some ++ c)).cell)
  /-- Before the condition of the join is applied. -/
  | pair {k wl wr on l r p out a b} : Meets w ch db l (0 :: p) out a → Meets w ch db r (1 :: p) out b →
      Meets w ch db (.join k wl wr on l r) p out (a ++ b)
  /-- Before the join, on a row of one side. -/
  | left {k wl wr on l r p out a} : Meets w ch db l (0 :: p) out a →
      Meets w ch db (.join k wl wr on l r) p out (a ++ List.replicate wr none)
  | right {k wl wr on l r p out b} : Meets w ch db r (1 :: p) out b →
      Meets w ch db (.join k wl wr on l r) p out (List.replicate wl none ++ b)
  /-- Before the aggregation, on a row of its input: the keys exist. -/
  | keys {keys aggs q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.agg keys aggs q) p out
      ((keys.map fun e => (e.part w (out.map some ++ c)).cell) ++ List.replicate aggs.length none)
  /-- Before the window function is computed. -/
  | window {part order f q p out c} : Meets w ch db q (0 :: p) out c →
      Meets w ch db (.window part order f q) p out (c ++ [none])
  | element {e o q p out c x} : Meets w ch db q (0 :: p) out c → (e.part w (out.map some ++ c)).ok = true →
      x ∈ Den.elems (e.part w (out.map some ++ c)).val → Meets w ch db (.unnest e o q) p out (c ++ [some x])
  /-- Before the array is taken apart. -/
  | array {e o q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.unnest e o q) p out (c ++ [none])
  | unionL {l r p out c} : Meets w ch db l (0 :: p) out c → Meets w ch db (.union l r) p out c
  | unionR {l r p out c} : Meets w ch db r (1 :: p) out c → Meets w ch db (.union l r) p out c
  | distinct {q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.distinct q) p out c
  | limit {order n q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.limit order n q) p out c
  /-- Before the subquery is evaluated. -/
  | apply {k need sub q p out c} : Meets w ch db q (0 :: p) out c →
      Meets w ch db (.apply k need sub q) p out (c ++ [none])
  | volatile {q p out c} : Meets w ch db q (0 :: p) out c → Meets w ch db (.volatile q) p out (c ++ [none])

/-- The inputs of an operator with their places. -/
def Rel.inputs : Rel → List (Rel × Nat)
  | .table _ | .values _ => []
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .apply _ _ _ q | .volatile q => [(q, 0)]
  | .join _ _ _ _ l r | .union l r => [(l, 0), (r, 1)]

/-- **An early evaluation meets an error**: at some operator of `q`, for one of its
expressions, on a row it may meet. -/
inductive Rel.Fault (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Prop
  | filter {e q p out c} : Meets w ch db q (0 :: p) out c → (e.part w (out.map some ++ c)).errs ≠ [] →
      Fault w ch db (.filter e q) p out
  | project {es e q p out c} : e ∈ es → Meets w ch db q (0 :: p) out c →
      (e.part w (out.map some ++ c)).errs ≠ [] → Fault w ch db (.project es q) p out
  /-- The condition of a join on a pair, or on a row of one side. -/
  | onPair {k wl wr on l r p out a b} : Meets w ch db l (0 :: p) out a → Meets w ch db r (1 :: p) out b →
      (on.part w (out.map some ++ (a ++ b))).errs ≠ [] → Fault w ch db (.join k wl wr on l r) p out
  | onLeft {k wl wr on l r p out a} : Meets w ch db l (0 :: p) out a →
      (on.part w (out.map some ++ (a ++ List.replicate wr none))).errs ≠ [] → Fault w ch db (.join k wl wr on l r) p out
  | onRight {k wl wr on l r p out b} : Meets w ch db r (1 :: p) out b →
      (on.part w (out.map some ++ (List.replicate wl none ++ b))).errs ≠ [] → Fault w ch db (.join k wl wr on l r) p out
  | agg {keys aggs e q p out c} : e ∈ keys ++ aggs.flatMap Agg.args → Meets w ch db q (0 :: p) out c →
      (e.part w (out.map some ++ c)).errs ≠ [] → Fault w ch db (.agg keys aggs q) p out
  | window {part order f e q p out c} : e ∈ part ++ order.map (·.1) ++ f.args → Meets w ch db q (0 :: p) out c →
      (e.part w (out.map some ++ c)).errs ≠ [] → Fault w ch db (.window part order f q) p out
  | unnest {e o q p out c} : Meets w ch db q (0 :: p) out c → (e.part w (out.map some ++ c)).errs ≠ [] →
      Fault w ch db (.unnest e o q) p out
  | limit {order e n q p out c} : e ∈ order.map (·.1) → Meets w ch db q (0 :: p) out c →
      (e.part w (out.map some ++ c)).errs ≠ [] → Fault w ch db (.limit order n q) p out
  /-- Inside a subquery, for a row of the result of `q`. -/
  | sub {k need sub q p out r i} : (r, i) ∈ (q.den w ch db (0 :: p) out).rows.zipIdx →
      Fault w ch db sub (i :: 1 :: p) (out ++ r) → Fault w ch db (.apply k need sub q) p out
  /-- At an operator below. -/
  | input {q q' i p out} : (q', i) ∈ q.inputs → Fault w ch db q' (i :: p) out → Fault w ch db q p out

/-- The numbers of columns written at every join are those of its inputs, as the conversion
has to set them. -/
def Rel.Widths (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Prop
  | .table _, _, _ | .values _, _, _ => True
  | .join _ wl wr _ l r, p, out =>
    (∀ a ∈ (l.den w ch db (0 :: p) out).reach, a.length = wl) ∧
    (∀ b ∈ (r.den w ch db (1 :: p) out).reach, b.length = wr) ∧
    l.Widths w ch db (0 :: p) out ∧ r.Widths w ch db (1 :: p) out
  | .union l r, p, out => l.Widths w ch db (0 :: p) out ∧ r.Widths w ch db (1 :: p) out
  | .apply _ _ sub q, p, out => q.Widths w ch db (0 :: p) out ∧
    ∀ x ∈ (q.den w ch db (0 :: p) out).rows.zipIdx, sub.Widths w ch db (x.2 :: 1 :: p) (out ++ x.1)
  | .filter _ q, p, out | .project _ q, p, out | .agg _ _ q, p, out | .window _ _ _ q, p, out
  | .unnest _ _ q, p, out | .distinct q, p, out | .limit _ _ q, p, out | .volatile q, p, out =>
    q.Widths w ch db (0 :: p) out

/-! ## Every operator keeps what is below it -/

/-- Some row the model lets an expression above meet has the values of `c`. -/
def Den.Shows (d : Den) (c : Cells) : Prop := ∃ r ∈ d.reach, Covers c r

theorem errsOnAll_map {w : World} {es : List Expr} {out : Row} {rows : List Row}
    (h : errsOnAll (es.map fun e r => e.den w (out ++ r)) rows = []) {r : Row} (hr : r ∈ rows) :
    ∀ e ∈ es, (e.den w (out ++ r)).errs = [] :=
  fun _ he => errsOnAll_nil.1 h _ (List.mem_map_of_mem he) r hr

/-- The cells computed early are covered by the values computed later. -/
theorem Covers.vals {w : World} {out : Row} {c : Cells} {r : Row} (hc : Covers c r) : ∀ {es : List Expr},
    (∀ e ∈ es, (e.den w (out ++ r)).errs = []) →
    Covers (es.map fun e => (e.part w (out.map some ++ c)).cell) (valsOf (es.map fun e r => e.den w (out ++ r)) r)
  | [], _ => .nil
  | e :: es, h => by
    have h1 := e.part_le w ((Covers.full out).append hc) (h e List.mem_cons_self)
    refine .cons (fun u hu => ?_) (Covers.vals hc fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [EDen.cell] at hu
    split at hu
    · rename_i ho; rw [← Option.some.inj hu, h1.2 ho]
    · cases hu

theorem Covers.length {c : Cells} {r : Row} (h : Covers c r) : c.length = r.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem mem_mapOk {fs : List RowFn} {rows : List Row} {r : Row} (hr : r ∈ rows) (h : allOk fs r = true) :
    valsOf fs r ∈ Den.mapOk fs rows :=
  List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, h⟩, rfl⟩

namespace Den

theorem project_reach {fs : List RowFn} {d : Den} {r : Row} (h : r ∈ d.reach) (ho : allOk fs r = true) :
    valsOf fs r ∈ (project fs d).reach := by
  rcases mem_reach.1 h with h | h | h
  · exact mem_reach.2 (.inl (List.mem_map_of_mem h))
  · exact mem_reach.2 (.inr (.inl (mem_mapOk h ho)))
  · exact mem_reach.2 (.inr (.inr (mem_mapOk h ho)))

theorem onRows_pair {wl wr : Nat} {xs ys : List Row} {a b : Cells} (ha : ∃ x ∈ xs, Covers a x)
    (hb : ∃ y ∈ ys, Covers b y) : ∃ x ∈ onRows wl wr xs ys, Covers (a ++ b) x :=
  let ⟨x, hx, cx⟩ := ha; let ⟨y, hy, cy⟩ := hb
  ⟨x ++ y, pairs_onRows hx hy, cx.append cy⟩

theorem onRows_left {wl wr : Nat} {xs ys : List Row} {a : Cells} (ha : ∃ x ∈ xs, Covers a x)
    (hw : ∀ y ∈ ys, y.length = wr) : ∃ x ∈ onRows wl wr xs ys, Covers (a ++ List.replicate wr none) x := by
  obtain ⟨x, hx, cx⟩ := ha
  cases ys with
  | nil => exact ⟨x ++ nulls wr, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hx)),
      cx.append (.none_of (by simp [nulls]))⟩
  | cons y ys => exact ⟨x ++ y, pairs_onRows hx List.mem_cons_self, cx.append (.none_of (hw y List.mem_cons_self))⟩

theorem onRows_right {wl wr : Nat} {xs ys : List Row} {b : Cells} (hb : ∃ y ∈ ys, Covers b y)
    (hw : ∀ x ∈ xs, x.length = wl) : ∃ x ∈ onRows wl wr xs ys, Covers (List.replicate wl none ++ b) x := by
  obtain ⟨y, hy, cy⟩ := hb
  cases xs with
  | nil => exact ⟨nulls wl ++ y, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hy)),
      Covers.append (.none_of (by simp [nulls])) cy⟩
  | cons x xs => exact ⟨x ++ y, pairs_onRows List.mem_cons_self hy, Covers.append (.none_of (hw x List.mem_cons_self)) cy⟩

theorem zipIdx_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) (n : Nat) : ∃ i, (a, i) ∈ l.zipIdx n := by
  rw [← List.zipIdx_map_fst n l] at h
  obtain ⟨⟨_, i⟩, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨i, hx⟩

theorem agg_reach {keys args needs : List RowFn} {aggs : List (Nat → List Row → EDen)}
    {late : List Row → List Row} {d : Den} {r : Row} (h : r ∈ d.reach) (ho : allOk keys r = true) :
    ∃ v : Row, v.length = aggs.length ∧ valsOf keys r ++ v ∈ (agg keys args needs aggs late d).reach := by
  -- a group of the result with this key
  have hkept : (valsOf keys r, if keys.isEmpty then d.rows else groupOf (valsOf keys) d.rows (valsOf keys r)) ∈
      groups keys d.rows → ∃ v : Row, v.length = aggs.length ∧
        valsOf keys r ++ v ∈ (agg keys args needs aggs late d).reach := by
    intro hg
    obtain ⟨i, hi⟩ := zipIdx_mem hg 0
    refine ⟨_, ?_, mem_reach.2 (.inl (List.mem_map_of_mem (List.mem_map_of_mem hi)))⟩
    simp
  cases hk : keys.isEmpty
  · by_cases hin : valsOf keys r ∈ keysOf (valsOf keys) d.rows
    · refine hkept ?_
      simp only [groups, hk, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map_of_mem (f := fun k => (k, groupOf (valsOf keys) d.rows k)) hin
    · refine ⟨nulls aggs.length, by simp [nulls], mem_reach.2 (.inr (.inr ?_))⟩
      have hr : r ∈ d.drop ++ d.lone := by
        rcases mem_reach.1 h with h | h | h
        · exact absurd (by simp only [keysOf, List.mem_eraseDups]; exact List.mem_map_of_mem h) hin
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
      simp only [agg, hk, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_map_of_mem (f := (· ++ nulls aggs.length)) (List.mem_filter.2 ⟨mem_mapOk hr ho, ?_⟩)
      simpa using hin
  · have : keys = [] := List.isEmpty_iff.1 hk
    subst this
    exact hkept (by simp [groups, valsOf])

theorem window_reach {part order : List RowFn} {dirs : List Dir} {args : List RowFn} {need : RowFn}
    {sh late : List Row → List Row} {f : List Row → Nat → EDen} {d : Den} (hs : ∀ l, (sh l).Perm l) {r : Row}
    (h : r ∈ d.reach) : ∃ v, r ++ [v] ∈ (window part order dirs args need sh f late d).reach := by
  rcases mem_reach.1 h with h | h
  · let s := sortBy (fun a b => keysLe dirs (valsOf order a) (valsOf order b))
      (sh (groupOf (valsOf part) d.rows (valsOf part r)))
    have hr : r ∈ s := (sortBy_perm _ _).mem_iff.2 ((hs _).mem_iff.2 (List.mem_filter.2 ⟨h, by simp⟩))
    obtain ⟨i, hi⟩ := zipIdx_mem hr 0
    refine ⟨(f s i).val, mem_reach.2 (.inl ?_)⟩
    refine List.mem_map.2 ⟨(r, f s i), List.mem_flatMap.2 ⟨s, List.mem_map.2 ⟨valsOf part r, ?_, rfl⟩,
      List.mem_map.2 ⟨(r, i), hi, rfl⟩⟩, rfl⟩
    simp only [keysOf, List.mem_eraseDups]; exact List.mem_map_of_mem h
  · exact ⟨.null, mem_reach.2 (.inr (.inr (List.mem_map_of_mem (f := (· ++ [Val.null]))
      (List.mem_append.2 h))))⟩

theorem elem_row {e : RowFn} {outer : Bool} {r : Row} {x : Val} (h : x ∈ elems (e r).val) :
    r ++ [x] ∈ unnestRow e outer r := by
  unfold unnestRow
  split
  · rename_i hn; rw [hn] at h; cases h
  · exact List.mem_map_of_mem h

theorem unnest_elem {e : RowFn} {outer : Bool} {d : Den} {r : Row} {x : Val} (h : r ∈ d.reach)
    (hx : x ∈ elems (e r).val) : r ++ [x] ∈ (unnest e outer d).reach := by
  have hm := elem_row (outer := outer) hx
  rcases mem_reach.1 h with h | h | h
  · exact mem_reach.2 (.inl (List.mem_flatMap.2 ⟨r, h, hm⟩))
  · exact mem_reach.2 (.inr (.inl (List.mem_flatMap.2 ⟨r, h, hm⟩)))
  · exact mem_reach.2 (.inr (.inr (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, h, hm⟩))))

theorem unnest_reach {e : RowFn} {outer : Bool} {d : Den} {r : Row} (h : r ∈ d.reach) :
    ∃ v, r ++ [v] ∈ (unnest e outer d).reach := by
  cases hx : elems (e r).val with
  | nil => exact ⟨.null, mem_reach.2 (.inr (.inr (List.mem_append_right _
      (List.mem_map_of_mem (f := (· ++ [Val.null])) (List.mem_filter.2 ⟨h, by simp [hx]⟩)))))⟩
  | cons x xs => exact ⟨x, unnest_elem h (hx ▸ List.mem_cons_self)⟩

theorem applyWith_reach {one : Nat → Row → EDen} {d : Den} {r : Row} (hg : ∀ i r, (one i r).Good)
    (he : (applyWith one d).errs = []) (h : r ∈ d.reach) : ∃ v, r ++ [v] ∈ (applyWith one d).reach := by
  simp only [applyWith, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at he
  have hz : d.reach.zipIdx = d.rows.zipIdx ++ d.drop.zipIdx d.rows.length ++
      d.lone.zipIdx (d.rows ++ d.drop).length := by
    simp [Den.reach, List.zipIdx_append]
  obtain ⟨i, hi⟩ := zipIdx_mem h 0
  have ho := hg i r (he.2 _ hi)
  rw [hz] at hi
  refine ⟨(one i r).val, ?_⟩
  simp only [List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact mem_reach.2 (.inl (List.mem_map_of_mem (f := fun x : Row × Nat => x.1 ++ [(one x.2 x.1).val]) hi))
  · exact mem_reach.2 (.inr (.inl (List.mem_map_of_mem (f := fun x : Row × Nat => x.1 ++ [(one x.2 x.1).val])
      (List.mem_filter.2 ⟨hi, ho⟩))))
  · exact mem_reach.2 (.inr (.inr (List.mem_map_of_mem (f := fun x : Row × Nat => x.1 ++ [(one x.2 x.1).val])
      (List.mem_filter.2 ⟨hi, ho⟩))))

end Den

theorem Covers.one {c : Cells} {r : Row} (h : Covers c r) (v : Val) : Covers (c ++ [none]) (r ++ [v]) :=
  h.append (.cons (fun _ h => nomatch h) .nil)

/-- **No operator loses a row that an expression above may meet**: where the model permits no
error, every row of the reference is covered by a row of `Den.reach`. -/
theorem Rel.meets_shows {w : World} {ch : Choice} {db : Database} {q : Rel} {p : List Nat} {out : Row} {c : Cells}
    (h : Meets w ch db q p out c) : (q.den w ch db p out).errs = [] → q.Widths w ch db p out →
      (q.den w ch db p out).Shows c := by
  induction h with
  | result h => exact fun _ _ => ⟨_, Den.rows_reach h, .full _⟩
  | filter _ ih =>
    intro he hw
    simp only [Rel.den, Den.filter, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw
    exact ⟨r, Den.mem_filter_reach.2 hr, hc⟩
  | @project es q p out c _ ih =>
    intro he hw
    simp only [Rel.den, Den.project, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw
    exact ⟨_, Den.project_reach hr (allOk_of he.2 (mapFn_good w out (·) es) hr), hc.vals (errsOnAll_map he.2 hr)⟩
  | pair _ _ ia ib =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_pair (ia he.1.1 hw.2.2.1) (ib he.1.2 hw.2.2.2)
    exact ⟨x, Den.mem_reach.2 (.inr (.inr hx)), hc⟩
  | left _ ia =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_left (ia he.1.1 hw.2.2.1) hw.2.1
    exact ⟨x, Den.mem_reach.2 (.inr (.inr hx)), hc⟩
  | right _ ib =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_right (ib he.1.2 hw.2.2.2) hw.1
    exact ⟨x, Den.mem_reach.2 (.inr (.inr hx)), hc⟩
  | @keys keys aggs q p out c _ ih =>
    intro he hw
    simp only [Rel.den, Den.agg, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1.1 hw
    have hk : errsOnAll (keys.map fun e r => e.den w (out ++ r)) (q.den w ch db (0 :: p) out).reach = [] :=
      errsOnAll_nil.2 fun f hf => errsOnAll_nil.1 he.1.2 f (List.mem_append_left _ hf)
    obtain ⟨v, hv, hm⟩ := Den.agg_reach hr (allOk_of hk (mapFn_good w out (·) keys) hr)
    exact ⟨_, hm, (hc.vals (errsOnAll_map hk hr)).append (.none_of (by simpa using hv))⟩
  | window _ ih =>
    intro he hw
    simp only [Rel.den, Den.window, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1.1 hw
    obtain ⟨v, hv⟩ := Den.window_reach (ch.perm _) hr
    exact ⟨_, hv, hc.one v⟩
  | @element e o q p out c x _ ho hx ih =>
    intro he hw
    simp only [Rel.den, Den.unnest, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw
    have := (e.part_le w ((Covers.full out).append hc) (errsOn_nil.1 he.2 r hr)).2 ho
    rw [this] at hx
    exact ⟨r ++ [x], Den.unnest_elem hr hx, hc.append (.full [x])⟩
  | array _ ih =>
    intro he hw
    simp only [Rel.den, Den.unnest, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw
    obtain ⟨v, hv⟩ := Den.unnest_reach hr
    exact ⟨_, hv, hc.one v⟩
  | unionL _ ih =>
    intro he hw
    simp only [Rel.den, Den.union, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw.1
    refine ⟨r, ?_, hc⟩
    simp only [Rel.den, Den.union, Den.mem_reach, List.mem_append] at hr ⊢
    exact hr.imp .inl (Or.imp .inl .inl)
  | unionR _ ih =>
    intro he hw
    simp only [Rel.den, Den.union, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.2 hw.2
    refine ⟨r, ?_, hc⟩
    simp only [Rel.den, Den.union, Den.mem_reach, List.mem_append] at hr ⊢
    exact hr.imp .inr (Or.imp .inr .inr)
  | distinct _ ih =>
    intro he hw
    obtain ⟨r, hr, hc⟩ := ih he hw
    refine ⟨r, ?_, hc⟩
    simp only [Rel.den, Den.distinct, Den.mem_reach, List.mem_eraseDups] at hr ⊢
    exact hr
  | limit _ ih =>
    intro he hw
    simp only [Rel.den, Den.limit, List.append_eq_nil_iff] at he
    obtain ⟨r, hr, hc⟩ := ih he.1 hw
    refine ⟨r, ?_, hc⟩
    simp only [Rel.den, Den.limit, Den.mem_reach, List.mem_append] at hr ⊢
    rcases hr with h | h | h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  | @apply k need sub q p out c _ ih =>
    intro he hw
    unfold Rel.den Den.apply at he
    obtain ⟨r, hr, hc⟩ := ih (by simp only [Den.applyWith, List.append_eq_nil_iff] at he; exact he.1) hw.1
    obtain ⟨v, hv⟩ := Den.applyWith_reach
      (fun i r => Den.ifNeeded_good (Den.subVal_good (sub.den_sound w ch db _ _))) he hr
    exact ⟨_, by unfold Rel.den Den.apply; exact hv, hc.one v⟩
  | volatile _ ih =>
    intro he hw
    unfold Rel.den Den.volatile at he
    obtain ⟨r, hr, hc⟩ := ih (by simp only [Den.applyWith, List.append_eq_nil_iff] at he; exact he.1) hw
    obtain ⟨v, hv⟩ := Den.applyWith_reach (fun _ _ _ => rfl) he hr
    exact ⟨_, by unfold Rel.den Den.volatile; exact hv, hc.one v⟩

/-- An operator's possible errors contain those of its inputs. -/
theorem Rel.input_errs {w : World} {ch : Choice} {db : Database} {p : List Nat} {out : Row} {q q' : Rel} {i : Nat}
    (h : (q', i) ∈ q.inputs) (he : (q.den w ch db p out).errs = []) (hw : q.Widths w ch db p out) :
    (q'.den w ch db (i :: p) out).errs = [] ∧ q'.Widths w ch db (i :: p) out := by
  cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  case join =>
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.1.1, hw.2.2.1⟩
    · exact ⟨he.1.2, hw.2.2.2⟩
  case union =>
    simp only [Rel.den, Den.union, List.append_eq_nil_iff] at he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.1, hw.1⟩
    · exact ⟨he.2, hw.2⟩
  all_goals obtain ⟨rfl, rfl⟩ := h
  case distinct => exact ⟨he, hw⟩
  case apply => unfold Rel.den Den.apply Den.applyWith at he; exact ⟨(List.append_eq_nil_iff.1 he).1, hw.1⟩
  case volatile => unfold Rel.den Den.volatile Den.applyWith at he; exact ⟨(List.append_eq_nil_iff.1 he).1, hw⟩
  case agg => simp only [Rel.den, Den.agg, List.append_eq_nil_iff] at he; exact ⟨he.1.1, hw⟩
  case window => simp only [Rel.den, Den.window, List.append_eq_nil_iff] at he; exact ⟨he.1.1, hw⟩
  all_goals
    simp only [Rel.den, Den.filter, Den.project, Den.unnest, Den.limit, List.append_eq_nil_iff] at he
    exact ⟨he.1, hw⟩

/-- An expression that has no possible error on the rows the model names has none early. -/
theorem Den.Shows.part {w : World} {out : Row} {d : Den} {c : Cells} {e : Expr} (h : d.Shows c)
    (he : ∀ r ∈ d.reach, (e.den w (out ++ r)).errs = []) : (e.part w (out.map some ++ c)).errs = [] :=
  let ⟨r, hr, hc⟩ := h
  (e.part_le w ((Covers.full out).append hc) (he r hr)).1

theorem condErrs_errs {f : RowFn} {rows : List Row} (h : condErrs f rows = []) {r : Row} (hr : r ∈ rows) :
    (f r).errs = [] := (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h r hr)).1

/-- **The errors the model permits are wide enough.** Where the model permits no error, no
expression meets one, however early it is evaluated. -/
theorem Rel.wide_at {w : World} {ch : Choice} {db : Database} {q : Rel} {p : List Nat} {out : Row}
    (hf : Fault w ch db q p out) : (q.den w ch db p out).errs = [] → ¬ q.Widths w ch db p out := by
  induction hf with
  | filter hm h =>
    intro he hw
    simp only [Rel.den, Den.filter, List.append_eq_nil_iff] at he
    exact h ((meets_shows hm he.1 hw).part fun r hr => condErrs_errs he.2 hr)
  | project hi hm h =>
    intro he hw
    simp only [Rel.den, Den.project, List.append_eq_nil_iff] at he
    exact h ((meets_shows hm he.1 hw).part fun r hr => errsOnAll_map he.2 hr _ hi)
  | @onPair k wl wr on l r p out a b ha hb h =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_pair (meets_shows ha he.1.1 hw.2.2.1) (meets_shows hb he.1.2 hw.2.2.2)
    exact h (on.part_le w ((Covers.full out).append hc) (condErrs_errs he.2 hx)).1
  | @onLeft k wl wr on l r p out a ha h =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_left (meets_shows ha he.1.1 hw.2.2.1) hw.2.1
    exact h (on.part_le w ((Covers.full out).append hc) (condErrs_errs he.2 hx)).1
  | @onRight k wl wr on l r p out b hb h =>
    intro he hw
    simp only [Rel.den, Den.join, List.append_eq_nil_iff] at he
    obtain ⟨x, hx, hc⟩ := Den.onRows_right (meets_shows hb he.1.2 hw.2.2.2) hw.1
    exact h (on.part_le w ((Covers.full out).append hc) (condErrs_errs he.2 hx)).1
  | agg hi hm h =>
    intro he hw
    simp only [Rel.den, Den.agg, List.append_eq_nil_iff, ← List.map_append] at he
    exact h ((meets_shows hm he.1.1 hw).part fun r hr => errsOnAll_map he.1.2 hr _ hi)
  | @window part order f e q p out c hi hm h =>
    intro he hw
    simp only [Rel.den, Den.window, List.append_eq_nil_iff] at he
    have : errsOnAll ((part ++ order.map (·.1) ++ f.args).map fun e r => e.den w (out ++ r))
        (q.den w ch db (0 :: p) out).reach = [] := by
      simpa only [List.map_append, List.map_map, Function.comp_def] using he.1.2
    exact h ((meets_shows hm he.1.1 hw).part fun r hr => errsOnAll_map this hr _ hi)
  | unnest hm h =>
    intro he hw
    simp only [Rel.den, Den.unnest, List.append_eq_nil_iff] at he
    exact h ((meets_shows hm he.1 hw).part fun r hr => errsOn_nil.1 he.2 r hr)
  | @limit order e n q p out c hi hm h =>
    intro he hw
    simp only [Rel.den, Den.limit, List.append_eq_nil_iff] at he
    have : errsOnAll ((order.map (·.1)).map fun e r => e.den w (out ++ r))
        (q.den w ch db (0 :: p) out).reach = [] := by
      simpa only [List.map_map, Function.comp_def] using he.2
    exact h ((meets_shows hm he.1 hw).part fun r hr => errsOnAll_map this hr _ hi)
  | @sub k need sub q p out r i hi _ ih =>
    intro he hw
    unfold Rel.den Den.apply Den.applyWith at he
    have := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 he).2 _ (Den.rows_zipIdx hi)
    refine ih ?_ (hw.2 _ hi)
    have hs : (Den.subVal k (sub.den w ch db (i :: 1 :: p) (out ++ r))).errs = [] := by
      simp only [Den.ifNeeded] at this; split at this <;> exact this
    cases k
    · exact hs
    · unfold Den.subVal at hs
      simp only at hs
      split at hs
      · exact hs
      · exact hs
      · simp at hs
  | input h _ ih => exact fun he hw => let ⟨h1, h2⟩ := input_errs h he hw; ih h1 h2

/-- **Any engine that evaluates expressions early fails only where the model permits it.** -/
theorem Rel.wide {w : World} {ch : Choice} {db : Database} {q : Rel} (hf : Fault w ch db q [] [])
    (hw : q.Widths w ch db [] []) : q.Sem w db .failure :=
  ⟨ch, fun he => wide_at hf he hw⟩

/-! ## The dropped rows that are aggregated -/

/-- **Every part of the dropped rows can be the one an aggregation or a window is computed
for**: some oracle chooses it there and nothing else differs. -/
theorem Den.late_any (ch : Choice) (p : List Nat) {drop s : List Row} (h : s.Sublist drop) :
    ∃ ch' : Choice, ch'.late (2 :: p) drop = s ∧ ch'.order = ch.order ∧ ch'.fresh = ch.fresh ∧
      ∀ p', p' ≠ 2 :: p → ch'.late p' = ch.late p' := by
  classical
  refine ⟨{ ch with
    late := fun p' l => if p' = 2 :: p ∧ l = drop then s else ch.late p' l
    late_sub := fun p' l => ?_ }, by simp, rfl, rfl, fun p' h => by funext l; simp [h]⟩
  split
  · rename_i hc; exact hc.2 ▸ h
  · exact ch.late_sub _ _

end GModel
