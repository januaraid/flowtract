import Flowtract.GoogleSql.Core.Evaluations
import Flowtract.GoogleSql.Core.Rounds
import Flowtract.GoogleSql.Core.Dropped

/-!
# Flowtract.GoogleSql.Core.Loose — queries that may give other rows when they are computed again

A join gives every row of one side the same evaluation of the other. The documentation lets the engine evaluate a volatile subquery once per row. Where both evaluations
give the same rows, nothing is assumed. `Rel.loose` finds, from the form of the plan, the queries of which this is not known, looking only at the columns that are read of them.

`Rel.steady_seen` — a query that is not loose gives, in every evaluation of one run, the same rows in the columns that are read.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ビューごとの、計算し直すと別の行になりうるかどうかと、外部の相手ごとの、同じ引数に同じ結果を契約が約束しているかどうか。 -/
structure Marks where
  view : String → Bool
  same : Callee → Bool

/-- 意味: 再帰の作業テーブルは、繰り返しの中では、1 つの決まった内容を持つ。 -/
def Marks.working (m : Marks) : Marks := { m with view := fun n => !decide (n = workName) && m.view n }

/-- **An expression whose value may be left out**: it cannot fail, also with no size beyond INT64, and it waits for no column of the row outside.

意味: 値を誰も読まないときに、式を無いものと見てよいこと。どの行の上でも失敗せず、外側の行の列を待つこともない。 -/
def Expr.sure (e : Expr) : Bool := e.static && e.sizes.isEmpty && e.outersAll fun _ => false

/-- 意味: 値を誰も読まないときに、集計の呼び出しを無いものと見てよいこと。引数の式も、集約関数も、失敗しない。 -/
def AggCall.sure (a : AggCall) : Bool := !a.fn.mayFail && a.fn.sizes.isEmpty && a.args.all Expr.sure

/-- **What fails is read.** An expression that can fail decides whether the query succeeds, also where nobody reads its value.

意味: 式の並び `es` から結果の列 `R` を得るために読む列。`R` の列を作る式が読む列と、値が読まれなくても失敗しうる式が読む列。 -/
def readBy (es : List Expr) (R : Columns) : Columns := fun i => es.zipIdx.any fun x => x.1.sees i && (R x.2 || !x.1.sure)

/-- 意味: グループのキーと、結果の列 `R` を作る集計と、値が読まれなくても失敗しうる集計が読む列。 -/
def readInGroups (keys : List Expr) (aggs : List AggCall) (R : Columns) : Columns := fun i =>
  Expr.seesAny i keys || aggs.zipIdx.any fun a => Expr.seesAny i a.1.args && (R (keys.length + a.2) || !a.1.sure)

/-- 意味: 式の並びのうち、失敗しうるものなど、値が読まれなくても無いものと見られない式。 -/
def unsure (es : List Expr) : List Expr := es.filter (!·.sure)

/-- 意味: 式の中のサブクエリの行のうち、値を決めるもの。EXISTS では行が在ることだけ、値を返すサブクエリでは先頭の列である。 -/
def SubKind.reads : SubKind → Columns
  | .exists => fun _ => false
  | .scalar => fun i => decide (i = 0)

/-- **Whether a query may give other rows, in the columns `R`, when it is computed again**: all of which the form of the plan does not show that it does not.

意味: 問い合わせの行が、読まれる列 `R` で見て、計算し直すと別のものになりうること。計算し直しても同じになることが、計画の形から分からないもののすべてである。
順序や同順位で結果の変わりうる集計、FLOAT64 の合計と平均、近似の集計、`WinFn.steady` でないウィンドウ関数、LIMIT、RAND などの新しい値、契約が同じ結果を約束しない外部の処理が作る列を読むものが、そうである。 -/
def Rel.loose (m : Marks) (R : Columns) : Rel → Bool
  | .scan n => m.view n
  | .values .. => false
  | .filter p q => q.loose m fun i => R i || p.sees i
  | .project es q => q.loose m (readBy es R)
  | .join _ wl _ on l r => (l.loose m fun i => R i || on.sees i) || r.loose m fun i => R (wl + i) || on.sees (wl + i)
  | .agg keys aggs q => (aggs.zipIdx.any fun a => R (keys.length + a.2) && !a.1.fn.steady m.same) || q.loose m (readInGroups keys aggs R)
  | .window part order f args q => !f.steady m.same || q.loose m fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))
  | .unnest e _ q => q.loose m fun i => R i || e.sees i
  | .union l r => l.loose m R || r.loose m R
  | .distinct q => q.loose m .all
  | .limit _ _ _ => true
  | .apply k _ sub q => sub.loose m k.reads || q.loose m fun i => R i || sub.looks i
  | .call f _ args q => !m.same f || q.loose m fun i => R i || Expr.seesAny i args
  | .rowwise f _ is _ q => !m.same f || q.loose m fun i => R i || is.contains i
  | .table f _ q => !m.same f || q.loose m .all
  | .recur _ b st => b.loose m .all || st.loose m.working .all

/-- 意味: サブクエリ `q` が、外側の行の列を読まないこと。 -/
def Rel.closed (q : Rel) : Bool := q.outersAll fun _ => false

theorem aggTypes?_mem {D : Decls} {os ts : List SqlType} : ∀ {aggs : List AggCall} {us : List SqlType}, aggTypes? D os ts aggs = some us →
    ∀ a ∈ aggs, ∃ as t, Expr.types? os ts a.args = some as ∧ a.fn.type? D as = some t
  | [], _, _, _, hm => nomatch hm
  | b :: aggs, us, h, a, hm => by
    simp only [aggTypes?] at h
    split at h
    · rename_i hb hr
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
        exact ⟨as, _, h1, h2⟩
      · exact aggTypes?_mem hr a hm
    · cases h

theorem Den.unnest_rows {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {e : Expr} {outer : Bool} {q : Rel}
    (h : ((Rel.unnest e outer q).den w db ch s o.full).errs = []) :
    (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).errs = [] ∧
      ((Rel.unnest e outer q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) o.full).rows.flatMap (Den.unnestRow (e.eval w.env o.full) outer) := by
  have hg := Rel.den_good w db (.unnest e outer q) ch s o h
  simp only [Rel.den, Den.unnest, Den.settle_errs, List.append_eq_nil_iff] at h hg ⊢
  simp only [Den.settle_ok, Bool.and_eq_true] at hg
  exact ⟨h.1, by simp only [Den.settle_rows, hg.1, ↓reduceIte]⟩

theorem Expr.outersList_iff {p : Nat → Bool} : ∀ {es : List Expr}, Expr.outersAllList p es = true ↔ ∀ e ∈ es, e.outersAll p = true
  | [] => by simp [Expr.outersAllList]
  | e :: es => by simp [Expr.outersAllList, Expr.outersList_iff (es := es)]

/-! ## Groups and iterations -/

theorem keptGroups_mem {keys : List CellFn} {rows : List Row} {x : Row × List Row} (hx : x ∈ Den.keptGroups keys rows) :
    x.2 = rows.filter (fun r => decide (rowOf keys r = x.1)) ∧ x.1.length = keys.length := by
  unfold Den.keptGroups at hx
  split at hx
  · rename_i h
    cases List.mem_singleton.1 hx
    cases List.isEmpty_iff.1 h
    exact ⟨(List.filter_eq_self.2 fun r _ => by simp [rowOf]).symm, rfl⟩
  · obtain ⟨⟨r, -, h⟩, e⟩ := Den.mem_groups hx
    exact ⟨e, by rw [← h]; simp [rowOf]⟩

theorem keptGroups_keys {keys keys' : List CellFn} {rows rows' : List Row} (hl : keys.length = keys'.length) (h : (rows.map (rowOf keys)).Perm (rows'.map (rowOf keys'))) :
    ((Den.keptGroups keys rows).map (·.1)).Perm ((Den.keptGroups keys' rows').map (·.1)) := by
  unfold Den.keptGroups
  have e : keys'.isEmpty = keys.isEmpty := by cases keys <;> cases keys' <;> simp_all
  rw [e]
  split
  · exact .refl _
  · unfold Den.groups Den.keysOf
    rw [List.map_map, List.map_map]
    have id_ : ∀ {α : Type} (f : Row → α) (l : List Row), l.map ((fun x : Row × α => x.1) ∘ fun k => (k, f k)) = l := fun f l => by simp [Function.comp_def]
    rw [id_, id_]
    exact @eraseDups_perm _ instBEqOfDecidableEq _ _ _ h

theorem Den.fresh_perm {d : Bool} {seen seen' new new' : List Row} (hs : seen.Perm seen') (h : new.Perm new') : (fresh d seen new).Perm (fresh d seen' new') := by
  unfold fresh
  split
  · refine ((eraseDups_perm h).filter _).trans (.of_eq (List.filter_congr fun r _ => ?_))
    simp only [hs.mem_iff]
  · exact h

/-- Two recursions whose iterations give the same rows for the same rows. `P`: what every row satisfies. -/
theorem Den.rounds_perm {d : Bool} {step step' : Nat → List Row → Den} {P : Row → Prop} (hg : ∀ i t, (step i t).errs = [] → (step i t).ok = true)
    (hg' : ∀ i t, (step' i t).errs = [] → (step' i t).ok = true) (hP : ∀ i t, (∀ r ∈ t, P r) → ∀ r ∈ (step i t).rows, P r)
    (hs : ∀ i t t', (∀ r ∈ t, P r) → t.Perm t' → (step i t).errs = [] → (step' i t').errs = [] → (step i t).rows.Perm (step' i t').rows) :
    ∀ {f i : Nat} {seen seen' new new' : List Row}, seen.Perm seen' → new.Perm new' → (∀ r ∈ new, P r) → (rounds d step f i seen new).errs = [] →
      (rounds d step' f i seen' new').errs = [] → (rounds d step f i seen new).rows.Perm (rounds d step' f i seen' new').rows := by
  intro f
  induction f with
  | zero =>
    intro i seen seen' new new' hs' hn _ h h'
    by_cases e : new = []
    · subst e; rw [List.nil_perm.1 hn, rounds_empty, rounds_empty]; exact hs'
    · rw [rounds_none e] at h; cases h
  | succ f ih =>
    intro i seen seen' new new' hs' hn hp h h'
    by_cases e : new = []
    · subst e; rw [List.nil_perm.1 hn, rounds_empty, rounds_empty]; exact hs'
    · have e' : new' ≠ [] := fun x => e (List.perm_nil.1 (x ▸ hn))
      rw [rounds_some e] at h ⊢
      rw [rounds_some e'] at h' ⊢
      rw [turn_errs] at h h'
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      obtain ⟨h1', h2'⟩ := List.append_eq_nil_iff.1 h'
      have a := (List.append_eq_nil_iff.1 h1).1
      have a' := (List.append_eq_nil_iff.1 h1').1
      rw [ite_eq_left (hg _ _ a)] at h2
      rw [ite_eq_left (hg' _ _ a')] at h2'
      rw [turn_rows, turn_rows, ite_eq_left (hg _ _ a), ite_eq_left (hg' _ _ a')]
      have p := fresh_perm (d := d) hs' (hs i _ _ hp hn a a')
      exact ih (hs'.append p) p (fun r hr => hP i _ hp r (mem_fresh hr)) h2 h2'

theorem Den.recur_perm {d : Bool} {b b' : Den} {step step' : Nat → List Row → Den} {P : Row → Prop} (hb : b.errs = [] → b.ok = true) (hb' : b'.errs = [] → b'.ok = true)
    (hg : ∀ i t, (step i t).errs = [] → (step i t).ok = true)
    (hg' : ∀ i t, (step' i t).errs = [] → (step' i t).ok = true) (hP : ∀ i t, (∀ r ∈ t, P r) → ∀ r ∈ (step i t).rows, P r) (hPb : ∀ r ∈ b.rows, P r)
    (hs : ∀ i t t', (∀ r ∈ t, P r) → t.Perm t' → (step i t).errs = [] → (step' i t').errs = [] → (step i t).rows.Perm (step' i t').rows)
    (hr : b.errs = [] → b'.errs = [] → b.rows.Perm b'.rows) (h : (recur d b step).errs = []) (h' : (recur d b' step').errs = []) :
    (recur d b step).rows.Perm (recur d b' step').rows := by
  unfold recur at h h' ⊢
  rw [turn_errs] at h h'
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h1', h2'⟩ := List.append_eq_nil_iff.1 h'
  have a := (List.append_eq_nil_iff.1 h1).1
  have a' := (List.append_eq_nil_iff.1 h1').1
  rw [ite_eq_left (hb a)] at h2
  rw [ite_eq_left (hb' a')] at h2'
  rw [turn_rows, turn_rows, ite_eq_left (hb a), ite_eq_left (hb' a')]
  have p := fresh_perm (d := d) (.refl []) (hr a a')
  exact rounds_perm hg hg' hP hs p p (fun r hm => hPb r (mem_fresh hm)) h2 h2'

/-! ## Two evaluations -/

theorem subVal_masks {k : SubKind} {d d' : Den} (ho : d.ok = true) (ho' : d'.ok = true) (h : (d.rows.map (mask k.reads)).Perm (d'.rows.map (mask k.reads))) :
    (Den.subVal k d).val = (Den.subVal k d').val := by
  unfold Den.subVal
  simp only [ho, ho', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hl : d.rows.length = d'.rows.length := by simpa using h.length_eq
  cases k with
  | «exists» =>
    have : d.rows.isEmpty = d'.rows.isEmpty := by
      rcases e : d.rows with _ | ⟨a, l⟩ <;> rcases e' : d'.rows with _ | ⟨a', l'⟩ <;> rw [e, e'] at hl <;> first | rfl | (simp at hl)
    simp only [this]
  | scalar =>
    rcases e : d.rows with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases e' : d'.rows with _ | ⟨a', _ | ⟨b', l'⟩⟩ <;> rw [e, e'] at hl h <;> simp at hl <;> try rfl
    simp only [List.map_cons, List.map_nil, List.perm_singleton, List.cons.injEq, and_true] at h
    have := (mask_eq.1 h).2 0 rfl
    cases a <;> cases a' <;> simp_all

private theorem or_l {a b : Bool} (h : a = true) : (a || b) = true := by simp [h]
private theorem or_r {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private theorem seesAny_of {i : Nat} {es : List Expr} (h : Expr.seesAny i es = true) : ∃ e ∈ es, e.sees i = true := Expr.seesAny_iff.1 h

private theorem fst_zipIdx {α β : Type} {m : α → β} {l : List α} : l.zipIdx.map (fun x => m x.1) = l.map m := by
  rw [show (fun x : α × Nat => m x.1) = m ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

/-- **Where nothing is loose, one evaluation and another give the same rows, in the columns that are read.** Both evaluations belong to one run and to one node: the environment and the tables are
the same, the choices of the engine are not.

題名: 計算し直すと別の行になりうると示されない問い合わせは、同じ実行の同じノードの中で何度計算しても、読まれる列では、順序のほかは同じ行になる

意味: エラーなしに計算できた 2 回の評価の行は、エンジンの選択 `ch` と `ch'` が何であっても、列 `R` だけを見れば（`mask`）、並べ替えると一致する。外側の行は、問い合わせの読む列（`p`）が同じなら、
違っていてもよい。外部の相手のうち `same` のものの契約は、同じ引数に同じ結果を約束している（`Decls.SameFor`）。 -/
theorem Rel.steady_seen {w : World} {same : Callee → Bool} : ∀ (q : Rel) {D : Decls} {db db' : Database} {R p : Columns} {os ts : List SqlType}, w.Conforms D.contracts → D.SameFor same →
    D.Given db → D.Given db' → db.BagEq db' → q.loose ⟨fun _ => false, same⟩ R = false → q.type? D os = some ts → q.outersAll p = true →
      ∀ (ch ch' : Choice) (s s' : Site) (o o' : Row), s.node = s'.node → CellsTyped o.full os → CellsTyped o'.full os → (∀ i, p i = true → o.full[i]? = o'.full[i]?) →
        (q.den w db ch s o.full).errs = [] → (q.den w db' ch' s' o'.full).errs = [] →
          ((q.den w db ch s o.full).rows.map (mask R)).Perm ((q.den w db' ch' s' o'.full).rows.map (mask R))
  | .scan n, _, db, db', _, _, _, _, _, _, _, _, hb, _, _, _, ch, ch', s, s', o, o', _, _, _, _, h, h' => by
    have hn := hb n
    simp only [Rel.den] at h h' ⊢
    cases e : db n with
    | none => rw [e] at h; cases h
    | some t =>
      cases e' : db' n with
      | none => rw [e'] at h'; cases h'
      | some t' =>
        rw [e, e'] at hn
        exact ((((ch.here.order 0).perm _).trans hn).trans ((ch'.here.order 0).perm _).symm).map _
  | .values _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => .refl _
  | .filter e q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Rel.filter_rows h
      obtain ⟨h1', h2'⟩ := Rel.filter_rows h'
      rw [h2, h2']
      refine perm_through_filter (Rel.steady_seen q hw hs hd hd' hb hq t hp.2 _ _ _ _ o o' (by simpa using hn) ho ho' hoo h1 h1') (fun r _ r' _ x => ?_) fun r _ r' _ x =>
        mask_mono (fun i => or_l) x
      rw [Expr.eval_mask hoo hp.1 (fun i => or_r) x]
    · cases ht
  | .project es q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Rel.project_rows h
      obtain ⟨h1', h2'⟩ := Rel.project_rows h'
      rw [h2, h2', List.map_map, List.map_map]
      refine perm_through (Rel.steady_seen q hw hs hd hd' hb hq t hp.2 (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1') fun r _ r' _ x => ?_
      refine mask_eq.2 ⟨by simp [rowOf, exprsOf], fun i hi => ?_⟩
      simp only [rowOf, exprsOf, List.map_map, List.getElem?_map]
      cases he : es[i]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Function.comp_apply]
        rw [Expr.eval_mask hoo (Expr.outersList_iff.1 hp.1 e (List.mem_of_getElem? he)) (fun j hj => ?_) x]
        exact List.any_eq_true.2 ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.2 he, by simp [hi, hj]⟩
    · cases ht
  | .distinct q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      exact (eraseDups_perm (perm_of_all (Rel.steady_seen q hw hs hd hd' hb hq t hp (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h h'))).map _
    · cases ht
  | .unnest e outer q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.type?] at ht
    split at ht
    · rename_i t
      obtain ⟨h1, h2⟩ := Den.unnest_rows h
      obtain ⟨h1', h2'⟩ := Den.unnest_rows h'
      rw [h2, h2', List.map_flatMap, List.map_flatMap]
      refine perm_through_flat (Rel.steady_seen q hw hs hd hd' hb hq t hp.2 _ _ _ _ o o' (by simpa using hn) ho ho' hoo h1 h1') fun r _ r' _ x => .of_eq ?_
      have x' : mask R r = mask R r' := mask_mono (fun i => or_l) x
      simp only [Den.unnestRow, Den.leftRows, Expr.eval_mask (env := w.env) hoo hp.1 (fun i => or_r) x]
      split
      · simp only [List.map_cons, List.map_nil, mask_append x' rfl]
      · simp only [List.map_map]; exact List.map_congr_left fun b _ => mask_append x' rfl
    · cases ht
  | .union l r, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      obtain ⟨h1, h2, h3⟩ := Rel.union_rows h
      obtain ⟨h1', h2', h3'⟩ := Rel.union_rows h'
      rw [h3, h3', List.map_append, List.map_append]
      exact (Rel.steady_seen l hw hs hd hd' hb hq.1 el hp.1 (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1').append
        (Rel.steady_seen r hw hs hd hd' hb hq.2 er hp.2 (ch.kid 1) (ch'.kid 1) (s.at 1) (s'.at 1) o o' hn ho ho' hoo h2 h2')
    · cases ht
  | .join k wl wr on l r, D, db, db', R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i el er
      split at ht
      · rename_i hwl
        have hg := Rel.den_good w _ (.join k wl wr on l r) ch s o h
        have hg' := Rel.den_good w _ (.join k wl wr on l r) ch' s' o' h'
        simp only [Rel.den, Den.join, List.append_eq_nil_iff] at h h' hg hg' ⊢
        have pl := Rel.steady_seen l hw hs hd hd' hb hq.1 el hp.1.2 _ _ _ _ o o' (by simpa using hn) ho ho' hoo h.1.1 h'.1.1
        have pr := Rel.steady_seen r hw hs hd hd' hb hq.2 er hp.2 _ _ _ _ o o' (by simpa using hn) ho ho' hoo h.1.2 h'.1.2
        have tl := (Den.typed_iff.1 (l.den_given hw hd el (ch.kid 0) (s.left k) ho)).1
        simp only [Den.settle_rows, hg, hg', ↓reduceIte, List.map_append]
        have cond : ∀ a : Row, a.length = wl → ∀ a' b b', mask (fun i => R i || on.sees i) a = mask (fun i => R i || on.sees i) a' →
            mask (fun i => R (wl + i) || on.sees (wl + i)) b = mask (fun i => R (wl + i) || on.sees (wl + i)) b' →
              mask (fun i => R i || on.sees i) (a ++ b) = mask (fun i => R i || on.sees i) (a' ++ b') := fun a ha a' b b' x y => mask_append x (by rw [ha]; exact y)
        refine .append ?_ ?_
        · rw [List.map_flatMap, List.map_flatMap]
          refine perm_through_flat pl fun a ha a' _ x => ?_
          have la : a.length = wl := (tl a ha).length.trans hwl.1.symm
          have inner := perm_through_filter (f := fun b => mask R (a ++ b)) (f' := fun b => mask R (a' ++ b)) (p := fun b => (on.eval w.env o.full (Row.full (a ++ b))).val.isTrue)
            (p' := fun b => (on.eval w.env o'.full (Row.full (a' ++ b))).val.isTrue) pr
            (fun b _ b' _ y => by rw [Expr.eval_mask hoo hp.1.1 (fun i => or_r) (cond a la a' b b' x y)]) fun b _ b' _ y => mask_mono (fun i => or_l) (cond a la a' b b' x y)
          have he : (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right k) o.full).rows).isEmpty =
              (Den.matched (on.eval w.env o'.full) a' (r.den w db' (ch'.kid 1) (s'.right k) o'.full).rows).isEmpty := by
            have := inner.isEmpty_eq
            simpa only [List.isEmpty_map, Den.matched] using this
          unfold Den.leftRows
          rw [he]
          split
          · refine .of_eq ?_
            simp only [List.map_cons, List.map_nil]
            exact congrArg (fun z => [z]) (mask_append (mask_mono (fun i => or_l) x) rfl)
          · simp only [List.map_map]; exact inner
        · split
          · simp only [List.map_map]
            refine perm_through_filter pr (fun b _ b' _ y => ?_) fun b _ b' _ y => ?_
            · refine perm_through_all pl fun a ha a' _ x => ?_
              have z := Expr.eval_mask (env := w.env) hoo hp.1.1 (fun i => or_r) (cond a ((tl a ha).length.trans hwl.1.symm) a' b b' x y)
              simp only [Row.full, List.map_append] at z
              rw [z]
            · exact mask_append rfl (mask_mono (fun i hi => or_l (by simpa [nulls] using hi)) y)
          · exact .refl _
      · cases ht
    · cases ht
  | .agg keys aggs q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · rename_i ks us hk ha
        obtain ⟨h1, g1, h2⟩ := Rel.agg_rows h
        obtain ⟨h1', g1', h2'⟩ := Rel.agg_rows h'
        have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
        have pq := Rel.steady_seen q hw hs hd hd' hb hq.2 e hp.2 (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1'
        have key : ∀ r r', mask (readInGroups keys aggs R) r = mask (readInGroups keys aggs R) r' → rowOf (exprsOf w.env o.full keys) r = rowOf (exprsOf w.env o'.full keys) r' :=
          fun r r' x => rowOf_mask hoo hp.1.1 (fun i => or_l) x
        rw [h2, h2', List.map_map, List.map_map]
        refine perm_through (m := fun x => x.1.1) (m' := fun x => x.1.1) ?_ fun x hx x' hx' ek => ?_
        · rw [fst_zipIdx (m := fun x : Row × List Row => x.1), fst_zipIdx (m := fun x : Row × List Row => x.1)]
          exact keptGroups_keys (by simp [exprsOf]) (perm_through pq fun r _ r' _ x => key r r' x)
        · obtain ⟨eg, el⟩ := keptGroups_mem (List.fst_mem_of_mem_zipIdx hx)
          obtain ⟨eg', -⟩ := keptGroups_mem (List.fst_mem_of_mem_zipIdx hx')
          have el : x.1.1.length = keys.length := by simpa [exprsOf] using el
          simp only [Function.comp_apply]
          rw [← ek]
          refine mask_append rfl (mask_eq.2 ⟨by simp [Den.AggSpec.kept, aggSpec], fun j hj => ?_⟩)
          rw [el] at hj
          have ge := g1 x hx
          have ge' := g1' x' hx'
          simp only [Den.AggSpec.kept, aggSpec, List.map_map, List.getElem?_map, List.getElem?_zipIdx, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ge ge' ⊢
          cases hj' : aggs[j]? with
          | none => rfl
          | some a =>
            have hm := List.mk_mem_zipIdx_iff_getElem?.2 hj'
            obtain ⟨as, u, has, hu⟩ := aggTypes?_mem ha a (List.mem_of_getElem? hj')
            have hst : a.fn.steady same = true := by
              have := List.any_eq_false.1 hq.1 (a, j) hm
              simpa [hj] using this
            have args : ∀ r r', mask (readInGroups keys aggs R) r = mask (readInGroups keys aggs R) r' → rowOf (exprsOf w.env o.full a.args) r = rowOf (exprsOf w.env o'.full a.args) r' :=
              fun r r' y => rowOf_mask hoo (hp.1.2 a (List.mem_of_getElem? hj')) (fun i hi => or_r (List.any_eq_true.2 ⟨(a, j), hm, by simp [hj, hi]⟩)) y
            have pg : (x.1.2.map (rowOf (exprsOf w.env o.full a.args))).Perm (x'.1.2.map (rowOf (exprsOf w.env o'.full a.args))) := by
              rw [eg, eg']
              exact perm_through_filter pq (fun r _ r' _ y => by rw [key r r' y, ek]) fun r _ r' _ y => args r r' y
            simp only [Option.map_some, Function.comp_apply, Nat.zero_add] at ge ge' ⊢
            refine congrArg some (AggFn.steady_run hw hs hn hst hu (fun r hr => ?_) pg (ge (a, j) hm) (ge' (a, j) hm))
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
            rw [eg] at hy
            exact rowOf_typed ho (tq y (List.mem_filter.1 hy).1) has
      · cases ht
    · cases ht
  | .window part order f args q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · rename_i ks us t hk hu hf
        obtain ⟨as, has, hf⟩ := Option.bind_eq_some_iff.1 hf
        obtain ⟨h1, g1, h2⟩ := Rel.window_rows h
        obtain ⟨h1', g1', h2'⟩ := Rel.window_rows h'
        have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
        have pq := Rel.steady_seen q hw hs hd hd' hb hq.2 e hp.2 (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1'
        have key : ∀ r r', mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) r = mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) r' →
            rowOf (exprsOf w.env o.full part) r = rowOf (exprsOf w.env o'.full part) r' := fun r r' x => rowOf_mask hoo hp.1.1.1 (fun i hi => or_r (or_l hi)) x
        have arg : ∀ r r', mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) r = mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) r' →
            rowOf (exprsOf w.env o.full args) r = rowOf (exprsOf w.env o'.full args) r' := fun r r' x => rowOf_mask hoo hp.1.2 (fun i hi => or_r (or_r (or_l hi))) x
        rw [h2, h2', List.map_map, List.map_map]
        unfold Den.windowOf at g1 g1' ⊢
        rw [List.map_flatMap, List.map_flatMap]
        refine perm_through_flat (m := fun x => x.1.1) (m' := fun x => x.1.1) ?_ fun x hx x' hx' ek => ?_
        · rw [fst_zipIdx (m := fun x : Row × List Row => x.1), fst_zipIdx (m := fun x : Row × List Row => x.1)]
          unfold Den.groups Den.keysOf
          rw [List.map_map, List.map_map]
          have id_ : ∀ {α : Type} (f : Row → α) (l : List Row), l.map ((fun x : Row × α => x.1) ∘ fun k => (k, f k)) = l := fun f l => by simp [Function.comp_def]
          rw [id_, id_]
          exact @eraseDups_perm _ instBEqOfDecidableEq _ _ _ (perm_through pq fun r _ r' _ x => key r r' x)
        · have eg := (Den.mem_groups (List.fst_mem_of_mem_zipIdx hx)).2
          have eg' := (Den.mem_groups (List.fst_mem_of_mem_zipIdx hx')).2
          have k1 := fun y hy => g1 _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩)
          have k1' := fun y hy => g1' _ (List.mem_flatMap.2 ⟨x', hx', List.mem_map.2 ⟨y, hy, rfl⟩⟩)
          simp only at k1 k1'
          generalize hL : Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) (ch.here.order (2 * x.2)) x.1.2 = L at k1 ⊢
          generalize hL' : Den.sorted (rowOf (exprsOf w.env o'.full (order.map (·.1)))) (order.map (·.2)) (ch'.here.order (2 * x'.2)) x'.1.2 = L' at k1' ⊢
          have pL : L.Perm x.1.2 := hL ▸ Den.sorted_perm _ _ _ _
          have pL' : L'.Perm x'.1.2 := hL' ▸ Den.sorted_perm _ _ _ _
          have pg : (L.map (mask fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1))))))).Perm (L'.map (mask fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1))))))) := by
            refine ((pL.map _).trans ?_).trans (pL'.map _).symm
            rw [eg, eg']
            unfold Den.groupOf
            exact perm_through_filter pq (fun r _ r' _ y => by rw [key r r' y, ek]) fun _ _ _ _ y => y
          have pa : (L.map (rowOf (exprsOf w.env o.full args))).Perm (L'.map (rowOf (exprsOf w.env o'.full args))) := perm_through pg fun r _ r' _ y => arg r r' y
          have tL : ∀ r ∈ L, r.Typed ts := fun r hr => tq r (by have := pL.mem_iff.1 hr; rw [eg] at this; exact (List.mem_filter.1 this).1)
          rw [List.map_map, List.map_map]
          refine perm_through (m := fun y => mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) y.1)
            (m' := fun y => mask (fun i => R i || (Expr.seesAny i part || (Expr.seesAny i args || Expr.seesAny i (unsure (order.map (·.1)))))) y.1) ?_ fun y hy y' hy' ey => ?_
          · rw [fst_zipIdx, fst_zipIdx]; exact pg
          · simp only [Function.comp_apply]
            refine mask_append (mask_mono (fun i => or_l) ey) (congrArg (fun v => mask _ [v]) ?_)
            have at1 := List.mem_zipIdx_iff_getElem?.1 hy
            have at2 := List.mem_zipIdx_iff_getElem?.1 hy'
            refine WinFn.steady_run hw hs (by simpa using hn) hq.1 hf (fun r hr => ?_) pa (r := rowOf (exprsOf w.env o.full args) y.1) (by simp [at1]) (by simp [at2, arg _ _ ey]) (k1 y hy) (k1' y' hy')
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
            exact rowOf_typed ho (tL z hz) has
      · cases ht
    · cases ht
  | .limit .., _, _, _, _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hq
  | .apply k n sub q, D, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff] at hq
    simp only [Rel.type?] at ht
    split at ht
    · rename_i ts e
      split at ht
      · have he : ∃ us, sub.type? D ts = some us := by
          split at ht
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases ht
        obtain ⟨us, he⟩ := he
        obtain ⟨h1, g1, h2⟩ := Rel.apply_rows h
        obtain ⟨h1', g1', h2'⟩ := Rel.apply_rows h'
        have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
        have tq' := (Den.typed_iff.1 (q.den_given hw hd' e (ch'.kid 0) (s'.at 0) ho')).1
        have pq := Rel.steady_seen q hw hs hd hd' hb hq.2 e hp (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1'
        rw [h2, h2', List.map_map, List.map_map]
        refine perm_through (m := fun x => mask (fun i => R i || sub.looks i) x.1) (m' := fun x => mask (fun i => R i || sub.looks i) x.1)
          (by rw [fst_zipIdx, fst_zipIdx]; exact pq) fun x hx x' hx' y => ?_
        simp only [Function.comp_apply]
        have tx := tq _ (List.fst_mem_of_mem_zipIdx hx)
        have tx' := tq' _ (List.fst_mem_of_mem_zipIdx hx')
        refine mask_append (mask_mono (fun i => or_l) y) (mask_eq.2 ⟨rfl, fun j _ => ?_⟩)
        cases j with
        | succ j => simp
        | zero =>
          have e1 := g1 x hx
          have e2 := g1' x' hx'
          have e1' := subVal_errs e1
          have e2' := subVal_errs e2
          simp only [List.getElem?_cons_zero, Option.some.injEq]
          refine subVal_masks (sub.den_good w _ _ _ x.1 e1') (sub.den_good w _ _ _ x'.1 e2') ?_
          refine Rel.steady_seen sub (p := fun i => sub.looks i) hw hs hd hd' hb hq.1 he Rel.outers_looks _ _ _ _ x.1 x'.1 (by simpa using hn)
            (cellsTyped_full.2 tx) (cellsTyped_full.2 tx') (fun i hi => ?_) e1' e2'
          simp only [Row.full, List.getElem?_map, (mask_eq.1 y).2 i (or_r hi)]
      · cases ht
    · cases ht
  | .call f consts args q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq
    obtain ⟨c, k, hc, hk⟩ := hs f hq.1
    simp only [Rel.type?, hc] at ht
    split at ht
    · rename_i ts c' e ec
      cases ec
      split at ht
      · rename_i hcs
        split at ht
        · rename_i ps r hform
          split at ht
          · rename_i hps
            obtain ⟨h1, v, g1, h2⟩ := Rel.call_rows h
            obtain ⟨h1', v', g1', h2'⟩ := Rel.call_rows h'
            have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
            have pq := Rel.steady_seen q hw hs hd hd' hb hq.2 e hp.2 (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1'
            rw [h2, h2', List.map_map, List.map_map]
            refine perm_through (m := fun x => mask (fun i => R i || Expr.seesAny i args) x.1) (m' := fun x => mask (fun i => R i || Expr.seesAny i args) x.1)
              (by rw [fst_zipIdx, fst_zipIdx]; exact pq) fun x hx x' hx' y => ?_
            simp only [Function.comp_apply]
            refine mask_append (mask_mono (fun i => or_l) y) (congrArg (fun v => mask _ [v]) ?_)
            have a1 := g1 x hx
            have a2 := g1' x' hx'
            rw [← rowOf_mask hoo hp.1 (fun i => or_r) y] at a2
            have := Decls.SameFor.answers hw hc hk (by rw [hform]; rfl) (by simpa using hn)
              ⟨hcs, fun z hz => by rw [List.mem_singleton.1 hz, hform]; exact rowOf_typed ho (tq _ (List.fst_mem_of_mem_zipIdx hx)) hps, fun _ => rfl⟩ (.refl _) a1 a2
            simpa using List.singleton_perm.1 this
          · cases ht
        · cases ht
      · cases ht
    · cases ht
  | .rowwise f consts is n q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq
    obtain ⟨c, k, hc, hk⟩ := hs f hq.1
    simp only [Rel.type?, hc] at ht
    split at ht
    · rename_i ts c' e ec
      cases ec
      split at ht
      · rename_i hcs
        split at ht
        · rename_i ps r hform
          split at ht
          · rename_i hps
            obtain ⟨h1, g1, h2⟩ := Rel.rowwise_rows h
            obtain ⟨h1', g1', h2'⟩ := Rel.rowwise_rows h'
            have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
            have pq := Rel.steady_seen q hw hs hd hd' hb hq.2 e hp (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1'
            rw [h2, h2', List.map_flatMap, List.map_flatMap]
            refine perm_through_flat (m := fun x => mask (fun i => R i || is.contains i) x.1) (m' := fun x => mask (fun i => R i || is.contains i) x.1)
              (by rw [fst_zipIdx, fst_zipIdx]; exact pq) fun x hx x' hx' y => ?_
            obtain ⟨t, a1⟩ := g1 x hx
            obtain ⟨t', a2⟩ := g1' x' hx'
            have ea : Den.argRow is x.1 = Den.argRow is x'.1 := List.map_congr_left fun i hi => by
              simp only [List.getD_eq_getElem?_getD, (mask_eq.1 y).2 i (or_r (by simpa using hi))]
            rw [← ea] at a2 ⊢
            have := Decls.SameFor.answers hw hc hk (by rw [hform]; rfl) (by simpa using hn)
              ⟨hcs, fun z hz => by rw [List.mem_singleton.1 hz, hform]; exact Den.argRow_typed (tq _ (List.fst_mem_of_mem_zipIdx hx)) hps.1, fun _ => rfl⟩ (.refl _) a1 a2
            rw [a1, a2]
            simp only [Den.outRows, List.map_map]
            exact (this.map _).trans (.of_eq (List.map_congr_left fun b _ => mask_append (mask_mono (fun i => or_l) y) rfl))
          · cases ht
        · cases ht
      · cases ht
    · cases ht
  | .table f consts q, _, _, _, R, p, _, _, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.loose, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq
    obtain ⟨c, k, hc, hk⟩ := hs f hq.1
    simp only [Rel.type?, hc] at ht
    split at ht
    · rename_i ts c' e ec
      cases ec
      split at ht
      · rename_i hcs
        split at ht
        · rename_i i os hform
          split at ht
          · rename_i hi
            subst hi
            obtain ⟨e1, -, e3⟩ := Form.whole_spec hform
            have hord : c.form.ordered = false := by
              cases hf : c.form <;> rw [hf] at hform <;> first | rfl | cases hform
            obtain ⟨h1, a1⟩ := Rel.table_rows h
            obtain ⟨h1', a2⟩ := Rel.table_rows h'
            have tq := (Den.typed_iff.1 (q.den_given hw hd e (ch.kid 0) (s.at 0) ho)).1
            have pq := perm_of_all (Rel.steady_seen q hw hs hd hd' hb hq.2 e hp (ch.kid 0) (ch'.kid 0) (s.at 0) (s'.at 0) o o' hn ho ho' hoo h1 h1')
            exact (Decls.SameFor.answers hw hc hk hord (by simpa using hn)
              ⟨hcs, fun z hz => by rw [e1]; exact tq z (((ch.here.order 0).perm _).mem_iff.1 hz), by simp [e3]⟩ (((ch.here.order 0).perm _).trans (pq.trans ((ch'.here.order 0).perm _).symm)) a1 a2).map _
          · cases ht
        · cases ht
      · cases ht
    · cases ht
  | .recur d b st, D, _, _, R, p, _, ts, hw, hs, hd, hd', hb, hq, ht, hp, ch, ch', s, s', o, o', hn, ho, ho', hoo, h, h' => by
    simp only [Rel.outersAll, Bool.and_eq_true] at hp
    simp only [Rel.loose, Bool.or_eq_false_iff, Marks.working, Bool.and_false] at hq
    obtain ⟨tb, tst, -⟩ := Rel.type?_recur ht
    refine List.Perm.map _ ?_
    simp only [Rel.den] at h h' ⊢
    refine Den.recur_perm (P := fun r => r.Typed ts) (b.den_good w _ _ _ o) (b.den_good w _ _ _ o') (fun i t => st.den_good w _ _ _ o) (fun i t => st.den_good w _ _ _ o')
      (fun i t ht' => (Den.typed_iff.1 (st.den_given (D := D.set workName ts) hw (hd.set ht') tst (ch.kid (i + 1)) ((s.at 1).at i) ho)).1)
      (Den.typed_iff.1 (b.den_given hw hd tb _ _ ho)).1 (fun i t t' ht' hp' e e' => ?_) (fun e e' => ?_) h h'
    · exact perm_of_all (Rel.steady_seen st (D := D.set workName ts) hw hs (hd.set ht') (hd'.set fun r hr => ht' r (hp'.mem_iff.2 hr)) (hb.set_perm _ hp') hq.2 tst hp.2 _ _ _ _ o o'
        (by simpa using hn) ho ho' hoo e e')
    · exact perm_of_all (Rel.steady_seen b hw hs hd hd' hb hq.1 tb hp.1 _ _ _ _ o o' hn ho ho' hoo e e')

/-- 題名: 計算し直すと別の行になりうると示されない問い合わせの、どの行についても、読まれる列の値の同じ行が、もう 1 度の計算の結果にもある -/
theorem Rel.steady_row {D : Decls} {w : World} {db : Database} {same : Callee → Bool} {q : Rel} {R : Columns} {os ts : List SqlType} (hw : w.Conforms D.contracts) (hs : D.SameFor same)
    (hd : D.Given db) (hq : q.loose ⟨fun _ => false, same⟩ R = false) (ht : q.type? D os = some ts) {ch ch' : Choice} {s s' : Site} {o : Row} (hn : s.node = s'.node)
    (ho : CellsTyped o.full os) (h : (q.den w db ch s o.full).errs = []) (h' : (q.den w db ch' s' o.full).errs = []) :
    ∀ r ∈ (q.den w db ch s o.full).rows, ∃ r' ∈ (q.den w db ch' s' o.full).rows, r.length = r'.length ∧ ∀ i, R i = true → r[i]? = r'[i]? := fun r hr => by
  have hb : db.BagEq db := fun n => by cases db n <;> simp
  obtain ⟨r', hr', e⟩ := List.mem_map.1 ((Rel.steady_seen q hw hs hd hd hb hq ht Rel.outers_looks ch ch' s s' o o hn ho ho (fun _ _ => rfl) h h').mem_iff.1 (List.mem_map_of_mem hr))
  exact ⟨r', hr', mask_eq.1 e.symm⟩

end Flowtract.GoogleSql.Core
