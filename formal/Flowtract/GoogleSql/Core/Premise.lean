import Flowtract.GoogleSql.Core.Push

/-!
# Flowtract.GoogleSql.Core.Premise — the premises about the environment

COUNT, ROW_NUMBER and the length functions return an INT64. A number of rows beyond INT64
would be an error, which no table of a real warehouse comes near to; asking every author to
state that is of no use. So Flowtract itself states it, as a premise that is shown.

* `SizeKind` is the **closed list** of these premises: a count, a row number, a length.
  An overflow of SUM or of `+` and a division by zero are no sizes and never a premise.
* `Rel.sizes` — which of them a query needs: read off its operations.
* `Rel.size_errs` — **only the listed kinds can occur**: an error of the kind `k` is possible
  only if an operation that measures `k` occurs. So the list is enough, and a premise is
  generated only for an operation that is there.
* `NoSize` — the premise itself: no run has an error of a size.
-/

namespace Flowtract.GoogleSql.Core

/-- The kinds that occur in a list, each once, in the order of `SizeKind`.

意味: 並び `l` に現れる種類。どれも 1 回だけ、COUNT、ROW_NUMBER、長さの順に並べる。 -/
def SizeKind.among (l : List SizeKind) : List SizeKind := [.count, .rowNumber, .length].filter (l.contains ·)

@[simp] theorem SizeKind.mem_among {l : List SizeKind} {k : SizeKind} : k ∈ SizeKind.among l ↔ k ∈ l := by
  unfold SizeKind.among; cases k <;> simp

theorem SizeKind.among_congr {l m : List SizeKind} (h : ∀ k, k ∈ l ↔ k ∈ m) : SizeKind.among l = SizeKind.among m := by
  unfold SizeKind.among
  exact List.filter_congr fun k _ => by rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h k

mutual
/-- 意味: 式の中で大きさを測る関数の種類の並び。 -/
def Expr.sizes : Expr → List SizeKind
  | .col _ | .outer _ | .lit _ _ => []
  | .call f as | .safe f as => f.measures.toList ++ Expr.sizesAll as
  | .conn _ as => Expr.sizesAll as
  | .ite c a b => c.sizes ++ a.sizes ++ b.sizes
  | .ifNull a b => a.sizes ++ b.sizes
def Expr.sizesAll : List Expr → List SizeKind
  | [] => []
  | e :: es => e.sizes ++ Expr.sizesAll es
end

/-- 意味: 集計関数が測る大きさ。COUNT は行数、ARRAY_AGG は配列の長さ。 -/
def AggFn.sizes : AggFn → List SizeKind
  | .countStar | .count | .countDistinct => [.count]
  | .arrayAgg | .arrayAggBy .. => [.length]
  | .of _ a => a.sizes
  | .lib f => f.entry.sizes
  | _ => []

def WinFn.sizes : WinFn → List SizeKind
  | .rowNumber => [.rowNumber]
  | .whole a | .frame a _ _ _ => a.sizes
  | .pos f _ _ _ => f.sizes
  | _ => []

/-- **The sizes a plan measures**: what the premises about the environment are generated from.

意味: 実行計画の中で、INT64 に収まることを環境の前提とする大きさの種類の並び。COUNT、ROW_NUMBER、長さを返す
関数があるときだけ、その種類が入る。

例: `SELECT customer_id, COUNT(*) … GROUP BY customer_id` では `[count]`。 -/
def Rel.sizes : Rel → List SizeKind
  | .scan _ | .values _ _ => []
  | .filter p q => q.sizes ++ p.sizes
  | .project es q => q.sizes ++ Expr.sizesAll es
  | .join _ _ _ on l r => l.sizes ++ r.sizes ++ on.sizes
  | .agg keys aggs q => q.sizes ++ Expr.sizesAll keys ++ aggs.flatMap fun a => a.fn.sizes ++ Expr.sizesAll a.args
  | .window part order f args q =>
    q.sizes ++ Expr.sizesAll part ++ Expr.sizesAll (order.map (·.1)) ++ Expr.sizesAll args ++ f.sizes
  | .unnest e _ q => q.sizes ++ e.sizes
  | .union l r => l.sizes ++ r.sizes
  | .distinct q => q.sizes
  | .limit order _ q => q.sizes ++ Expr.sizesAll (order.map (·.1))
  | .apply _ _ sub q => q.sizes ++ sub.sizes
  | .call _ _ args q => q.sizes ++ Expr.sizesAll args
  | .rowwise _ _ _ _ q | .table _ _ q => q.sizes
  | .recur _ b st => b.sizes ++ st.sizes

/-- Every error of a size among `errs` is of a kind in `S`. -/
def Sized (S : List SizeKind) (errs : List Err) : Prop := ∀ k, Err.size k ∈ errs → k ∈ S

theorem Sized.nil {S : List SizeKind} : Sized S [] := nofun
theorem Sized.mono {S T : List SizeKind} {errs : List Err} (h : Sized S errs) (hs : ∀ k ∈ S, k ∈ T) : Sized T errs :=
  fun k hk => hs k (h k hk)
theorem Sized.append {S : List SizeKind} {a b : List Err} (ha : Sized S a) (hb : Sized S b) : Sized S (a ++ b) :=
  fun k hk => (List.mem_append.1 hk).elim (ha k) (hb k)
theorem Sized.flatMap {α : Type} {S : List SizeKind} {l : List α} {f : α → List Err} (h : ∀ x ∈ l, Sized S (f x)) :
    Sized S (l.flatMap f) := fun k hk => by
  obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 hk; exact h x hx k hk
theorem Sized.single {S : List SizeKind} {e : Err} (h : ∀ k, e ≠ .size k) : Sized S [e] := fun k hk =>
  absurd (List.mem_singleton.1 hk).symm (h k)

theorem Sized.ofRes {S : List SizeKind} {errs : List Err} {ok : Bool} {r : Except Err Value} (h : Sized S errs)
    (hr : ∀ k, r = .error (.size k) → k ∈ S) : Sized S (EDen.ofRes errs ok r).errs := by
  unfold EDen.ofRes
  split
  · split
    · exact h
    · refine h.append fun k hk => hr k ?_
      rw [List.mem_singleton.1 hk]
  · exact h

mutual
theorem Expr.size_errs (env : Env) (o c : Cells) : ∀ e : Expr, Sized e.sizes (e.eval env o c).errs
  | .col i => by unfold Expr.eval cellAt; split <;> first | exact .nil | exact .single nofun
  | .outer i => by unfold Expr.eval cellAt; split <;> first | exact .nil | exact .single nofun
  | .lit _ _ => .nil
  | .call f as => by
    unfold Expr.eval Expr.sizes
    refine .ofRes ((Expr.sizesAll_errs env o c as).mono fun k hk => List.mem_append_right _ hk) fun k hk => ?_
    rw [Fn.app_size hk]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  | .safe f as => by
    unfold Expr.eval Expr.sizes
    refine .ofRes ((Expr.sizesAll_errs env o c as).mono fun k hk => List.mem_append_right _ hk) fun k hk => ?_
    dsimp only at hk
    split at hk
    · rename_i k' hk'
      cases hk
      rw [Fn.app_size hk']; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
    · cases hk
  | .conn abs as => by
    unfold Expr.eval Expr.sizes
    rw [EDen.conn_errs]
    refine .flatMap fun d hd => .append (fun k hk => Expr.sizesAll_errs env o c as k (List.mem_flatMap.2 ⟨d, hd, hk⟩)) ?_
    split
    · exact .nil
    · exact .single nofun
  | .ite q a b => by
    unfold Expr.eval Expr.sizes
    have h1 := (q.size_errs env o c).mono fun k hk =>
      List.mem_append_left b.sizes (List.mem_append_left a.sizes hk)
    have h2 := (a.size_errs env o c).mono fun k hk =>
      List.mem_append_left b.sizes (List.mem_append_right q.sizes hk)
    have h3 := (b.size_errs env o c).mono fun k hk => List.mem_append_right (q.sizes ++ a.sizes) hk
    unfold EDen.ite
    split
    · exact h1
    · split
      · exact h1.append (.single nofun)
      · split
        · exact h1.append h2
        · exact h1.append h3
  | .ifNull a b => by
    unfold Expr.eval Expr.sizes
    have h1 := (a.size_errs env o c).mono fun k hk => List.mem_append_left b.sizes hk
    have h2 := (b.size_errs env o c).mono fun k hk => List.mem_append_right a.sizes hk
    unfold EDen.ifNull
    split
    · exact h1
    · split
      · exact h1.append h2
      · exact h1
theorem Expr.sizesAll_errs (env : Env) (o c : Cells) : ∀ es : List Expr,
    Sized (Expr.sizesAll es) ((Expr.evalList env o c es).flatMap (·.errs))
  | [] => .nil
  | e :: es => by
    unfold Expr.evalList Expr.sizesAll
    rw [List.flatMap_cons]
    exact ((e.size_errs env o c).mono fun k hk => List.mem_append_left _ hk).append
      ((Expr.sizesAll_errs env o c es).mono fun k hk => List.mem_append_right _ hk)
end

theorem sizesAll_mem {es : List Expr} {e : Expr} (h : e ∈ es) : ∀ k ∈ e.sizes, k ∈ Expr.sizesAll es := by
  induction es with
  | nil => cases h
  | cons x es ih =>
    intro k hk
    unfold Expr.sizesAll
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (ih h k hk)

theorem errsOn_sized {w : World} {out : Cells} {es : List Expr} {cs : List Cells} :
    Sized (Expr.sizesAll es) (errsOn (exprsOf w.env out es) cs) :=
  .flatMap fun c _ => .flatMap fun f hf => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    exact (e.size_errs w.env out c).mono (sizesAll_mem he)

theorem errsOne_sized {w : World} {out : Cells} {e : Expr} {cs : List Cells} :
    Sized e.sizes (errsOn [e.eval w.env out] cs) :=
  .flatMap fun c _ => .flatMap fun f hf => by
    obtain rfl := List.mem_singleton.1 hf; exact e.size_errs w.env out c

theorem sizeDen_sized (k : SizeKind) (n : Nat) : Sized [k] (sizeDen k n).errs := by
  unfold sizeDen; split
  · exact .nil
  · intro k' hk; simpa using hk

theorem sumDen_sized (vs : List Value) : Sized [] (sumDen vs).errs := by
  unfold sumDen; simp only
  split
  · exact .single nofun
  · split
    · exact .nil
    · dsimp only
      split
      · exact .nil
      · exact .single nofun

theorem oneValue_sized {S : List SizeKind} (o : Except Err Table) : Sized S (oneValue o).errs := by
  unfold oneValue; split
  · exact .nil
  · exact .single nofun
  · exact .single nofun

theorem extErrs_sized {S : List SizeKind} (o : Except Err Table) : Sized S (Den.extErrs o) := by
  unfold Den.extErrs; split
  · exact .nil
  · exact .single nofun

theorem AggFn.size_errs (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (a : AggFn) :
    Sized a.sizes (a.run w s ord rows).errs := by
  induction a generalizing ord rows <;> simp only [AggFn.run, AggFn.sizes]
  case of m a ih =>
    split
    · exact .single nofun
    · exact .append (ih _ _) (.flatMap fun _ _ => ih _ _)
  case lib f => exact fun k hk => f.ok.sized _ _ k hk
  case countStar | count | countDistinct => exact sizeDen_sized _ _
  case sum => exact sumDen_sized _
  case min | max | anyValue | stringAgg => exact .nil
  case arrayAgg | arrayAggBy =>
    split
    · exact .nil
    · split
      · exact .nil
      · intro k hk; simpa using hk
  case ext => exact oneValue_sized _

theorem WinFn.size_errs (w : World) (s : Site) (ord : Shuffle Row) (rows : List Row) (i : Nat) (f : WinFn) :
    Sized f.sizes (f.run w s ord rows i).errs := by
  cases f <;> simp only [WinFn.run, WinFn.sizes]
  case rowNumber => exact sizeDen_sized _ _
  case lag | lead => exact .nil
  case sumRows => exact sumDen_sized _
  case whole a => exact a.size_errs w s _ rows
  case frame a args fr dirs => exact a.size_errs w s _ _
  case pos f args fr dirs =>
    intro k hk
    rcases PosFn.run_errs hk with ⟨h, _⟩ | ⟨h, h'⟩ <;> cases h
    exact h'
  case ext =>
    split
    · split
      · exact .nil
      · exact .single nofun
    · exact .single nofun

theorem onCellRows_sized {S : List SizeKind} {args : List CellFn} {run : List Row → EDen} {g : List Cells}
    (h : ∀ rows, Sized S (run rows).errs) : Sized S (Den.onCellRows args run g).errs := by
  unfold Den.onCellRows; split
  · exact h _
  · exact .nil

theorem subVal_sized {S : List SizeKind} {k : SubKind} {d : Den} (h : Sized S d.errs) : Sized S (Den.subVal k d).errs := by
  unfold Den.subVal; split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · exact h
      · exact h.append (.single nofun)

theorem append_sized {S : List SizeKind} {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} (hd : Sized S d.errs) (ho : ∀ i c, Sized S (one i c).errs) :
    Sized S (Den.append one more part place d).errs := by
  simp only [Den.append, Den.settle_errs]
  exact (hd.append (.flatMap fun _ _ => ho _ _)).append (.flatMap fun _ _ => ho _ _)

/-- The sizes an operator measures itself, without those of its inputs. -/
def Rel.ownSizes : Rel → List SizeKind
  | .filter p _ => p.sizes
  | .project es _ => Expr.sizesAll es
  | .join _ _ _ on _ _ => on.sizes
  | .agg keys aggs _ => Expr.sizesAll keys ++ aggs.flatMap fun a => a.fn.sizes ++ Expr.sizesAll a.args
  | .window part order f args _ => Expr.sizesAll (part ++ order.map (·.1) ++ args) ++ f.sizes
  | .unnest e _ _ => e.sizes
  | .limit order _ _ => Expr.sizesAll (order.map (·.1))
  | .call _ _ args _ => Expr.sizesAll args
  | _ => []

theorem Expr.sizesAll_append (es fs : List Expr) : Expr.sizesAll (es ++ fs) = Expr.sizesAll es ++ Expr.sizesAll fs := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append, Expr.sizesAll, ih, List.append_assoc]

/-- **What an operator evaluates again and again**, and on which tables: the subquery of `apply`, and the step of a recursion with new
rows in its working table.

意味: `sub` は、演算 `q` が何度も評価する問い合わせであり、`db'` はそのときのテーブルの内容であること。副問い合わせでは元のまま、
再帰の繰り返しでは、作業テーブルにその回の行が入ったもの。 -/
inductive Rel.Inner (db : Database) : Rel → Rel → Database → Prop
  | apply {k m sub q} : Inner db (.apply k m sub q) sub db
  | recur {d b st} {t : Table} : Inner db (.recur d b st) st (db.set workName t)

/-- **One operator**: it adds errors of the sizes it measures itself, and no others. -/
theorem Rel.size_step {w : World} {db : Database} {S : List SizeKind} : ∀ (q : Rel) {ch : Choice} {s : Site} {out : Cells},
    (∀ x ∈ q.inputs s, Sized S (x.1.den w db (ch.kid x.2.1) x.2.2 out).errs) →
    (∀ sub db', Rel.Inner db q sub db' → ∀ ch s out, Sized S (sub.den w db' ch s out).errs) →
    (∀ k ∈ q.ownSizes, k ∈ S) → Sized S (q.den w db ch s out).errs
  | .scan n, _, _, _, _, _, _ => by unfold Rel.den; split <;> first | exact .nil | exact .single nofun
  | .values _ _, _, _, _, _, _, _ => .nil
  | .filter p q, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.filter, Den.settle_errs]
    exact (hi _ List.mem_cons_self).append (errsOne_sized.mono ho)
  | .project es q, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.project, Den.settle_errs]
    exact (hi _ List.mem_cons_self).append (errsOn_sized.mono ho)
  | .join k wl wr on l r, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.join]
    exact ((hi _ List.mem_cons_self).append (hi _ (List.mem_cons_of_mem _ List.mem_cons_self))).append (errsOne_sized.mono ho)
  | .agg keys aggs q, ch, s, out, hi, _, ho => by
    have hrun : ∀ a ∈ aggSpec w aggs ch s out, ∀ i rows, Sized S (a.2 i rows).errs := by
      intro a ha i rows
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact (AggFn.size_errs _ _ _ _ _).mono fun k hk => ho k (List.mem_append_right _
        (List.mem_flatMap.2 ⟨x.1, List.fst_mem_of_mem_zipIdx hx, List.mem_append_left _ hk⟩))
    have hargs : ∀ cs, Sized S (errsOn (exprsOf w.env out keys ++ (aggSpec w aggs ch s out).args) cs) := by
      intro cs
      refine .flatMap fun c hc => .flatMap fun f hf => ?_
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
        exact (e.size_errs w.env out c).mono fun k hk => ho k (List.mem_append_left _ (sizesAll_mem he k hk))
      · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
        exact (e.size_errs w.env out c).mono fun k hk => ho k (List.mem_append_right _
          (List.mem_flatMap.2 ⟨x.1, List.fst_mem_of_mem_zipIdx hx, List.mem_append_right _ (sizesAll_mem he k hk)⟩))
    simp only [Rel.den, Den.agg, Den.settle_errs, List.append_assoc]
    refine (hi _ List.mem_cons_self).append ((hargs _).append (.append (.flatMap fun x hx => .flatMap fun d hd => ?_)
      (.flatMap fun x hx => .flatMap fun d hd => ?_)))
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact hrun a ha _ _
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact onCellRows_sized fun rows => hrun a ha _ _
  | .window part order f args q, ch, s, out, hi, _, ho => by
    have hw : ∀ {α β : Type} [DecidableEq β] (p : α → β) (ord : α → Row) (dirs : List Dir) (sh : Nat → Shuffle α)
        (g : Nat → List α → Nat → EDen) (n : Nat → Nat) (rows : List α), (∀ j l i, Sized f.sizes (g j l i).errs) →
        Sized S ((Den.windowOf p ord dirs sh g n rows).flatMap (·.2.errs)) := by
      intro α β _ p ord dirs sh g n rows hg
      refine .flatMap fun x hx => ?_
      obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact (hg _ _ _).mono fun k hk => ho k (List.mem_append_right _ hk)
    have happ : exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++ exprsOf w.env out args =
        exprsOf w.env out (part ++ order.map (·.1) ++ args) := by simp only [exprsOf, List.map_append]
    simp only [Rel.den, Den.window, Den.settle_errs, happ]
    exact .append (.append (.append (hi _ List.mem_cons_self) (errsOn_sized.mono fun k hk => ho k (List.mem_append_left _ hk)))
      (hw _ _ _ _ _ _ _ fun j l i => WinFn.size_errs _ _ _ _ _ _))
      (hw _ _ _ _ _ _ _ fun j l i => onCellRows_sized fun rows => WinFn.size_errs _ _ _ _ _ _)
  | .unnest e _ q, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.unnest, Den.settle_errs]
    exact (hi _ List.mem_cons_self).append (errsOne_sized.mono ho)
  | .union l r, ch, s, out, hi, _, _ => by
    simp only [Rel.den, Den.union]
    exact (hi _ List.mem_cons_self).append (hi _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | .distinct q, ch, s, out, hi, _, _ => hi _ List.mem_cons_self
  | .limit order n q, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.limit, Den.settle_errs]
    exact (hi _ List.mem_cons_self).append (errsOn_sized.mono ho)
  | .apply k n sub q, ch, s, out, hi, hs, _ => by
    simp only [Rel.den, Den.apply]
    exact (append_sized (hi _ List.mem_cons_self) fun i c => subVal_sized (hs _ _ .apply _ _ _)).append (subVal_sized (hs _ _ .apply _ _ _))
  | .call f consts args q, ch, s, out, hi, _, ho => by
    simp only [Rel.den, Den.call]
    refine (append_sized (hi _ List.mem_cons_self) fun i c => ?_).append (errsOn_sized.mono ho)
    split
    · exact oneValue_sized _
    · exact .nil
  | .rowwise f consts is n q, ch, s, out, hi, _, _ => by
    simp only [Rel.den, Den.rowwise]
    refine ((hi _ List.mem_cons_self).append (.flatMap fun x _ => extErrs_sized _)).append (.flatMap fun x _ => ?_)
    unfold Den.rowwiseErrs; split
    · exact extErrs_sized _
    · exact .nil
  | .table f consts q, ch, s, out, hi, _, _ => by
    simp only [Rel.den, Den.table]
    exact ((hi _ List.mem_cons_self).append (extErrs_sized _)).append (extErrs_sized _)
  | .recur d b st, ch, s, out, hi, hs, _ => by
    simp only [Rel.den]
    intro k hk
    rcases Den.recur_errs hk with h | ⟨j, s', t, -, -, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact hi _ List.mem_cons_self k h
    · exact hs _ _ .recur _ _ _ k h
    · cases h

theorem Rel.ownSizes_sub (q : Rel) : ∀ k ∈ q.ownSizes, k ∈ q.sizes := by
  intro k hk
  cases q
  case window =>
    simp only [Rel.ownSizes, Rel.sizes, Expr.sizesAll_append, List.mem_append] at hk ⊢
    rcases hk with ((h | h) | h) | h <;> simp [h]
  case agg =>
    simp only [Rel.ownSizes, Rel.sizes, List.mem_append] at hk ⊢
    rcases hk with h | h <;> simp only [h, or_true, true_or]
  all_goals first
    | cases hk
    | exact List.mem_append_right _ hk

/-- **Only the listed sizes can be exceeded.** If the plan has no operation that measures the
kind `k`, no run has an error of the kind `k`. No condition on the tables or on the world.

**大きさのエラーは、`Rel.sizes` に挙がった種類のものしか起こらない。** 挙がっていない種類について、前提は要らない。 -/
theorem Rel.size_errs (w : World) (db : Database) : ∀ (q : Rel) (ch : Choice) (s : Site) (out : Cells),
    Sized q.sizes (q.den w db ch s out).errs := by
  intro q
  induction q generalizing db with
  | scan | values => intro ch s out; exact Rel.size_step _ nofun nofun (Rel.ownSizes_sub _)
  | join k wl wr on l r hl hr | union l r hl hr =>
    intro ch s out
    refine Rel.size_step _ (fun x hx => ?_) nofun (Rel.ownSizes_sub _)
    simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hl _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
    · exact (hr _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
  | apply k n sub q hs hq =>
    intro ch s out
    refine Rel.size_step _ (fun x hx => ?_) (fun _ _ e _ _ _ => ?_) (Rel.ownSizes_sub _)
    · cases List.mem_singleton.1 hx; exact (hq _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
    · cases e; exact (hs _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
  | recur d b st hb hs =>
    intro ch s out
    refine Rel.size_step _ (fun x hx => ?_) (fun _ _ e _ _ _ => ?_) (Rel.ownSizes_sub _)
    · cases List.mem_singleton.1 hx; exact (hb _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
    · cases e; exact (hs _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]
  | _ =>
    rename_i hq
    intro ch s out
    refine Rel.size_step _ (fun x hx => ?_) nofun (Rel.ownSizes_sub _)
    cases List.mem_singleton.1 hx; exact (hq _ _ _ _).mono fun k hk => by simp [Rel.sizes, hk]

end Flowtract.GoogleSql.Core
