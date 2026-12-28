import Flowtract.GoogleSql.Tree.Progress
import Flowtract.GoogleSql.Tree.Script.ReferenceParts

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceWhole — a query of which no outcome is missing

The rules of `Tree.Sem` have no outcome for a part they do not describe: a column that is not there, a name that stands for nothing, a LIMIT that is no constant, a frame
without a meaning. Such a part must not drop an outcome without notice. `Expr.Fits` and `Scan.Fits` name each of these places, so that a hypothesis shows them.

`Expr.outcome`, `Scan.outcome`, `Stmt.outcome`: where the functions have an outcome for all arguments (`Asks.answered`) and the parts fit, there is an outcome, on every row with the columns the expression is
computed on. As this holds for every part, no rule of an evaluation around it lacks a premise.

`define_outcome`, `define_answered`: a call of a function of the script has an outcome where the bodies fit (`WholeDefs`), so such a call meets `Asks.answered`.

A statement that changes rows: `Dml.outcome` (`Script.ReferenceChanges`).

What it does not say: that every outcome BigQuery has is among those of a part. That is the trusted correspondence of the rules with BigQuery.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-! ## What has to be there -/

/-- 意味: 行 `r` に、番号 `cs` のどの列の値もあること。 -/
def Supplied (cs : List ColId) (r : Asn) : Prop := ∀ i ∈ cs, ∃ v, r i = some v

/-- 意味: 問い合わせを評価する場所で読めるもの。`known` は、内容かエラーのあるテーブルの名前。`holds` は、テーブルの、どの行にも値がある列の位置。`withs` は、WITH の名前と、その列の数。 -/
structure InSight where
  known : String → Prop
  holds : String → Nat → Prop
  withs : List (String × Nat) := []

/-- 意味: 問い合わせ文から見て、テーブルの内容が `T` であるときに読めるもの。 -/
def InSight.of (T : Tables) : InSight where
  known n := ∃ r, T n r
  holds n i := ∀ t, T n (.ok t) → ∀ r ∈ t, ∃ v, r i = some v

/-- 意味: `n` 列の再帰する問い合わせの、繰り返しの中で読めるもの。 -/
def InSight.bind (S : InSight) (n : Nat) : InSight where
  known m := m = Core.workName ∨ S.known m
  holds m i := if m = Core.workName then i < n else S.holds m i
  withs := S.withs

/-- 意味: WITH の問い合わせを 1 つずつ加えたもの。 -/
def InSight.addAll (S : InSight) (es : List (String × Scan)) : InSight := es.foldl (fun S e => { S with withs := (e.1, e.2.head.cols.length) :: S.withs }) S

/-- 意味: 並べ替えの項目の列が、外側の行か、いまの行にあること。 -/
def OrderItem.In (O C : List ColId) (i : OrderItem) : Prop := if i.correlated then i.col.id ∈ O else i.col.id ∈ C

/-- 意味: 窓関数の並べ替えの列が、外側の行の列 `O` か、そこまでに在る列 `C` であること。窓関数は、書いた順に 1 列ずつ加わる。 -/
def OrdersIn (O : List ColId) : List ColId → List WinSpec → Prop
  | _, [] => True
  | C, (_, is, c, _) :: ws => (∀ i ∈ is, i.In O C) ∧ OrdersIn O (C ++ [c.id]) ws

/-- 意味: IF と CASE の引数の数が、書き方に合うこと。値の無い CASE は、WHEN と THEN の組と ELSE で奇数、値のある CASE は、その前に値が 1 つ。 -/
def lazyShape (f : Fn) (n : Nat) : Prop :=
  (f.name = "GoogleSQL:if" → n = 3) ∧ (f.name = "GoogleSQL:$case_no_value" → n % 2 = 1) ∧ (f.name = "GoogleSQL:$case_with_value" → n % 2 = 0 ∧ 0 < n)

/-- 意味: 集約関数の呼び出しの、式でない部分に意味があること。LIMIT は 0 以上の定数で、`RESPECT NULLS` と `HAVING` は、意味を定めた書き方だけ。 -/
def Agg.Shaped : Agg → Prop
  | .mk f _ as _ n hv is l => (∃ m, CountOf l m) ∧ (n = "RESPECT_NULLS" → f.respectsNulls = true) ∧ (∀ k, hv = some k → k = "MAX" ∨ k = "MIN" ∨ k = "WHERE") ∧ is.length + hv.toList.length ≤ as.length

/-- 意味: 窓関数の呼び出しの、式でない部分に意味があること。枠の書き方に意味があり、`DISTINCT` は、枠の上の集約関数にだけ付く。 -/
def Win.Shaped (M : Meaning) (is : List OrderItem) : Win → Prop
  | .mk f t _ d _ fr => (∀ x, fr = some x → (windowFrame is x).isSome) ∧ (d = true → fr.isSome ∧ ∀ rows, ∃ r, M.agg f t rows r)

mutual
/-- **Every part of an expression that is no function has a meaning, too.**

意味: 式のどこにも、結果の無い書き方が無いこと。`S` は、読めるテーブルと WITH の名前。`O` は外側の行の列、`C` はいまの行の列。関数の結果があることは `Asks.answered` が述べ、ここでは述べない。

* 定数に値があり、読む列がある。
* IF と CASE の引数の数が合う。`Fn.inside` の名前（文には書けない）を呼ばない。
* 副問い合わせの種類に意味があり、値として使う問い合わせは 1 列である。 -/
def Expr.Fits (M : Meaning) : InSight → List ColId → List ColId → Expr → Prop
  | _, _, _, .lit _ l _ _ => l.value?.isSome
  | _, O, C, .col c b => if b then c.id ∈ O else c.id ∈ C
  | S, O, C, .call f _ as => (∀ g : Fn, f ≠ g.inside) ∧ (f.name ∈ lazyNames → lazyShape f as.length) ∧ Exprs.Fits M (f.name ∈ lazyNames) S O C as
  | S, O, C, .makeStruct _ as => Exprs.Fits M True S O C as
  | S, O, C, .cast _ a _ | S, O, C, .getField _ a _ => a.Fits M S O C
  | S, O, C, .withExpr _ _ _ b => b.Fits M S O C
  | S, O, C, .subquery _ k ps i s => (∀ p ∈ ps, if p.2 then p.1.id ∈ O else p.1.id ∈ C) ∧ Expr.Fits? M S O C i ∧ s.Fits M S (ps.map (·.1.id)) ∧
      ((k = "EXISTS" ∧ i = none) ∨ (((k = "SCALAR" ∨ k = "ARRAY") ∧ i = none ∨ Compares k ∧ i.isSome) ∧ s.head.cols.length = 1))
/-- `strict`: also a constant that is no value, such as a date part, has to fit. -/
def Exprs.Fits (M : Meaning) (strict : Prop) : InSight → List ColId → List ColId → List Expr → Prop
  | _, _, _, [] => True
  | S, O, C, a :: as => (strict ∨ partOf a = none → a.Fits M S O C) ∧ Exprs.Fits M strict S O C as
def Expr.Fits? (M : Meaning) : InSight → List ColId → List ColId → Option Expr → Prop
  | _, _, _, none => True
  | S, O, C, some a => a.Fits M S O C
def Computed.Fits (M : Meaning) : InSight → List ColId → List ColId → List (Col × Expr) → Prop
  | _, _, _, [] => True
  | S, O, C, (_, a) :: as => a.Fits M S O C ∧ Computed.Fits M S O C as
def Agg.Fits (M : Meaning) : InSight → List ColId → List ColId → Agg → Prop
  | S, O, C, .mk f t as d n hv is l => (Agg.mk f t as d n hv is l).Shaped ∧ Exprs.Fits M True S O C as
def Aggs.Fits (M : Meaning) : InSight → List ColId → List ColId → List (Col × Agg) → Prop
  | _, _, _, [] => True
  | S, O, C, (_, a) :: as => a.Fits M S O C ∧ Aggs.Fits M S O C as
def Calls.Fits (M : Meaning) : InSight → List ColId → List ColId → List Agg → Prop
  | _, _, _, [] => True
  | S, O, C, a :: as => a.Fits M S O C ∧ Calls.Fits M S O C as
def Wins.Fits (M : Meaning) (is : List OrderItem) : InSight → List ColId → List ColId → List (Col × Win) → Prop
  | _, _, _, [] => True
  | S, O, C, (_, .mk f t as d n fr) :: ws => ((Win.mk f t as d n fr).Shaped M is ∧ Exprs.Fits M True S O C as) ∧ Wins.Fits M is S O C ws
def Groups.Fits (M : Meaning) : InSight → List ColId → List ColId → List WinGroup → Prop
  | _, _, _, [] => True
  | S, O, C, .mk _ is fs :: gs => Wins.Fits M (is.getD []) S O C fs ∧ Groups.Fits M S O C gs
def Args.Fits (M : Meaning) : InSight → List ColId → List TvfArg → Prop
  | _, _, [] => True
  | S, O, .scalar a :: as => a.Fits M S O [] ∧ Args.Fits M S O as
  | S, O, .relation s cs :: as => (s.Fits M S O ∧ ∀ c ∈ cs, c.id ∈ s.head.ids) ∧ Args.Fits M S O as
  | S, O, .model .. :: as => Args.Fits M S O as
def Entries.Fits (M : Meaning) : InSight → List ColId → List (String × Scan) → Prop
  | _, _, [] => True
  | S, O, (n, s) :: es => s.Fits M S O ∧ Entries.Fits M { S with withs := (n, s.head.cols.length) :: S.withs } O es
/-- `n`: the number of columns every input passes on. -/
def Inputs.Fits (M : Meaning) (n : Nat) : InSight → List ColId → List (Scan × List Col) → Prop
  | _, _, [] => True
  | S, O, (s, cs) :: is => (s.Fits M S O ∧ (∀ c ∈ kept cs, c.id ∈ s.head.ids) ∧ (kept cs).length = n) ∧ Inputs.Fits M n S O is
def Scan.Fits? (M : Meaning) : InSight → List ColId → Option Scan → Prop
  | _, _, none => True
  | S, O, some s => s.Fits M S O
/-- **Every part of a query that is no function has a meaning, too.**

意味: 走査のどこにも、結果の無い書き方が無いこと。`O` は外側の行の列。

* 上に渡す列が、入力の列か、ここで作る列である。
* 読むテーブルに内容かエラーがあり、読む位置に値がある。WITH の名前が、問い合わせを表す。
* 結合、集合演算の種類に意味があり、集合演算の入力の列の数が合う。
* LIMIT と OFFSET は 0 以上の定数で、枠の書き方に意味がある。
* UNNEST の配列は 1 つ。PIVOT と UNPIVOT の列が決まり、テーブル関数の答えの列の数が合う。 -/
def Scan.Fits (M : Meaning) : InSight → List ColId → Scan → Prop
  | _, _, .singleRow h => h.ids = []
  | S, _, .table h n _ is => S.known n ∧ (∀ i ∈ h.at is, S.holds n i) ∧ h.cols.length ≤ (h.at is).length
  | S, _, .recursiveRef h => S.known Core.workName ∧ (∀ i ∈ h.at (List.range h.all.length), S.holds Core.workName i) ∧ h.cols.length ≤ (h.at (List.range h.all.length)).length
  | S, O, .filter h i p => (i.Fits M S O ∧ p.Fits M S O i.head.ids) ∧ h.ids ⊆ i.head.ids
  | S, O, .project h cs i => (i.Fits M S O ∧ Computed.Fits M S O i.head.ids cs) ∧ h.ids ⊆ i.head.ids ++ cs.map (·.1.id)
  | S, O, .join h k l r on _ => (l.Fits M S O ∧ r.Fits M S O ∧ Expr.Fits? M S O (l.head.ids ++ r.head.ids) on) ∧ k ∈ ["INNER", "LEFT", "RIGHT", "FULL"] ∧ h.ids ⊆ l.head.ids ++ r.head.ids
  | S, O, .aggregate h i ks as => (i.Fits M S O ∧ Computed.Fits M S O i.head.ids ks ∧ Aggs.Fits M S O i.head.ids as) ∧ h.ids ⊆ ks.map (·.1.id) ++ as.map (·.1.id)
  | S, O, .analytic h i gs => (i.Fits M S O ∧ Groups.Fits M S O i.head.ids gs ∧ OrdersIn O i.head.ids (gs.flatMap WinGroup.flat)) ∧ h.ids ⊆ i.head.ids ++ (gs.flatMap WinGroup.flat).map (·.2.2.1.id)
  | S, O, .setOp h k is => Inputs.Fits M h.cols.length S O is ∧ (k = "UNION_ALL" ∨ k = "UNION_DISTINCT" ∨ ((k = "INTERSECT_DISTINCT" ∨ k = "EXCEPT_DISTINCT") ∧ is ≠ []))
  | S, O, .recursive h b st => Inputs.Fits M h.cols.length S O b ∧ Inputs.Fits M h.cols.length (S.bind h.cols.length) O st
  | S, O, .array h i as cs off on _ => (Scan.Fits? M S O i ∧ Exprs.Fits M True S O (i.elim [] (·.head.ids)) as ∧
      Expr.Fits? M S O (i.elim [] (·.head.ids) ++ (cs.map (·.id) ++ (off.map (·.id)).toList)) on) ∧ as.length = 1 ∧ cs.length = 1 ∧
      h.ids ⊆ i.elim [] (·.head.ids) ++ (cs.map (·.id) ++ (off.map (·.id)).toList)
  | S, O, .grouping h _ _ _ _ _ b | S, O, .keyed h _ b => b.Fits M S O ∧ h.ids ⊆ b.head.ids
  | S, O, .pivot h i ks calls t vs cs => (i.Fits M S O ∧ Computed.Fits M S O i.head.ids ks ∧ Calls.Fits M S O i.head.ids calls ∧ t.Fits M S O i.head.ids ∧ Exprs.Fits M True S O i.head.ids vs) ∧
      (pivotAggs calls t vs cs).isSome ∧ h.ids ⊆ ks.map (·.1.id) ++ cs.map (·.1.id)
  | S, O, .unpivot h i vs c ls as ps _ => (i.Fits M S O ∧ Computed.Fits M S O i.head.ids ps) ∧ (ls.mapM litOf?).isSome ∧ ls.length = as.length ∧ (∀ a ∈ as, a.length = vs.length ∧ ∀ c ∈ a, c.id ∈ (passedOn i ps).head.ids) ∧
      h.ids ⊆ (passedOn i ps).head.ids ++ (vs.map (·.id) ++ [c.id])
  | S, O, .sample h i .. => i.Fits M S O ∧ h.ids ⊆ i.head.ids
  | S, O, .withs h es q => (Entries.Fits M S O es ∧ q.Fits M (S.addAll es) O) ∧ h.ids ⊆ q.head.ids
  | S, _, .withRef h n => ∃ m, S.withs.lookup n = some m ∧ h.cols.length ≤ m
  | S, O, .tvf h n _ rs out as is sig => Args.Fits M S O as ∧ (∀ vs t, Each ArgVal.Of as vs → M.tvf n sig rs vs (.ok t) → ∀ r ∈ t, r.length = out.length) ∧ (∀ i ∈ is, i < out.length) ∧ h.cols.length ≤ is.length
  | S, O, .orderBy h i is => i.Fits M S O ∧ (∀ j ∈ is, j.In O i.head.ids) ∧ h.ids ⊆ i.head.ids
  | S, O, .limit h i c d => i.Fits M S O ∧ (∃ n, CountOf c n) ∧ (∃ m, CountOf d m) ∧ h.ids ⊆ i.head.ids
end

/-- 意味: 問い合わせ文のどこにも、結果の無い書き方が無く、出力の列があること。テーブルの内容は `T`。 -/
def Stmt.Fits (M : Meaning) (T : Tables) (q : Stmt) : Prop := q.scan.Fits M (.of T) [] ∧ ∀ c ∈ q.output, c.2.id ∈ q.scan.head.ids

/-! ## The place of an evaluation -/

variable {M : Meaning} {x : Ctx} {o : Asn} {S : InSight} {O C : List ColId}

/-- 意味: 場所 `x` で、`S` の述べるものが、確かに読めること。 -/
def InSight.At (M : Meaning) (S : InSight) (x : Ctx) : Prop :=
  (∀ n, S.known n → ∃ r, x.tables n r) ∧ (∀ n t, x.tables n (.ok t) → ∀ r ∈ t, ∀ i, S.holds n i → ∃ v, r i = some v) ∧
    Each (fun (e : String × Nat) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ e.2 = c.2.1.head.cols.length ∧ SRun M c.2.2.2 c.2.2.1 c.2.1) S.withs x.withs

theorem InSight.of_at (T : Tables) : (InSight.of T).At M (.mk T []) := ⟨fun _ h => h, fun _ t ht r hr _ h => h t ht r hr, trivial⟩

theorem InSight.At.bind (h : S.At M x) {n : Nat} {rows : List (List Value)} (hl : ∀ v ∈ rows, v.length = n) : (S.bind n).At M (x.bind rows) := by
  refine ⟨fun m hm => ?_, fun m t ht r hr i hi => ?_, h.2.2⟩
  · by_cases e : m = Core.workName
    · exact ⟨.ok (rows.map fun v i => v[i]?), by simp only [Ctx.bind, Ctx.tables, ite_eq_left e]⟩
    · obtain ⟨r, hr⟩ := h.1 m (hm.resolve_left e)
      exact ⟨r, by simpa only [Ctx.bind, Ctx.tables, ite_eq_right e] using hr⟩
  · by_cases e : m = Core.workName
    · simp only [Ctx.bind, Ctx.tables, ite_eq_left e, Except.ok.injEq] at ht
      simp only [InSight.bind, ite_eq_left e] at hi
      subst ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      exact ⟨_, List.getElem?_eq_getElem (hl v hv ▸ hi)⟩
    · simp only [Ctx.bind, Ctx.tables, ite_eq_right e] at ht
      simp only [InSight.bind, ite_eq_right e] at hi
      exact h.2.1 m t ht r hr i hi

/-! ## Rows -/

theorem supplied_filled {h : Head} {r : Asn} : Filled (slots h.cols) r ↔ Supplied h.ids r := by
  simp [filled_slots, Supplied, Head.ids]

theorem Supplied.mono {A B : List ColId} {r : Asn} (h : Supplied B r) (hs : A ⊆ B) : Supplied A r := fun i hi => h i (hs hi)

theorem Supplied.append {A B : List ColId} {a b : Asn} (ha : Supplied A a) (hb : Supplied B b) : Supplied (A ++ B) (a.with b) := fun i hi =>
  (List.mem_append.1 hi).elim (fun h => with_left (ha i h)) fun h => with_right (hb i h)

theorem Supplied.of {A : List ColId} {vs : List Value} (h : A.length ≤ vs.length) : Supplied A (.of A vs) := fun _ hi => of_filled hi h

theorem Supplied.vals {A : List ColId} {r : Asn} (h : Supplied A r) : ∃ vs, r.vals A = some vs ∧ vs.length = A.length := vals_some h

theorem SRun.supplied {s : Scan} (h : SRun M x o s) : ∃ res, Scan.Ev M x o s res ∧ ∀ l, res = .ok l → ∀ r ∈ l, Supplied s.head.ids r := by
  obtain ⟨res, h1, h2⟩ := h; exact ⟨res, h1, fun l e r hr => supplied_filled.1 (h2 l e r hr)⟩

theorem SRun.sub {s i : Scan} (hi : i ∈ s.inputs) (h : SRun M x o i) (hs : ∀ l, Scan.Ev M x o i (.ok l) → (∀ r ∈ l, Supplied i.head.ids r) → SRun M x o s) : SRun M x o s :=
  .over hi h fun l h1 h2 => hs l h1 fun r hr => supplied_filled.1 (h2 r hr)

theorem SRun.pass {s : Scan} {k : List Asn} {A : List ColId} (h : ∀ l', Delivered s.head k l' → Scan.Ev M x o s (.ok l')) (hA : s.head.ids ⊆ A) (hk : ∀ r ∈ k, Supplied A r) : SRun M x o s :=
  .of h fun r hr c hc => hk r hr _ (hA (List.mem_map.2 ⟨c, hc, rfl⟩))

/-- A scan that means the scan written for it. -/
theorem SRun.body {s b : Scan} {y : Ctx} (hb : SRun M y o b) (h1 : ∀ {l l'}, Scan.Ev M y o b (.ok l) → (if s.head.ordered then l' = l else l'.Perm l) → Scan.Ev M x o s (.ok l'))
    (h2 : ∀ {e}, Scan.Ev M y o b (.error e) → Scan.Ev M x o s (.error e)) (hs : s.head.ids ⊆ b.head.ids) : SRun M x o s := by
  obtain ⟨res, h3, h4⟩ := hb.supplied
  cases res with
  | error e => exact .err (h2 h3)
  | ok l => exact ⟨_, h1 h3 (by split <;> first | rfl | exact .refl _), by rintro _ ⟨⟩ r hr; exact supplied_filled.2 ((h4 l rfl r hr).mono hs)⟩

/-- Rows made of lists of values. -/
theorem SRun.rows {s : Scan} {vs : List (List Value)} (h : Scan.Ev M x o s (.ok (vs.map (Asn.of s.head.ids)))) (hl : ∀ v ∈ vs, s.head.cols.length ≤ v.length) : SRun M x o s := by
  refine ⟨_, h, ?_⟩
  rintro _ ⟨⟩ r hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
  exact supplied_filled.2 (.of (by simpa [Head.ids] using hl v hv))

/-! ## Order -/

/-- 意味: 並べ替えの項目の向き。 -/
def OrderItem.dir (i : OrderItem) : Core.Dir := ⟨i.descending, OrderItem.before.nullsFirst i == i.descending⟩

theorem OrderItem.dir_before (i : OrderItem) (a b : Value) : i.before a b = !Core.keyLe i.dir b a := by
  have h1 : ∀ d : Core.Datum, Core.Value.le none (some d) = true := fun d => by cases d <;> simp [Core.Value.le, Core.Value.key]
  have h2 : ∀ d : Core.Datum, Core.Value.le (some d) none = false := fun d => by cases d <;> simp [Core.Value.le, Core.Value.key]
  unfold OrderItem.dir
  cases a <;> cases b
  · simp [OrderItem.before, Core.keyLe, Core.Value.le]
  · simp only [OrderItem.before, Core.keyLe, h1, h2]
    cases OrderItem.before.nullsFirst i <;> cases i.descending <;> simp
  · simp only [OrderItem.before, Core.keyLe, h1, h2]
    cases OrderItem.before.nullsFirst i <;> cases i.descending <;> simp
  · simp only [OrderItem.before, Core.keyLe, Option.isNone_some, bne_self_eq_false, Bool.and_false]
    cases i.descending <;> simp

theorem dirs_before : ∀ is : List OrderItem, Each (fun i d => ∀ a b, OrderItem.before i a b = !Core.keyLe d b a) is (is.map OrderItem.dir)
  | [] => trivial
  | i :: is => ⟨i.dir_before, dirs_before is⟩

theorem arranged_supplied {is : List OrderItem} (ho : Supplied O o) (hi : ∀ i ∈ is, i.In O C) {l : List Asn} (hl : ∀ r ∈ l, Supplied C r) : ∃ k, Arranged o is l k :=
  arranged_exists (dirs_before is) (P := Supplied C) (fun r hr i hm => by
    have h := hi i hm
    unfold OrderItem.In at h; unfold Before.get
    split at h
    · rw [ite_eq_left (by assumption)]; exact ho _ h
    · rw [ite_eq_right (by assumption)]; exact hr _ h) hl

theorem keys_before : ∀ {is : List OrderItem} {a b : List Value}, a.length = is.length → b.length = is.length → (KeysBefore is b a ↔ Core.keysLe (is.map OrderItem.dir) a b = false)
  | [], a, b, _, _ => by simp [KeysBefore, Core.keysLe]
  | i :: is, a :: as, b :: bs, ha, hb => by
    have h := keys_before (is := is) (a := as) (b := bs) (by simpa using ha) (by simpa using hb)
    simp only [KeysBefore, List.map_cons, Core.keysLe, h, i.dir_before]
    cases Core.keyLe i.dir a b <;> cases Core.keyLe i.dir b a <;> simp

/-! ## Functions -/

/-- What an aggregate function reads. -/
theorem shaped_run {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} (h : (Agg.mk f t as d n hv is l).Shaped)
    (hf : ∀ rows, ∃ r, M.agg f t rows r) {rows : List Asn} (ha : ∀ r ∈ rows, ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) : ∃ res, Agg.Ev M x o (.mk f t as d n hv is l) rows res := by
  obtain ⟨⟨m, hm⟩, h1, h2, h3⟩ := h
  obtain ⟨res, h4, h5⟩ := argRows_run ha
  cases res with
  | error e => exact ⟨_, .err h4⟩
  | ok vs =>
    let k := as.length - is.length - hv.toList.length
    let keys (r : List Value) := r.drop (k + hv.toList.length)
    let le (a b : List Value) : Bool := Core.keysLe (is.map OrderItem.dir) (keys a) (keys b)
    have hk : ∀ r ∈ vs, (keys r).length = is.length := fun r hr => by simp only [keys, k, List.length_drop, (h5 vs rfl).2 r hr]; omega
    have hs := Core.sortBy_sorted (le := le) (fun r => (keys r).length = is.length) (fun a b => Core.keysLe_total _ _ _)
      (fun a b c ha hb hc => Core.keysLe_trans (by simpa using ha) (by simpa using hb) (by simpa using hc)) (l := vs) hk
    have hp := Core.sortBy_perm le vs
    obtain ⟨res, h6⟩ := hf _
    refine ⟨res, .mk h4 (.inl ⟨_, ⟨Core.sortBy le vs, m, hm, h1, h2, .inl hp, ?_, rfl⟩, h6⟩)⟩
    refine hs.imp_of_mem fun {a b} ha hb hab hc => ?_
    rw [keys_before (hk a (hp.mem_iff.1 ha)) (hk b (hp.mem_iff.1 hb))] at hc
    exact absurd hab (by simp only [le, keys, k, hc]; simp)

/-- A window function on one partition. -/
theorem framed_run {is : List OrderItem} {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} (h : (Win.mk f t as d n fr).Shaped M is)
    (hf : M.Windowed f t n fr.isSome) {part : List Asn} (ha : ∀ r ∈ part, ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) : ∃ res, Win.Ev M x o is (.mk f t as d n fr) part res := by
  obtain ⟨res, h1, _⟩ := argRows_run ha
  cases res with
  | error e => exact ⟨_, .err h1⟩
  | ok vs =>
    have hg : ∃ g, FrameRead is fr g := by
      cases fr with
      | none => exact ⟨none, rfl⟩
      | some y => obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h.1 y rfl); exact ⟨some g, g, hg, rfl⟩
    have framed : ∀ y, fr = some y → (∀ rows, ∃ r, M.agg f t rows r) → ∃ res, Win.Ev M x o is (.mk f t as d n fr) part res := by
      rintro y rfl hf
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h.1 y rfl)
      obtain ⟨res, h2⟩ := byPlace_run (n := part.length) (P := fun i r => ∃ (idx : List Nat) (used : List (List Value)),
          Lists idx (InFrame o is part g i) ∧ ReadBy d n (idx.filterMap (vs[·]?)) used ∧ M.agg f t used r) fun i _ => by
        obtain ⟨idx, hi⟩ := lists_exists part.length fun j => InFrame.starts o is part g i j ∧ InFrame.ends o is part g i j
        obtain ⟨res, h⟩ := hf (once d (withoutNulls n (idx.filterMap (vs[·]?))))
        exact ⟨res, idx, _, hi, ⟨_, .refl _, rfl⟩, h⟩
      rcases h2 with ⟨out, rfl, h3, h4⟩ | ⟨i, e, rfl, hi, idx, used, h3, h4, h5⟩
      · exact ⟨_, .frame h1 hg h3 h4⟩
      · exact ⟨_, .frameErr h1 hg hi h3 h4 h5⟩
    cases d with
    | true => obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.2 rfl).1; exact framed y hy (h.2 rfl).2
    | false =>
      rcases hf with ⟨e, hf⟩ | hf | ⟨e, hf⟩
      · cases fr with
        | none => obtain ⟨res, h2⟩ := hf vs; exact ⟨res, .whole h1 h2⟩
        | some _ => cases e
      · obtain ⟨g, hg⟩ := hg
        obtain ⟨res, h2⟩ := byPlace_run (n := part.length) (P := fun i r => ∃ s, SpotAt o is part vs g i s ∧ M.pos f t n s r) fun i _ => by
          obtain ⟨s, hs⟩ := spot_exists o is part vs g i
          obtain ⟨res, h⟩ := hf s
          exact ⟨res, s, hs, h⟩
        rcases h2 with ⟨out, rfl, h3, h4⟩ | ⟨i, e, rfl, hi, s, h3, h4⟩
        · exact ⟨_, .place h1 hg h3 h4⟩
        · exact ⟨_, .placeErr h1 hg hi h3 h4⟩
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 e; exact framed y hy hf

theorem windows_run (ho : Supplied O o) : ∀ {ws : List (List (Col × Bool) × List OrderItem × Col × Win)} {A : List ColId} {l : List Asn}, C ⊆ A → (∀ r ∈ l, Supplied A r) → OrdersIn O A ws →
    (∀ w ∈ ws, ∀ part : List Asn, (∀ r ∈ part, Supplied C r) → ∃ res, Win.Ev M x o w.2.1 w.2.2.2 part res) →
    ∃ res, Wins.Ev M x o ws l res ∧ ∀ k, res = .ok k → ∀ r ∈ k, Supplied (A ++ ws.map (·.2.2.1.id)) r
  | [], _, _, _, hl, _, _ => ⟨_, .nil, by rintro _ ⟨⟩; simpa using hl⟩
  | (p, is, c, f) :: ws, A, l, hA, hl, hi, h => by
    have hw := h _ (.head _)
    obtain ⟨parts, hp⟩ := partitioned_exists (P := Supplied A) (fun l hl => arranged_supplied ho hi.1 hl) p hl
    have hm : ∀ q ∈ parts, ∀ r ∈ q, r ∈ l := fun q hq r hr => hp.1.mem_iff.1 (List.mem_flatten.2 ⟨q, hq, hr⟩)
    obtain ⟨res, h5, h6⟩ := parts_run (M := M) (x := x) (o := o) (is := is) (c := c) (f := f) (parts := parts) fun q hq => hw q fun r hr => (hl r (hm q hq r hr)).mono hA
    cases res with
    | error e => exact ⟨_, .err hp h5, nofun⟩
    | ok l' =>
      obtain ⟨res, h7, h8⟩ := windows_run ho (ws := ws) (A := A ++ [c.id]) (l := l') (fun i hi => List.mem_append_left _ (hA hi)) (fun r hr => by
        obtain ⟨q, hq, a, ha, v, rfl⟩ := h6 l' rfl r hr
        exact (hl a (hm q hq a ha)).append (.of (by simp))) hi.2 fun w hw => h w (.tail _ hw)
      exact ⟨_, .cons hp h5 h7, by simpa using h8⟩

theorem case_shape {r : Asn} (v : Value) : ∀ {as : List Expr}, as.length % 2 = 1 → (∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) → ∃ res, Case.Ev M x o r v as res
  | [a], _, h => by obtain ⟨res, h1⟩ := h a (.head _); exact ⟨res, .else h1⟩
  | w :: a :: rest, hl, h => by
    obtain ⟨res, h1⟩ := h w (.head _)
    cases res with
    | error e => exact ⟨_, .err h1⟩
    | ok u =>
      by_cases hu : sameValue v u = true
      · obtain ⟨res, h2⟩ := h a (.tail _ (.head _)); exact ⟨res, .hit h1 hu h2⟩
      · obtain ⟨res, h2⟩ := case_shape v (as := rest) (by simp only [List.length_cons] at hl; omega) fun b hb => h b (.tail _ (.tail _ hb))
        exact ⟨res, .miss h1 (by simpa using hu) h2⟩

theorem lazy_shape {r : Asn} {f : Fn} {t : Ty} {as : List Expr} (hn : f.name ∈ lazyNames) (hs : lazyShape f as.length) (h : ∀ a ∈ as, ∃ res, Expr.Ev M x o r a res) :
    ∃ res, Expr.Ev M x o r (.call f t as) res := by
  simp only [lazyNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn
  · exact conn_run (.inl hn) h
  · exact conn_run (.inr hn) h
  · have h0 := hs.1 hn
    match as, h0 with
    | [c, a, b], _ =>
      obtain ⟨res, h1⟩ := h c (.head _)
      cases res with
      | error e => exact ⟨_, .ifErr hn h1⟩
      | ok v =>
        by_cases hv : v = some (.bool true)
        · obtain ⟨_, h2⟩ := h a (by simp); exact ⟨_, .ifTrue hn (hv ▸ h1) h2⟩
        · obtain ⟨_, h2⟩ := h b (by simp); exact ⟨_, .ifElse hn h1 hv h2⟩
  · obtain ⟨_, h1⟩ := first_run h; exact ⟨_, .first (.inr hn) h1⟩
  · obtain ⟨_, h1⟩ := first_run h; exact ⟨_, .first (.inl hn) h1⟩
  · obtain ⟨_, h1⟩ := case_shape (some (.bool true)) (hs.2.1 hn) h; exact ⟨_, .caseNo hn h1⟩
  · have h0 := hs.2.2 hn
    match as, h0 with
    | b :: as, h0 =>
      obtain ⟨res, h1⟩ := h b (.head _)
      cases res with
      | error e => exact ⟨_, .caseErr hn h1⟩
      | ok v =>
        obtain ⟨_, h2⟩ := case_shape v (as := as) (by simp only [List.length_cons] at h0; omega) fun c hc => h c (.tail _ hc)
        exact ⟨_, .caseWith hn h1 h2⟩

theorem call_shape {r : Asn} {f : Fn} {t : Ty} {as : List Expr} (hn : f.name ∉ lazyNames) (hf : ∀ vs, vs.length = (valueArgs as).length → ∃ r, M.scalar f (as.filterMap partOf) t vs r)
    (h : ∀ a ∈ valueArgs as, ∃ res, Expr.Ev M x o r a res) : ∃ res, Expr.Ev M x o r (.call f t as) res := by
  obtain ⟨res, h1, h2⟩ := exprs_run h
  cases res with
  | error e => exact ⟨_, .callErr hn h1⟩
  | ok vs => obtain ⟨res, h3⟩ := hf vs (h2 vs rfl); exact ⟨res, .call hn h1 h3⟩

theorem sameFn_inside (g : Fn) : sameFn ≠ g.inside := fun h => by
  obtain ⟨_, h1⟩ := Fn.inside_variable g
  rw [← h, show sameFn.variable? = none by decide +kernel] at h1; cases h1

/-! ## Scans -/

theorem params_run {ps : List (Col × Bool)} (ho : Supplied O o) {r : Asn} (hr : Supplied C r) (h : ∀ p ∈ ps, if p.2 then p.1.id ∈ O else p.1.id ∈ C) :
    ∃ p, Params o r ps p ∧ Supplied (ps.map (·.1.id)) p := by
  obtain ⟨vs, h1, _⟩ := mapM_total (f := fun c : Col × Bool => if c.2 then o c.1.id else r c.1.id) (l := ps) fun p hp => by
    have := h p hp
    split at this
    · rw [ite_eq_left (by assumption)]; exact ho _ this
    · rw [ite_eq_right (by assumption)]; exact hr _ this
  exact ⟨_, ⟨vs, h1, rfl⟩, .of (by simp [← Each.length (mapM_some.1 h1)])⟩

/-- The values of the only column of a scan. -/
theorem single_run {h : Head} (h1 : h.cols.length = 1) {l : List Asn} (hl : ∀ r ∈ l, Supplied h.ids r) : ∃ vs : List Value, l.mapM (Asn.vals · h.ids) = some (vs.map fun v => [v]) := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h1
  have e : h.ids = [c.id] := by simp [Head.ids, hc]
  rw [e] at hl ⊢
  exact column_run fun r hr => hl r hr _ (.head _)

theorem table_shape (hS : S.At M x) {h : Head} {n a : String} {is : List Nat} (h1 : S.known n) (h2 : ∀ i ∈ h.at is, S.holds n i) (h3 : h.cols.length ≤ (h.at is).length) : SRun M x o (.table h n a is) := by
  obtain ⟨res, h4⟩ := hS.1 n h1
  cases res with
  | error e => exact .err (.tableErr h4)
  | ok t =>
    obtain ⟨rows, h5, h6⟩ := mapM_total (f := fun r : Stored => (h.at is).mapM r) (l := t) fun r hr => by
      obtain ⟨vs, h7, _⟩ := mapM_total (f := r) (l := h.at is) fun i hi => hS.2.1 n t h4 r hr i (h2 i hi)
      exact ⟨vs, h7⟩
    refine .rows (vs := rows) (.table h4 h5 (.refl _)) fun v hv => ?_
    obtain ⟨r, _, e⟩ := h6 v hv
    exact Nat.le_trans h3 (Nat.le_of_eq (Each.length (mapM_some.1 e)))

theorem project_shape {h : Head} {cs : List (Col × Expr)} {i : Scan} (hi : SRun M x o i) (hc : ∀ r, Supplied i.head.ids r → ∀ a ∈ cs.map (·.2), ∃ res, Expr.Ev M x o r a res)
    (hh : h.ids ⊆ i.head.ids ++ cs.map (·.1.id)) : SRun M x o (.project h cs i) := by
  refine .sub (.head _) hi fun l h1 h2 => ?_
  obtain ⟨res, h3, h4⟩ := computed_run fun r hr => hc r (h2 r hr)
  cases res with
  | error e => exact .err (.projectErr h1 h3)
  | ok k =>
    refine .pass (fun l' => .project h1 h3) hh fun r hr => ?_
    obtain ⟨a, ha, vs, hl, rfl⟩ := h4 k rfl r hr
    exact (h2 a ha).append (.of (by simp [hl]))

theorem aggregate_shape {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} (hi : SRun M x o i) (hk : ∀ r, Supplied i.head.ids r → ∀ a ∈ ks.map (·.2), ∃ res, Expr.Ev M x o r a res)
    (ha : ∀ a ∈ as, ∀ rows : List Asn, (∀ r ∈ rows, Supplied i.head.ids r) → ∃ res, Agg.Ev M x o a.2 rows res) (hh : h.ids ⊆ ks.map (·.1.id) ++ as.map (·.1.id)) : SRun M x o (.aggregate h i ks as) := by
  refine .sub (.head _) hi fun l h6 h7 => ?_
  obtain ⟨res, h8, h9⟩ := argRows_run fun r hr => hk r (h7 r hr)
  cases res with
  | error e => exact .err (.keyErr h6 h8)
  | ok kv =>
    obtain ⟨hl, h9⟩ := h9 kv rfl
    have hks : ∃ qs : List (List Value), (if ks = [] then qs = [[]] else qs.Nodup ∧ ∀ k, k ∈ qs ↔ k ∈ kv) ∧ ∀ k ∈ qs, k.length = ks.length := by
      by_cases hk : ks = []
      · exact ⟨[[]], by rw [ite_eq_left hk], fun k hk' => by simp [List.mem_singleton.1 hk', hk]⟩
      · exact ⟨kv.eraseDups, by rw [ite_eq_right hk]; exact ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun _ => List.mem_eraseDups⟩,
          fun k hk' => by simpa using h9 k (List.mem_eraseDups.1 hk')⟩
    obtain ⟨qs, hks, hkl⟩ := hks
    obtain ⟨res, h10, h11⟩ := groups_run (M := M) (x := x) (o := o) (cs := ks.map (·.1.id)) (as := as) (keyed := l.zip kv)
      (fun rows hr a hm => ha a hm rows fun r hr' => h7 r (by rw [List.map_fst_zip (Nat.le_of_eq hl.symm)] at hr; exact hr r hr')) qs
    cases res with
    | error e => exact .err (.aggErr h6 h8 hks h10)
    | ok g =>
      refine .pass (fun l' => .aggregate h6 h8 hks h10) hh fun r hr => ?_
      obtain ⟨k, hk, vs, h12, rfl⟩ := h11 g rfl r hr
      exact Supplied.append (.of (by simp [hkl k hk])) (.of (by simp [h12]))

theorem null_supplied (h : Head) : Supplied h.ids (nullRow h) := .of (by simp)

theorem join_shape {h : Head} {k : String} {l r : Scan} {on : Option Expr} {u : Bool} (hk : k ∈ ["INNER", "LEFT", "RIGHT", "FULL"]) (hl : SRun M x o l) (hr : SRun M x o r)
    (hp : ∀ p, on = some p → ∀ a, Supplied (l.head.ids ++ r.head.ids) a → ∃ res, Expr.Ev M x o a p res) (hh : h.ids ⊆ l.head.ids ++ r.head.ids) : SRun M x o (.join h k l r on u) := by
  refine .sub (.head _) hl fun ls hl hl' => .sub (.tail _ (.head _)) hr fun rs hr hr' => ?_
  obtain ⟨res, h7, h8⟩ := pairs_run (M := M) (x := x) (o := o) (on := on) (k := decide (k = "LEFT" ∨ k = "FULL")) (n := nullRow r.head) (rs := rs) (ls := ls)
    fun e he a ha b hb => hp e he _ ((hl' a ha).append (hr' b hb))
  cases res with
  | error e => exact .err (.joinErr hl hr h7)
  | ok lh =>
    refine .pass (fun l' => .join (hits := lh.2) hk hl hr h7) hh fun r' hr2 => ?_
    rcases List.mem_append.1 hr2 with hr2 | hr2
    · obtain ⟨a, ha, ⟨b, hb, rfl⟩ | rfl⟩ := h8 lh.1 lh.2 rfl r' hr2
      · exact (hl' a ha).append (hr' b hb)
      · exact (hl' a ha).append (null_supplied _)
    · split at hr2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr2
        have hb : b.1 ∈ rs := (List.mem_zipIdx' (List.mem_filter.1 hb).1).2 ▸ List.getElem_mem _
        exact (null_supplied _).append (hr' b.1 hb)
      · cases hr2

/-- 意味: 集合演算の入力の結果の、どの行も `n` 個の値を持つこと。 -/
def IRun (M : Meaning) (x : Ctx) (o : Asn) (n : Nat) (is : List (Scan × List Col)) : Prop := ∃ res, Inputs.Ev M x o is res ∧ ∀ vs, res = .ok vs → ∀ v ∈ vs, v.length = n

theorem input_shape {s : Scan} {cs : List Col} (h : SRun M x o s) (hc : ∀ c ∈ kept cs, c.id ∈ s.head.ids) :
    (∃ e, Scan.Ev M x o s (.error e)) ∨ ∃ l vs, Scan.Ev M x o s (.ok l) ∧ l.mapM (Asn.vals · ((kept cs).map (·.id))) = some vs ∧ ∀ v ∈ vs, v.length = (kept cs).length := by
  obtain ⟨res, h1, h2⟩ := h.supplied
  cases res with
  | error e => exact .inl ⟨e, h1⟩
  | ok l =>
    obtain ⟨vs, h3, h4⟩ := rows_vals (ids := (kept cs).map (·.id)) (l := l) fun r hr => Supplied.vals ((h2 l rfl r hr).mono fun i hi => by
      obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hi; exact hc c hm)
    exact .inr ⟨l, vs, h1, h3, by simpa using h4⟩

theorem set_shape {h : Head} {k : String} {is : List (Scan × List Col)} (hi : ∀ j ∈ is, IRun M x o h.cols.length [j]) (hk : k = "INTERSECT_DISTINCT" ∨ k = "EXCEPT_DISTINCT") (hn : is ≠ []) :
    SRun M x o (.setOp h k is) := by
  by_cases he : ∃ j ∈ is, ∃ e, Inputs.Ev M x o [j] (.error e)
  · obtain ⟨j, hj, e, he⟩ := he
    cases he with | err hm h1 => rw [List.mem_singleton] at hm; subst hm; exact .err (.unionErr (.err hj h1))
  · have H : ∀ js : List (Scan × List Col), (∀ j ∈ js, j ∈ is) → ∃ vss : List (List (List Value)), vss.length = js.length ∧ (∀ (n : Nat) j vs, js[n]? = some j → vss[n]? = some vs → Inputs.Ev M x o [j] (.ok vs)) ∧
        ∀ vs ∈ vss, ∀ v ∈ vs, v.length = h.cols.length := by
      intro js
      induction js with
      | nil => exact fun _ => ⟨[], rfl, by simp, nofun⟩
      | cons j js ih =>
        intro hj
        obtain ⟨vss, h1, h2, h3⟩ := ih fun a ha => hj a (.tail _ ha)
        obtain ⟨res, h4, h5⟩ := hi j (hj j (.head _))
        cases res with
        | error e => exact absurd ⟨j, hj j (.head _), e, h4⟩ he
        | ok vs =>
          refine ⟨vs :: vss, by simp [h1], fun n a us ha hu => ?_, List.forall_mem_cons.2 ⟨h5 vs rfl, h3⟩⟩
          cases n with
          | zero => cases ha; cases hu; exact h4
          | succ n => exact h2 n a us (by simpa using ha) (by simpa using hu)
    obtain ⟨vss, h1, h2, h3⟩ := H is fun _ h => h
    match vss, h1 with
    | [], h1 => exact absurd (List.length_eq_zero_iff.1 h1.symm) hn
    | a :: rest, h1 =>
      open Classical in
      have hm : ∀ p : List Value → Prop, ((a.filter fun v => decide (p v)).eraseDups).Nodup ∧ ∀ v, v ∈ (a.filter fun v => decide (p v)).eraseDups ↔ v ∈ a ∧ p v := fun p =>
        ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun v => by rw [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq]⟩
      rcases hk with rfl | rfl
      · have h4 := hm fun v => ∀ vs ∈ rest, v ∈ vs
        exact .rows (.setRows h1 h2 h4) fun v hv => Nat.le_of_eq (h3 a (.head _) v ((h4.2 v).1 hv).1).symm
      · have h4 := hm fun v => ∀ vs ∈ rest, v ∉ vs
        exact .rows (.setRows h1 h2 h4) fun v hv => Nat.le_of_eq (h3 a (.head _) v ((h4.2 v).1 hv).1).symm

theorem rounds_shape {st : List (Scan × List Col)} {n : Nat} (hs : ∀ new : List (List Value), (∀ v ∈ new, v.length = n) → IRun M (x.bind new) o n st) {vs : List (List Value)} (hv : ∀ v ∈ vs, v.length = n) :
    ∃ res, Rounds.Ev M x o st Core.iterationLimit vs vs res ∧ ∀ r, res = .ok r → ∀ v ∈ r, v.length = n := rounds_run hs _ hv hv

theorem unpivot_shape {h : Head} {i : Scan} {vs : List Col} {c : Col} {ls : List Expr} {as : List (List Col)} {ps : List (Col × Expr)} {n : Bool} (hi : SRun M x o (passedOn i ps)) (h1 : (ls.mapM litOf?).isSome)
    (h2 : ls.length = as.length) (h3 : ∀ a ∈ as, a.length = vs.length ∧ ∀ c ∈ a, c.id ∈ (passedOn i ps).head.ids) (hh : h.ids ⊆ (passedOn i ps).head.ids ++ (vs.map (·.id) ++ [c.id])) :
    SRun M x o (.unpivot h i vs c ls as ps n) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨res, h4, h5⟩ := hi.supplied
  cases res with
  | error e => exact .err (.unpivotErr h4)
  | ok k =>
    have hw : ∀ r ∈ k, ∃ out, unpivoted (vs.map (·.id)) c.id n ((as.map fun a => a.map (·.id)).zip l) r = some out ∧ ∀ q ∈ out, Supplied ((passedOn i ps).head.ids ++ (vs.map (·.id) ++ [c.id])) q := fun r hr => by
      obtain ⟨rows, h6, h7⟩ := mapM_total (f := fun a : List ColId × Value => do some (← r.vals a.1, a.2)) (l := (as.map fun a => a.map (·.id)).zip l) fun a ha => by
        obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.of_mem_zip (show (a.1, a.2) ∈ _ from ha)).1
        obtain ⟨us, hu, _⟩ := Supplied.vals (A := a.1) ((h5 k rfl r hr).mono fun i hi => by
          rw [← e] at hi; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi; exact (h3 b hb).2 c hc)
        exact ⟨(us, a.2), by simp [hu]⟩
      refine ⟨_, by rw [unpivoted, h6]; rfl, fun q hq => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, ha, e⟩ := h7 p (List.mem_filter.1 hp).1
      obtain ⟨b, hb, e'⟩ := List.mem_map.1 (List.of_mem_zip (show (a.1, a.2) ∈ _ from ha)).1
      obtain ⟨us, hu, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      refine (h5 k rfl r hr).append (.of ?_)
      simp [vals_length hu, ← e', (h3 b hb).1]
    obtain ⟨rows, h6, h7⟩ := mapM_total (f := unpivoted (vs.map (·.id)) c.id n ((as.map fun a => a.map (·.id)).zip l)) (l := k) fun r hr => let ⟨out, h, _⟩ := hw r hr; ⟨out, h⟩
    refine .pass (fun l' => .unpivot hl h2 (fun a ha => (h3 a ha).1) h4 h6) hh fun q hq => ?_
    obtain ⟨out, hm, hq⟩ := List.mem_flatten.1 hq
    obtain ⟨r, hr, e⟩ := h7 out hm
    obtain ⟨out', e', h8⟩ := hw r hr
    rw [e] at e'; cases e'
    exact h8 q hq

/-- The columns of PIVOT, from the calls written. -/
theorem pivot_shape {calls : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} {as : List (Col × Agg)} (h : pivotAggs calls t vs cs = some as) {r : Asn → Prop}
    (hc : ∀ a ∈ calls, match a with | .mk f u es d n hv is l => (Agg.mk f u es d n hv is l).Shaped ∧ (∀ rows, ∃ res, M.agg f u rows res) ∧ ∀ q, r q → ∀ e ∈ es, ∃ res, Expr.Ev M x o q e res)
    (hs : ∀ v ∈ vs, ∀ q, r q → ∃ res, Expr.Ev M x o q (.call sameFn (.simple "BOOL") [t, v]) res) :
    as.map (·.1.id) = cs.map (·.1.id) ∧ ∀ a ∈ as, ∀ rows : List Asn, (∀ q ∈ rows, r q) → ∃ res, Agg.Ev M x o a.2 rows res := by
  refine ⟨?_, fun a ha rows hr => ?_⟩
  · have := mapM_some.1 h
    clear h hc hs
    induction cs generalizing as with
    | nil => cases as with | nil => rfl | cons => cases this
    | cons c cs ih =>
      cases as with
      | nil => cases this
      | cons a as =>
        obtain ⟨h1, h2⟩ := this
        obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h1
        obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h1
        obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h1
        cases h1
        simp [ih h2]
  · obtain ⟨⟨c, i, j⟩, _, h1⟩ := mem_mapM h a ha
    obtain ⟨b, hb, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨v, hv, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨d, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
    cases h1
    have h2 := hc b (List.mem_of_getElem? hb)
    match b, h2, hd with
    | .mk f u es d n none is l, h2, hd =>
      cases hd
      obtain ⟨⟨h3, h4, _, h5⟩, h6, h7⟩ := h2
      refine shaped_run ⟨h3, h4, by rintro _ ⟨⟩; simp, ?_⟩ h6 fun q hq e he => ?_
      · simp only [Option.toList, List.length_nil, List.length_append, List.length_take, List.length_cons, List.length_drop] at h5 ⊢; omega
      · rcases List.mem_append.1 he with he | he
        · exact h7 q (hr q hq) e (List.mem_of_mem_take he)
        · rcases List.mem_cons.1 he with rfl | he
          · exact hs v (List.mem_of_getElem? hv) q (hr q hq)
          · exact h7 q (hr q hq) e (List.mem_of_mem_drop he)

/-! ## Every tree that fits has an outcome -/

variable {T : Tables}

theorem exprs_fit {p : Prop} : ∀ {as : List Expr}, Exprs.Fits M p S O C as ↔ ∀ a ∈ as, (p ∨ partOf a = none) → a.Fits M S O C
  | [] => by simp [Exprs.Fits]
  | a :: as => by simp only [Exprs.Fits, exprs_fit (as := as), List.forall_mem_cons]

theorem lookup_there {W : List (String × Nat)} {ws : List (String × Scan × Asn × Ctx)} {n : String} {m : Nat} (h : Each (fun (e : String × Nat) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ e.2 = c.2.1.head.cols.length ∧
    SRun M c.2.2.2 c.2.2.1 c.2.1) W ws) (h1 : W.lookup n = some m) : ∃ c, ws.lookup n = some c := by
  induction W generalizing ws with
  | nil => cases h1
  | cons e W ih =>
    match ws, h with
    | c :: ws, hc =>
      obtain ⟨⟨h2, _⟩, hw⟩ := hc
      obtain ⟨k, e⟩ := e; obtain ⟨k', c⟩ := c
      simp only at h2; subst h2
      simp only [List.lookup_cons] at h1 ⊢
      split at h1
      · exact ⟨_, rfl⟩
      · exact ih hw h1

mutual
/-- **An expression that fits has an outcome.**

題名: 使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある式には、列の値がそろったどの行でも、結果かエラーがある

変数:
* `M` — 関数の意味
* `T` — 関数についての条件 `Asks.answered` に渡すテーブルの内容。読めるテーブルは `S` が述べる
* `S` — 読めるテーブルと WITH の名前
* `x` — 評価する場所
* `O` — 外側の行の列
* `o` — 外側の行
* `C` — いまの行の列
* `a` — 式
* `r` — いまの行 -/
theorem Expr.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (a : Expr), a.Meets (.answered M T) → a.Fits M S O C → ∀ r, Supplied C r → ∃ res, Expr.Ev M x o r a res
  | .lit _ l _ _, _, h, _, _ => by
    simp only [Expr.Fits] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h; exact ⟨_, .lit hv⟩
  | .col c true, _, h, _, _ => by obtain ⟨v, hv⟩ := ho _ (by simpa [Expr.Fits] using h); exact ⟨_, .outer hv⟩
  | .col c false, _, h, r, hr => by obtain ⟨v, hv⟩ := hr c.id (by simpa [Expr.Fits] using h); exact ⟨_, .col hv⟩
  | .call f t as, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    have ih := Exprs.outcome hS ho as hm.2 h.2.2
    by_cases hn : f.name ∈ lazyNames
    · exact lazy_shape hn (h.2.1 hn) fun a ha => ih a ha (.inl hn) r hr
    · refine call_shape hn ((hm.1.resolve_left hn).resolve_left fun ⟨g, e⟩ => h.1 g e) fun a ha => ?_
      have ha := List.mem_filter.1 ha
      exact ih a ha.1 (.inr (by simpa using ha.2)) r hr
  | .makeStruct _ as, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    obtain ⟨res, h1, _⟩ := exprs_run fun a ha => Exprs.outcome hS ho as hm h a ha (.inl trivial) r hr
    cases res with
    | error e => exact ⟨_, .makeErr h1⟩
    | ok vs => exact ⟨_, .makeStruct h1⟩
  | .cast t a s, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    obtain ⟨res, h1⟩ := Expr.outcome hS ho a hm.2 h r hr
    cases res with
    | error e => exact ⟨_, .castErr h1⟩
    | ok v => obtain ⟨res, h2⟩ := hm.1 v; exact ⟨res, .cast h1 h2⟩
  | .getField _ a i, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    obtain ⟨res, h1⟩ := Expr.outcome hS ho a hm h r hr
    match res, h1 with
    | .error e, h1 => exact ⟨_, .getErr h1⟩
    | .ok none, h1 => exact ⟨_, .getNull h1⟩
    | .ok (some d), h1 =>
      by_cases hd : ∃ xs v, d = .struct xs ∧ xs[i]? = some v
      · obtain ⟨xs, v, rfl, hv⟩ := hd; exact ⟨_, .getField h1 hv⟩
      · refine ⟨_, .getBad h1 fun xs e => ?_⟩
        cases hv : xs[i]? with
        | none => rfl
        | some v => exact absurd ⟨xs, v, e, hv⟩ hd
  | .withExpr _ _ _ b, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    obtain ⟨res, h1⟩ := Expr.outcome hS ho b hm h r hr; exact ⟨res, .withExpr h1⟩
  | .subquery _ k ps i s, hm, h, r, hr => by
    simp only [Expr.Meets] at hm
    simp only [Expr.Fits] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨p, hp, hp'⟩ := params_run ho hr h1
    obtain ⟨res, h5, h6⟩ := (Scan.outcome hS hp' s hm.2 h3).supplied
    cases res with
    | error e => exact ⟨_, .subErr hp h5⟩
    | ok l =>
      have h6 := h6 l rfl
      rcases h4 with ⟨rfl, rfl⟩ | ⟨⟨hk, rfl⟩ | ⟨hk, hi⟩, h7⟩
      · exact ⟨_, .exists hp h5⟩
      · obtain ⟨vs, h8⟩ := single_run h7 h6
        rcases hk with rfl | rfl
        · match l, h5, h6 with
          | [], h5, _ => exact ⟨_, .scalarNone hp h5⟩
          | [a], h5, h6 =>
            obtain ⟨us, h9, h10⟩ := (h6 a (.head _)).vals
            obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (h10.trans (by simpa [Head.ids] using h7))
            exact ⟨_, .scalarOne hp h5 h9⟩
          | _ :: _ :: _, h5, _ => exact ⟨_, .scalarMany hp h5⟩
        · exact ⟨_, .array hp h5 h8⟩
      · obtain ⟨vs, h8⟩ := single_run h7 h6
        have ih := Expr.outcome? hS ho i hm.1 h2
        match i, hi, ih with
        | some a, _, ih =>
          obtain ⟨res, h9⟩ := ih a rfl r hr
          cases res with
          | error e => exact ⟨_, .inErr hk h9⟩
          | ok v => exact ⟨_, .in hk h9 hp h5 h8⟩
termination_by structural a => a

theorem Exprs.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) {p : Prop} :
    ∀ (as : List Expr), Exprs.Meets (.answered M T) as → Exprs.Fits M p S O C as → ∀ a ∈ as, (p ∨ partOf a = none) → ∀ r, Supplied C r → ∃ res, Expr.Ev M x o r a res
  | a :: as, hm, h, b, hb, hp, r, hr => by
    simp only [Exprs.Meets] at hm
    simp only [Exprs.Fits] at h
    rcases List.mem_cons.1 hb with e | hb
    · exact e ▸ Expr.outcome hS ho a hm.1 (h.1 (e ▸ hp)) r hr
    · exact Exprs.outcome hS ho as hm.2 h.2 b hb hp r hr
termination_by structural a => a

theorem Expr.outcome? {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (a : Option Expr), Expr.Meets? (.answered M T) a → Expr.Fits? M S O C a → ∀ p, a = some p → ∀ r, Supplied C r → ∃ res, Expr.Ev M x o r p res
  | some a, hm, h, p, e, r, hr => by
    simp only [Expr.Meets?] at hm
    simp only [Expr.Fits?] at h
    have h1 := Expr.outcome hS ho a hm h r hr
    cases e; exact h1
termination_by structural a => a

theorem Computed.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (as : List (Col × Expr)), Computed.Meets (.answered M T) as → Computed.Fits M S O C as → ∀ r, Supplied C r → ∀ b ∈ as.map (·.2), ∃ res, Expr.Ev M x o r b res
  | (_, a) :: as, hm, h, r, hr, b, hb => by
    simp only [Computed.Meets] at hm
    simp only [Computed.Fits] at h
    rcases List.mem_cons.1 hb with e | hb
    · exact e ▸ Expr.outcome hS ho a hm.1 h.1 r hr
    · exact Computed.outcome hS ho as hm.2 h.2 r hr b hb
termination_by structural a => a

theorem Aggs.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (as : List (Col × Agg)), Aggs.Meets (.answered M T) as → Aggs.Fits M S O C as → ∀ a ∈ as, ∀ rows : List Asn, (∀ r ∈ rows, Supplied C r) → ∃ res, Agg.Ev M x o a.2 rows res
  | (_, .mk f t es d n hv is l) :: as, hm, h, b, hb, rows, hr => by
    simp only [Aggs.Meets, Agg.Meets] at hm
    simp only [Aggs.Fits, Agg.Fits] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact shaped_run h.1.1 hm.1.1 fun r hq a ha => Exprs.outcome hS ho es hm.1.2 h.1.2 a ha (.inl trivial) r (hr r hq)
    · exact Aggs.outcome hS ho as hm.2 h.2 b hb rows hr
termination_by structural a => a

theorem Calls.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (as : List Agg), Calls.Meets (.answered M T) as → Calls.Fits M S O C as → ∀ a ∈ as,
      match a with | .mk f u es d n hv is l => (Agg.mk f u es d n hv is l).Shaped ∧ (∀ rows, ∃ res, M.agg f u rows res) ∧ ∀ q, Supplied C q → ∀ e ∈ es, ∃ res, Expr.Ev M x o q e res
  | .mk f t es d n hv is l :: as, hm, h, b, hb => by
    simp only [Calls.Meets, Agg.Meets] at hm
    simp only [Calls.Fits, Agg.Fits] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨h.1.1, hm.1.1, fun q hq a ha => Exprs.outcome hS ho es hm.1.2 h.1.2 a ha (.inl trivial) q hq⟩
    · exact Calls.outcome hS ho as hm.2 h.2 b hb
termination_by structural a => a

theorem Wins.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) {is : List OrderItem} :
    ∀ (ws : List (Col × Win)), Wins.Meets (.answered M T) ws → Wins.Fits M is S O C ws → ∀ w ∈ ws, ∀ part : List Asn, (∀ r ∈ part, Supplied C r) → ∃ res, Win.Ev M x o is w.2 part res
  | (_, .mk f t es d n fr) :: ws, hm, h, w, hw, part, hr => by
    simp only [Wins.Meets, Win.Meets] at hm
    simp only [Wins.Fits] at h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact framed_run h.1.1 hm.1.1 fun r hq a ha => Exprs.outcome hS ho es hm.1.2 h.1.2 a ha (.inl trivial) r (hr r hq)
    · exact Wins.outcome hS ho ws hm.2 h.2 w hw part hr
termination_by structural a => a

theorem Groups.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O C : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (gs : List WinGroup), Groups.Meets (.answered M T) gs → Groups.Fits M S O C gs → ∀ w ∈ gs.flatMap WinGroup.flat,
      ∀ part : List Asn, (∀ r ∈ part, Supplied C r) → ∃ res, Win.Ev M x o w.2.1 w.2.2.2 part res
  | .mk p is fs :: gs, hm, h, w, hw => by
    simp only [Groups.Meets] at hm
    simp only [Groups.Fits] at h
    rcases List.mem_append.1 (by simpa only [List.flatMap_cons] using hw) with hw | hw
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
      exact fun part hr => Wins.outcome hS ho fs hm.1 h.1 f hf part hr
    · exact Groups.outcome hS ho gs hm.2 h.2 w hw
termination_by structural a => a

theorem Args.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (as : List TvfArg), Args.Meets (.answered M T) as → Args.Fits M S O as → ∃ res, TvfArgs.Ev M x o as res
  | [], _, _ => ⟨_, .nil⟩
  | .scalar a :: as, hm, h => by
    simp only [Args.Meets] at hm
    simp only [Args.Fits] at h
    obtain ⟨res, h1⟩ := Expr.outcome hS ho a hm.1 h.1 .empty nofun
    obtain ⟨res', h2⟩ := Args.outcome hS ho as hm.2 h.2
    match res, res', h1, h2 with
    | .error e, _, h1, _ => exact ⟨_, .scalarErr (.head _) h1⟩
    | .ok v, .ok vs, h1, h2 => exact ⟨_, .scalar h1 h2⟩
    | .ok v, .error e, _, h2 =>
      cases h2 with
      | scalarErr hm h => exact ⟨_, .scalarErr (.tail _ hm) h⟩
      | relationErr hm h => exact ⟨_, .relationErr (.tail _ hm) h⟩
  | .relation s cs :: as, hm, h => by
    simp only [Args.Meets] at hm
    simp only [Args.Fits] at h
    obtain ⟨res, h1, h1'⟩ := (Scan.outcome hS ho s hm.1 h.1.1).supplied
    obtain ⟨res', h2⟩ := Args.outcome hS ho as hm.2 h.2
    match res, res', h1, h1', h2 with
    | .error e, _, h1, _, _ => exact ⟨_, .relationErr (.head _) h1⟩
    | .ok l, .ok vs, h1, h1', h2 =>
      obtain ⟨rows, h3, _⟩ := rows_vals (ids := cs.map (·.id)) (l := l) fun r hr => Supplied.vals ((h1' l rfl r hr).mono fun i hi => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi; exact h.1.2 c hc)
      exact ⟨_, .relation h1 h3 (.refl _) h2⟩
    | .ok l, .error e, _, _, h2 =>
      cases h2 with
      | scalarErr hm h => exact ⟨_, .scalarErr (.tail _ hm) h⟩
      | relationErr hm h => exact ⟨_, .relationErr (.tail _ hm) h⟩
  | .model n i :: as, hm, h => by
    simp only [Args.Meets] at hm
    simp only [Args.Fits] at h
    obtain ⟨res, h2⟩ := Args.outcome hS ho as hm h
    cases res with
    | ok vs => exact ⟨_, .model h2⟩
    | error e =>
      cases h2 with
      | scalarErr hm h => exact ⟨_, .scalarErr (.tail _ hm) h⟩
      | relationErr hm h => exact ⟨_, .relationErr (.tail _ hm) h⟩
termination_by structural a => a

theorem Entries.outcome {O : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (es : List (String × Scan)) {S : InSight} {x : Ctx}, S.At M x → Entries.Meets (.answered M T) es → Entries.Fits M S O es → (S.addAll es).At M (x.addAll o es)
  | [], _, _, hS, _, _ => hS
  | (n, s) :: es, _, _, hS, hm, h => by
    simp only [Entries.Meets] at hm
    simp only [Entries.Fits] at h
    exact Entries.outcome ho es ⟨hS.1, hS.2.1, ⟨rfl, rfl, Scan.outcome hS ho s hm.1 h.1⟩, hS.2.2⟩ hm.2 h.2
termination_by structural a => a

theorem Inputs.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O : List ColId} {o : Asn} (ho : Supplied O o) {n : Nat} :
    ∀ (is : List (Scan × List Col)), Inputs.Meets (.answered M T) is → Inputs.Fits M n S O is → IRun M x o n is ∧ ∀ i ∈ is, IRun M x o n [i]
  | [], _, _ => ⟨⟨_, .nil, by rintro _ ⟨⟩; exact nofun⟩, nofun⟩
  | (s, cs) :: is, hm, h => by
    simp only [Inputs.Meets] at hm
    simp only [Inputs.Fits] at h
    obtain ⟨⟨res, h2, h3⟩, h4⟩ := Inputs.outcome hS ho is hm.2 h.2
    rcases input_shape (Scan.outcome hS ho s hm.1 h.1.1) h.1.2.1 with ⟨e, h1⟩ | ⟨l, vs, h1, h5, h6⟩
    · exact ⟨⟨_, .err (.head _) h1, nofun⟩, List.forall_mem_cons.2 ⟨⟨_, .err (.head _) h1, nofun⟩, h4⟩⟩
    · rw [h.1.2.2] at h6
      refine ⟨?_, List.forall_mem_cons.2 ⟨⟨_, .cons h1 h5 .nil, by rintro _ ⟨⟩; simpa using h6⟩, h4⟩⟩
      cases res with
      | ok us => exact ⟨_, .cons h1 h5 h2, by rintro _ ⟨⟩ v hv; exact (List.mem_append.1 hv).elim (h6 v) (h3 us rfl v)⟩
      | error e => cases h2 with | err hm h2 => exact ⟨_, .err (.tail _ hm) h2, nofun⟩
termination_by structural a => a

theorem Scan.outcome? {S : InSight} {x : Ctx} (hS : S.At M x) {O : List ColId} {o : Asn} (ho : Supplied O o) :
    ∀ (i : Option Scan), Scan.Meets? (.answered M T) i → Scan.Fits? M S O i →
      (∃ e s, i = some s ∧ Scan.Ev M x o s (.error e)) ∨ ∃ l, InputOf.Ev M x o i (.ok l) ∧ ∀ r ∈ l, Supplied (i.elim [] (·.head.ids)) r
  | none, _, _ => .inr ⟨_, .none, fun _ _ => nofun⟩
  | some s, hm, h => by
    simp only [Scan.Meets?] at hm
    simp only [Scan.Fits?] at h
    obtain ⟨res, h1, h2⟩ := (Scan.outcome hS ho s hm h).supplied
    cases res with
    | error e => exact .inl ⟨e, s, rfl, h1⟩
    | ok l => exact .inr ⟨l, .some h1, h2 l rfl⟩
termination_by structural a => a

/-- **A query that fits has an outcome**, and every row of a result has the columns the scan passes on.

題名: 使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある走査には、結果かエラーがあり、結果のどの行にも、上に渡すどの列の値もある

変数:
* `M` — 関数の意味
* `T` — 関数についての条件 `Asks.answered` に渡すテーブルの内容。読めるテーブルは `S` が述べる
* `S` — 読めるテーブルと WITH の名前
* `x` — 評価する場所
* `O` — 外側の行の列
* `o` — 外側の行
* `s` — 走査 -/
theorem Scan.outcome {S : InSight} {x : Ctx} (hS : S.At M x) {O : List ColId} {o : Asn} (ho : Supplied O o) : ∀ (s : Scan), s.Meets (.answered M T) → s.Fits M S O → SRun M x o s
  | .singleRow hd, _, h => ⟨_, .singleRow, by simp only [Scan.Fits] at h; rintro _ ⟨⟩ r _; exact supplied_filled.2 (by rw [show (Scan.singleRow hd).head.ids = [] from h]; exact nofun)⟩
  | .table hd n a is, _, h => by simp only [Scan.Fits] at h; exact table_shape hS h.1 h.2.1 h.2.2
  | .recursiveRef hd, _, h => by
    simp only [Scan.Fits] at h
    obtain ⟨res, h1, h2⟩ := table_shape (o := o) (a := "") hS h.1 h.2.1 h.2.2
    exact ⟨res, .recursiveRef h1, h2⟩
  | .filter hd i p, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    refine .sub (.head _) (Scan.outcome hS ho i hm.1 h.1.1) fun l h4 h5 => ?_
    obtain ⟨res, h6, h7⟩ := keep_run fun r hr => Expr.outcome hS ho p hm.2 h.1.2 r (h5 r hr)
    cases res with
    | error e => exact .err (.filterErr h4 h6)
    | ok k => exact .pass (fun l' => .filter h4 h6) h.2 fun r hr => h5 r (h7 k rfl r hr)
  | .project hd cs i, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact project_shape (Scan.outcome hS ho i hm.2 h.1.1) (Computed.outcome hS ho cs hm.1 h.1.2) h.2
  | .join hd k l r on u, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact join_shape h.2.1 (Scan.outcome hS ho l hm.1 h.1.1) (Scan.outcome hS ho r hm.2.1 h.1.2.1) (Expr.outcome? hS ho on hm.2.2 h.1.2.2) h.2.2
  | .aggregate hd i ks as, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact aggregate_shape (Scan.outcome hS ho i hm.1 h.1.1) (Computed.outcome hS ho ks hm.2.1 h.1.2.1) (Aggs.outcome hS ho as hm.2.2 h.1.2.2) h.2
  | .analytic hd i gs, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    refine .sub (.head _) (Scan.outcome hS ho i hm.1 h.1.1) fun l h4 h5 => ?_
    obtain ⟨res, h6, h7⟩ := windows_run (M := M) (x := x) ho (fun _ h => h) h5 h.1.2.2 (Groups.outcome hS ho gs hm.2 h.1.2.1)
    cases res with
    | error e => exact .err (.analyticErr h4 h6)
    | ok k => exact .pass (fun l' => .analytic h4 h6) h.2 (h7 k rfl)
  | .setOp hd k is, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨⟨res, h1, h2⟩, h3⟩ := Inputs.outcome hS ho is hm h.1
    rcases h.2 with rfl | rfl | ⟨hk, hn⟩
    · cases res with
      | error e => exact .err (.unionErr h1)
      | ok vs => exact .rows (.unionAll h1 (.refl _)) fun v hv => Nat.le_of_eq (h2 vs rfl v hv).symm
    · cases res with
      | error e => exact .err (.unionErr h1)
      | ok vs => exact .rows (.unionDistinct h1 (Core.nodup_eraseDups _ _ (Nat.le_refl _)) fun _ => List.mem_eraseDups) fun v hv => Nat.le_of_eq (h2 vs rfl v (List.mem_eraseDups.1 hv)).symm
    · exact set_shape h3 hk hn
  | .recursive hd b st, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨⟨res, h1, h2⟩, _⟩ := Inputs.outcome hS ho b hm.1 h.1
    cases res with
    | error e => exact .err (.recursiveBaseErr h1)
    | ok vs =>
      obtain ⟨res, h3, h4⟩ := rounds_shape (M := M) (x := x) (o := o) (st := st) (fun new hn => (Inputs.outcome (hS.bind hn) ho st hm.2 h.2).1) (h2 vs rfl)
      cases res with
      | error e => exact .err (.recursiveErr h1 h3)
      | ok r => exact .rows (.recursive h1 h3 (.refl _)) fun v hv => Nat.le_of_eq (h4 r rfl v hv).symm
  | .array hd i as cs off on out, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    have ha := Exprs.outcome hS ho as hm.2.1 h2
    have hp := Expr.outcome? hS ho on hm.2.2 h3
    rcases Scan.outcome? hS ho i hm.1 h1 with ⟨e, s, hi, h7⟩ | ⟨l, h7, h8⟩
    · exact .err (.input (by rw [hi]; exact .head _) h7)
    · clear h1 h2 h3 hm
      match as, h4, cs, h5 with
      | [a], _, [c], _ =>
        have hc : ∀ {r : Asn} (_ : r ∈ l) (v j : Value), Supplied (i.elim [] (·.head.ids) ++ ([c].map (·.id) ++ (off.map (·.id)).toList)) (r.with (.of (c.id :: (off.map (·.id)).toList) [v, j])) :=
          fun hr v j => (h8 _ hr).append (.of (by cases off <;> simp))
        obtain ⟨res, h9, h10⟩ := unnest_run (M := M) (x := x) (o := o) (a := a) (cs := c.id :: (off.map (·.id)).toList) (on := on) (out := out) (l := l)
          (fun r hr => ha a (.head _) (.inl trivial) r (h8 r hr)) (fun p e r hr v j => hp p e _ (hc hr v j))
        cases res with
        | error e => exact .err (.arrayErr h7 h9)
        | ok k =>
          refine .pass (fun l' => .array h7 h9) h6 fun r hr => ?_
          obtain ⟨a, ha, v, j, rfl⟩ := h10 k rfl r hr
          exact hc ha v j
  | .grouping hd i ks as gs cs b, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact .body (Scan.outcome hS ho b hm h.1) .grouping .groupingErr h.2
  | .keyed hd s b, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact .body (Scan.outcome hS ho b hm h.1) .keyed .keyedErr h.2
  | .pivot hd i ks calls t vs cs, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨as, ha⟩ := Option.isSome_iff_exists.1 h.2.1
    have ht := Expr.outcome hS ho t hm.2.2.2.2.1 h.1.2.2.2.1
    have hv := Exprs.outcome hS ho vs hm.2.2.2.2.2 h.1.2.2.2.2
    obtain ⟨h1, h2⟩ := pivot_shape ha (r := Supplied i.head.ids) (Calls.outcome hS ho calls hm.2.2.2.1 h.1.2.2.1) fun v hv' q hq =>
      call_shape (by decide +kernel) (((hm.1 v hv').resolve_left (by decide +kernel)).resolve_left fun ⟨g, e⟩ => sameFn_inside g e) fun a ha => by
        have ha := (List.mem_filter.1 ha).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ht q hq
        · exact hv _ hv' (.inl trivial) q hq
    obtain ⟨res, h3, h4⟩ := aggregate_shape (h := hd) (Scan.outcome hS ho i hm.2.1 h.1.1) (Computed.outcome hS ho ks hm.2.2.1 h.1.2.1) h2 (h1 ▸ h.2.2)
    exact ⟨res, .pivot ha h3, h4⟩
  | .unpivot hd i vs c ls as ps n, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    refine unpivot_shape (project_shape (Scan.outcome hS ho i hm.1 h.1.1) (Computed.outcome hS ho ps hm.2 h.1.2) fun j hj => ?_) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    simp only [Head.ids, Head.cols, kept, List.filter_append, List.map_append, List.mem_append] at hj ⊢
    refine hj.imp id fun hj => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  | .sample hd i m z u, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨res, h4, h5⟩ := (Scan.outcome hS ho i hm h.1).supplied
    cases res with
    | error e => exact .err (.sampleErr h4)
    | ok l => exact .pass (fun l' => .sample h4 (.refl _)) h.2 (h5 l rfl)
  | .withs hd es q, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    exact .body (Scan.outcome (Entries.outcome ho es hS hm.1 h.1.1) ho q hm.2 h.1.2) .withs .withsErr h.2
  | .withRef hd n, _, h => by
    simp only [Scan.Fits] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨c, hc⟩ := lookup_there hS.2.2 h1
    obtain ⟨h4, h5⟩ := lookup_each (R := fun (e : Nat) (c : Scan × Asn × Ctx) => e = c.1.head.cols.length ∧ SRun M c.2.2 c.2.1 c.1) hS.2.2 h1 hc
    obtain ⟨res, h5, h6⟩ := h5.supplied
    cases res with
    | error e => exact .err (.withErr hc h5)
    | ok l =>
      obtain ⟨vs, h7, h8⟩ := rows_vals (ids := c.1.head.ids) (l := l) fun r hr => (h6 l rfl r hr).vals
      exact .rows (.withRef hc h5 h7 (.refl _)) fun v hv => by rw [h8 v hv]; rw [Head.ids, List.length_map, ← h4]; exact h2
  | .tvf hd n a rs out as is sig, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨res, h1⟩ := Args.outcome hS ho as hm.2 h.1
    cases res with
    | error e => exact .err (.tvfArgErr h1)
    | ok vs =>
      obtain ⟨res, h2⟩ := hm.1 vs h1.of
      cases res with
      | error e => exact .err (.tvfErr h1 h2)
      | ok t =>
        have h3 := h.2.1 vs t h1.of h2
        obtain ⟨rows, h4, h5⟩ := mapM_total (f := fun r : List Value => is.mapM (r[·]?)) (l := t) fun r hr => by
          obtain ⟨us, h, _⟩ := mapM_total (f := (r[·]?)) (l := is) fun i hi => ⟨_, List.getElem?_eq_getElem (h3 r hr ▸ h.2.2.1 i hi)⟩
          exact ⟨us, h⟩
        refine .rows (.tvf h1 h2 h3 h4 (.refl _)) fun v hv => ?_
        obtain ⟨r, _, e⟩ := h5 v hv
        exact Nat.le_trans h.2.2.2 (Nat.le_of_eq (Each.length (mapM_some.1 e)))
  | .orderBy hd i is, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    refine .sub (.head _) (Scan.outcome hS ho i hm h.1) fun l h4 h5 => ?_
    obtain ⟨k, h6⟩ := arranged_supplied ho h.2.1 h5
    exact .pass (fun l' => .orderBy h4 h6) h.2.2 fun r hr => h5 r (h6.1.mem_iff.1 hr)
  | .limit hd i c d, hm, h => by
    simp only [Scan.Meets] at hm
    simp only [Scan.Fits] at h
    obtain ⟨h1, ⟨n, hn⟩, ⟨m, hm'⟩, h2⟩ := h
    refine .sub (.head _) (Scan.outcome hS ho i hm h1) fun l h4 h5 => .pass (fun l' => .limit h4 hn hm') h2 fun r hr => h5 r ?_
    cases n with
    | none => exact List.mem_of_mem_drop hr
    | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
termination_by structural a => a

end

/-- **A query statement of which every part has a meaning has an outcome.**

題名: 使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある問い合わせ文には、結果かエラーがある

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `q` — 問い合わせ文 -/
theorem Stmt.outcome {q : Stmt} (hm : q.scan.Meets (.answered M T)) (h : q.Fits M T) : ∃ res, Stmt.Ev M T q res := by
  obtain ⟨res, h1, h2⟩ := (Scan.outcome (InSight.of_at T) (o := .empty) (fun _ hi => absurd hi List.not_mem_nil) q.scan hm h.1).supplied
  cases res with
  | error e => exact ⟨_, .err h1⟩
  | ok l =>
    obtain ⟨vs, h3, _⟩ := rows_vals (ids := q.output.map (·.2.id)) (l := l) fun r hr => Supplied.vals ((h2 l rfl r hr).mono fun i hi => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi; exact h.2 c hc)
    exact ⟨_, .rows h1 h3 (.refl _)⟩

/-! ## A function of the script -/

/-- 意味: テーブルを読めないこと。関数の本体を計算する場所である。 -/
def noTables : Tables := fun _ _ => False

/-- 意味: 関数の本体に、どの引数の値でも結果があると言えること。使うどの関数にも結果があり、どの部分の書き方にも意味があり、引数のほかの列とテーブルを読まない。 -/
def FunDef.Whole (M : Meaning) (d : FunDef) : Prop := d.body.Meets (.answered M noTables) ∧ d.body.Fits M (.of noTables) [] (d.params.map (·.id))

theorem FunDef.Whole.outcome {d : FunDef} (h : d.Whole M) {vs : List Value} (hl : vs.length = d.params.length) : ∃ res, d.Ev M vs res := by
  obtain ⟨res, h1⟩ := Expr.outcome (InSight.of_at noTables) (o := .empty) (fun _ hi => absurd hi List.not_mem_nil) d.body h.1 h.2 _ (Supplied.of (A := d.params.map (·.id)) (vs := vs) (by simp [hl]))
  exact ⟨res, hl, h1⟩

/-- **The outcomes of a call are those of the body.**

題名: スクリプトの関数の呼び出しに許される結果は、引数の値の上で本体を計算した結果と、同じである

変数:
* `M` — 関数の意味
* `V` — 変数の値と関数の定義
* `f` — 呼ぶ関数
* `d` — その定義
* `ps` — 値でない引数
* `t` — 呼び出しの型
* `vs` — 引数の値
* `res` — 結果 -/
theorem reading_scalar {V : Values} {f : Fn} {d : FunDef} (hd : definition V.defs f = some d) {ps t vs res} : (M.reading V).scalar f ps t vs res ↔ d.type = t ∧ d.Ev M vs res := by
  simp only [Meaning.reading, (definition_ok hd).1, hd]

/-- 意味: スクリプトの関数の定義（新しいものが先）のどの本体にも、それより前の定義の意味の下で、結果があると言えること。 -/
def WholeDefs (M : Meaning) : List (String × FunDef) → Prop
  | [] => True
  | d :: ds => d.2.Whole (M.define ds) ∧ WholeDefs M ds

/-- **A function whose body has a meaning has an outcome**, also where the body calls functions the script made before.

題名: どの関数の本体にも結果があると言えるなら、スクリプトの関数の呼び出しには、引数の数と型が定義と合うとき、どの引数の値でも結果がある

変数:
* `M` — スクリプトの関数を除く関数の意味
* `F` — スクリプトの関数の定義。新しいものが先
* `f` — 呼ぶ関数
* `d` — その定義
* `ps` — 値でない引数
* `vs` — 引数の値 -/
theorem define_outcome : ∀ {F : List (String × FunDef)} (_ : WholeDefs M F) {f : Fn} {d : FunDef} (_ : definition F f = some d) {ps} {vs : List Value} (_ : vs.length = d.params.length),
    ∃ res, (M.define F).scalar f ps d.type vs res
  | [], _, f, d, hd, _, _, _ => by unfold definition at hd; split at hd <;> cases hd
  | (n, e) :: F, h, f, d, hd, ps, vs, hl => by
    by_cases hn : answersTo n f.name = true
    · have h1 : definition [(n, e)] f = some d := by simpa [definition, List.find?_cons, hn] using hd
      have h2 : e = d := by unfold definition at h1; split at h1 <;> simp [hn] at h1; exact h1
      subst h2
      obtain ⟨res, h3⟩ := h.1.outcome hl
      exact ⟨res, (reading_scalar (V := ⟨_, [(n, e)]⟩) h1).2 ⟨rfl, h3⟩⟩
    · have hb : answersTo n f.name = false := by simpa using hn
      have h1 : definition [(n, e)] f = none := by unfold definition; split <;> simp [hb]
      have h2 : definition F f = some d := by simpa [definition, List.find?_cons, hb] using hd
      obtain ⟨res, h3⟩ := define_outcome h.2 h2 (ps := ps) hl
      exact ⟨res, by simpa only [Meaning.define, Meaning.reading, (definition_ok hd).1, h1] using h3⟩

/-- **So a call of such a function meets the condition on functions.**

題名: どの関数の本体にも結果があると言えるなら、引数の数が定義と合うスクリプトの関数の呼び出しは、「どの値でも結果がある」という条件を満たす

変数:
* `M` — スクリプトの関数を除く関数の意味
* `T` — 読めるテーブルの内容
* `F` — スクリプトの関数の定義。新しいものが先
* `f` — 呼ぶ関数
* `d` — その定義
* `as` — 引数 -/
theorem define_answered {F : List (String × FunDef)} (h : WholeDefs M F) {f : Fn} {d : FunDef} (hd : definition F f = some d) {as : List Expr} (hl : (valueArgs as).length = d.params.length) :
    (Asks.answered (M.define F) T).call f d.type as := .inr (.inr fun _ h1 => define_outcome h hd (h1.trans hl))

end Flowtract.GoogleSql.Tree
