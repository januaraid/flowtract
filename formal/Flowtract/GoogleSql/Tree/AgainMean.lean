import Flowtract.GoogleSql.Tree.Again
import Flowtract.GoogleSql.Tree.ArrayOnMean
import Flowtract.GoogleSql.Tree.Script.Eval

/-!
# Flowtract.GoogleSql.Tree.AgainMean — a join with an item computed again loses no outcome

`Again.Ev` states what the documentation permits for a join of which an item is computed again for every row of the other one. Every such outcome is one of the scan
`Tree.againScan` writes (`againScan_all`), and so is every outcome of the join with each item computed once (`again_once`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open UnnestOn (Moved inside_to params_at keep_error)
open Build

variable {M : Meaning}

/-! ## Names that are not used make no difference -/

/-- 意味: 2 つの場所の違いが、`N` の名前の `WITH` だけであること。 -/
def Ctx.Off (M : Meaning) (N : String → Prop) (x x' : Ctx) : Prop :=
  x.tables = x'.tables ∧ ∀ n, ¬ N n → match x.withs.lookup n, x'.withs.lookup n with
    | none, none => True
    | some (s, o, y), some (s', o', y') => s.head = s'.head ∧ ∀ res, Scan.Ev M y o s res ↔ Scan.Ev M y' o' s' res
    | _, _ => False

theorem Ctx.Off.symm {N : String → Prop} {x x' : Ctx} (h : Ctx.Off M N x x') : Ctx.Off M N x' x := by
  refine ⟨h.1.symm, fun n hn => ?_⟩
  have := h.2 n hn
  revert this
  cases x.withs.lookup n <;> cases x'.withs.lookup n
  · exact id
  · exact id
  · exact id
  · exact fun h => ⟨h.1.symm, fun res => (h.2 res).symm⟩

theorem Ctx.Off.add {N : String → Prop} {x x' : Ctx} (h : Ctx.Off M N x x') (n : String) {s s' : Scan} (hs : Scan.Same M x x' s s') (o : Asn) :
    Ctx.Off M N (x.add n s o) (x'.add n s' o) := by
  refine ⟨h.1, fun m hm => ?_⟩
  by_cases e : m = n
  · subst e
    simp only [Ctx.add, Ctx.withs, List.lookup_cons, beq_self_eq_true]
    exact ⟨hs.head, fun res => hs.ev o res⟩
  · have := h.2 m hm
    simpa only [Ctx.add, Ctx.withs, List.lookup_cons, beq_eq_false_iff_ne.2 e] using this

theorem Ctx.Off.bind {N : String → Prop} {x x' : Ctx} (h : Ctx.Off M N x x') (rows : List (List Value)) : Ctx.Off M N (x.bind rows) (x'.bind rows) :=
  ⟨congrArg (fun T : Tables => fun n r => if n = Core.workName then r = Except.ok (rows.map fun (v : List Value) (i : Nat) => v[i]?) else T n r) h.1, h.2⟩

/-- A place with one more name. -/
theorem Ctx.off_add {x : Ctx} {n : String} {s : Scan} {o : Asn} : Ctx.Off M (· = n) x (x.add n s o) := by
  refine ⟨rfl, fun m hm => ?_⟩
  obtain ⟨T, W⟩ := x
  simp only [Ctx.add, Ctx.withs, List.lookup_cons, beq_eq_false_iff_ne.2 hm]
  cases W.lookup m with
  | none => trivial
  | some y => exact ⟨rfl, fun _ => .rfl⟩

theorem withRef_off {N : String → Prop} (h : Head) {n : String} {x x' : Ctx} (hx : Ctx.Off M N x x') (hn : ¬ N n) : Scan.Same M x x' (.withRef h n) (.withRef h n) := by
  have key : ∀ {x x' : Ctx}, Ctx.Off M N x x' → ∀ o res, Scan.Ev M x o (.withRef h n) res → Scan.Ev M x' o (.withRef h n) res := by
    intro x x' hx o res hv
    cases hv with
    | withRef h1 h2 h3 h4 =>
      have hn := hx.2 n hn
      rw [h1] at hn
      cases h5 : x'.withs.lookup n with
      | none => rw [h5] at hn; exact hn.elim
      | some y => rw [h5] at hn; exact .withRef h5 ((hn.2 _).1 h2) (hn.1 ▸ h3) h4
    | withErr h1 h2 =>
      have hn := hx.2 n hn
      rw [h1] at hn
      cases h5 : x'.withs.lookup n with
      | none => rw [h5] at hn; exact hn.elim
      | some y => rw [h5] at hn; exact .withErr h5 ((hn.2 _).1 h2)
    | input hm _ => cases hm
  exact .of rfl (key hx) (key hx.symm)

/-- None of the names `N` is used. -/
def Clear (N : String → Prop) (us : List Dep) : Prop := ∀ n, .name n ∈ us → ¬ N n

variable {N : String → Prop}

theorem Clear.left {us vs : List Dep} (h : Clear N (us ++ vs)) : Clear N us := fun n hn => h n (List.mem_append_left _ hn)
theorem Clear.right {us vs : List Dep} (h : Clear N (us ++ vs)) : Clear N vs := fun n hn => h n (List.mem_append_right _ hn)
theorem Clear.tail {u : Dep} {us : List Dep} (h : Clear N (u :: us)) : Clear N us := fun n hn => h n (List.mem_cons_of_mem _ hn)

mutual
theorem Expr.off : ∀ (a : Expr) {x x' : Ctx}, Clear N a.deps → Ctx.Off M N x x' → Expr.Same M x x' a a
  | .lit t l e i, _, _, _, _ => lit_same t l e i
  | .col c b, _, _, _, _ => col_same c b
  | .call f t as, _, _, c, h => call_same f t (Exprs.off as (by unfold Expr.deps at c; exact c.tail) h)
  | .cast t a s, _, _, c, h => cast_same t s (Expr.off a (by unfold Expr.deps at c; exact c) h)
  | .makeStruct t as, _, _, c, h => makeStruct_same t (Exprs.off as (by unfold Expr.deps at c; exact c) h)
  | .getField t a i, _, _, c, h => getField_same t i (Expr.off a (by unfold Expr.deps at c; exact c) h)
  | .withExpr t vs a b, _, _, c, h => withExpr_same t vs a (Expr.off b (by unfold Expr.deps at c; exact c) h)
  | .subquery t k ps none s, _, _, c, h => subquery_same t k ps (i := none) (i' := none) trivial (Scan.off s (by unfold Expr.deps at c; exact c) h)
  | .subquery t k ps (some a) s, _, _, c, h =>
    subquery_same t k ps (i := some a) (i' := some a) (Expr.off a (by unfold Expr.deps at c; exact c.left) h) (Scan.off s (by unfold Expr.deps at c; exact c.right) h)
theorem Exprs.off : ∀ (as : List Expr) {x x' : Ctx}, Clear N (Exprs.deps as) → Ctx.Off M N x x' → Each (Expr.Same M x x') as as
  | [], _, _, _, _ => trivial
  | a :: as, _, _, c, h => ⟨Expr.off a (by unfold Exprs.deps at c; exact c.left) h, Exprs.off as (by unfold Exprs.deps at c; exact c.right) h⟩
theorem Expr.off? : ∀ (a : Option Expr) {x x' : Ctx}, Clear N (Expr.deps? a) → Ctx.Off M N x x' → OptSame (Expr.Same M x x') a a
  | none, _, _, _, _ => trivial
  | some a, _, _, c, h => Expr.off a (by unfold Expr.deps? at c; exact c) h
theorem Computed.off : ∀ (cs : List (Col × Expr)) {x x' : Ctx}, Clear N (Computed.deps cs) → Ctx.Off M N x x' → ComputedSame M x x' cs cs
  | [], _, _, _, _ => trivial
  | (_, a) :: as, _, _, c, h => ⟨⟨rfl, Expr.off a (by unfold Computed.deps at c; exact c.left) h⟩, Computed.off as (by unfold Computed.deps at c; exact c.right) h⟩
theorem Aggs.off : ∀ (as : List (Col × Agg)) {x x' : Ctx}, Clear N (Aggs.deps as) → Ctx.Off M N x x' → AggsSame M x x' as as
  | [], _, _, _, _ => trivial
  | (_, .mk f t as d n hv is l) :: rest, _, _, c, h =>
    ⟨⟨rfl, agg_same f t d n hv is l (Exprs.off as (by unfold Aggs.deps at c; exact c.tail.left) h)⟩, Aggs.off rest (by unfold Aggs.deps at c; exact c.tail.right) h⟩
theorem Calls.off : ∀ (as : List Agg) {x x' : Ctx}, Clear N (Calls.deps as) → Ctx.Off M N x x' → Each (Agg.Alike M x x') as as
  | [], _, _, _, _ => trivial
  | .mk _ _ as _ _ _ _ _ :: rest, _, _, c, h =>
    ⟨⟨_, rfl, Exprs.off as (by unfold Calls.deps at c; exact c.tail.left) h⟩, Calls.off rest (by unfold Calls.deps at c; exact c.tail.right) h⟩
theorem Wins.off : ∀ (as : List (Col × Win)) {x x' : Ctx}, Clear N (Wins.deps as) → Ctx.Off M N x x' → WinsSame M x x' as as
  | [], _, _, _, _ => trivial
  | (_, .mk _ _ as _ _ _) :: rest, _, _, c, h =>
    ⟨⟨rfl, _, rfl, Exprs.off as (by unfold Wins.deps at c; exact c.tail.left) h⟩, Wins.off rest (by unfold Wins.deps at c; exact c.tail.right) h⟩
theorem Groups.off : ∀ (gs : List WinGroup) {x x' : Ctx}, Clear N (Groups.deps gs) → Ctx.Off M N x x' → Each (WinGroup.Same M x x') gs gs
  | [], _, _, _, _ => trivial
  | .mk _ _ fs :: rest, _, _, c, h => ⟨⟨rfl, rfl, Wins.off fs (by unfold Groups.deps at c; exact c.left) h⟩, Groups.off rest (by unfold Groups.deps at c; exact c.right) h⟩
theorem TvfArgs.off : ∀ (as : List TvfArg) {x x' : Ctx}, Clear N (TvfArgs.deps as) → Ctx.Off M N x x' → Each (TvfArg.Same M x x') as as
  | [], _, _, _, _ => trivial
  | .scalar a :: as, _, _, c, h => ⟨Expr.off a (by unfold TvfArgs.deps at c; exact c.left) h, TvfArgs.off as (by unfold TvfArgs.deps at c; exact c.right) h⟩
  | .relation s _ :: as, _, _, c, h => ⟨⟨Scan.off s (by unfold TvfArgs.deps at c; exact c.left) h, rfl⟩, TvfArgs.off as (by unfold TvfArgs.deps at c; exact c.right) h⟩
  | .model _ _ :: as, _, _, c, h => ⟨⟨rfl, rfl⟩, TvfArgs.off as (by unfold TvfArgs.deps at c; exact c) h⟩
theorem Entries.off : ∀ (es : List (String × Scan)) {x x' : Ctx}, Clear N (Entries.deps es) → Ctx.Off M N x x' → ∀ o, Ctx.Off M N (x.addAll o es) (x'.addAll o es)
  | [], _, _, _, h, _ => h
  | (n, s) :: es, _, _, c, h, o => Entries.off es (by unfold Entries.deps at c; exact c.right) (h.add n (Scan.off s (by unfold Entries.deps at c; exact c.left) h) o) o
theorem Inputs.off : ∀ (is : List (Scan × List Col)) {x x' : Ctx}, Clear N (Inputs.deps is) → Ctx.Off M N x x' → InputsSame M x x' is is
  | [], _, _, _, _ => trivial
  | (s, _) :: is, _, _, c, h => ⟨⟨Scan.off s (by unfold Inputs.deps at c; exact c.left) h, rfl⟩, Inputs.off is (by unfold Inputs.deps at c; exact c.right) h⟩
theorem Scan.off? : ∀ (s : Option Scan) {x x' : Ctx}, Clear N (Scan.deps? s) → Ctx.Off M N x x' → OptSame (Scan.Same M x x') s s
  | none, _, _, _, _ => trivial
  | some s, _, _, c, h => Scan.off s (by unfold Scan.deps? at c; exact c) h
/-- **A scan means the same under other queries of names it does not use.** -/
theorem Scan.off : ∀ (s : Scan) {x x' : Ctx}, Clear N s.deps → Ctx.Off M N x x' → Scan.Same M x x' s s
  | .singleRow hd, _, _, _, h => singleRow_same hd h.1
  | .table hd n a is, _, _, _, h => table_same hd n a is h.1
  | .filter hd i p, _, _, c, h => by unfold Scan.deps at c; exact filter_same hd (Scan.off i c.left h) (Expr.off p c.right h)
  | .project hd cs i, _, _, c, h => by unfold Scan.deps at c; exact project_same hd (Scan.off i c.left h) (Computed.off cs c.right h)
  | .join hd k l r on u, _, _, c, h => by
    unfold Scan.deps at c; exact joined_same hd k u (Scan.off l c.left h) (Scan.off r c.right.left h) (Expr.off? on c.right.right h)
  | .aggregate hd i ks as, _, _, c, h => by
    unfold Scan.deps at c; exact aggregate_same hd (Scan.off i c.left h) (Computed.off ks c.right.left h) (Aggs.off as c.right.right h)
  | .grouping hd i ks as gs cs b, _, _, c, h => by unfold Scan.deps at c; exact grouping_same hd i ks as gs cs (Scan.off b c h)
  | .keyed hd s b, _, _, c, h => by unfold Scan.deps at c; exact keyed_same hd s (Scan.off b c h)
  | .analytic hd i gs, _, _, c, h => by unfold Scan.deps at c; exact analytic_same hd (Scan.off i c.left h) (Groups.off gs c.right h)
  | .setOp hd k is, _, _, c, h => by unfold Scan.deps at c; exact setOp_same hd k (Inputs.off is c h)
  | .array hd i as es off on out, _, _, c, h => by
    unfold Scan.deps at c; exact array_same hd es off out (Scan.off? i c.left h) (Exprs.off as c.right.left h) (Expr.off? on c.right.right h)
  | .withs hd es q, _, _, c, h => by unfold Scan.deps at c; exact withs_same hd fun o => Scan.off q c.right (Entries.off es c.left h o)
  | .withRef hd n, _, _, c, h => by unfold Scan.deps at c; exact withRef_off hd h (c n (List.mem_singleton_self _))
  | .recursive hd b st, _, _, c, h => by
    unfold Scan.deps at c; exact recursive_same hd (Inputs.off b c.left h) fun rows => Inputs.off st c.right (h.bind rows)
  | .recursiveRef hd, _, _, _, h => recursiveRef_same hd h.1
  | .tvf hd n a rs out as is sig, _, _, c, h => by unfold Scan.deps at c; exact tvf_same hd n a rs out is sig (TvfArgs.off as c.tail h)
  | .pivot hd i ks calls t vs cs, _, _, c, h => by
    unfold Scan.deps at c
    exact pivot_same hd cs (Scan.off i c.left h) (Computed.off ks c.right.left h) (Calls.off calls c.right.right.left h) (Expr.off t c.right.right.right.left h)
      (Exprs.off vs c.right.right.right.right h)
  | .unpivot hd i vs c' ls as ps n, _, _, c, h => by
    unfold Scan.deps at c; exact unpivot_same hd vs c' ls as n (Scan.off i c.left h) (Computed.off ps c.right h)
  | .sample hd i m z u, _, _, c, h => by unfold Scan.deps at c; exact sample_same hd m z u (Scan.off i c.tail h)
  | .orderBy hd i is, _, _, c, h => by unfold Scan.deps at c; exact orderBy_same hd is (Scan.off i c h)
  | .limit hd i c' d, _, _, c, h => by unfold Scan.deps at c; exact limit_same hd c' d (Scan.off i c h)
end

/-! ## What the documentation permits -/

/-- 意味: `FROM` の項目 `s` を 1 度計算した結果。行が持つのは、項目の列だけである。 -/
inductive Item.Ev (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) : Except Err (List Asn) → Prop
  | rows {l vs l'} : Scan.Ev M x o s (.ok l) → l.mapM (Asn.vals · s.head.ids) = some vs → l'.Perm (vs.map (Asn.of s.head.ids)) → Item.Ev M x o s (.ok l')
  | err {e} : Scan.Ev M x o s (.error e) → Item.Ev M x o s (.error e)

/-- 意味: 行の並び `as` のそれぞれについて、項目 `b` を計算し直し、条件 `on` に合う行と組にしたもの。`keep` なら、相手の無い行を、NULL の行と組にして残す。 -/
inductive Driven.Ev (M : Meaning) (x : Ctx) (o : Asn) (b : Scan) (on : Expr) (keep : Bool) : List Asn → Except Err (List Asn) → Prop
  | nil : Driven.Ev M x o b on keep [] (.ok [])
  | cons {r rs bs k l} : Item.Ev M x o b (.ok bs) → Keep.Ev M x o (some on) (bs.map r.with) (.ok k) → Driven.Ev M x o b on keep rs (.ok l) →
      Driven.Ev M x o b on keep (r :: rs) (.ok ((if k.isEmpty && keep then [r.with (nullRow b.head)] else k) ++ l))
  | err {r rs e} : r ∈ rs → Item.Ev M x o b (.error e) → Driven.Ev M x o b on keep rs (.error e)
  | onErr {r rs bs e} : r ∈ rs → Item.Ev M x o b (.ok bs) → Keep.Ev M x o (some on) (bs.map r.with) (.error e) → Driven.Ev M x o b on keep rs (.error e)

/-- **A join in which the item `b` is computed again for every row of the item `a`.** `b` may be computed, and may fail, where `a` has no row, too.

意味: 項目 `a` の行ごとに項目 `b` を計算し直す結合に許される結果。`keep` は、相手の無い `a` の行を残すかどうか。 -/
inductive Again.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (a b : Scan) (on : Expr) (keep : Bool) : Except Err (List Asn) → Prop
  | rows {as l bs l'} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keep as (.ok l) → Item.Ev M x o b (.ok bs) → l'.Perm (l.map (Asn.only h.ids)) →
      Again.Ev M x o h a b on keep (.ok l')
  | itemErr {e} : Item.Ev M x o a (.error e) → Again.Ev M x o h a b on keep (.error e)
  | drivenErr {as e} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keep as (.error e) → Again.Ev M x o h a b on keep (.error e)
  | restErr {as e} : Item.Ev M x o a (.ok as) → Item.Ev M x o b (.error e) → Again.Ev M x o h a b on keep (.error e)

/-! ## The scan that is written -/

/-- 意味: 列 `ids` の値の並び。 -/
abbrev Vals (ids : List ColId) := {vs : List Value // vs.length = ids.length}

abbrev Vals.row {ids : List ColId} (v : Vals ids) : Asn := .of ids v.1

theorem mapM_vals {ids : List ColId} : ∀ {l : List Asn} {vs : List (List Value)}, l.mapM (Asn.vals · ids) = some vs → ∃ ws : List (Vals ids), vs = ws.map (·.1)
  | [], _, h => by cases h; exact ⟨[], rfl⟩
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    cases h1 : a.vals ids with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : l.mapM (Asn.vals · ids) with
      | none => rw [h1, h2] at h; cases h
      | some vs =>
        rw [h1, h2] at h; cases h
        obtain ⟨ws, rfl⟩ := mapM_vals h2
        exact ⟨⟨v, (Core.Each.length (each_mapM.1 h1)).symm⟩ :: ws, rfl⟩

theorem Item.Ev.vals {x : Ctx} {o : Asn} {s : Scan} {l : List Asn} (h : Item.Ev M x o s (.ok l)) : ∃ ws : List (Vals s.head.ids), l = ws.map (·.row) := by
  cases h with | rows h1 h2 h3 =>
  obtain ⟨ws, rfl⟩ := mapM_vals h2
  obtain ⟨m, rfl, -⟩ := UnnestOn.perm_map_inv (f := fun v : Vals s.head.ids => v.row) h3 (by rw [List.map_map]; rfl)
  exact ⟨m, rfl⟩

theorem Item.Ev.same {x x' : Ctx} {o : Asn} {s : Scan} {res} (hs : Scan.Same M x x' s s) (h : Item.Ev M x o s res) : Item.Ev M x' o s res := by
  cases h with
  | rows h1 h2 h3 => exact .rows ((hs.ev ..).1 h1) h2 h3
  | err h1 => exact .err ((hs.ev ..).1 h1)

theorem kept_cols (h : Head) : kept h.cols = h.cols := List.filter_eq_self.2 fun _ hc => (List.mem_filter.1 hc).2

theorem cols_ids (h : Head) : Head.ids ⟨h.cols, false, []⟩ = h.ids := by unfold Head.ids; rw [show Head.cols ⟨h.cols, false, []⟩ = h.cols from kept_cols h]

theorem kept_append (a b : List Col) : kept (a ++ b) = kept a ++ kept b := List.filter_append ..

theorem append_ids (a b : Head) : Head.ids ⟨a.cols ++ b.cols, false, []⟩ = a.ids ++ b.ids := by
  unfold Head.ids; rw [show Head.cols ⟨a.cols ++ b.cols, false, []⟩ = kept (a.cols ++ b.cols) from rfl, kept_append, kept_cols, kept_cols, List.map_append]

/-- Reading a named item is an evaluation of it. -/
theorem named_ev {x y : Ctx} {o q : Asn} {s : Scan} {n : String} (hy : y.withs.lookup n = some (s, o, x)) {res} (h : Item.Ev M x o s res) : Scan.Ev M y q (s.named n) res := by
  cases h with
  | rows h1 h2 h3 => exact .withRef hy h1 h2 (by rw [cols_ids]; exact h3)
  | err h1 => exact .withErr hy h1

theorem of_there {ids : List ColId} {vs : List Value} (hl : vs.length = ids.length) {i : ColId} (hi : i ∈ ids) : ∃ v, Asn.of ids vs i = some v := by
  induction ids generalizing vs with
  | nil => cases hi
  | cons j ids ih =>
    cases vs with
    | nil => cases hl
    | cons v vs =>
      unfold Asn.of
      split
      · exact ⟨_, rfl⟩
      · next e => exact ih (Nat.succ.inj hl) ((List.mem_cons.1 hi).resolve_left e)

theorem cols_ev {x : Ctx} {q r : Asn} : ∀ {cs : List Col} {vs : List Value}, r.vals (cs.map (·.id)) = some vs → Exprs.Ev M x q r (cs.map (.col · false)) (.ok vs)
  | [], _, h => by cases h; exact .nil
  | c :: cs, _, h => by
    unfold Asn.vals at h
    rw [List.map_cons, List.mapM_cons] at h
    cases h1 : r c.id with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : (cs.map (·.id)).mapM r with
      | none => rw [h1, h2] at h; cases h
      | some vs => rw [h1, h2] at h; cases h; exact .cons (.col h1) (cols_ev h2)

/-- The fields of the row of an item, or NULLs. -/
theorem fields_ev {x : Ctx} {q r : Asn} {v : Col} {w : Option (List Value)} (hr : r v.id = some (w.map .struct)) : ∀ {cs : List Col} {k : Nat} {vs : List Value},
    vs.length = cs.length → (∀ u, w = some u → u.drop k = vs) → (w = none → vs = cs.map fun _ => none) →
    Exprs.Ev M x q r ((cs.zipIdx k).map fun c => .getField c.1.type (.col v false) c.2) (.ok vs)
  | [], _, [], _, _, _ => .nil
  | c :: cs, k, u :: us, hl, h1, h2 => by
    rw [List.zipIdx_cons, List.map_cons]
    refine .cons ?_ (fields_ev hr (Nat.succ.inj hl) (fun z hz => by rw [← List.tail_drop, h1 z hz]; rfl) fun hw => (List.cons.inj (h2 hw)).2)
    cases w with
    | none => rw [(List.cons.inj (h2 rfl)).1]; exact .getNull (.col hr)
    | some z =>
      refine .getField (.col hr) ?_
      have := h1 z rfl
      rw [← List.head?_drop, this]; rfl

theorem blanks_ev {x : Ctx} {q r : Asn} : ∀ cs : List Col, Exprs.Ev M x q r (cs.map nullOf) (.ok (cs.map fun _ => none))
  | [] => .nil
  | _ :: cs => .cons (.lit rfl) (blanks_ev cs)

/-- Columns with one outcome on every row. -/
theorem computed_all {ι : Type} {x : Ctx} {o : Asn} {cs : List (Col × Expr)} {f : ι → Asn} {g : ι → List Value} :
    ∀ {l : List ι}, (∀ e ∈ l, Exprs.Ev M x o (f e) (cs.map (·.2)) (.ok (g e))) → Computed.Ev M x o cs (l.map f) (.ok (l.map fun e => (f e).with (.of (cs.map (·.1.id)) (g e))))
  | [], _ => .nil
  | e :: _, h => .cons (h e (List.mem_cons_self ..)) (computed_all fun e he => h e (List.mem_cons_of_mem _ he))

theorem keep_map {ι : Type} {x y : Ctx} {o₁ o₂ : Asn} {p₁ p₂ : Expr} {f g : ι → Asn} : ∀ {l : List ι}, (∀ e ∈ l, ∀ res, Expr.Ev M x o₁ (f e) p₁ res → Expr.Ev M y o₂ (g e) p₂ res) →
    (∀ {k}, Keep.Ev M x o₁ (some p₁) (l.map f) (.ok k) → ∃ es : List ι, k = es.map f ∧ (∀ e ∈ es, e ∈ l) ∧ Keep.Ev M y o₂ (some p₂) (l.map g) (.ok (es.map g)))
  | [], _, _, h' => by cases h'; exact ⟨[], rfl, fun _ h => h, .nil⟩
  | e :: l, h, _, h' => by
    have ht := @keep_map _ x y o₁ o₂ p₁ p₂ f g l fun e he => h e (List.mem_cons_of_mem _ he)
    have hh := h e (List.mem_cons_self ..)
    cases h' with
    | yes h1 h2 =>
      obtain ⟨es, rfl, h3, h4⟩ := ht h2
      exact ⟨e :: es, rfl, fun a ha => (List.mem_cons.1 ha).elim (· ▸ List.mem_cons_self ..) fun ha => List.mem_cons_of_mem _ (h3 a ha), .yes (hh _ h1) h4⟩
    | no h1 h5 h2 =>
      obtain ⟨es, rfl, h3, h4⟩ := ht h2
      exact ⟨es, rfl, fun a ha => List.mem_cons_of_mem _ (h3 a ha), .no (hh _ h1) h5 h4⟩

theorem keep_map_error {ι : Type} {x y : Ctx} {o₁ o₂ : Asn} {p₁ p₂ : Expr} {f g : ι → Asn} {l : List ι} (h : ∀ e ∈ l, ∀ res, Expr.Ev M x o₁ (f e) p₁ res → Expr.Ev M y o₂ (g e) p₂ res)
    {e : Err} (h' : Keep.Ev M x o₁ (some p₁) (l.map f) (.error e)) : Keep.Ev M y o₂ (some p₂) (l.map g) (.error e) := by
  obtain ⟨r, hr, h1⟩ := keep_error h'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  exact .err (List.mem_map_of_mem hi) (h i hi _ h1)

/-! ## The condition inside a subquery -/

section
variable {x y : Ctx} {o q : Asn} {on : Expr} {here : List ColId}

/-- The columns the condition reads beside those of the item are there. -/
theorem params_there {r : Asn} (h : ∀ c ∈ on.around, outside here c = true → ∃ v, (if c.2 then o c.1.id else r c.1.id) = some v) :
    ∃ q, Params o r (condReads here on) q := by
  have : ∀ {ps : List (Col × Bool)}, (∀ c ∈ ps, ∃ v, (if c.2 then o c.1.id else r c.1.id) = some v) → ∃ vs, ps.mapM (fun c => if c.2 then o c.1.id else r c.1.id) = some vs := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons c ps ih =>
      intro h
      obtain ⟨v, hv⟩ := h c (List.mem_cons_self ..)
      obtain ⟨vs, hvs⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      exact ⟨v :: vs, by rw [List.mapM_cons, hv, hvs]; rfl⟩
  obtain ⟨vs, hvs⟩ := this (ps := condReads here on) fun c hc => by
    have := List.mem_filter.1 (List.mem_eraseDups.1 hc)
    exact h c this.1 this.2
  exact ⟨_, vs, hvs, rfl⟩

end

/-! ## The rows -/

theorem of_out : ∀ {ids : List ColId} {vs : List Value} {i : ColId}, i ∉ ids → Asn.of ids vs i = none
  | [], _, _, _ => by unfold Asn.of; rfl
  | j :: ids, [], _, _ => by unfold Asn.of; rfl
  | j :: ids, v :: vs, i, h => by
    unfold Asn.of
    rw [ite_eq_right (by rintro rfl; exact h (List.mem_cons_self ..))]
    exact of_out fun hi => h (List.mem_cons_of_mem _ hi)

theorem of_join {a b : List ColId} {u w : List Value} (hu : u.length = a.length) (hn : (a ++ b).Nodup) :
    Asn.of (a ++ b) (u ++ w) = (Asn.of a u).with (Asn.of b w) := by
  induction a generalizing u with
  | nil =>
    cases u with
    | nil => funext i; simp [Asn.with, Asn.of, Asn.empty]
    | cons => cases hu
  | cons j a ih =>
    cases u with
    | nil => cases hu
    | cons z u =>
      have hn := List.nodup_cons.1 hn
      funext i
      have h := congrFun (ih (Nat.succ.inj hu) hn.2) i
      simp only [List.cons_append, Asn.of, Asn.with] at h ⊢
      split
      · next e => subst e; rw [of_out fun hb => hn.1 (List.mem_append_right _ hb)]; rfl
      · exact h

theorem row_only {ids : List ColId} (e : Vals ids) : e.row.only ids = e.row := by
  funext i
  unfold Asn.only
  split
  · rfl
  · next h => exact (of_out h).symm

theorem again_vals {ids : List ColId} (hn : ids.Nodup) : ∀ ws : List (Vals ids), (ws.map (·.row)).mapM (Asn.vals · ids) = some (ws.map (·.1))
  | [] => rfl
  | w :: ws => by rw [List.map_cons, List.mapM_cons, of_vals hn w.2.symm, again_vals hn ws]; rfl

/-- 意味: 列 `ids` がすべて NULL の行。 -/
def nulls (ids : List ColId) : Vals ids := ⟨ids.map fun _ => none, by simp⟩

/-- 意味: `drivers` の行。`a` の行か、`a` に行が無いときの 1 行。 -/
def driver {ids : List ColId} (f : Col) : Option (Vals ids) → Asn
  | some r => r.row.with (.of [f.id] [some (.bool true)])
  | none => (nulls ids).row.with (.of [f.id] [none])

theorem driver_f {ids : List ColId} {f : Col} (d : Option (Vals ids)) : driver f d f.id = some (d.elim none fun _ => some (.bool true)) := by
  cases d <;> simp [driver, Asn.with, Asn.of]

theorem driver_other {ids : List ColId} {f : Col} (r : Vals ids) {i : ColId} (h : i ≠ f.id) : driver f (some r) i = r.row i := by
  simp [driver, Asn.with, Asn.of, h, Asn.empty]

theorem driver_there {ids : List ColId} {f : Col} (d : Option (Vals ids)) {i : ColId} (h : i ∈ ids) : ∃ w, driver f d i = some w := by
  by_cases e : i = f.id
  · exact ⟨_, e ▸ driver_f d⟩
  · cases d with
    | some r => obtain ⟨w, hw⟩ := of_there r.2 h; exact ⟨w, by rw [driver_other r e]; exact hw⟩
    | none => obtain ⟨w, hw⟩ := of_there (nulls ids).2 h; exact ⟨w, by simp [driver, Asn.with, Asn.of, e, Asn.empty, Vals.row, hw]⟩

/-- What the pass has checked, and what the name of the item computed again stands for. `x`: the place of the join; `y`: that inside its WITH. -/
structure AgainPlaced (M : Meaning) (x y : Ctx) (o : Asn) (a b : Scan) (nb : String) (on : Expr) (f v : Col) : Prop where
  left : ∀ {res}, Scan.Ev M x o a res → Scan.Ev M y o a res
  right : ∀ {q res}, Item.Ev M x o b res → Scan.Ev M y q (b.named nb) res
  cond : Expr.Same M x y on on
  ids : (a.head.ids ++ b.head.ids).Nodup
  newF : f.id ∉ a.head.ids ++ b.head.ids
  newV : v.id ∉ a.head.ids ++ b.head.ids
  apartV : v.id ≠ f.id
  typeF : f.type = boolT
  type : v.type = elementRow b.head.cols
  readsB : ((condReads b.head.ids (onThere f on)).map (·.1.id)).Nodup
  reads : ∀ c ∈ on.around, c.2 = false ∧ c.1.id ∈ a.head.ids ++ b.head.ids

section
variable {x y : Ctx} {o : Asn} {a b : Scan} {nb : String} {on : Expr} {f v : Col}

theorem AgainPlaced.idsB (hp : AgainPlaced M x y o a b nb on f v) : b.head.ids.Nodup := (List.nodup_append.1 hp.ids).2.1
theorem AgainPlaced.idsA (hp : AgainPlaced M x y o a b nb on f v) : a.head.ids.Nodup := (List.nodup_append.1 hp.ids).1

theorem AgainPlaced.sql (hp : AgainPlaced M x y o a b nb on f v) : v.type.sql?.isSome = true := by
  rw [hp.type]; exact UnnestOn.elementRow_sql (List.all_eq_true.2 fun _ hc => (List.mem_filter.1 hc).2)
theorem AgainPlaced.sqlF (hp : AgainPlaced M x y o a b nb on f v) : f.type.sql?.isSome = true := by rw [hp.typeF]; decide

theorem ids_and {cs : List Col} {c : Col} (h : c.type.sql?.isSome = true) : Head.ids ⟨cs ++ [c], false, []⟩ = Head.ids ⟨cs, false, []⟩ ++ [c.id] := by
  unfold Head.ids
  rw [show Head.cols ⟨cs ++ [c], false, []⟩ = kept (cs ++ [c]) from rfl, kept_append, List.map_append]
  simp [kept, h, Head.cols]

theorem ids_one {c : Col} (h : c.type.sql?.isSome = true) : Head.ids ⟨[c], false, []⟩ = [c.id] := by simp [Head.ids, Head.cols, kept, h]

theorem AgainPlaced.idsF (hp : AgainPlaced M x y o a b nb on f v) : Head.ids ⟨a.head.cols ++ [f], false, []⟩ = a.head.ids ++ [f.id] := by rw [ids_and hp.sqlF, cols_ids]
theorem AgainPlaced.idsV (hp : AgainPlaced M x y o a b nb on f v) : Head.ids ⟨a.head.cols ++ [f] ++ [v], false, []⟩ = a.head.ids ++ [f.id] ++ [v.id] := by
  rw [ids_and hp.sql, hp.idsF]

/-! ## The rows of the other item -/

theorem of_vals_at {r : Asn} : ∀ {ids : List ColId} {u : List Value}, r.vals ids = some u → ∀ i ∈ ids, Asn.of ids u i = r i
  | [], _, _, _, hi => by cases hi
  | j :: ids, _, h, i, hi => by
    unfold Asn.vals at h
    rw [List.mapM_cons] at h
    cases h1 : r j with
    | none => rw [h1] at h; cases h
    | some w =>
      cases h2 : ids.mapM r with
      | none => rw [h1, h2] at h; cases h
      | some u =>
        rw [h1, h2] at h; cases h
        simp only [Asn.of]
        split
        · next e => rw [e, h1]
        · next e => exact of_vals_at (r := r) h2 i ((List.mem_cons.1 hi).resolve_left e)

theorem vals_rows {f : Col} {ids : List ColId} (hf : f.id ∉ ids) : ∀ {l : List Asn} {vs : List (List Value)}, l.mapM (Asn.vals · ids) = some vs →
    l.map (fun r => (r.with (.of [f.id] [some (.bool true)])).only (ids ++ [f.id])) = vs.map fun u => (Asn.of ids u).with (.of [f.id] [some (.bool true)])
  | [], _, h => by cases h; rfl
  | r :: l, _, h => by
    rw [List.mapM_cons] at h
    cases h1 : r.vals ids with
    | none => rw [h1] at h; cases h
    | some u =>
      cases h2 : l.mapM (Asn.vals · ids) with
      | none => rw [h1, h2] at h; cases h
      | some vs =>
        rw [h1, h2] at h; cases h
        rw [List.map_cons, List.map_cons, vals_rows hf h2]
        congr 1
        funext i
        by_cases e : i = f.id
        · simp [Asn.only, Asn.with, Asn.of, e]
        · by_cases hi : i ∈ ids
          · simp [Asn.only, Asn.with, Asn.of, e, hi, Asn.empty, of_vals_at h1 i hi]
          · simp [Asn.only, Asn.with, Asn.of, e, hi, Asn.empty, of_out hi]

theorem driver_only {ids : List ColId} (d : Option (Vals ids)) : (driver f d).only (ids ++ [f.id]) = driver f d := by
  funext i
  unfold Asn.only
  split
  · rfl
  · next h =>
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    cases d <;> simp [driver, Asn.with, Asn.of, h.2, Asn.empty, Vals.row, of_out h.1]

/-- 意味: `a` の行 `rs` についての、`drivers` の行。 -/
def driversOf {ids : List ColId} (rs : List (Vals ids)) : List (Option (Vals ids)) := if rs.isEmpty then [none] else rs.map some

theorem drivers_ok (hp : AgainPlaced M x y o a b nb on f v) {rs : List (Vals a.head.ids)} (h : Item.Ev M x o a (.ok (rs.map (·.row)))) :
    Scan.Ev M y o (drivers a f) (.ok ((driversOf rs).map (driver f))) := by
  have hf : f.id ∉ a.head.ids := fun h => hp.newF (List.mem_append_left _ h)
  cases h with | rows h1 h2 h3 =>
  have hc : ∀ l : List Asn, Computed.Ev M y o [(f, yes)] l (.ok (l.map fun r => r.with (.of [f.id] [some (.bool true)]))) := fun l => by
    induction l with
    | nil => exact .nil
    | cons r l ih => exact .cons (.cons (.lit rfl) .nil) ih
  have h4 : Scan.Ev M y o (.project ⟨a.head.cols ++ [f], false, []⟩ [(f, yes)] a) (.ok (rs.map fun r => driver f (some r))) := by
    refine .project (hp.left h1) (hc _) ?_
    show List.Perm _ _
    rw [hp.idsF, List.map_map]
    have e := vals_rows hf h2
    simp only [Function.comp_def] at e ⊢
    rw [e]
    have := h3.map fun r : Asn => r.with (.of [f.id] [some (.bool true)])
    rw [List.map_map, List.map_map] at this
    exact this
  have hn : nullRow (Scan.head (.project ⟨a.head.cols ++ [f], false, []⟩ [(f, yes)] a)) = driver (ids := a.head.ids) f none := by
    have hi : Head.ids (Scan.head (.project ⟨a.head.cols ++ [f], false, []⟩ [(f, yes)] a)) = a.head.ids ++ [f.id] := hp.idsF
    unfold nullRow
    rw [hi, List.map_append]
    exact of_join (nulls a.head.ids).2 (List.nodup_append.2 ⟨hp.idsA, by simp, fun i hi j hj => by simp only [List.mem_singleton] at hj; subst hj; exact fun e => hf (e ▸ hi)⟩)
  refine .join (by simp) .singleRow h4 (.cons .cross .nil) ?_
  show List.Perm _ _
  refine .of_eq ?_
  rw [hp.idsF, hn]
  have e0 : ∀ r : Asn, Asn.empty.with r = r := fun r => by funext i; simp [Asn.with, Asn.empty]
  cases rs with
  | nil => simp [driversOf, e0, driver_only]
  | cons r rs =>
    have hz : ∀ l : List Asn, ((l.zip (l.map fun _ => true)).filter (·.2)).map (fun b => Asn.empty.with b.1) = l := fun l => by
      induction l with
      | nil => rfl
      | cons r l ih => simp only [e0] at ih; simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, ↓reduceIte, ih, e0]
    have ha : (((r :: rs).map fun r => driver f (some r)).map fun _ => true).any id = true := by simp
    have hl : ¬("LEFT" = "RIGHT" ∨ "LEFT" = "FULL") := by decide
    simp only [ha, hl, ↓reduceIte, hz, List.append_nil]
    simp only [driversOf, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, driver_only]

theorem drivers_error {e : Err} (h : Scan.Ev M y o a (.error e)) : Scan.Ev M y o (drivers a f) (.error e) :=
  .input (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (.input (List.mem_singleton.2 rfl) h)

/-! ## The condition inside the subquery -/

theorem there_around : (onThere f on).around = (f, false) :: on.around := by simp [onThere, ifE, Expr.around, Exprs.around, Build.at_, no]

theorem there_inside {here : List ColId} (h : f.id ∉ here) : (onThere f on).inside here = ifE boolT (.col f true) (on.inside here) no := by
  simp [onThere, ifE, Expr.inside, Exprs.inside, Build.at_, no, outside, h]

/-- The row of the other item hands over what the condition reads. -/
theorem AgainPlaced.handed (hp : AgainPlaced M x y o a b nb on f v) (d : Option (Vals a.head.ids)) : ∃ q, Params o (driver f d) (condReads b.head.ids (onThere f on)) q :=
  params_there fun c hc ho => by
    rw [there_around] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, driver_f d⟩
    · obtain ⟨h1, h2⟩ := hp.reads c hc
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have ho : c.1.id ∉ b.head.ids := by simpa [outside, h1] using ho
      exact driver_there d ((List.mem_append.1 h2).resolve_right ho)

theorem AgainPlaced.outF (hp : AgainPlaced M x y o a b nb on f v) : f.id ∉ b.head.ids := fun h => hp.newF (List.mem_append_right _ h)

theorem AgainPlaced.sees (hp : AgainPlaced M x y o a b nb on f v) {d : Option (Vals a.head.ids)} {q : Asn} (hq : Params o (driver f d) (condReads b.head.ids (onThere f on)) q)
    {k : Col × Bool} (hk : k ∈ (onThere f on).around) (h1 : k.2 = false) (ho : k.1.id ∉ b.head.ids) : q k.1.id = driver f d k.1.id := by
  rw [params_at hq hp.readsB k (List.mem_eraseDups.2 (List.mem_filter.2 ⟨hk, by simp [outside, ho]⟩)), h1]; rfl

theorem AgainPlaced.seesF (hp : AgainPlaced M x y o a b nb on f v) {d : Option (Vals a.head.ids)} {q : Asn} (hq : Params o (driver f d) (condReads b.head.ids (onThere f on)) q) :
    q f.id = some (d.elim none fun _ => some (.bool true)) := by
  rw [hp.sees hq (k := (f, false)) (by rw [there_around]; exact List.mem_cons_self ..) rfl hp.outF, driver_f]

theorem with_of_right {ids : List ColId} (r : Asn) (e : Vals ids) : (∀ i ∈ ids, (r.with e.row) i = e.row i) ∧ ∀ i, i ∉ ids → (r.with e.row) i = r i := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨w, hw⟩ := of_there e.2 hi
    simp [Asn.with, Vals.row, hw]
  · simp [Asn.with, Vals.row, of_out hi]

/-- **The condition means the same where it is evaluated inside a subquery over one item.** `r` is the row of the other item, `e` that of this one. -/
theorem AgainPlaced.condB (hp : AgainPlaced M x y o a b nb on f v) {r : Vals a.head.ids} {q : Asn} (hq : Params o (driver f (some r)) (condReads b.head.ids (onThere f on)) q)
    (e : Vals b.head.ids) {res} (h : Expr.Ev M x o (r.row.with e.row) on res) : Expr.Ev M y q e.row ((onThere f on).inside b.head.ids) res := by
  rw [there_inside hp.outF]
  refine if_iff.2 (.inl ⟨.outer (hp.seesF hq), (inside_to (here := b.head.ids) on fun k hk => ?_).1.ev ((hp.cond.ev ..).1 h)⟩)
  obtain ⟨h1, h2⟩ := hp.reads k hk
  unfold Moved
  by_cases ho : k.1.id ∈ b.head.ids
  · simp only [h1, outside, List.contains_iff_mem.2 ho, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, (with_of_right r.row e).1 _ ho]
  · have hf : k.1.id ≠ f.id := fun e => hp.newF (e ▸ h2)
    have hc : outside b.head.ids k = true := by simp [outside, ho]
    simp only [h1, hc, Bool.false_eq_true, ↓reduceIte, (with_of_right r.row e).2 _ ho]
    rw [hp.sees hq (by rw [there_around]; exact List.mem_cons_of_mem _ hk) h1 ho, driver_other r hf]

/-- Without a row of the other item the condition is FALSE. -/
theorem AgainPlaced.condNone (hp : AgainPlaced M x y o a b nb on f v) {q : Asn} (hq : Params o (driver (ids := a.head.ids) f none) (condReads b.head.ids (onThere f on)) q) (r : Asn) :
    Expr.Ev M y q r ((onThere f on).inside b.head.ids) (.ok (some (.bool false))) := by
  rw [there_inside hp.outF]
  exact if_iff.2 (.inr (.inl ⟨none, .outer (hp.seesF hq), by simp, .lit rfl⟩))

/-! ## The rows of the item computed for one row of the other -/

theorem named_filter {q : Asn} {s : Scan} {n : String} {p : Expr} {l es : List (Vals s.head.ids)} (h1 : Scan.Ev M y q (s.named n) (.ok (l.map (·.row))))
    (h2 : Keep.Ev M y q (some p) (l.map (·.row)) (.ok (es.map (·.row)))) : Scan.Ev M y q (.filter ⟨s.head.cols, false, []⟩ (s.named n) p) (.ok (es.map (·.row))) := by
  refine .filter h1 h2 (.of_eq ?_)
  rw [cols_ids, List.map_map]
  exact List.map_congr_left fun e _ => (row_only e).symm

theorem partners_of (hp : AgainPlaced M x y o a b nb on f v) {d : Option (Vals a.head.ids)} {q : Asn} (hq : Params o (driver f d) (condReads b.head.ids (onThere f on)) q)
    {ws es : List (Vals b.head.ids)} (h1 : Item.Ev M x o b (.ok (ws.map (·.row))))
    (h3 : Keep.Ev M y q (some ((onThere f on).inside b.head.ids)) (ws.map (·.row)) (.ok (es.map (·.row)))) :
    Expr.Ev M y o (driver f d) (partnersOf b nb (onThere f on) v) (.ok (some (.arr (es.map fun e => some (.struct e.1))))) := by
  refine .array hq (l := es.map fun e => .of [v.id] [some (.struct e.1)]) (.project (named_filter (hp.right h1) h3)
    (computed_all (g := fun e => [some (.struct e.1)]) fun e _ => ?_) (.of_eq ?_)) ?_
  · exact .cons (.makeStruct (cols_ev (of_vals hp.idsB e.2.symm))) .nil
  · rw [ids_one hp.sql, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    funext i
    by_cases hi : i = v.id <;> simp [Asn.only, Asn.with, Asn.of, hi, Asn.empty]
  · change (es.map _).mapM (Asn.vals · (Head.ids ⟨[v], false, []⟩)) = _
    rw [ids_one hp.sql]
    clear h3
    induction es with
    | nil => rfl
    | cons e es ih => rw [List.map_cons, List.mapM_cons, ih]; simp [Asn.vals, Asn.of]

theorem partners_ok (hp : AgainPlaced M x y o a b nb on f v) (r : Vals a.head.ids) {bs k : List Asn} (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Keep.Ev M x o (some on) (bs.map r.row.with) (.ok k)) :
    ∃ es : List (Vals b.head.ids), k = es.map (fun e => r.row.with e.row) ∧
      Expr.Ev M y o (driver f (some r)) (partnersOf b nb (onThere f on) v) (.ok (some (.arr (es.map fun e => some (.struct e.1))))) := by
  obtain ⟨ws, rfl⟩ := h1.vals
  obtain ⟨q, hq⟩ := hp.handed (some r)
  rw [List.map_map] at h2
  obtain ⟨es, rfl, -, h3⟩ := keep_map (f := fun e : Vals b.head.ids => r.row.with e.row) (g := fun e => e.row) (fun e _ res => hp.condB hq e) h2
  exact ⟨es, rfl, partners_of hp hq h1 h3⟩

theorem partners_none (hp : AgainPlaced M x y o a b nb on f v) {bs : List Asn} (h1 : Item.Ev M x o b (.ok bs)) :
    Expr.Ev M y o (driver (ids := a.head.ids) f none) (partnersOf b nb (onThere f on) v) (.ok (some (.arr []))) := by
  obtain ⟨ws, rfl⟩ := h1.vals
  obtain ⟨q, hq⟩ := hp.handed none
  refine partners_of hp hq (es := []) h1 ?_
  generalize ws.map (·.row) = l
  induction l with
  | nil => exact .nil
  | cons r l ih => exact .no (hp.condNone hq r) (by decide) ih

theorem partners_item (hp : AgainPlaced M x y o a b nb on f v) (d : Option (Vals a.head.ids)) {e : Err} (h1 : Item.Ev M x o b (.error e)) :
    Expr.Ev M y o (driver f d) (partnersOf b nb (onThere f on) v) (.error e) := by
  obtain ⟨q, hq⟩ := hp.handed d
  exact .subErr hq (.input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (hp.right h1)))

theorem partners_cond (hp : AgainPlaced M x y o a b nb on f v) (r : Vals a.head.ids) {bs : List Asn} {e : Err} (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Keep.Ev M x o (some on) (bs.map r.row.with) (.error e)) : Expr.Ev M y o (driver f (some r)) (partnersOf b nb (onThere f on) v) (.error e) := by
  obtain ⟨ws, rfl⟩ := h1.vals
  obtain ⟨q, hq⟩ := hp.handed (some r)
  rw [List.map_map] at h2
  exact .subErr hq (.input (List.mem_singleton.2 rfl) (.filterErr (hp.right h1)
    (keep_map_error (f := fun e : Vals b.head.ids => r.row.with e.row) (g := fun e => e.row) (fun e _ res => hp.condB hq e) h2)))

/-! ## The join with the other item driving -/

/-- A row of the other item with a partner or without. -/
abbrev Pair (a b : Scan) := Vals a.head.ids × Option (Vals b.head.ids)

/-- The row of the join. -/
def Pair.all (p : Pair a b) : Vals (a.head.ids ++ b.head.ids) := ⟨p.1.1 ++ (p.2.getD (nulls _)).1, by rw [List.length_append, List.length_append, p.1.2, (p.2.getD _).2]⟩

/-- The row with the partner as a STRUCT. -/
abbrev Pair.packed (f v : Col) (p : Pair a b) : Asn := (driver f (some p.1)).with (.of [v.id] [(p.2.map (·.1)).map .struct])

theorem Pair.all_row (hn : (a.head.ids ++ b.head.ids).Nodup) (p : Pair a b) : p.all.row = p.1.row.with (p.2.getD (nulls _)).row := of_join p.1.2 hn

theorem driven_ok (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} : ∀ {rs : List (Vals a.head.ids)} {l}, Driven.Ev M x o b on keep (rs.map (·.row)) (.ok l) →
    ∃ L : List (Pair a b), l = L.map (·.all.row) ∧
      Unnest.Ev M y o (partnersOf b nb (onThere f on) v) [v.id] none keep (rs.map fun r => driver f (some r)) (.ok (L.map (·.packed f v)))
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | r :: rs, _, h => by
    cases h with | cons h1 h2 h3 =>
    obtain ⟨L, rfl, h4⟩ := driven_ok hp h3
    obtain ⟨es, rfl, h5⟩ := partners_ok hp r h1 h2
    refine ⟨(if es.isEmpty && keep then [(r, none)] else es.map fun e => (r, some e)) ++ L, ?_, ?_⟩
    · rw [List.map_append, List.isEmpty_map]
      congr 1
      split
      · rw [List.map_singleton, Pair.all_row hp.ids]; rfl
      · rw [List.map_map]; exact List.map_congr_left fun e _ => (Pair.all_row (a := a) hp.ids (r, some e)).symm
    · rw [List.map_cons, List.map_append]
      refine cast ?_ (Unnest.Ev.cons (out := keep) h5 .all h4)
      congr 3
      rw [show elements (some (.arr (es.map fun e => some (.struct e.1)))) = es.map fun e => some (.struct e.1) from rfl, List.isEmpty_map, show ∀ l : List Value, l.zipIdx.isEmpty = l.isEmpty from fun l => by cases l <;> rfl, List.isEmpty_map]
      split
      · rw [List.map_singleton, UnnestOn.of_one]; rfl
      · rw [show (fun e : Value × Nat => (driver f (some r)).with (.of [v.id] [e.1, Value.int e.2])) = (fun w : Value => (driver f (some r)).with (.of [v.id] [w])) ∘ Prod.fst from
          funext fun e => by simp only [Function.comp, UnnestOn.of_one], ← List.map_map, List.zipIdx_map_fst, List.map_map, List.map_map]
        rfl

theorem driven_error (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {rs : List (Vals a.head.ids)} {e : Err} (h : Driven.Ev M x o b on keep (rs.map (·.row)) (.error e)) :
    rs ≠ [] ∧ Unnest.Ev M y o (partnersOf b nb (onThere f on) v) [v.id] none keep (rs.map fun r => driver f (some r)) (.error e) := by
  generalize hl : rs.map (·.row) = l at h
  cases h with
  | err h1 h2 =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (hl ▸ h1)
    exact ⟨List.ne_nil_of_mem hr, .err (List.mem_map_of_mem hr) (partners_item hp (some r) h2)⟩
  | onErr h1 h2 h3 =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (hl ▸ h1)
    exact ⟨List.ne_nil_of_mem hr, .err (List.mem_map_of_mem hr) (partners_cond hp r h2 h3)⟩

/-- The column of the STRUCT, read back. -/
theorem packed_row (hp : AgainPlaced M x y o a b nb on f v) (p : Pair a b) :
    (((p.packed f v).only (a.head.ids ++ [f.id] ++ [v.id])).with (.of b.head.ids (p.2.getD (nulls _)).1)).only (a.head.ids ++ b.head.ids) = p.all.row := by
  have hv := hp.newV
  have hf := hp.newF
  simp only [List.mem_append, not_or] at hv hf
  rw [Pair.all_row hp.ids]
  funext i
  by_cases hb : i ∈ b.head.ids
  · obtain ⟨w, hw⟩ := of_there (p.2.getD (nulls _)).2 hb
    simp [Asn.only, Asn.with, Vals.row, hb, hw]
  · by_cases ha : i ∈ a.head.ids
    · have h1 : i ≠ v.id := fun e => hv.1 (e ▸ ha)
      have h2 : i ≠ f.id := fun e => hf.1 (e ▸ ha)
      simp only [Asn.only, Asn.with, List.mem_append, ha, true_or, ↓reduceIte, of_out hb, Asn.of, h1, Asn.empty, Option.none_or, driver_other p.1 h2, Vals.row]
    · simp [Asn.only, Asn.with, Vals.row, ha, hb, of_out hb, of_out ha]

/-- What is unnested, with at most a row without `there` behind it, gives the rows of the join. -/
theorem drivenScan_rows (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {L : List (Pair a b)} {J : List Asn} (hJ : ∀ r ∈ J, r f.id = some none)
    (h : Scan.Ev M y o (.array ⟨a.head.cols ++ [f] ++ [v], false, []⟩ (some (drivers a f)) [partnersOf b nb (onThere f on) v] [v] none none keep)
      (.ok ((L.map (·.packed f v) ++ J).map (Asn.only (a.head.ids ++ [f.id] ++ [v.id]))))) :
    Scan.Ev M y o (drivenScan a b nb on keep f v) (.ok (L.map (·.all.row))) := by
  have hc : ((b.head.cols.zipIdx.map fun k => (k.1, Expr.getField k.1.type (.col v false) k.2)).map (·.1.id)) = b.head.ids := by
    rw [List.map_map]
    exact (List.map_map (f := Prod.fst) (g := Col.id) (l := b.head.cols.zipIdx)).symm.trans (by rw [List.zipIdx_map_fst]; rfl)
  have only2 : ∀ (is : List ColId) (r : Asn), (r.only is).only is = r.only is := fun is r => by funext i; unfold Asn.only; split <;> rfl
  have k0 : ∀ J : List Asn, (∀ r ∈ J, r f.id = some none) → Keep.Ev M y o (some (Build.at_ f)) (J.map (Asn.only (a.head.ids ++ [f.id] ++ [v.id]))) (.ok []) := fun J => by
    induction J with
    | nil => exact fun _ => .nil
    | cons r J ih =>
      exact fun h => .no (v := none) (.col (by simp [Asn.only, h r (List.mem_cons_self ..)])) (by decide) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
  have k1 : Keep.Ev M y o (some (Build.at_ f)) ((L.map (·.packed f v) ++ J).map (Asn.only (a.head.ids ++ [f.id] ++ [v.id])))
      (.ok (L.map fun p => (p.packed f v).only (a.head.ids ++ [f.id] ++ [v.id]))) := by
    clear h
    induction L with
    | nil => exact k0 J hJ
    | cons p L ih =>
      refine .yes (.col ?_) ih
      have := hp.apartV.symm
      simp [Asn.only, Pair.packed, Asn.with, Asn.of, this, Asn.empty, driver_f]
  refine .project (.filter h k1 (l' := L.map fun p => (p.packed f v).only (a.head.ids ++ [f.id] ++ [v.id])) (.of_eq ?_))
    (computed_all (g := fun p : Pair a b => (p.2.getD (nulls _)).1) fun p _ => ?_) (.of_eq ?_)
  · rw [hp.idsV, List.map_map]; exact List.map_congr_left fun p _ => (only2 _ _).symm
  · rw [List.map_map]
    refine fields_ev (w := p.2.map (·.1)) (by simp [Asn.only, Pair.packed, Asn.with, Asn.of]) ?_ ?_ ?_
    · rw [(p.2.getD (nulls _)).2]; simp [Head.ids]
    · intro u hu; obtain ⟨r, e⟩ := p; cases e with
      | none => cases hu
      | some e => cases hu; rfl
    · intro hu; obtain ⟨r, e⟩ := p; cases e with
      | none => simp [nulls, Head.ids]
      | some e => cases hu
  · rw [append_ids, List.map_map, hc]
    exact List.map_congr_left fun p _ => (packed_row hp p).symm

theorem drivenScan_ok (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {as bs l : List Asn} (h1 : Item.Ev M x o a (.ok as)) (h0 : Item.Ev M x o b (.ok bs))
    (h2 : Driven.Ev M x o b on keep as (.ok l)) : Scan.Ev M y o (drivenScan a b nb on keep f v) (.ok l) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  have hd := drivers_ok hp h1
  obtain ⟨L, rfl, h3⟩ := driven_ok hp h2
  cases rs with
  | nil =>
    cases L with
    | cons => cases h2
    | nil =>
      have hu := Unnest.Ev.cons (out := keep) (partners_none hp h0) .all (.nil (cs := [v.id]))
      refine drivenScan_rows hp (L := []) (J := if keep then [(driver (ids := a.head.ids) f none).with (.of [v.id] [none, none])] else []) (fun r hr => ?_)
        (.array (.some hd) (l := _) (k := if keep then [(driver (ids := a.head.ids) f none).with (.of [v.id] [none, none])] else []) ?_ (.of_eq ?_))
      · cases keep with
        | false => cases hr
        | true => rw [List.mem_singleton.1 hr]; simp [Asn.with, Asn.of, hp.apartV.symm, Asn.empty, driver_f]
      · simpa [driversOf, elements] using hu
      · rw [hp.idsV]; rfl
  | cons r rs =>
    refine drivenScan_rows hp (L := L) (J := []) (fun _ h => by cases h) (.array (.some hd) (k := L.map (·.packed f v)) ?_ (.of_eq ?_))
    · simpa [driversOf, Function.comp_def] using h3
    · rw [hp.idsV, List.append_nil]

theorem drivenScan_error (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {as : List Asn} {e : Err} (h1 : Item.Ev M x o a (.ok as))
    (h2 : Driven.Ev M x o b on keep as (.error e)) : Scan.Ev M y o (drivenScan a b nb on keep f v) (.error e) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  obtain ⟨hn, h3⟩ := driven_error hp h2
  refine .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (.arrayErr (.some (drivers_ok hp h1)) ?_))
  cases rs with
  | nil => exact absurd rfl hn
  | cons r rs => simpa [driversOf, Function.comp_def] using h3

theorem drivenScan_rest (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {as : List Asn} {e : Err} (h1 : Item.Ev M x o a (.ok as)) (h2 : Item.Ev M x o b (.error e)) :
    Scan.Ev M y o (drivenScan a b nb on keep f v) (.error e) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  refine .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (.arrayErr (.some (drivers_ok hp h1)) ?_))
  cases rs with
  | nil => exact .err (List.mem_singleton.2 rfl) (partners_item hp none h2)
  | cons r rs => exact .err (List.mem_cons_self ..) (partners_item hp (some r) h2)

theorem drivenScan_item (hp : AgainPlaced M x y o a b nb on f v) {keep : Bool} {e : Err} (h1 : Item.Ev M x o a (.error e)) :
    Scan.Ev M y o (drivenScan a b nb on keep f v) (.error e) := by
  cases h1 with
  | err h => exact .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (drivers_error (hp.left h))))

end

/-! ## The whole -/

theorem longest_le {n : String} : ∀ {us : List Dep}, .name n ∈ us → n.length ≤ longest us
  | [], h => by cases h
  | u :: us, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left ..
    · have := longest_le h
      cases u <;> simp only [longest] <;> omega

theorem longer_clear (us : List Dep) : Clear (· = longerName us) us := by
  rintro n hn rfl
  have := longest_le hn
  simp only [longerName, String.length_ofList, List.length_replicate] at this
  omega

/-- The columns passed on by the last SELECT below the WITH. -/
theorem shown_with {x : Ctx} {o : Asn} {h : Head} {es : List (String × Scan)} {s : Scan} {l l' : List Asn} (hs : Scan.Ev M (x.addAll o es) o s (.ok l))
    (hl : l'.Perm (l.map (Asn.only h.ids))) : Scan.Ev M x o (.withs ⟨h.all, false, []⟩ es (.project ⟨h.all, false, []⟩ [] s)) (.ok l') := by
  have hc : Computed.Ev M (x.addAll o es) o [] l (.ok l) := by
    clear hs hl
    induction l with
    | nil => exact .nil
    | cons r l ih => exact .cons .nil ih
  exact .withs (.project hs hc hl) (.refl _)

section
variable {x : Ctx} {o : Asn} {h : Head} {a b : Scan} {on : Expr} {keep : Bool}

/-- What `againFits` establishes, in the place inside the WITH that is written. -/
theorem placed_of (hf : againFits h a b on = true) :
    let nb := longerName (a.deps ++ (b.deps ++ on.deps))
    let f : Col := ⟨freshId (a.head.cols ++ b.head.cols), "$again", "there", boolT⟩
    let v : Col := ⟨f.id + 1, "$again", "row", elementRow b.head.cols⟩
    AgainPlaced M x (x.addAll o [(nb, b)]) o a b nb on f v := by
  intro nb f v
  simp only [againFits, Bool.and_eq_true, Bool.not_eq_true', distinct_nodup, List.all_eq_true, List.map_map, List.contains_iff_mem] at hf
  obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h5⟩, -⟩, -⟩ := hf
  have hc : Clear (· = nb) (a.deps ++ (b.deps ++ on.deps)) := longer_clear _
  have o1 : Ctx.Off M (· = nb) x (x.add nb b o) := Ctx.off_add
  have above : ∀ {i : ColId}, i ∈ a.head.ids ++ b.head.ids → i < f.id := fun {i} hi => by
    have : i ∈ (a.head.cols ++ b.head.cols).map (·.id) := by simpa [Head.ids] using hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 this
    exact fresh_above hk
  refine ⟨((Scan.off a hc.left o1).ev ..).1, fun hi => named_ev (by simp only [Ctx.addAll, List.foldl, Ctx.add, Ctx.withs, List.lookup_cons, beq_self_eq_true]) hi,
    Expr.off on hc.right.right o1, by simpa [Head.ids] using h2, fun hi => Nat.lt_irrefl _ (above hi), fun hi => Nat.lt_irrefl _ (Nat.lt_succ_of_lt (above hi)),
    fun e => Nat.succ_ne_self _ e, rfl, rfl, ?_, h5⟩
  have hr : condReads b.head.ids (onThere f on) = (f, false) :: condReads b.head.ids on := by
    have h1 : outside b.head.ids (f, false) = true := by
      simp only [outside, Bool.false_or, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact fun hi => Nat.lt_irrefl _ (above (List.mem_append_right _ hi))
    unfold condReads
    rw [there_around, List.filter_cons, h1, ite_eq_left rfl, List.eraseDups_cons]
    congr 2
    refine List.filter_eq_self.2 fun c hc' => ?_
    have := above (h5 c (List.mem_filter.1 hc').1).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro rfl
    exact Nat.lt_irrefl _ this
  rw [hr, List.map_cons, List.nodup_cons]
  refine ⟨fun hi => ?_, h3⟩
  obtain ⟨c, hc', e⟩ := List.mem_map.1 hi
  exact Nat.lt_irrefl _ (e ▸ above (h5 c (List.mem_filter.1 (List.mem_eraseDups.1 hc')).1).2)

/-- 題名: 項目を行ごとに計算し直す結合に許される結果は、どれも、書き直した走査に許される

変数:
* `M` — 演算と関数と外部の呼び出しの意味
* `x` — 読むテーブルと、名前の付いた問い合わせの結果
* `o` — 外側の問い合わせの行
* `h` — 走査が渡す列
* `a` — 行ごとに相手を計算し直す項目
* `b` — 計算し直される項目
* `on` — 結合の条件
* `keep` — 相手の無い `a` の行を残すか
* `res` — 結果 -/
theorem againScan_all (hf : againFits h a b on = true) {res} (hv : Again.Ev M x o h a b on keep res) : Scan.Ev M x o (againScan h a b on keep) res := by
  have hp := placed_of (M := M) (x := x) (o := o) hf
  unfold againScan
  cases hv with
  | rows h3 h4 h5 h6 => exact shown_with (drivenScan_ok hp h3 h5 h4) h6
  | itemErr h3 => exact .withsErr (.input (List.mem_singleton.2 rfl) (drivenScan_item hp h3))
  | drivenErr h3 h4 => exact .withsErr (.input (List.mem_singleton.2 rfl) (drivenScan_error hp h3 h4))
  | restErr h3 h4 => exact .withsErr (.input (List.mem_singleton.2 rfl) (drivenScan_rest hp h3 h4))

end

end Flowtract.GoogleSql.Tree
