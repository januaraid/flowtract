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

/-- 意味: 行の並び `bs` のうち、項目 `a` を計算し直しても、条件 `on` に合う相手の無いもの。`a` の列は NULL。 -/
inductive Lonely.Ev (M : Meaning) (x : Ctx) (o : Asn) (a : Scan) (on : Expr) : List Asn → Except Err (List Asn) → Prop
  | nil : Lonely.Ev M x o a on [] (.ok [])
  | cons {r rs as k l} : Item.Ev M x o a (.ok as) → Keep.Ev M x o (some on) (as.map (·.with r)) (.ok k) → Lonely.Ev M x o a on rs (.ok l) →
      Lonely.Ev M x o a on (r :: rs) (.ok (if k.isEmpty then (nullRow a.head).with r :: l else l))
  | err {r rs e} : r ∈ rs → Item.Ev M x o a (.error e) → Lonely.Ev M x o a on rs (.error e)
  | onErr {r rs as e} : r ∈ rs → Item.Ev M x o a (.ok as) → Keep.Ev M x o (some on) (as.map (·.with r)) (.error e) → Lonely.Ev M x o a on rs (.error e)

/-- **A join in which the item `b` is computed again for every row of the item `a`.** The rows of `b` that no row of `a` matches come from an evaluation of their own;
it may fail where `a` has no row, too.

意味: 項目 `a` の行ごとに項目 `b` を計算し直す結合に許される結果。`keepA` と `keepB` は、相手の無い行を残すかどうか。 -/
inductive Again.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (a b : Scan) (on : Expr) (keepA keepB : Bool) : Except Err (List Asn) → Prop
  | rows {as l bs u l'} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keepA as (.ok l) →
      Item.Ev M x o b (.ok bs) → (if keepB then Lonely.Ev M x o a on bs (.ok u) else u = []) → l'.Perm ((l ++ u).map (Asn.only h.ids)) →
      Again.Ev M x o h a b on keepA keepB (.ok l')
  | itemErr {e} : Item.Ev M x o a (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
  | drivenErr {as e} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keepA as (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
  | restErr {e} : Item.Ev M x o b (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
  | lonelyErr {bs e} : keepB = true → Item.Ev M x o b (.ok bs) → Lonely.Ev M x o a on bs (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)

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

/-- **The condition means the same where it is evaluated inside a subquery over one item.** `r` is the row of the other item, `e` that of this one, `j` both. -/
theorem cond_to (hs : Expr.Same M x y on on) {r e j : Asn} (hq : Params o r (condReads here on) q) (hn : ((condReads here on).map (·.1.id)).Nodup)
    (h1 : ∀ i ∈ here, j i = e i) (h2 : ∀ i, i ∉ here → j i = r i) {res} (h : Expr.Ev M x o j on res) : Expr.Ev M y q e (on.inside here) res := by
  refine (inside_to (here := here) on fun k hk => ?_).1.ev ((hs.ev ..).1 h)
  unfold Moved
  cases ho : outside here k with
  | true =>
    simp only [↓reduceIte]
    rw [params_at hq hn k (List.mem_eraseDups.2 (List.mem_filter.2 ⟨hk, ho⟩))]
    cases hb : k.2 with
    | true => rfl
    | false =>
      have hn : k.1.id ∉ here := by simpa [outside, hb] using ho
      simp only [Bool.false_eq_true, ↓reduceIte, h2 _ hn]
  | false =>
    simp only [outside, Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem] at ho
    simp only [ho.1, Bool.false_eq_true, ↓reduceIte, h1 _ ho.2]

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

/-- What the pass has checked, and what the names of the two items stand for. `x`: the place of the join; `y`: that inside its WITH. -/
structure AgainPlaced (M : Meaning) (x y : Ctx) (o : Asn) (a : Scan) (na : String) (b : Scan) (nb : String) (on : Expr) (v : Col) : Prop where
  left : ∀ {q res}, Item.Ev M x o a res → Scan.Ev M y q (a.named na) res
  right : ∀ {q res}, Item.Ev M x o b res → Scan.Ev M y q (b.named nb) res
  cond : Expr.Same M x y on on
  ids : (a.head.ids ++ b.head.ids).Nodup
  new : v.id ∉ a.head.ids ++ b.head.ids
  type : v.type = elementRow b.head.cols
  readsB : ((condReads b.head.ids on).map (·.1.id)).Nodup
  readsA : ((condReads a.head.ids on).map (·.1.id)).Nodup
  reads : ∀ c ∈ on.around, if c.2 then ∃ w, o c.1.id = some w else c.1.id ∈ a.head.ids ++ b.head.ids

section
variable {x y : Ctx} {o : Asn} {a b : Scan} {na nb : String} {on : Expr} {v : Col}

theorem AgainPlaced.idsB (hp : AgainPlaced M x y o a na b nb on v) : b.head.ids.Nodup := (List.nodup_append.1 hp.ids).2.1
theorem AgainPlaced.idsA (hp : AgainPlaced M x y o a na b nb on v) : a.head.ids.Nodup := (List.nodup_append.1 hp.ids).1
theorem AgainPlaced.apart (hp : AgainPlaced M x y o a na b nb on v) {i : ColId} (h : i ∈ a.head.ids) : i ∉ b.head.ids :=
  fun h' => (List.nodup_append.1 hp.ids).2.2 i h i h' rfl

theorem AgainPlaced.sql (hp : AgainPlaced M x y o a na b nb on v) : v.type.sql?.isSome = true := by
  rw [hp.type]; exact UnnestOn.elementRow_sql (List.all_eq_true.2 fun _ hc => (List.mem_filter.1 hc).2)

theorem ids_and {cs : Head} {c : Col} (h : c.type.sql?.isSome = true) : Head.ids ⟨cs.cols ++ [c], false, []⟩ = cs.ids ++ [c.id] := by
  unfold Head.ids; rw [show Head.cols ⟨cs.cols ++ [c], false, []⟩ = kept (cs.cols ++ [c]) from rfl, kept_append, kept_cols]
  simp [kept, h]

theorem ids_one {c : Col} (h : c.type.sql?.isSome = true) : Head.ids ⟨[c], false, []⟩ = [c.id] := by simp [Head.ids, Head.cols, kept, h]

/-- The row of the other item hands over what the condition reads. -/
theorem AgainPlaced.handedB (hp : AgainPlaced M x y o a na b nb on v) (r : Vals a.head.ids) : ∃ q, Params o r.row (condReads b.head.ids on) q :=
  params_there fun c hc ho => by
    have h := hp.reads c hc
    cases hb : c.2 with
    | true => simpa [hb] using h
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ho : c.1.id ∉ b.head.ids := by simpa [outside, hb] using ho
      exact of_there r.2 ((List.mem_append.1 h).resolve_right ho)

theorem AgainPlaced.handedA (hp : AgainPlaced M x y o a na b nb on v) (r : Vals b.head.ids) : ∃ q, Params o r.row (condReads a.head.ids on) q :=
  params_there fun c hc ho => by
    have h := hp.reads c hc
    cases hb : c.2 with
    | true => simpa [hb] using h
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ho : c.1.id ∉ a.head.ids := by simpa [outside, hb] using ho
      exact of_there r.2 ((List.mem_append.1 h).resolve_left ho)

theorem with_of_right {ids : List ColId} (r : Asn) (e : Vals ids) : (∀ i ∈ ids, (r.with e.row) i = e.row i) ∧ ∀ i, i ∉ ids → (r.with e.row) i = r i := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨w, hw⟩ := of_there e.2 hi
    simp [Asn.with, Vals.row, hw]
  · simp [Asn.with, Vals.row, of_out hi]

theorem AgainPlaced.condB (hp : AgainPlaced M x y o a na b nb on v) {r : Vals a.head.ids} {q : Asn} (hq : Params o r.row (condReads b.head.ids on) q) (e : Vals b.head.ids) {res}
    (h : Expr.Ev M x o (r.row.with e.row) on res) : Expr.Ev M y q e.row (on.inside b.head.ids) res :=
  cond_to hp.cond hq hp.readsB (with_of_right ..).1 (with_of_right ..).2 h

theorem AgainPlaced.condA (hp : AgainPlaced M x y o a na b nb on v) {r : Vals b.head.ids} {q : Asn} (hq : Params o r.row (condReads a.head.ids on) q) (e : Vals a.head.ids) {res}
    (h : Expr.Ev M x o (e.row.with r.row) on res) : Expr.Ev M y q e.row (on.inside a.head.ids) res :=
  cond_to hp.cond hq hp.readsA (fun i hi => by simp [Asn.with, Vals.row, of_out (hp.apart hi)]) (fun i hi => by simp [Asn.with, Vals.row, of_out hi]) h

/-! ## The rows of the item computed for one row of the other -/

theorem named_filter {q : Asn} {s : Scan} {n : String} {p : Expr} {l es : List (Vals s.head.ids)} (h1 : Scan.Ev M y q (s.named n) (.ok (l.map (·.row))))
    (h2 : Keep.Ev M y q (some p) (l.map (·.row)) (.ok (es.map (·.row)))) : Scan.Ev M y q (.filter ⟨s.head.cols, false, []⟩ (s.named n) p) (.ok (es.map (·.row))) := by
  refine .filter h1 h2 (.of_eq ?_)
  rw [cols_ids, List.map_map]
  exact List.map_congr_left fun e _ => (row_only e).symm

theorem partners_ok (hp : AgainPlaced M x y o a na b nb on v) (r : Vals a.head.ids) {bs k : List Asn} (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Keep.Ev M x o (some on) (bs.map r.row.with) (.ok k)) :
    ∃ es : List (Vals b.head.ids), k = es.map (fun e => r.row.with e.row) ∧
      Expr.Ev M y o r.row (partnersOf b nb on v) (.ok (some (.arr (es.map fun e => some (.struct e.1))))) := by
  obtain ⟨ws, rfl⟩ := h1.vals
  obtain ⟨q, hq⟩ := hp.handedB r
  rw [List.map_map] at h2
  obtain ⟨es, rfl, -, h3⟩ := keep_map (f := fun e : Vals b.head.ids => r.row.with e.row) (g := fun e => e.row) (fun e _ res => hp.condB hq e) h2
  refine ⟨es, rfl, .array hq (l := es.map fun e => .of [v.id] [some (.struct e.1)]) (.project (named_filter (hp.right h1) h3)
    (computed_all (g := fun e => [some (.struct e.1)]) fun e _ => ?_) (.of_eq ?_)) ?_⟩
  · exact .cons (.makeStruct (cols_ev (of_vals hp.idsB e.2.symm))) .nil
  · rw [ids_one hp.sql, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    funext i
    by_cases hi : i = v.id <;> simp [Asn.only, Asn.with, Asn.of, hi, Asn.empty]
  · change (es.map _).mapM (Asn.vals · (Head.ids ⟨[v], false, []⟩)) = _
    rw [ids_one hp.sql]
    clear h3 h2
    induction es with
    | nil => rfl
    | cons e es ih => rw [List.map_cons, List.mapM_cons, ih]; simp [Asn.vals, Asn.of]

theorem partners_item (hp : AgainPlaced M x y o a na b nb on v) (r : Vals a.head.ids) {e : Err} (h1 : Item.Ev M x o b (.error e)) :
    Expr.Ev M y o r.row (partnersOf b nb on v) (.error e) := by
  obtain ⟨q, hq⟩ := hp.handedB r
  exact .subErr hq (.input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (hp.right h1)))

theorem partners_cond (hp : AgainPlaced M x y o a na b nb on v) (r : Vals a.head.ids) {bs : List Asn} {e : Err} (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Keep.Ev M x o (some on) (bs.map r.row.with) (.error e)) : Expr.Ev M y o r.row (partnersOf b nb on v) (.error e) := by
  obtain ⟨ws, rfl⟩ := h1.vals
  obtain ⟨q, hq⟩ := hp.handedB r
  rw [List.map_map] at h2
  exact .subErr hq (.input (List.mem_singleton.2 rfl) (.filterErr (hp.right h1)
    (keep_map_error (f := fun e : Vals b.head.ids => r.row.with e.row) (g := fun e => e.row) (fun e _ res => hp.condB hq e) h2)))

/-! ## The join with the other item driving -/

/-- A row of the other item with a partner or without. -/
abbrev Pair (a b : Scan) := Vals a.head.ids × Option (Vals b.head.ids)

def nulls (ids : List ColId) : Vals ids := ⟨ids.map fun _ => none, by simp⟩

/-- The row of the join. -/
def Pair.all (p : Pair a b) : Vals (a.head.ids ++ b.head.ids) := ⟨p.1.1 ++ (p.2.getD (nulls _)).1, by rw [List.length_append, List.length_append, p.1.2, (p.2.getD _).2]⟩

/-- The row with the partner as a STRUCT. -/
abbrev Pair.packed (v : Col) (p : Pair a b) : Asn := p.1.row.with (.of [v.id] [(p.2.map (·.1)).map .struct])

theorem Pair.all_row (hn : (a.head.ids ++ b.head.ids).Nodup) (p : Pair a b) : p.all.row = p.1.row.with (p.2.getD (nulls _)).row := of_join p.1.2 hn

theorem driven_ok (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} : ∀ {rs : List (Vals a.head.ids)} {l}, Driven.Ev M x o b on keep (rs.map (·.row)) (.ok l) →
    ∃ L : List (Pair a b), l = L.map (·.all.row) ∧ Unnest.Ev M y o (partnersOf b nb on v) [v.id] none keep (rs.map (·.row)) (.ok (L.map (·.packed v)))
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
      · rw [show (fun e : Value × Nat => r.row.with (.of [v.id] [e.1, Value.int e.2])) = (fun w : Value => r.row.with (.of [v.id] [w])) ∘ Prod.fst from
          funext fun e => by simp only [Function.comp, UnnestOn.of_one], ← List.map_map, List.zipIdx_map_fst, List.map_map, List.map_map]
        rfl

theorem driven_error (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} {rs : List (Vals a.head.ids)} {e : Err} (h : Driven.Ev M x o b on keep (rs.map (·.row)) (.error e)) :
    Unnest.Ev M y o (partnersOf b nb on v) [v.id] none keep (rs.map (·.row)) (.error e) := by
  generalize hl : rs.map (·.row) = l at h ⊢
  cases h with
  | err h1 h2 => obtain ⟨r, -, rfl⟩ := List.mem_map.1 (hl ▸ h1); exact .err h1 (partners_item hp r h2)
  | onErr h1 h2 h3 => obtain ⟨r, -, rfl⟩ := List.mem_map.1 (hl ▸ h1); exact .err h1 (partners_cond hp r h2 h3)

/-- The column of the STRUCT, read back. -/
theorem packed_row (hp : AgainPlaced M x y o a na b nb on v) (p : Pair a b) :
    (((p.packed v).only (a.head.ids ++ [v.id])).with (.of b.head.ids (p.2.getD (nulls _)).1)).only (a.head.ids ++ b.head.ids) = p.all.row := by
  have hv := hp.new
  simp only [List.mem_append, not_or] at hv
  rw [Pair.all_row hp.ids]
  funext i
  by_cases hb : i ∈ b.head.ids
  · obtain ⟨w, hw⟩ := of_there (p.2.getD (nulls _)).2 hb
    simp [Asn.only, Asn.with, Vals.row, hb, hw]
  · by_cases ha : i ∈ a.head.ids
    · have : i ≠ v.id := fun e => hv.1 (e ▸ ha)
      simp [Asn.only, Asn.with, Vals.row, ha, of_out hb, Asn.of, this, Asn.empty]
    · simp [Asn.only, Asn.with, Vals.row, ha, hb, of_out hb, of_out ha]

theorem drivenScan_ok (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} {as l : List Asn} (h1 : Item.Ev M x o a (.ok as)) (h2 : Driven.Ev M x o b on keep as (.ok l)) :
    ∃ L : List (Vals (a.head.ids ++ b.head.ids)), l = L.map (·.row) ∧ Scan.Ev M y o (drivenScan a na b nb on keep v) (.ok l) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  obtain ⟨L, rfl, h3⟩ := driven_ok hp h2
  refine ⟨L.map (·.all), by rw [List.map_map]; rfl, ?_⟩
  have hc : ((b.head.cols.zipIdx.map fun k => (k.1, Expr.getField k.1.type (.col v false) k.2)).map (·.1.id)) = b.head.ids := by
    rw [List.map_map]
    exact (List.map_map (f := Prod.fst) (g := Col.id) (l := b.head.cols.zipIdx)).symm.trans (by rw [List.zipIdx_map_fst]; rfl)
  refine .project (.array (.some (hp.left h1)) h3 (l' := L.map fun p => (p.packed v).only (a.head.ids ++ [v.id])) (.of_eq ?_))
    (computed_all (g := fun p : Pair a b => (p.2.getD (nulls _)).1) fun p _ => ?_) (.of_eq ?_)
  · rw [ids_and hp.sql, List.map_map]; rfl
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

theorem drivenScan_error (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} {as : List Asn} {e : Err} (h1 : Item.Ev M x o a (.ok as))
    (h2 : Driven.Ev M x o b on keep as (.error e)) : Scan.Ev M y o (drivenScan a na b nb on keep v) (.error e) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  exact .input (List.mem_singleton.2 rfl) (.arrayErr (.some (hp.left h1)) (driven_error hp h2))

theorem drivenScan_item (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} {e : Err} (h1 : Item.Ev M x o a (.error e)) :
    Scan.Ev M y o (drivenScan a na b nb on keep v) (.error e) :=
  .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (hp.left h1))

/-! ## The rows without a partner -/

/-- 意味: 項目 `a` に、条件に合う行があるか。 -/
abbrev metOf (a : Scan) (na : String) (on : Expr) : Expr :=
  .subquery boolT "EXISTS" (condReads a.head.ids on) none (.filter ⟨a.head.cols, false, []⟩ (a.named na) (on.inside a.head.ids))

theorem lonely_ok (hp : AgainPlaced M x y o a na b nb on v) : ∀ {rs : List (Vals b.head.ids)} {l}, Lonely.Ev M x o a on (rs.map (·.row)) (.ok l) →
    ∃ F : List (Vals b.head.ids × Bool), F.map (·.1) = rs ∧ l = (F.filter (!·.2)).map (fun p => (nullRow a.head).with p.1.row) ∧
      ∀ p ∈ F, Expr.Ev M y o p.1.row (metOf a na on) (.ok (some (.bool p.2)))
  | [], _, h => by cases h; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | r :: rs, _, h => by
    cases h with | cons h1 h2 h3 =>
    obtain ⟨F, rfl, rfl, h4⟩ := lonely_ok hp h3
    obtain ⟨ws, rfl⟩ := h1.vals
    obtain ⟨q, hq⟩ := hp.handedA r
    rw [List.map_map] at h2
    obtain ⟨es, rfl, -, h5⟩ := keep_map (f := fun e : Vals a.head.ids => e.row.with r.row) (g := fun e => e.row) (fun e _ res => hp.condA hq e) h2
    refine ⟨(r, !es.isEmpty) :: F, rfl, ?_, ?_⟩
    · rw [List.isEmpty_map]; cases es <;> simp
    · intro p hm
      rcases List.mem_cons.1 hm with rfl | hm
      · have := Expr.Ev.exists (t := boolT) hq (named_filter (hp.left h1) h5)
        rwa [List.isEmpty_map] at this
      · exact h4 p hm

theorem lonely_error (hp : AgainPlaced M x y o a na b nb on v) {rs : List (Vals b.head.ids)} {e : Err} (h : Lonely.Ev M x o a on (rs.map (·.row)) (.error e)) :
    ∃ r ∈ rs.map (·.row), Expr.Ev M y o r (metOf a na on) (.error e) := by
  generalize hl : rs.map (·.row) = l at h ⊢
  cases h with
  | err h1 h2 =>
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 (hl ▸ h1)
    obtain ⟨q, hq⟩ := hp.handedA r
    exact ⟨_, h1, .subErr hq (.input (List.mem_singleton.2 rfl) (hp.left h2))⟩
  | onErr h1 h2 h3 =>
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 (hl ▸ h1)
    obtain ⟨q, hq⟩ := hp.handedA r
    obtain ⟨ws, rfl⟩ := h2.vals
    rw [List.map_map] at h3
    exact ⟨_, h1, .subErr hq (.filterErr (hp.left h2)
      (keep_map_error (f := fun e : Vals a.head.ids => e.row.with r.row) (g := fun e => e.row) (fun e _ res => hp.condA hq e) h3))⟩

theorem keep_unmet {ι : Type} {q : Asn} {f : Col} {R : ι → Asn} {m : ι → Bool} (h : ∀ i, R i f.id = some (some (.bool (m i)))) :
    ∀ l : List ι, Keep.Ev M y q (some (ifE boolT (Build.at_ f) no yes)) (l.map R) (.ok ((l.filter (!m ·)).map R))
  | [] => .nil
  | i :: l => by
    have ih := keep_unmet (q := q) h l
    rw [List.map_cons, List.filter_cons]
    cases hm : m i with
    | true =>
      exact .no (v := some (.bool false)) (if_ok.2 (.inl ⟨.col (by rw [h, hm]), .lit rfl⟩)) (by decide) ih
    | false =>
      exact .yes (if_ok.2 (.inr ⟨some (.bool false), .col (by rw [h, hm]), by decide, .lit rfl⟩)) ih

theorem lonelyScan_ok (hp : AgainPlaced M x y o a na b nb on v) {bs u : List Asn} {f : Col} (hf : f.id = v.id) (ht : f.type = boolT) (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Lonely.Ev M x o a on bs (.ok u)) :
    ∃ L : List (Vals (a.head.ids ++ b.head.ids)), u = L.map (·.row) ∧ Scan.Ev M y o (lonelyScan a na b nb on f) (.ok u) := by
  have hv := hp.new
  simp only [List.mem_append, not_or, ← hf] at hv
  have hs : f.type.sql?.isSome = true := by rw [ht]; decide
  obtain ⟨rs, rfl⟩ := h1.vals
  obtain ⟨F, rfl, rfl, h3⟩ := lonely_ok hp h2
  have hr : ∀ e : Vals b.head.ids, (nullRow a.head).with e.row = Vals.row (ids := a.head.ids ++ b.head.ids) ⟨(nulls a.head.ids).1 ++ e.1, by simp [nulls, e.2]⟩ :=
    fun e => (of_join (nulls a.head.ids).2 hp.ids).symm
  refine ⟨(F.filter (!·.2)).map fun p => ⟨(nulls a.head.ids).1 ++ p.1.1, by simp [nulls, p.1.2]⟩, by
    rw [List.map_map]; exact List.map_congr_left fun p _ => hr p.1, ?_⟩
  let R : Vals b.head.ids × Bool → Asn := fun p => (p.1.row.with (.of [f.id] [some (.bool p.2)])).only (b.head.ids ++ [f.id])
  have hR : ∀ p i, R p i = if i = f.id then some (some (.bool p.2)) else p.1.row i := fun p i => by
    by_cases hi : i = f.id
    · simp [R, Asn.only, Asn.with, Asn.of, hi]
    · by_cases hb : i ∈ b.head.ids
      · simp [R, Asn.only, Asn.with, Asn.of, hi, hb, Asn.empty]
      · simp [R, Asn.only, hi, hb, Vals.row, of_out hb]
  have h1' := hp.right (q := o) h1
  rw [List.map_map] at h1'
  refine .project (l := (F.filter (!·.2)).map R) (.filter (.project h1' (computed_all (f := fun p : Vals b.head.ids × Bool => p.1.row) (g := fun p => [some (.bool p.2)])
      fun p hm => .cons (h3 p hm) .nil) (l' := F.map R) (.of_eq ?_)) (keep_unmet (R := R) (m := (·.2)) (fun p => by rw [hR]; simp) F) (.of_eq ?_))
    (computed_all (g := fun _ => a.head.cols.map fun _ => none) fun p _ => ?_) (.of_eq ?_)
  · rw [ids_and hs, List.map_map]; rfl
  · rw [ids_and hs, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    funext i
    simp only [Function.comp, Asn.only, R]
    split <;> rfl
  · rw [List.map_map]; exact blanks_ev _
  · rw [append_ids, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    funext i
    have hc : (a.head.cols.map fun k => (k, nullOf k)).map (·.1.id) = a.head.ids := by rw [List.map_map]; rfl
    have hn : (Asn.of a.head.ids (a.head.cols.map fun _ => none)) = nullRow a.head := by unfold nullRow Head.ids; rw [List.map_map]; rfl
    simp only [Function.comp, hc, hn]
    by_cases ha : i ∈ a.head.ids
    · obtain ⟨w, hw⟩ := of_there (nulls a.head.ids).2 ha
      have hw : nullRow a.head i = some w := hw
      simp [Asn.only, Asn.with, ha, hw, Vals.row, of_out (hp.apart ha)]
    · have hw : nullRow a.head i = none := of_out ha
      by_cases hb : i ∈ b.head.ids
      · have : i ≠ f.id := fun e => hv.2 (e ▸ hb)
        simp [Asn.only, Asn.with, hb, hw, hR, this]
      · simp [Asn.only, Asn.with, ha, hb, hw, Vals.row, of_out hb]

theorem lonelyScan_error (hp : AgainPlaced M x y o a na b nb on v) {bs : List Asn} {f : Col} {e : Err} (h1 : Item.Ev M x o b (.ok bs))
    (h2 : Lonely.Ev M x o a on bs (.error e)) : Scan.Ev M y o (lonelyScan a na b nb on f) (.error e) := by
  obtain ⟨rs, rfl⟩ := h1.vals
  obtain ⟨r, h3, h4⟩ := lonely_error hp h2
  exact .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (.projectErr (hp.right h1) (.err h3 (.err (List.mem_singleton.2 rfl) h4))))

theorem lonelyScan_item (hp : AgainPlaced M x y o a na b nb on v) {f : Col} {e : Err} (h1 : Item.Ev M x o b (.error e)) : Scan.Ev M y o (lonelyScan a na b nb on f) (.error e) :=
  .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (hp.right h1)))

theorem idleScan_ok (hp : AgainPlaced M x y o a na b nb on v) {bs : List Asn} (h1 : Item.Ev M x o b (.ok bs)) : Scan.Ev M y o (idleScan a b nb) (.ok []) := by
  have hn : ∀ l : List Asn, Keep.Ev M y o (some no) l (.ok []) := fun l => by
    induction l with
    | nil => exact .nil
    | cons r l ih => exact .no (.lit rfl) (by decide) ih
  exact .project (.filter (hp.right h1) (hn _) (.of_eq rfl)) .nil (.of_eq rfl)

/-- The rows of `b` without a partner, kept or not. -/
theorem again_rest (hp : AgainPlaced M x y o a na b nb on v) {keep : Bool} {bs u : List Asn} {f : Col} (hf : f.id = v.id) (ht : f.type = boolT) (h1 : Item.Ev M x o b (.ok bs))
    (h2 : if keep then Lonely.Ev M x o a on bs (.ok u) else u = []) : ∃ L : List (Vals (a.head.ids ++ b.head.ids)), u = L.map (·.row) ∧
      Scan.Ev M y o (if keep then lonelyScan a na b nb on f else idleScan a b nb) (.ok u) := by
  cases keep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    subst h2
    exact ⟨[], rfl, idleScan_ok hp h1⟩
  | true => exact lonelyScan_ok hp hf ht h1 h2

theorem idleScan_item (hp : AgainPlaced M x y o a na b nb on v) {e : Err} (h1 : Item.Ev M x o b (.error e)) : Scan.Ev M y o (idleScan a b nb) (.error e) :=
  .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) (hp.right h1))

end

/-! ## The whole -/

theorem longest_le {n : String} : ∀ {us : List Dep}, .name n ∈ us → n.length ≤ longest us
  | [], h => by cases h
  | u :: us, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left ..
    · have := longest_le h
      cases u <;> simp only [longest] <;> omega

theorem longer_clear (us : List Dep) (s : String) : Clear (· = longerName us ++ s) us := by
  rintro n hn rfl
  have := longest_le hn
  simp only [longerName, String.length_append, String.length_ofList, List.length_replicate] at this
  omega

theorem Clear.or {N N' : String → Prop} {us : List Dep} (h : Clear N us) (h' : Clear N' us) : Clear (fun n => N n ∨ N' n) us := fun n hn => fun | .inl e => h n hn e | .inr e => h' n hn e

theorem Ctx.Off.trans_add {N : String → Prop} {x x' : Ctx} (h : Ctx.Off M N x x') {n : String} (hn : N n) (s : Scan) (o : Asn) : Ctx.Off M N x (x'.add n s o) := by
  refine ⟨h.1, fun m hm => ?_⟩
  have := h.2 m hm
  simpa only [Ctx.add, Ctx.withs, List.lookup_cons, beq_eq_false_iff_ne.2 fun e : m = n => hm (e ▸ hn)] using this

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
variable {x : Ctx} {o : Asn} {h : Head} {a b : Scan} {on : Expr} {keepA keepB : Bool}

/-- What `againFits` establishes, in the place inside the WITH that is written. -/
theorem placed_of (hf : againFits h a b on = true) (ho : ∀ c ∈ on.around, c.2 = true → ∃ w, o c.1.id = some w) :
    let na := longerName (a.deps ++ (b.deps ++ on.deps))
    let v : Col := ⟨freshId (a.head.cols ++ b.head.cols ++ h.all ++ on.around.map (·.1)), "$again", "row", elementRow b.head.cols⟩
    AgainPlaced M x (x.addAll o [(na, a), (na ++ "#", b)]) o a na b (na ++ "#") on v ∧ h.ordered = false ∧ ∀ i ∈ h.ids, i ∈ a.head.ids ++ b.head.ids := by
  intro na v
  simp only [againFits, Bool.and_eq_true, Bool.not_eq_true', distinct_nodup, List.all_eq_true, List.map_map, List.contains_iff_mem] at hf
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hf
  have hc : Clear (fun n => n = na ∨ n = na ++ "#") (a.deps ++ (b.deps ++ on.deps)) := by
    refine Clear.or (N := (· = na)) (N' := (· = na ++ "#")) ?_ (longer_clear _ _)
    have := longer_clear (a.deps ++ (b.deps ++ on.deps)) ""
    rwa [String.append_empty] at this
  have hne : na ≠ na ++ "#" := fun e => by simpa [String.length_append] using congrArg String.length e
  have o1 : Ctx.Off M (fun n => n = na ∨ n = na ++ "#") x (x.add na a o) :=
    Ctx.Off.trans_add (x' := x) ⟨rfl, fun m _ => by cases x.withs.lookup m with | none => trivial | some y => exact ⟨rfl, fun _ => .rfl⟩⟩ (.inl rfl) a o
  have o2 := o1.trans_add (.inr rfl) b o
  refine ⟨⟨?_, ?_, Expr.off on hc.right.right o2, ?_, ?_, rfl, ?_, ?_, ?_⟩, h1, fun i hi => h6 i hi⟩
  · intro q res hi
    exact named_ev (by simp only [Ctx.addAll, List.foldl, Ctx.add, Ctx.withs, List.lookup_cons, beq_eq_false_iff_ne.2 hne, beq_self_eq_true]) hi
  · intro q res hi
    exact named_ev (x := x.add na a o) (by simp only [Ctx.addAll, List.foldl, Ctx.add, Ctx.withs, List.lookup_cons, beq_self_eq_true]) (hi.same (Scan.off b hc.right.left o1))
  · simpa [Head.ids] using h2
  · intro hi
    have : v.id ∈ (a.head.cols ++ b.head.cols).map (·.id) := by simpa [Head.ids] using hi
    obtain ⟨k, hk, e⟩ := List.mem_map.1 this
    exact Nat.lt_irrefl _ (e ▸ fresh_above (List.mem_append_left _ (List.mem_append_left _ hk)))
  · exact h3
  · exact h4
  · intro c hc'
    have := h5 c hc'
    cases hb : c.2 with
    | true => exact ho c hc' hb
    | false => simpa [hb] using this

/-- 題名: 項目を行ごとに計算し直す結合に許される結果は、どれも、書き直した走査に許される

変数:
* `M` — 演算と関数と外部の呼び出しの意味
* `x` — 読むテーブルと、名前の付いた問い合わせの結果
* `o` — 外側の問い合わせの行
* `h` — 走査が渡す列
* `a` — 行ごとに相手を計算し直す項目
* `b` — 計算し直される項目
* `on` — 結合の条件
* `keepA` — 相手の無い `a` の行を残すか
* `keepB` — 相手の無い `b` の行を残すか
* `res` — 結果 -/
theorem againScan_all (hf : againFits h a b on = true) (ho : ∀ c ∈ on.around, c.2 = true → ∃ w, o c.1.id = some w) {res}
    (hv : Again.Ev M x o h a b on keepA keepB res) : Scan.Ev M x o (againScan h a b on keepA keepB) res := by
  obtain ⟨hp, h1, h2⟩ := placed_of (M := M) (x := x) hf ho
  let all : Head := ⟨a.head.cols ++ b.head.cols, false, []⟩
  have hi : (kept all.all).map (·.id) = a.head.ids ++ b.head.ids := append_ids a.head b.head
  unfold againScan
  cases hv with
  | rows h3 h4 h8 h5 h6 =>
    obtain ⟨L, rfl, h7⟩ := drivenScan_ok hp h3 h4
    obtain ⟨U, rfl, h10⟩ := again_rest hp (f := ⟨_, "$again", "partner", boolT⟩) rfl rfl h8 h5
    refine shown_with (.unionAll (.cons h7 (by rw [hi]; exact again_vals hp.ids L) (.cons h10 (by rw [hi]; exact again_vals hp.ids U) .nil)) (.refl _)) (h6.trans (.of_eq ?_))
    rw [show Head.ids _ = _ from append_ids a.head b.head, List.append_nil, List.map_append, List.map_append, List.map_append]
    simp only [List.map_map]; rfl
  | itemErr h3 => exact .withsErr (.input (List.mem_singleton.2 rfl) (.unionErr (.err (List.mem_cons_self ..) (drivenScan_item hp h3))))
  | drivenErr h3 h4 => exact .withsErr (.input (List.mem_singleton.2 rfl) (.unionErr (.err (List.mem_cons_self ..) (drivenScan_error hp h3 h4))))
  | restErr h4 =>
    refine .withsErr (.input (List.mem_singleton.2 rfl) (.unionErr (.err (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_)))
    cases keepB with
    | false => exact idleScan_item hp h4
    | true => exact lonelyScan_item hp h4
  | lonelyErr h3 h4 h5 =>
    subst h3
    exact .withsErr (.input (List.mem_singleton.2 rfl) (.unionErr (.err (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (lonelyScan_error hp h4 h5))))

end

end Flowtract.GoogleSql.Tree
