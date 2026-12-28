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
def Clear (N : String → Prop) (us : List Use) : Prop := ∀ n, .name n ∈ us → ¬ N n

variable {N : String → Prop}

theorem Clear.left {us vs : List Use} (h : Clear N (us ++ vs)) : Clear N us := fun n hn => h n (List.mem_append_left _ hn)
theorem Clear.right {us vs : List Use} (h : Clear N (us ++ vs)) : Clear N vs := fun n hn => h n (List.mem_append_right _ hn)
theorem Clear.tail {u : Use} {us : List Use} (h : Clear N (u :: us)) : Clear N us := fun n hn => h n (List.mem_cons_of_mem _ hn)

mutual
theorem Expr.off : ∀ (a : Expr) {x x' : Ctx}, Clear N a.uses → Ctx.Off M N x x' → Expr.Same M x x' a a
  | .lit t l e i, _, _, _, _ => lit_same t l e i
  | .col c b, _, _, _, _ => col_same c b
  | .call f t as, _, _, c, h => call_same f t (Exprs.off as (by unfold Expr.uses at c; exact c.tail) h)
  | .cast t a s, _, _, c, h => cast_same t s (Expr.off a (by unfold Expr.uses at c; exact c) h)
  | .makeStruct t as, _, _, c, h => makeStruct_same t (Exprs.off as (by unfold Expr.uses at c; exact c) h)
  | .getField t a i, _, _, c, h => getField_same t i (Expr.off a (by unfold Expr.uses at c; exact c) h)
  | .withExpr t vs a b, _, _, c, h => withExpr_same t vs a (Expr.off b (by unfold Expr.uses at c; exact c) h)
  | .subquery t k ps none s, _, _, c, h => subquery_same t k ps (i := none) (i' := none) trivial (Scan.off s (by unfold Expr.uses at c; exact c) h)
  | .subquery t k ps (some a) s, _, _, c, h =>
    subquery_same t k ps (i := some a) (i' := some a) (Expr.off a (by unfold Expr.uses at c; exact c.left) h) (Scan.off s (by unfold Expr.uses at c; exact c.right) h)
theorem Exprs.off : ∀ (as : List Expr) {x x' : Ctx}, Clear N (Exprs.uses as) → Ctx.Off M N x x' → Each (Expr.Same M x x') as as
  | [], _, _, _, _ => trivial
  | a :: as, _, _, c, h => ⟨Expr.off a (by unfold Exprs.uses at c; exact c.left) h, Exprs.off as (by unfold Exprs.uses at c; exact c.right) h⟩
theorem Expr.off? : ∀ (a : Option Expr) {x x' : Ctx}, Clear N (Expr.uses? a) → Ctx.Off M N x x' → OptSame (Expr.Same M x x') a a
  | none, _, _, _, _ => trivial
  | some a, _, _, c, h => Expr.off a (by unfold Expr.uses? at c; exact c) h
theorem Computed.off : ∀ (cs : List (Col × Expr)) {x x' : Ctx}, Clear N (Computed.uses cs) → Ctx.Off M N x x' → ComputedSame M x x' cs cs
  | [], _, _, _, _ => trivial
  | (_, a) :: as, _, _, c, h => ⟨⟨rfl, Expr.off a (by unfold Computed.uses at c; exact c.left) h⟩, Computed.off as (by unfold Computed.uses at c; exact c.right) h⟩
theorem Aggs.off : ∀ (as : List (Col × Agg)) {x x' : Ctx}, Clear N (Aggs.uses as) → Ctx.Off M N x x' → AggsSame M x x' as as
  | [], _, _, _, _ => trivial
  | (_, .mk f t as d n hv is l) :: rest, _, _, c, h =>
    ⟨⟨rfl, agg_same f t d n hv is l (Exprs.off as (by unfold Aggs.uses at c; exact c.tail.left) h)⟩, Aggs.off rest (by unfold Aggs.uses at c; exact c.tail.right) h⟩
theorem Calls.off : ∀ (as : List Agg) {x x' : Ctx}, Clear N (Calls.uses as) → Ctx.Off M N x x' → Each (Agg.Alike M x x') as as
  | [], _, _, _, _ => trivial
  | .mk _ _ as _ _ _ _ _ :: rest, _, _, c, h =>
    ⟨⟨_, rfl, Exprs.off as (by unfold Calls.uses at c; exact c.tail.left) h⟩, Calls.off rest (by unfold Calls.uses at c; exact c.tail.right) h⟩
theorem Wins.off : ∀ (as : List (Col × Win)) {x x' : Ctx}, Clear N (Wins.uses as) → Ctx.Off M N x x' → WinsSame M x x' as as
  | [], _, _, _, _ => trivial
  | (_, .mk _ _ as _ _ _) :: rest, _, _, c, h =>
    ⟨⟨rfl, _, rfl, Exprs.off as (by unfold Wins.uses at c; exact c.tail.left) h⟩, Wins.off rest (by unfold Wins.uses at c; exact c.tail.right) h⟩
theorem Groups.off : ∀ (gs : List WinGroup) {x x' : Ctx}, Clear N (Groups.uses gs) → Ctx.Off M N x x' → Each (WinGroup.Same M x x') gs gs
  | [], _, _, _, _ => trivial
  | .mk _ _ fs :: rest, _, _, c, h => ⟨⟨rfl, rfl, Wins.off fs (by unfold Groups.uses at c; exact c.left) h⟩, Groups.off rest (by unfold Groups.uses at c; exact c.right) h⟩
theorem TvfArgs.off : ∀ (as : List TvfArg) {x x' : Ctx}, Clear N (TvfArgs.uses as) → Ctx.Off M N x x' → Each (TvfArg.Same M x x') as as
  | [], _, _, _, _ => trivial
  | .scalar a :: as, _, _, c, h => ⟨Expr.off a (by unfold TvfArgs.uses at c; exact c.left) h, TvfArgs.off as (by unfold TvfArgs.uses at c; exact c.right) h⟩
  | .relation s _ :: as, _, _, c, h => ⟨⟨Scan.off s (by unfold TvfArgs.uses at c; exact c.left) h, rfl⟩, TvfArgs.off as (by unfold TvfArgs.uses at c; exact c.right) h⟩
  | .model _ _ :: as, _, _, c, h => ⟨⟨rfl, rfl⟩, TvfArgs.off as (by unfold TvfArgs.uses at c; exact c) h⟩
theorem Entries.off : ∀ (es : List (String × Scan)) {x x' : Ctx}, Clear N (Entries.uses es) → Ctx.Off M N x x' → ∀ o, Ctx.Off M N (x.addAll o es) (x'.addAll o es)
  | [], _, _, _, h, _ => h
  | (n, s) :: es, _, _, c, h, o => Entries.off es (by unfold Entries.uses at c; exact c.right) (h.add n (Scan.off s (by unfold Entries.uses at c; exact c.left) h) o) o
theorem Inputs.off : ∀ (is : List (Scan × List Col)) {x x' : Ctx}, Clear N (Inputs.uses is) → Ctx.Off M N x x' → InputsSame M x x' is is
  | [], _, _, _, _ => trivial
  | (s, _) :: is, _, _, c, h => ⟨⟨Scan.off s (by unfold Inputs.uses at c; exact c.left) h, rfl⟩, Inputs.off is (by unfold Inputs.uses at c; exact c.right) h⟩
theorem Scan.off? : ∀ (s : Option Scan) {x x' : Ctx}, Clear N (Scan.uses? s) → Ctx.Off M N x x' → OptSame (Scan.Same M x x') s s
  | none, _, _, _, _ => trivial
  | some s, _, _, c, h => Scan.off s (by unfold Scan.uses? at c; exact c) h
/-- **A scan means the same under other queries of names it does not use.** -/
theorem Scan.off : ∀ (s : Scan) {x x' : Ctx}, Clear N s.uses → Ctx.Off M N x x' → Scan.Same M x x' s s
  | .singleRow hd, _, _, _, h => singleRow_same hd h.1
  | .table hd n a is, _, _, _, h => table_same hd n a is h.1
  | .filter hd i p, _, _, c, h => by unfold Scan.uses at c; exact filter_same hd (Scan.off i c.left h) (Expr.off p c.right h)
  | .project hd cs i, _, _, c, h => by unfold Scan.uses at c; exact project_same hd (Scan.off i c.left h) (Computed.off cs c.right h)
  | .join hd k l r on u, _, _, c, h => by
    unfold Scan.uses at c; exact joined_same hd k u (Scan.off l c.left h) (Scan.off r c.right.left h) (Expr.off? on c.right.right h)
  | .aggregate hd i ks as, _, _, c, h => by
    unfold Scan.uses at c; exact aggregate_same hd (Scan.off i c.left h) (Computed.off ks c.right.left h) (Aggs.off as c.right.right h)
  | .grouping hd i ks as gs cs b, _, _, c, h => by unfold Scan.uses at c; exact grouping_same hd i ks as gs cs (Scan.off b c h)
  | .keyed hd s b, _, _, c, h => by unfold Scan.uses at c; exact keyed_same hd s (Scan.off b c h)
  | .analytic hd i gs, _, _, c, h => by unfold Scan.uses at c; exact analytic_same hd (Scan.off i c.left h) (Groups.off gs c.right h)
  | .setOp hd k is, _, _, c, h => by unfold Scan.uses at c; exact setOp_same hd k (Inputs.off is c h)
  | .array hd i as es off on out, _, _, c, h => by
    unfold Scan.uses at c; exact array_same hd es off out (Scan.off? i c.left h) (Exprs.off as c.right.left h) (Expr.off? on c.right.right h)
  | .withs hd es q, _, _, c, h => by unfold Scan.uses at c; exact withs_same hd fun o => Scan.off q c.right (Entries.off es c.left h o)
  | .withRef hd n, _, _, c, h => by unfold Scan.uses at c; exact withRef_off hd h (c n (List.mem_singleton_self _))
  | .recursive hd b st, _, _, c, h => by
    unfold Scan.uses at c; exact recursive_same hd (Inputs.off b c.left h) fun rows => Inputs.off st c.right (h.bind rows)
  | .recursiveRef hd, _, _, _, h => recursiveRef_same hd h.1
  | .tvf hd n a rs out as is sig, _, _, c, h => by unfold Scan.uses at c; exact tvf_same hd n a rs out is sig (TvfArgs.off as c.tail h)
  | .pivot hd i ks calls t vs cs, _, _, c, h => by
    unfold Scan.uses at c
    exact pivot_same hd cs (Scan.off i c.left h) (Computed.off ks c.right.left h) (Calls.off calls c.right.right.left h) (Expr.off t c.right.right.right.left h)
      (Exprs.off vs c.right.right.right.right h)
  | .unpivot hd i vs c' ls as ps n, _, _, c, h => by
    unfold Scan.uses at c; exact unpivot_same hd vs c' ls as n (Scan.off i c.left h) (Computed.off ps c.right h)
  | .sample hd i m z u, _, _, c, h => by unfold Scan.uses at c; exact sample_same hd m z u (Scan.off i c.tail h)
  | .orderBy hd i is, _, _, c, h => by unfold Scan.uses at c; exact orderBy_same hd is (Scan.off i c h)
  | .limit hd i c' d, _, _, c, h => by unfold Scan.uses at c; exact limit_same hd c' d (Scan.off i c h)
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

/-- **A join in which the item `b` is computed again for every row of the item `a`.** The rows of `b` that no row of `a` matches come from an evaluation of their own.

意味: 項目 `a` の行ごとに項目 `b` を計算し直す結合に許される結果。`keepA` と `keepB` は、相手の無い行を残すかどうか。 -/
inductive Again.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (a b : Scan) (on : Expr) (keepA keepB : Bool) : Except Err (List Asn) → Prop
  | rows {as l bs u l'} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keepA as (.ok l) →
      (if keepB then Item.Ev M x o b (.ok bs) ∧ Lonely.Ev M x o a on bs (.ok u) else u = []) → l'.Perm ((l ++ u).map (Asn.only h.ids)) →
      Again.Ev M x o h a b on keepA keepB (.ok l')
  | itemErr {e} : Item.Ev M x o a (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
  | drivenErr {as e} : Item.Ev M x o a (.ok as) → Driven.Ev M x o b on keepA as (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
  | restErr {e} : keepB = true → Item.Ev M x o b (.error e) → Again.Ev M x o h a b on keepA keepB (.error e)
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

theorem Item.vals {x : Ctx} {o : Asn} {s : Scan} {l : List Asn} (h : Item.Ev M x o s (.ok l)) : ∃ ws : List (Vals s.head.ids), l = ws.map (·.row) := by
  cases h with | rows h1 h2 h3 =>
  obtain ⟨ws, rfl⟩ := mapM_vals h2
  obtain ⟨m, rfl, -⟩ := UnnestOn.perm_map_inv (f := fun v : Vals s.head.ids => v.row) h3 (by rw [List.map_map]; rfl)
  exact ⟨m, rfl⟩

theorem Item.same {x x' : Ctx} {o : Asn} {s : Scan} {res} (hs : Scan.Same M x x' s s) (h : Item.Ev M x o s res) : Item.Ev M x' o s res := by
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

end Flowtract.GoogleSql.Tree
