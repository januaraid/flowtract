import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.Placed — the order of the columns of a table function does not reach the result

A contract may leave open in which order a table function returns its columns. The analyzer is told one order, and its answer refers to a column of the result by its position in
`output`. `Scan.placed` writes the same statement for a function that returns its columns in another order: everywhere, in subqueries, in WITH and in arguments of other
calls, the call lists its output in the new order and picks the same columns by their new positions. `Stmt.placed_ev` says that this statement has exactly the same outcomes, failures included, under the
same names and types of the output columns, in the same order. It holds for every tree and for every permutation; no kind of statement is listed.

What is left is a matter of the analyzer: that its answer for the other order is this tree. Its answers list columns by name lookup, and a place where it writes down all columns of the result in their
order (a star, a row as one value) would differ. These places are refused (`Tree.orderReasons`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: 列を並べ替えたテーブル関数。関数の名前とシグネチャから、並べ替えた関数のシグネチャと、新しい並びの各位置に来る、もとの位置。並べ替えない関数では「なし」。
例: 結果が `id`、`score` の順の関数を `score`、`id` の順にするなら、`[1, 0]`。 -/
abbrev Moves := String → Sig → Option (Sig × List Nat)

/-- 意味: 行の値を、`π` の並びで取り出したもの。 -/
def along (π : List Nat) (r : List Value) : List Value := π.map fun k => (r[k]?).getD .null

/-- **The function with its columns in another order.** Which rows it returns, and how it fails, is unchanged.

意味: `mv` のシグネチャの関数が、もとの関数と同じ引数に、同じ行を、列だけを並べ替えて返し、同じ失敗をすること。 -/
def Meaning.Moved (M : Meaning) (mv : Moves) : Prop :=
  ∀ n sig sig' π, mv n sig = some (sig', π) → ∀ rs vs,
    (∀ e, M.tvf n sig' rs vs (.error e) ↔ M.tvf n sig rs vs (.error e)) ∧
      ∀ t', (∀ r ∈ t', r.length = π.length) → (M.tvf n sig' rs vs (.ok t') ↔ ∃ t, M.tvf n sig rs vs (.ok t) ∧ (∀ r ∈ t, r.length = π.length) ∧ t' = t.map (along π))

/-- 意味: 呼び出し 1 つを、列を並べ替えた関数の呼び出しに書き直したもの。`π` が出力の列の並べ替えでないか、`is` に無い位置があれば、そのまま。 -/
def tvfPlaced (mv : Moves) (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) : Scan :=
  match mv n sig with
  | some (sig', π) => if π.Perm (List.range out.length) ∧ ∀ i ∈ is, i < out.length then .tvf h n a rs (π.filterMap (out[·]?)) as (is.map π.idxOf) sig' else .tvf h n a rs out as is sig
  | none => .tvf h n a rs out as is sig

theorem along_get {π : List Nat} {r : List Value} {i : Nat} (hi : i ∈ π) (hr : i < r.length) : (along π r)[π.idxOf i]? = r[i]? := by
  have h := List.idxOf_lt_length_of_mem hi
  simp [along, List.getElem?_map, List.getElem?_eq_getElem h, List.getElem_idxOf h, List.getElem?_eq_getElem hr]

theorem mapM_along {π is : List Nat} {r : List Value} (hi : ∀ i ∈ is, i ∈ π ∧ i < r.length) : (is.map π.idxOf).mapM ((along π r)[·]?) = is.mapM (r[·]?) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.mapM_cons, along_get (hi i List.mem_cons_self).1 (hi i List.mem_cons_self).2, ih fun j hj => hi j (List.mem_cons_of_mem _ hj)]

theorem rows_along {π is : List Nat} {t : List (List Value)} (hi : ∀ r ∈ t, ∀ i ∈ is, i ∈ π ∧ i < r.length) :
    (t.map (along π)).mapM (fun r => (is.map π.idxOf).mapM (r[·]?)) = t.mapM fun r => is.mapM (r[·]?) := by
  induction t with
  | nil => rfl
  | cons r t ih => simp only [List.map_cons, List.mapM_cons, mapM_along (hi r List.mem_cons_self), ih fun s hs => hi s (List.mem_cons_of_mem _ hs)]

variable {M : Meaning} {mv : Moves}

theorem tvfPlaced_head (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) :
    (tvfPlaced mv h n a rs out as is sig).head = h := by
  unfold tvfPlaced
  split
  · split <;> rfl
  · rfl

theorem tvfPlaced_ev (hM : M.Moved mv) {x : Ctx} {o : Asn} (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (as : List TvfArg) (is : List Nat) (sig : Sig) (res) :
    Scan.Ev M x o (.tvf h n a rs out as is sig) res ↔ Scan.Ev M x o (tvfPlaced mv h n a rs out as is sig) res := by
  unfold tvfPlaced
  split
  case h_2 => rfl
  rename_i sig' π hm
  split
  case isFalse => rfl
  rename_i hp
  obtain ⟨hp, hi⟩ := hp
  have hlen : π.length = out.length := by simpa using hp.length_eq
  have hmem : ∀ i ∈ is, i ∈ π := fun i h => hp.mem_iff.2 (List.mem_range.2 (hi i h))
  have hout : (π.filterMap (out[·]?)).length = out.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length.2, hlen]
    intro k hk
    simp [List.getElem?_eq_getElem (List.mem_range.1 (hp.mem_iff.1 hk))]
  constructor
  · intro hv
    cases hv with
    | @tvf _ _ _ _ _ _ _ _ _ _ _ t rows _ h1 h2 h3 h4 h5 =>
      refine .tvf (t := t.map (along π)) h1 (((hM n sig sig' π hm _ _).2 _ (by simp [along])).2 ⟨t, h2, fun r hr => (h3 r hr).trans hlen.symm, rfl⟩) (by simp [along, hout, hlen]) ?_ h5
      rw [rows_along fun r hr i hj => ⟨hmem i hj, by rw [h3 r hr]; exact hi i hj⟩]
      exact h4
    | tvfErr h1 h2 => exact .tvfErr h1 (((hM n sig sig' π hm _ _).1 _).2 h2)
    | tvfArgErr h1 => exact .tvfArgErr h1
    | input hm _ => cases hm
  · intro hv
    cases hv with
    | tvf h1 h2 h3 h4 h5 =>
      obtain ⟨t, h6, h7, rfl⟩ := ((hM n sig sig' π hm _ _).2 _ (fun r hr => (h3 r hr).trans (hout.trans hlen.symm))).1 h2
      refine .tvf h1 h6 (fun r hr => (h7 r hr).trans hlen) ?_ h5
      rw [rows_along fun r hr i hj => ⟨hmem i hj, by rw [h7 r hr, hlen]; exact hi i hj⟩] at h4
      exact h4
    | tvfErr h1 h2 => exact .tvfErr h1 (((hM n sig sig' π hm _ _).1 _).1 h2)
    | tvfArgErr h1 => exact .tvfArgErr h1
    | input hm _ => cases hm

/-! ## The whole tree -/

mutual
/-- 意味: 式の中の問い合わせの、テーブル関数の呼び出しを書き直した式。 -/
def Expr.placed (mv : Moves) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c b => .col c b
  | .call f t as => .call f t (Exprs.placed mv as)
  | .cast t a s => .cast t (a.placed mv) s
  | .makeStruct t as => .makeStruct t (Exprs.placed mv as)
  | .getField t a i => .getField t (a.placed mv) i
  | .withExpr t vs a b => .withExpr t vs a (b.placed mv)
  | .subquery t k ps none s => .subquery t k ps none (s.placed mv)
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.placed mv)) (s.placed mv)
def Exprs.placed (mv : Moves) : List Expr → List Expr
  | [] => []
  | a :: as => a.placed mv :: Exprs.placed mv as
def Expr.placed? (mv : Moves) : Option Expr → Option Expr
  | none => none
  | some a => some (a.placed mv)
def Computed.placed (mv : Moves) : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.placed mv) :: Computed.placed mv as
def Aggs.placed (mv : Moves) : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, .mk f t as d n h o l) :: rest => (c, .mk f t (Exprs.placed mv as) d n h o l) :: Aggs.placed mv rest
def Calls.placed (mv : Moves) : List Agg → List Agg
  | [] => []
  | .mk f t as d n h o l :: rest => .mk f t (Exprs.placed mv as) d n h o l :: Calls.placed mv rest
def Wins.placed (mv : Moves) : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, .mk f t as d n fr) :: rest => (c, .mk f t (Exprs.placed mv as) d n fr) :: Wins.placed mv rest
def Groups.placed (mv : Moves) : List WinGroup → List WinGroup
  | [] => []
  | .mk p o fs :: rest => .mk p o (Wins.placed mv fs) :: Groups.placed mv rest
def TvfArgs.placed (mv : Moves) : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar (e.placed mv) :: TvfArgs.placed mv as
  | .relation s cs :: as => .relation (s.placed mv) cs :: TvfArgs.placed mv as
  | .model n i :: as => .model n i :: TvfArgs.placed mv as
def Entries.placed (mv : Moves) : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.placed mv) :: Entries.placed mv es
def Inputs.placed (mv : Moves) : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.placed mv, cs) :: Inputs.placed mv is
def Scan.placed? (mv : Moves) : Option Scan → Option Scan
  | none => none
  | some s => some (s.placed mv)
/-- 意味: 走査の、どの深さにあるテーブル関数の呼び出しも、列を並べ替えた関数の呼び出しに書き直したもの（`tvfPlaced`）。ほかは変わらない。 -/
def Scan.placed (mv : Moves) : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => .table h n a is
  | .filter h i p => .filter h (i.placed mv) (p.placed mv)
  | .project h cs i => .project h (Computed.placed mv cs) (i.placed mv)
  | .join h k l r on u => .join h k (l.placed mv) (r.placed mv) (Expr.placed? mv on) u
  | .aggregate h i ks as => .aggregate h (i.placed mv) (Computed.placed mv ks) (Aggs.placed mv as)
  | .grouping h i ks as gs cs b => .grouping h i ks as gs cs (b.placed mv)
  | .keyed h s b => .keyed h s (b.placed mv)
  | .analytic h i gs => .analytic h (i.placed mv) (Groups.placed mv gs)
  | .setOp h k is => .setOp h k (Inputs.placed mv is)
  | .array h i as es off on out => .array h (Scan.placed? mv i) (Exprs.placed mv as) es off (Expr.placed? mv on) out
  | .withs h es q => .withs h (Entries.placed mv es) (q.placed mv)
  | .withRef h n => .withRef h n
  | .recursive h b st => .recursive h (Inputs.placed mv b) (Inputs.placed mv st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => tvfPlaced mv h n a rs out (TvfArgs.placed mv as) is sig
  | .pivot h i ks calls t vs cs => .pivot h (i.placed mv) (Computed.placed mv ks) (Calls.placed mv calls) (t.placed mv) (Exprs.placed mv vs) cs
  | .unpivot h i vs c ls as ps n => .unpivot h (i.placed mv) vs c ls as (Computed.placed mv ps) n
  | .sample h i m z u => .sample h (i.placed mv) m z u
  | .orderBy h i is => .orderBy h (i.placed mv) is
  | .limit h i c d => .limit h (i.placed mv) c d
end

/-- 意味: 文の、どの深さにあるテーブル関数の呼び出しも、列を並べ替えた関数の呼び出しに書き直したもの。出力の列の名前と型と順序は変わらない。 -/
def Stmt.placed (mv : Moves) (s : Stmt) : Stmt := { s with scan := s.scan.placed mv }

/-! What a node carries beside the form its meaning rests on has no part in its outcomes. -/

theorem Expr.Same.trans_vars {x x' : Ctx} {t : Ty} {a : Expr} {vs : List (Col × Expr)} {b' c : Expr} (h : Expr.Same M x x' c (.withExpr t vs a b')) (vs' : List (Col × Expr)) (a' : Expr) :
    Expr.Same M x x' c (.withExpr t vs' a' b') := by
  refine ⟨h.type, h.part, fun o r res => (h.ev o r res).trans ⟨?_, ?_⟩, fun o r e => (h.apart o r e).trans ⟨?_, ?_⟩⟩
  · intro hv; cases hv with | withExpr h1 => exact .withExpr h1
  · intro hv; cases hv with | withExpr h1 => exact .withExpr h1
  · rintro ⟨p, h1, h2⟩; cases h1 with | withExpr h1 => exact ⟨p, .withExpr h1, h2⟩
  · rintro ⟨p, h1, h2⟩; cases h1 with | withExpr h1 => exact ⟨p, .withExpr h1, h2⟩

theorem Scan.Same.trans_grouping {x x' : Ctx} {s : Scan} {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} {gs : List GroupingSet} {cs : List (Col × Col)} {b : Scan}
    (hs : Scan.Same M x x' s (.grouping h i ks as gs cs b)) (i' : Scan) (ks' : List (Col × Expr)) (as' : List (Col × Agg)) : Scan.Same M x x' s (.grouping h i' ks' as' gs cs b) := by
  refine ⟨hs.head, fun o res => (hs.ev o res).trans ⟨fun hv => ?_, fun hv => ?_⟩⟩ <;>
  · cases hv with
    | grouping h1 h2 => exact .grouping h1 h2
    | groupingErr h1 => exact .groupingErr h1
    | input hm _ => cases hm

theorem Scan.Same.trans_keyed {x x' : Ctx} {s : Scan} {h : Head} {i b : Scan} (hs : Scan.Same M x x' s (.keyed h i b)) (i' : Scan) : Scan.Same M x x' s (.keyed h i' b) := by
  refine ⟨hs.head, fun o res => (hs.ev o res).trans ⟨fun hv => ?_, fun hv => ?_⟩⟩ <;>
  · cases hv with
    | keyed h1 h2 => exact .keyed h1 h2
    | keyedErr h1 => exact .keyedErr h1
    | input hm _ => cases hm

mutual
theorem Expr.placed_same (hM : M.Moved mv) : ∀ (a : Expr) {x x' : Ctx}, Ctx.Same M x x' → Expr.Same M x x' a (a.placed mv)
  | .lit t l e i, _, _, _ => lit_same t l e i
  | .col c b, _, _, _ => col_same c b
  | .call f t as, _, _, h => call_same f t (Exprs.placed_same hM as h)
  | .cast t a s, _, _, h => cast_same t s (Expr.placed_same hM a h)
  | .makeStruct t as, _, _, h => makeStruct_same t (Exprs.placed_same hM as h)
  | .getField t a i, _, _, h => getField_same t i (Expr.placed_same hM a h)
  | .withExpr t vs a b, _, _, h => Expr.Same.trans_vars (withExpr_same t vs a (Expr.placed_same hM b h)) _ _
  | .subquery t k ps none s, _, _, h => subquery_same t k ps (i := none) (i' := none) trivial (Scan.placed_same hM s h)
  | .subquery t k ps (some a) s, _, _, h => subquery_same t k ps (i := some a) (i' := some (a.placed mv)) (Expr.placed_same hM a h) (Scan.placed_same hM s h)
theorem Exprs.placed_same (hM : M.Moved mv) : ∀ (as : List Expr) {x x' : Ctx}, Ctx.Same M x x' →
    Each (Expr.Same M x x') as (Exprs.placed mv as)
  | [], _, _, _ => trivial
  | a :: as, _, _, h => ⟨Expr.placed_same hM a h, Exprs.placed_same hM as h⟩
theorem Expr.placed?_same (hM : M.Moved mv) : ∀ (a : Option Expr) {x x' : Ctx}, Ctx.Same M x x' →
    OptSame (Expr.Same M x x') a (Expr.placed? mv a)
  | none, _, _, _ => trivial
  | some a, _, _, h => Expr.placed_same hM a h
theorem Computed.placed_same (hM : M.Moved mv) : ∀ (cs : List (Col × Expr)) {x x' : Ctx}, Ctx.Same M x x' →
    ComputedSame M x x' cs (Computed.placed mv cs)
  | [], _, _, _ => trivial
  | (_, a) :: as, _, _, h => ⟨⟨rfl, Expr.placed_same hM a h⟩, Computed.placed_same hM as h⟩
theorem Aggs.placed_same (hM : M.Moved mv) : ∀ (as : List (Col × Agg)) {x x' : Ctx}, Ctx.Same M x x' →
    AggsSame M x x' as (Aggs.placed mv as)
  | [], _, _, _ => trivial
  | (_, .mk f t as d n hv is l) :: rest, _, _, h => ⟨⟨rfl, agg_same f t d n hv is l (Exprs.placed_same hM as h)⟩, Aggs.placed_same hM rest h⟩
theorem Calls.placed_same (hM : M.Moved mv) : ∀ (as : List Agg) {x x' : Ctx}, Ctx.Same M x x' →
    Each (Agg.Alike M x x') as (Calls.placed mv as)
  | [], _, _, _ => trivial
  | .mk _ _ as _ _ _ _ _ :: rest, _, _, h => ⟨⟨_, rfl, Exprs.placed_same hM as h⟩, Calls.placed_same hM rest h⟩
theorem Wins.placed_same (hM : M.Moved mv) : ∀ (as : List (Col × Win)) {x x' : Ctx}, Ctx.Same M x x' →
    WinsSame M x x' as (Wins.placed mv as)
  | [], _, _, _ => trivial
  | (_, .mk _ _ as _ _ _) :: rest, _, _, h => ⟨⟨rfl, _, rfl, Exprs.placed_same hM as h⟩, Wins.placed_same hM rest h⟩
theorem Groups.placed_same (hM : M.Moved mv) : ∀ (gs : List WinGroup) {x x' : Ctx}, Ctx.Same M x x' →
    Each (WinGroup.Same M x x') gs (Groups.placed mv gs)
  | [], _, _, _ => trivial
  | .mk _ _ fs :: rest, _, _, h => ⟨⟨rfl, rfl, Wins.placed_same hM fs h⟩, Groups.placed_same hM rest h⟩
theorem TvfArgs.placed_same (hM : M.Moved mv) : ∀ (as : List TvfArg) {x x' : Ctx}, Ctx.Same M x x' →
    Each (TvfArg.Same M x x') as (TvfArgs.placed mv as)
  | [], _, _, _ => trivial
  | .scalar a :: as, _, _, h => ⟨Expr.placed_same hM a h, TvfArgs.placed_same hM as h⟩
  | .relation s _ :: as, _, _, h => ⟨⟨Scan.placed_same hM s h, rfl⟩, TvfArgs.placed_same hM as h⟩
  | .model _ _ :: as, _, _, h => ⟨⟨rfl, rfl⟩, TvfArgs.placed_same hM as h⟩
theorem Entries.placed_same (hM : M.Moved mv) : ∀ (es : List (String × Scan)) {x x' : Ctx}, Ctx.Same M x x' → ∀ o,
    Ctx.Same M (x.addAll o es) (x'.addAll o (Entries.placed mv es))
  | [], _, _, h, _ => h
  | (n, s) :: es, _, _, h, o => Entries.placed_same hM es (h.add n (Scan.placed_same hM s h) o) o
theorem Inputs.placed_same (hM : M.Moved mv) : ∀ (is : List (Scan × List Col)) {x x' : Ctx}, Ctx.Same M x x' →
    InputsSame M x x' is (Inputs.placed mv is)
  | [], _, _, _ => trivial
  | (s, _) :: is, _, _, h => ⟨⟨Scan.placed_same hM s h, rfl⟩, Inputs.placed_same hM is h⟩
theorem Scan.placed?_same (hM : M.Moved mv) : ∀ (s : Option Scan) {x x' : Ctx}, Ctx.Same M x x' →
    OptSame (Scan.Same M x x') s (Scan.placed? mv s)
  | none, _, _, _ => trivial
  | some s, _, _, h => Scan.placed_same hM s h
theorem Scan.placed_same (hM : M.Moved mv) : ∀ (s : Scan) {x x' : Ctx}, Ctx.Same M x x' → Scan.Same M x x' s (s.placed mv)
  | .singleRow hd, _, _, h => singleRow_same hd h.1
  | .table hd n a is, _, _, h => table_same hd n a is h.1
  | .filter hd i p, _, _, h => filter_same hd (Scan.placed_same hM i h) (Expr.placed_same hM p h)
  | .project hd cs i, _, _, h => project_same hd (Scan.placed_same hM i h) (Computed.placed_same hM cs h)
  | .join hd k l r on u, _, _, h => joined_same hd k u (Scan.placed_same hM l h) (Scan.placed_same hM r h) (Expr.placed?_same hM on h)
  | .aggregate hd i ks as, _, _, h => aggregate_same hd (Scan.placed_same hM i h) (Computed.placed_same hM ks h) (Aggs.placed_same hM as h)
  | .grouping hd i ks as gs cs b, _, _, h => (grouping_same hd i ks as gs cs (Scan.placed_same hM b h)).trans_grouping _ _ _
  | .keyed hd s b, _, _, h => (keyed_same hd s (Scan.placed_same hM b h)).trans_keyed _
  | .analytic hd i gs, _, _, h => analytic_same hd (Scan.placed_same hM i h) (Groups.placed_same hM gs h)
  | .setOp hd k is, _, _, h => setOp_same hd k (Inputs.placed_same hM is h)
  | .array hd i as es off on out, _, _, h => array_same hd es off out (Scan.placed?_same hM i h) (Exprs.placed_same hM as h) (Expr.placed?_same hM on h)
  | .withs hd es q, _, _, h => withs_same hd fun o => Scan.placed_same hM q (Entries.placed_same hM es h o)
  | .withRef hd n, _, _, h => withRef_same hd n h
  | .recursive hd b st, _, _, h => recursive_same hd (Inputs.placed_same hM b h) fun rows => Inputs.placed_same hM st (h.bind rows)
  | .recursiveRef hd, _, _, h => recursiveRef_same hd h.1
  | .tvf hd n a rs out as is sig, _, _, h =>
    have h1 := tvf_same hd n a rs out is sig (TvfArgs.placed_same hM as h)
    ⟨h1.head.trans (tvfPlaced_head hd n a rs out _ is sig).symm, fun o res => (h1.ev o res).trans (tvfPlaced_ev hM hd n a rs out _ is sig res)⟩
  | .pivot hd i ks calls t vs cs, _, _, h =>
    pivot_same hd cs (Scan.placed_same hM i h) (Computed.placed_same hM ks h) (Calls.placed_same hM calls h) (Expr.placed_same hM t h) (Exprs.placed_same hM vs h)
  | .unpivot hd i vs c ls as ps n, _, _, h => unpivot_same hd vs c ls as n (Scan.placed_same hM i h) (Computed.placed_same hM ps h)
  | .sample hd i m z u, _, _, h => sample_same hd m z u (Scan.placed_same hM i h)
  | .orderBy hd i is, _, _, h => orderBy_same hd is (Scan.placed_same hM i h)
  | .limit hd i c d, _, _, h => limit_same hd c d (Scan.placed_same hM i h)
end

/-- **The order in which a table function returns its columns does not reach the result of a statement that picks them one by one.**

題名: 文のどのテーブル関数の呼び出しを、同じ行を、列だけを別の順で返す関数の呼び出しに書き直しても、文の許される結果は、失敗も含めて同じであり、出力の列の名前、型、順序も変わらない

どの深さの副問い合わせ、WITH、ほかの呼び出しの引数の中にある呼び出しでも、どの並べ替えでも、同じである。文の種類は、列挙していない。

述べていないこと: 列の順を違えて解析した答えが、この書き直した木であること。解析器が、結果の列のすべてを、その順に書き並べる所（`*` と、1 つの値としての行）では、そうではない。そのような文は、変換が断る（`Tree.orderReasons`）。

変数:
* `M` — 関数の意味
* `mv` — 関数ごとの並べ替え。例: 結果の `id`、`score` を、`score`、`id` の順にする
* `tables` — テーブルの行
* `s` — 解析器の答えの文
* `res` — 結果。行の並びか、失敗 -/
theorem Stmt.placed_ev (hM : M.Moved mv) {tables : Tables} {s : Stmt} {res : Except Err (List (List Value))} :
    (Stmt.Ev M tables s res ↔ Stmt.Ev M tables (s.placed mv) res) ∧ (s.placed mv).output = s.output := by
  have h := (Scan.placed_same hM s.scan (x := .mk tables []) (x' := .mk tables []) ⟨rfl, fun n => trivial⟩).ev .empty
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1⟩)
    · exact .rows ((h _).1 h1) h2 h3
    · exact .err ((h _).1 h1)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1⟩)
    · exact .rows ((h _).2 h1) h2 h3
    · exact .err ((h _).2 h1)

end Flowtract.GoogleSql.Tree
