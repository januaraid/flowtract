import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.Rename — the same query over tables with other names

In a script a name stands for different contents before and after a statement. The translation gives every version of a table its
own name, and writes these names into the later queries. `Scan.rename` does that; `Scan.Ev.rename` says that a query with other
names, where every new name holds what the old one held, has the same outcomes.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable (σ : String → String)

mutual
/-- 意味: 式の中の副問い合わせが読むテーブルの名前を、`σ` で置き換えたもの。 -/
def Expr.rename : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col c k => .col c k
  | .call f t as => .call f t (Expr.renames as)
  | .cast t a s => .cast t a.rename s
  | .makeStruct t as => .makeStruct t (Expr.renames as)
  | .getField t a i => .getField t a.rename i
  | .subquery t k ps none s => .subquery t k ps none s.rename
  | .subquery t k ps (some a) s => .subquery t k ps (some a.rename) s.rename
def Expr.renames : List Expr → List Expr
  | [] => []
  | a :: as => a.rename :: Expr.renames as
/-- The limit of an aggregate has a meaning only as a constant; it is left as it is. -/
def Agg.rename : Agg → Agg
  | .mk f t as d n is l => .mk f t (Expr.renames as) d n is l
def Win.rename : Win → Win
  | .mk f t as d n fr => .mk f t (Expr.renames as) d n fr
def WinGroup.rename : WinGroup → WinGroup
  | .mk p is fs => .mk p is (WinGroup.wins fs)
def WinGroup.wins : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, w) :: ws => (c, w.rename) :: WinGroup.wins ws
def WinGroup.renames : List WinGroup → List WinGroup
  | [] => []
  | g :: gs => g.rename :: WinGroup.renames gs
def TvfArg.renames : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar e.rename :: TvfArg.renames as
  | .relation s cs :: as => .relation s.rename cs :: TvfArg.renames as
  | .model n i :: as => .model n i :: TvfArg.renames as
/-- 意味: 走査が読むテーブルの名前を、`σ` で置き換えたもの。WITH の名前は変えない。 -/
def Scan.rename : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => .table h (σ n) a is
  | .filter h i p => .filter h i.rename p.rename
  | .project h cs i => .project h (Expr.columns cs) i.rename
  | .join h k l r none u => .join h k l.rename r.rename none u
  | .join h k l r (some p) u => .join h k l.rename r.rename (some p.rename) u
  | .aggregate h i ks as => .aggregate h i.rename (Expr.columns ks) (Agg.columns as)
  | .analytic h i gs => .analytic h i.rename (WinGroup.renames gs)
  | .setOp h k is => .setOp h k (Scan.sides is)
  | .array h none as es off none out => .array h none (Expr.renames as) es off none out
  | .array h none as es off (some p) out => .array h none (Expr.renames as) es off (some p.rename) out
  | .array h (some i) as es off none out => .array h (some i.rename) (Expr.renames as) es off none out
  | .array h (some i) as es off (some p) out => .array h (some i.rename) (Expr.renames as) es off (some p.rename) out
  | .withs h es q => .withs h (Scan.entries es) q.rename
  | .withRef h n => .withRef h n
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArg.renames as) is sig
  | .orderBy h i is => .orderBy h i.rename is
  | .limit h i c d => .limit h i.rename c d
def Expr.columns : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, e) :: cs => (c, e.rename) :: Expr.columns cs
def Agg.columns : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, a) :: cs => (c, a.rename) :: Agg.columns cs
def Scan.sides : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.rename, cs) :: Scan.sides is
def Scan.entries : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.rename) :: Scan.entries es
end

variable {σ}

theorem Expr.renames_eq : ∀ as : List Expr, Expr.renames σ as = as.map (Expr.rename σ)
  | [] => by simp only [Expr.renames, List.map_nil]
  | a :: as => by simp only [Expr.renames, List.map_cons, Expr.renames_eq as]
theorem Expr.columns_eq : ∀ cs : List (Col × Expr), Expr.columns σ cs = cs.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [Expr.columns, List.map_nil]
  | (c, a) :: as => by simp only [Expr.columns, List.map_cons, Expr.columns_eq as]
theorem Agg.columns_eq : ∀ cs : List (Col × Agg), Agg.columns σ cs = cs.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [Agg.columns, List.map_nil]
  | (c, a) :: as => by simp only [Agg.columns, List.map_cons, Agg.columns_eq as]
theorem Scan.sides_eq : ∀ is : List (Scan × List Col), Scan.sides σ is = is.map fun i => (i.1.rename σ, i.2)
  | [] => by simp only [Scan.sides, List.map_nil]
  | (c, a) :: as => by simp only [Scan.sides, List.map_cons, Scan.sides_eq as]
theorem WinGroup.wins_eq : ∀ ws : List (Col × Win), WinGroup.wins σ ws = ws.map fun c => (c.1, c.2.rename σ)
  | [] => by simp only [WinGroup.wins, List.map_nil]
  | (c, a) :: as => by simp only [WinGroup.wins, List.map_cons, WinGroup.wins_eq as]

theorem partOf_rename (a : Expr) : partOf (a.rename σ) = partOf a := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.rename, partOf]
  | _ => simp only [Expr.rename, partOf]

theorem type_rename (a : Expr) : (a.rename σ).type = a.type := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.rename, Expr.type]
  | _ => simp only [Expr.rename, Expr.type]

theorem head_rename (s : Scan) : (s.rename σ).head = s.head := by
  cases s with
  | join h k l r on u => cases on <;> simp only [Scan.rename, Scan.head]
  | array h i as es off on out => cases i <;> cases on <;> simp only [Scan.rename, Scan.head]
  | _ => simp only [Scan.rename, Scan.head]

theorem valueArgs_renames (as : List Expr) : valueArgs (Expr.renames σ as) = Expr.renames σ (valueArgs as) := by
  simp only [valueArgs, Expr.renames_eq, List.filter_map, Function.comp_def, partOf_rename]

theorem parts_renames (as : List Expr) : (Expr.renames σ as).filterMap partOf = as.filterMap partOf := by
  simp only [Expr.renames_eq, List.filterMap_map, Function.comp_def, partOf_rename]

theorem columns_cols (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.1) = cs.map (·.1) := by
  simp only [Expr.columns_eq, List.map_map, Function.comp_def]

theorem columns_ids (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.1.id) = cs.map (·.1.id) := by
  simp only [Expr.columns_eq, List.map_map, Function.comp_def]

theorem columns_exprs (cs : List (Col × Expr)) : (Expr.columns σ cs).map (·.2) = Expr.renames σ (cs.map (·.2)) := by
  simp only [Expr.columns_eq, Expr.renames_eq, List.map_map, Function.comp_def]

theorem aggs_ids (cs : List (Col × Agg)) : (Agg.columns σ cs).map (·.1.id) = cs.map (·.1.id) := by
  simp only [Agg.columns_eq, List.map_map, Function.comp_def]

/-- One window function with its partition and order. -/
def flatRename (w : List (Col × Bool) × List OrderItem × Col × Win) : List (Col × Bool) × List OrderItem × Col × Win :=
  (w.1, w.2.1, w.2.2.1, w.2.2.2.rename σ)

theorem groups_flat : ∀ gs : List WinGroup, (WinGroup.renames σ gs).flatMap WinGroup.flat = (gs.flatMap WinGroup.flat).map (flatRename (σ := σ))
  | [] => by simp only [WinGroup.renames, List.flatMap_nil, List.map_nil]
  | .mk p is fs :: gs => by
    simp only [WinGroup.renames, WinGroup.rename, List.flatMap_cons, List.map_append, groups_flat gs, WinGroup.flat, WinGroup.wins_eq,
      List.map_map, Function.comp_def, flatRename]

theorem mem_inputs {s i : Scan} (h : i ∈ s.inputs) : i.rename σ ∈ (s.rename σ).inputs := by
  have e : (s.rename σ).inputs = s.inputs.map (Scan.rename σ) := by
    cases s with
    | join hd k l r on u => cases on <;> simp only [Scan.inputs, Scan.rename, List.map_cons, List.map_nil]
    | array hd j as es off on out => cases j <;> cases on <;> simp only [Scan.inputs, Scan.rename, List.map_cons, List.map_nil]
    | _ => simp only [Scan.inputs, Scan.rename, List.map_cons, List.map_nil]
  exact e ▸ List.mem_map_of_mem h

/-- Two places where a query is evaluated: the second has the content of a name under its new name.

意味: 2 つ目の場所では、1 つ目での名前 `n` の内容が、名前 `σ n` に付いていること。WITH で見えている問い合わせも、同じように対応する。 -/
inductive Ctx.Renamed (σ : String → String) : Ctx → Ctx → Prop
  | mk {T T' w w'} (f : String → Ctx) : (∀ n r, T n r → T' (σ n) r) →
      (∀ n s o c, w.lookup n = some (s, o, c) → w'.lookup n = some (Scan.rename σ s, o, f n)) →
      (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Renamed σ c (f n)) → Ctx.Renamed σ (.mk T w) (.mk T' w')

theorem Ctx.Renamed.tables {x y : Ctx} (h : Ctx.Renamed σ x y) {n : String} {r} (hr : x.tables n r) : y.tables (σ n) r := by
  obtain ⟨_, h, _, _⟩ := h; exact h _ _ hr

theorem Ctx.Renamed.withs {x y : Ctx} (h : Ctx.Renamed σ x y) {n : String} {s o c} (hr : x.withs.lookup n = some (s, o, c)) :
    ∃ c', y.withs.lookup n = some (Scan.rename σ s, o, c') ∧ Ctx.Renamed σ c c' := by
  obtain ⟨f, _, h, h'⟩ := h; exact ⟨f n, h _ _ _ _ hr, h' _ _ _ _ hr⟩

theorem Ctx.Renamed.add {x y : Ctx} (h : Ctx.Renamed σ x y) (n : String) (s : Scan) (o : Asn) : Ctx.Renamed σ (x.add n s o) (y.add n (s.rename σ) o) := by
  have h' := h
  obtain ⟨f, h1, h2, h3⟩ := h
  rename_i T T' w w'
  refine .mk (fun m => if m = n then .mk T' w' else f m) h1 (fun m t p c hc => ?_) fun m t p c hc => ?_ <;>
    simp only [Ctx.withs, List.lookup_cons] at hc ⊢ <;> by_cases hm : m = n
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h2 _ _ _ _ hc
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using h'
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h3 _ _ _ _ hc

theorem Ctx.Renamed.addAll (o : Asn) : ∀ (es : List (String × Scan)) {x y : Ctx}, Ctx.Renamed σ x y →
    Ctx.Renamed σ (x.addAll o es) (y.addAll o (Scan.entries σ es))
  | [], _, _, h => by simpa only [Scan.entries, Ctx.addAll, List.foldl_nil] using h
  | (n, s) :: es, _, _, h => by
    simp only [Scan.entries]
    exact Ctx.Renamed.addAll o es (h.add n s o)

variable {M : Meaning}

theorem Apart.rename {a p : Expr} (h : Apart M a p) : Apart M (a.rename σ) (p.rename σ) := by
  induction h with
  | @sub t k ps i s => cases i <;> simp only [Expr.rename] <;> exact .sub
  | operand hk _ ih => simp only [Expr.rename]; exact .operand hk ih
  | extern hf => simp only [Expr.rename]; exact .extern hf
  | call hm _ ih =>
    simp only [Expr.rename]
    exact .call (by rw [valueArgs_renames, Expr.renames_eq]; exact List.mem_map_of_mem hm) ih
  | cast _ ih => simp only [Expr.rename]; exact .cast ih
  | makeStruct hm _ ih => simp only [Expr.rename]; exact .makeStruct (by rw [Expr.renames_eq]; exact List.mem_map_of_mem hm) ih
  | getField _ ih => simp only [Expr.rename]; exact .getField ih

theorem columns_nil {cs : List (Col × Expr)} : Expr.columns σ cs = [] ↔ cs = [] := by rw [Expr.columns_eq]; exact List.map_eq_nil_iff

theorem mem_scalar {e : Expr} : ∀ {as : List TvfArg}, .scalar e ∈ as → .scalar (e.rename σ) ∈ TvfArg.renames σ as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renames, List.mem_cons, TvfArg.scalar.injEq, reduceCtorEq, false_or] at h ⊢
    · exact h.imp (congrArg _) mem_scalar
    all_goals exact mem_scalar h

theorem mem_relation {s : Scan} {cs : List Col} : ∀ {as : List TvfArg}, .relation s cs ∈ as → .relation (s.rename σ) cs ∈ TvfArg.renames σ as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renames, List.mem_cons, TvfArg.relation.injEq, reduceCtorEq, false_or] at h ⊢
    · exact mem_relation h
    · exact h.imp (fun h => ⟨congrArg _ h.1, h.2⟩) mem_relation
    · exact mem_relation h

theorem nullHead (s : Scan) : nullRow (s.rename σ).head = nullRow s.head := by rw [head_rename]

mutual
/-- **A query over tables with other names has the same outcomes.** This half: every outcome stays one.

意味: テーブルの名前を付け替えても、新しい名前に元の内容が付いていれば、式に許される結果は、そのまま許される。 -/
theorem Expr.Ev.rename {x y : Ctx} {o r a res} (h : Expr.Ev M x o r a res) (hc : Ctx.Renamed σ x y) : Expr.Ev M y o r (a.rename σ) res := by
  match h with
  | .lit hv => simp only [Expr.rename]; exact .lit hv
  | .col hv => simp only [Expr.rename]; exact .col hv
  | .outer hv => simp only [Expr.rename]; exact .outer hv
  | .call hn hs hm =>
    simp only [Expr.rename]
    exact .call hn (by rw [valueArgs_renames]; exact hs.rename hc) (by rw [parts_renames]; exact hm)
  | .callErr hn hs => simp only [Expr.rename]; exact .callErr hn (by rw [valueArgs_renames]; exact hs.rename hc)
  | .callForm hn hs hm =>
    simp only [Expr.rename]
    exact .callForm hn (by rw [valueArgs_renames]; exact hs.rename hc) (by rw [parts_renames]; exact hm)
  | .conn hf hs hr => simp only [Expr.rename]; exact .conn hf (hs.rename hc) hr
  | .connBad hf hs hm hv => simp only [Expr.rename]; exact .connBad hf (hs.rename hc) hm hv
  | .ifTrue hf h1 h2 => simp only [Expr.rename, Expr.renames]; exact .ifTrue hf (h1.rename hc) (h2.rename hc)
  | .ifElse hf h1 hv h2 => simp only [Expr.rename, Expr.renames]; exact .ifElse hf (h1.rename hc) hv (h2.rename hc)
  | .ifErr hf h1 => simp only [Expr.rename, Expr.renames]; exact .ifErr hf (h1.rename hc)
  | .ifBad hf h1 hv => simp only [Expr.rename, Expr.renames]; exact .ifBad hf (h1.rename hc) hv
  | .first hf h1 => simp only [Expr.rename]; exact .first hf (h1.rename hc)
  | .caseNo hf h1 => simp only [Expr.rename]; exact .caseNo hf (h1.rename hc)
  | .caseWith hf h1 h2 => simp only [Expr.rename, Expr.renames]; exact .caseWith hf (h1.rename hc) (h2.rename hc)
  | .caseErr hf h1 => simp only [Expr.rename, Expr.renames]; exact .caseErr hf (h1.rename hc)
  | .early hf hm hp h1 =>
    simp only [Expr.rename]
    exact .early hf (by rw [valueArgs_renames, Expr.renames_eq]; exact List.mem_map_of_mem hm) hp.rename (h1.rename hc)
  | .cast h1 hm => simp only [Expr.rename]; exact .cast (h1.rename hc) (by rw [type_rename]; exact hm)
  | .castErr h1 => simp only [Expr.rename]; exact .castErr (h1.rename hc)
  | .makeStruct h1 => simp only [Expr.rename]; exact .makeStruct (h1.rename hc)
  | .makeErr h1 => simp only [Expr.rename]; exact .makeErr (h1.rename hc)
  | .getField h1 hi => simp only [Expr.rename]; exact .getField (h1.rename hc) hi
  | .getNull h1 => simp only [Expr.rename]; exact .getNull (h1.rename hc)
  | .getBad h1 hi => simp only [Expr.rename]; exact .getBad (h1.rename hc) hi
  | .getErr h1 => simp only [Expr.rename]; exact .getErr (h1.rename hc)
  | .exists hp h1 => simp only [Expr.rename]; exact .exists hp (h1.rename hc)
  | .scalarNone hp h1 => simp only [Expr.rename]; exact .scalarNone hp (h1.rename hc)
  | .scalarOne hp h1 hv => simp only [Expr.rename]; exact .scalarOne hp (h1.rename hc) (by rw [head_rename]; exact hv)
  | .scalarMany hp h1 => simp only [Expr.rename]; exact .scalarMany hp (h1.rename hc)
  | .array hp h1 hv => simp only [Expr.rename]; exact .array hp (h1.rename hc) (by rw [head_rename]; exact hv)
  | .arrayMany hp h1 hv => simp only [Expr.rename]; exact .arrayMany hp (h1.rename hc) hv
  | .in h1 hp h2 hv => simp only [Expr.rename]; exact .in (h1.rename hc) hp (h2.rename hc) (by rw [head_rename]; exact hv)
  | .inNone h1 hp h2 => simp only [Expr.rename]; exact .inNone (h1.rename hc) hp (h2.rename hc)
  | .inErr h1 => simp only [Expr.rename]; exact .inErr (h1.rename hc)
  | .subErr (i := none) hp h1 => simp only [Expr.rename]; exact .subErr hp (h1.rename hc)
  | .subErr (i := some _) hp h1 => simp only [Expr.rename]; exact .subErr hp (h1.rename hc)

theorem Exprs.Ev.rename {x y : Ctx} {o r as res} (h : Exprs.Ev M x o r as res) (hc : Ctx.Renamed σ x y) :
    Exprs.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .cons h1 h2 => simp only [Expr.renames]; exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err (by rw [Expr.renames_eq]; exact List.mem_map_of_mem hm) (h1.rename hc)

theorem Operands.Ev.rename {x y : Ctx} {o r as res} (h : Operands.Ev M x o r as res) (hc : Ctx.Renamed σ x y) :
    Operands.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .cons h1 h2 => simp only [Expr.renames]; exact .cons (h1.rename hc) (h2.rename hc)

theorem FirstNonNull.Ev.rename {x y : Ctx} {o r as res} (h : FirstNonNull.Ev M x o r as res) (hc : Ctx.Renamed σ x y) :
    FirstNonNull.Ev M y o r (Expr.renames σ as) res := by
  match h with
  | .nil => simp only [Expr.renames]; exact .nil
  | .found h1 => simp only [Expr.renames]; exact .found (h1.rename hc)
  | .next h1 h2 => simp only [Expr.renames]; exact .next (h1.rename hc) (h2.rename hc)
  | .err h1 => simp only [Expr.renames]; exact .err (h1.rename hc)

theorem Case.Ev.rename {x y : Ctx} {o r v as res} (h : Case.Ev M x o r v as res) (hc : Ctx.Renamed σ x y) :
    Case.Ev M y o r v (Expr.renames σ as) res := by
  match h with
  | .else h1 => simp only [Expr.renames]; exact .else (h1.rename hc)
  | .hit h1 hv h2 => simp only [Expr.renames]; exact .hit (h1.rename hc) hv (h2.rename hc)
  | .miss h1 hv h2 => simp only [Expr.renames]; exact .miss (h1.rename hc) hv (by simpa only [Expr.renames] using h2.rename hc)
  | .err h1 => simp only [Expr.renames]; exact .err (h1.rename hc)
  | .bad h1 hv => simp only [Expr.renames]; exact .bad (h1.rename hc) hv

theorem Computed.Ev.rename {x y : Ctx} {o cs l res} (h : Computed.Ev M x o cs l res) (hc : Ctx.Renamed σ x y) :
    Computed.Ev M y o (Expr.columns σ cs) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => rw [← columns_ids (σ := σ) cs]; exact .cons (by rw [columns_exprs]; exact h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (by rw [columns_exprs]; exact h1.rename hc)

theorem Keep.Ev.rename {x y : Ctx} {o p l res} (h : Keep.Ev M x o p l res) (hc : Ctx.Renamed σ x y) :
    Keep.Ev M y o (p.map (Expr.rename σ)) l res := by
  match h with
  | .all => exact .all
  | .nil => exact .nil
  | .yes h1 h2 => exact .yes (h1.rename hc) (h2.rename hc)
  | .no h1 hv h2 => exact .no (h1.rename hc) hv (h2.rename hc)
  | .err (r := r) hm h1 => exact .err (r := r) hm (h1.rename hc)

theorem ArgRows.Ev.rename {x y : Ctx} {o as l res} (h : ArgRows.Ev M x o as l res) (hc : Ctx.Renamed σ x y) :
    ArgRows.Ev M y o (Expr.renames σ as) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)

theorem Agg.Ev.rename {x y : Ctx} {o a l res} (h : Agg.Ev M x o a l res) (hc : Ctx.Renamed σ x y) : Agg.Ev M y o (a.rename σ) l res := by
  match h with
  | .mk h1 h2 h3 h4 => simp only [Agg.rename]; exact .mk h1 (h2.rename hc) h3 h4
  | .err h1 => simp only [Agg.rename]; exact .err (h1.rename hc)

theorem Aggs.Ev.rename {x y : Ctx} {o as l res} (h : Aggs.Ev M x o as l res) (hc : Ctx.Renamed σ x y) :
    Aggs.Ev M y o (Agg.columns σ as) l res := by
  match h with
  | .nil => simp only [Agg.columns]; exact .nil
  | .cons h1 h2 => simp only [Agg.columns]; exact .cons (h1.rename hc) (h2.rename hc)
  | .err (c := c) hm h1 => exact .err (c := c) (by rw [Agg.columns_eq]; exact List.mem_map_of_mem hm) (h1.rename hc)

theorem Groups.Ev.rename {x y : Ctx} {o ids as l ks res} (h : Groups.Ev M x o ids as l ks res) (hc : Ctx.Renamed σ x y) :
    Groups.Ev M y o ids (Agg.columns σ as) l ks res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => rw [← aggs_ids (σ := σ) as]; exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)

theorem Win.Ev.rename {x y : Ctx} {o is w l res} (h : Win.Ev M x o is w l res) (hc : Ctx.Renamed σ x y) : Win.Ev M y o is (w.rename σ) l res := by
  match h with
  | .whole h1 h2 => simp only [Win.rename]; exact .whole (h1.rename hc) h2
  | .frame h1 h2 h3 h4 h5 h6 => simp only [Win.rename]; exact .frame (h1.rename hc) h2 h3 h4 h5 h6
  | .frameErr h1 h2 h3 h4 h5 h6 h7 h8 => simp only [Win.rename]; exact .frameErr (h1.rename hc) h2 h3 h4 h5 h6 h7 h8
  | .err h1 => simp only [Win.rename]; exact .err (h1.rename hc)

theorem Parts.Ev.rename {x y : Ctx} {o is w l res} (h : Parts.Ev M x o is w l res) (hc : Ctx.Renamed σ x y) :
    Parts.Ev M y o is (w.1, w.2.rename σ) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)

theorem Wins.Ev.rename {x y : Ctx} {o ws l res} (h : Wins.Ev M x o ws l res) (hc : Ctx.Renamed σ x y) :
    Wins.Ev M y o (ws.map (flatRename (σ := σ))) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 => exact .cons h1 (h2.rename hc) (h3.rename hc)
  | .err h1 h2 => exact .err h1 (h2.rename hc)

theorem Unnest.Ev.rename {x y : Ctx} {o a cs on out l res} (h : Unnest.Ev M x o a cs on out l res) (hc : Ctx.Renamed σ x y) :
    Unnest.Ev M y o (a.rename σ) cs (on.map (Expr.rename σ)) out l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 => exact .cons (h1.rename hc) (h2.rename hc) (h3.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)
  | .onErr hm h1 h2 => exact .onErr hm (h1.rename hc) (h2.rename hc)

theorem Pairs.Ev.rename {x y : Ctx} {o on k n l rs res} (h : Pairs.Ev M x o on k n l rs res) (hc : Ctx.Renamed σ x y) :
    Pairs.Ev M y o (on.map (Expr.rename σ)) k n l rs res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)

theorem OnEach.Ev.rename {x y : Ctx} {o on a rs res} (h : OnEach.Ev M x o on a rs res) (hc : Ctx.Renamed σ x y) :
    OnEach.Ev M y o (on.map (Expr.rename σ)) a rs res := by
  match h with
  | .cross => exact .cross
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.rename hc) (h2.rename hc)
  | .err hm h1 => exact .err hm (h1.rename hc)

theorem Inputs.Ev.rename {x y : Ctx} {o is res} (h : Inputs.Ev M x o is res) (hc : Ctx.Renamed σ x y) :
    Inputs.Ev M y o (Scan.sides σ is) res := by
  match h with
  | .nil => simp only [Scan.sides]; exact .nil
  | .cons h1 h2 h3 => simp only [Scan.sides]; exact .cons (h1.rename hc) h2 (h3.rename hc)
  | .err (cs := cs) hm h1 => exact .err (cs := cs) (by rw [Scan.sides_eq]; exact List.mem_map_of_mem hm) (h1.rename hc)

theorem TvfArgs.Ev.rename {x y : Ctx} {o as res} (h : TvfArgs.Ev M x o as res) (hc : Ctx.Renamed σ x y) :
    TvfArgs.Ev M y o (TvfArg.renames σ as) res := by
  match h with
  | .nil => simp only [TvfArg.renames]; exact .nil
  | .scalar h1 h2 => simp only [TvfArg.renames]; exact .scalar (h1.rename hc) (h2.rename hc)
  | .relation h1 h2 h3 h4 => simp only [TvfArg.renames]; exact .relation (h1.rename hc) h2 h3 (h4.rename hc)
  | .model h1 => simp only [TvfArg.renames]; exact .model (h1.rename hc)
  | .scalarErr hm h1 => exact .scalarErr (mem_scalar hm) (h1.rename hc)
  | .relationErr (cs := cs) hm h1 => exact .relationErr (cs := cs) (mem_relation hm) (h1.rename hc)

/-- **A scan over tables with other names has the same outcomes**, in this direction; the other one is the same theorem with the
names put back (`Scan.rename_back`).

意味: テーブルの名前を付け替えても、新しい名前に元の内容が付いていれば、走査に許される結果は、そのまま許される。 -/
theorem Scan.Ev.rename {x y : Ctx} {o s res} (h : Scan.Ev M x o s res) (hc : Ctx.Renamed σ x y) : Scan.Ev M y o (s.rename σ) res := by
  match h with
  | .singleRow => simp only [Scan.rename]; exact .singleRow
  | .table h1 h2 h3 => simp only [Scan.rename]; exact .table (hc.tables h1) h2 h3
  | .tableErr h1 => simp only [Scan.rename]; exact .tableErr (hc.tables h1)
  | .filter h1 h2 h3 => simp only [Scan.rename]; exact .filter (h1.rename hc) (h2.rename hc) h3
  | .filterErr h1 h2 => simp only [Scan.rename]; exact .filterErr (h1.rename hc) (h2.rename hc)
  | .project h1 h2 h3 => simp only [Scan.rename]; exact .project (h1.rename hc) (h2.rename hc) h3
  | .projectErr h1 h2 => simp only [Scan.rename]; exact .projectErr (h1.rename hc) (h2.rename hc)
  | .join (on := none) hk h1 h2 h3 h4 =>
    simp only [Scan.rename]
    exact .join hk (h1.rename hc) (h2.rename hc) (by rw [head_rename]; exact h3.rename hc) (by rw [head_rename]; exact h4)
  | .join (on := some _) hk h1 h2 h3 h4 =>
    simp only [Scan.rename]
    exact .join hk (h1.rename hc) (h2.rename hc) (by rw [head_rename]; exact h3.rename hc) (by rw [head_rename]; exact h4)
  | .joinErr (on := none) h1 h2 h3 =>
    simp only [Scan.rename]; exact .joinErr (h1.rename hc) (h2.rename hc) (by rw [head_rename]; exact h3.rename hc)
  | .joinErr (on := some _) h1 h2 h3 =>
    simp only [Scan.rename]; exact .joinErr (h1.rename hc) (h2.rename hc) (by rw [head_rename]; exact h3.rename hc)
  | .aggregate (keys := keys) h1 h2 h3 h4 h5 =>
    simp only [Scan.rename]
    exact .aggregate (h1.rename hc) (by rw [columns_exprs]; exact h2.rename hc) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc) h5
  | .keyErr h1 h2 => simp only [Scan.rename]; exact .keyErr (h1.rename hc) (by rw [columns_exprs]; exact h2.rename hc)
  | .aggErr h1 h2 h3 h4 =>
    simp only [Scan.rename]
    exact .aggErr (h1.rename hc) (by rw [columns_exprs]; exact h2.rename hc) (by simpa only [columns_nil] using h3)
      (by rw [columns_ids]; exact h4.rename hc)
  | .analytic h1 h2 h3 => simp only [Scan.rename]; exact .analytic (h1.rename hc) (by rw [groups_flat]; exact h2.rename hc) h3
  | .analyticErr h1 h2 => simp only [Scan.rename]; exact .analyticErr (h1.rename hc) (by rw [groups_flat]; exact h2.rename hc)
  | .unionAll h1 h2 => simp only [Scan.rename]; exact .unionAll (h1.rename hc) h2
  | .unionDistinct h1 h2 h3 => simp only [Scan.rename]; exact .unionDistinct (h1.rename hc) h2 h3
  | .unionErr h1 => simp only [Scan.rename]; exact .unionErr (h1.rename hc)
  | .array (i := none) (on := none) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc) (h2.rename hc) h3
  | .array (i := none) (on := some _) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc) (h2.rename hc) h3
  | .array (i := some _) (on := none) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc) (h2.rename hc) h3
  | .array (i := some _) (on := some _) h1 h2 h3 => simp only [Scan.rename, Expr.renames]; exact .array (h1.rename hc) (h2.rename hc) h3
  | .arrayErr (i := none) (on := none) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc) (h2.rename hc)
  | .arrayErr (i := none) (on := some _) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc) (h2.rename hc)
  | .arrayErr (i := some _) (on := none) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc) (h2.rename hc)
  | .arrayErr (i := some _) (on := some _) h1 h2 => simp only [Scan.rename, Expr.renames]; exact .arrayErr (h1.rename hc) (h2.rename hc)
  | .withs h1 h2 => simp only [Scan.rename]; exact .withs (h1.rename (hc.addAll _ _)) h2
  | .withsErr h1 => simp only [Scan.rename]; exact .withsErr (h1.rename (hc.addAll _ _))
  | .withRef h1 h2 h3 h4 =>
    simp only [Scan.rename]
    obtain ⟨c, e, hc'⟩ := hc.withs h1
    exact .withRef e (h2.rename hc') (by rw [head_rename]; exact h3) h4
  | .withErr h1 h2 => simp only [Scan.rename]; obtain ⟨c, e, hc'⟩ := hc.withs h1; exact .withErr e (h2.rename hc')
  | .tvf h1 h2 h3 h4 h5 => simp only [Scan.rename]; exact .tvf (h1.rename hc) h2 h3 h4 h5
  | .tvfErr h1 h2 => simp only [Scan.rename]; exact .tvfErr (h1.rename hc) h2
  | .tvfArgErr h1 => simp only [Scan.rename]; exact .tvfArgErr (h1.rename hc)
  | .orderBy h1 h2 h3 => simp only [Scan.rename]; exact .orderBy (h1.rename hc) h2 h3
  | .limit h1 h2 h3 h4 => simp only [Scan.rename]; exact .limit (h1.rename hc) h2 h3 h4
  | .input hm h1 => exact .input (mem_inputs hm) (h1.rename hc)

theorem InputOf.Ev.rename {x y : Ctx} {o i res} (h : InputOf.Ev M x o i res) (hc : Ctx.Renamed σ x y) :
    InputOf.Ev M y o (i.map (Scan.rename σ)) res := by
  match h with
  | .none => exact .none
  | .some h1 => exact .some (h1.rename hc)
end

/-! ## Back to the old names -/

section Back

set_option linter.unusedSectionVars false

variable {τ : String → String} (hb : ∀ n, τ (σ n) = n)
include hb

mutual
theorem Expr.rename_back : ∀ a : Expr, (a.rename σ).rename τ = a
  | .lit .. | .col .. => by simp only [Expr.rename]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.rename, Expr.renames_back as]
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.rename, Expr.rename_back a]
  | .subquery _ _ _ none s => by simp only [Expr.rename, Scan.rename_back s]
  | .subquery _ _ _ (some a) s => by simp only [Expr.rename, Expr.rename_back a, Scan.rename_back s]
theorem Expr.renames_back : ∀ as : List Expr, Expr.renames τ (Expr.renames σ as) = as
  | [] => by simp only [Expr.renames]
  | a :: as => by simp only [Expr.renames, Expr.rename_back a, Expr.renames_back as]
theorem Agg.rename_back : ∀ a : Agg, (a.rename σ).rename τ = a
  | .mk _ _ as _ _ _ _ => by simp only [Agg.rename, Expr.renames_back as]
theorem Win.rename_back : ∀ a : Win, (a.rename σ).rename τ = a
  | .mk _ _ as _ _ _ => by simp only [Win.rename, Expr.renames_back as]
theorem WinGroup.rename_back : ∀ a : WinGroup, (a.rename σ).rename τ = a
  | .mk _ _ fs => by simp only [WinGroup.rename, WinGroup.wins_back fs]
theorem WinGroup.wins_back : ∀ as : List (Col × Win), WinGroup.wins τ (WinGroup.wins σ as) = as
  | [] => by simp only [WinGroup.wins]
  | (_, a) :: as => by simp only [WinGroup.wins, Win.rename_back a, WinGroup.wins_back as]
theorem WinGroup.renames_back : ∀ as : List WinGroup, WinGroup.renames τ (WinGroup.renames σ as) = as
  | [] => by simp only [WinGroup.renames]
  | a :: as => by simp only [WinGroup.renames, WinGroup.rename_back a, WinGroup.renames_back as]
theorem TvfArg.renames_back : ∀ as : List TvfArg, TvfArg.renames τ (TvfArg.renames σ as) = as
  | [] => by simp only [TvfArg.renames]
  | .scalar a :: as => by simp only [TvfArg.renames, Expr.rename_back a, TvfArg.renames_back as]
  | .relation a _ :: as => by simp only [TvfArg.renames, Scan.rename_back a, TvfArg.renames_back as]
  | .model .. :: as => by simp only [TvfArg.renames, TvfArg.renames_back as]
theorem Scan.rename_back : ∀ s : Scan, (s.rename σ).rename τ = s
  | .singleRow _ | .withRef .. => by simp only [Scan.rename]
  | .table .. => by simp only [Scan.rename, hb]
  | .filter _ i p => by simp only [Scan.rename, Scan.rename_back i, Expr.rename_back p]
  | .project _ cs i => by simp only [Scan.rename, Scan.rename_back i, Expr.columns_back cs]
  | .join _ _ l r none _ => by simp only [Scan.rename, Scan.rename_back l, Scan.rename_back r]
  | .join _ _ l r (some p) _ => by simp only [Scan.rename, Scan.rename_back l, Scan.rename_back r, Expr.rename_back p]
  | .aggregate _ i ks as => by simp only [Scan.rename, Scan.rename_back i, Expr.columns_back ks, Agg.columns_back as]
  | .analytic _ i gs => by simp only [Scan.rename, Scan.rename_back i, WinGroup.renames_back gs]
  | .setOp _ _ is => by simp only [Scan.rename, Scan.sides_back is]
  | .array _ none as _ _ none _ => by simp only [Scan.rename, Expr.renames_back as]
  | .array _ none as _ _ (some p) _ => by simp only [Scan.rename, Expr.renames_back as, Expr.rename_back p]
  | .array _ (some i) as _ _ none _ => by simp only [Scan.rename, Scan.rename_back i, Expr.renames_back as]
  | .array _ (some i) as _ _ (some p) _ => by simp only [Scan.rename, Scan.rename_back i, Expr.renames_back as, Expr.rename_back p]
  | .withs _ es q => by simp only [Scan.rename, Scan.entries_back es, Scan.rename_back q]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.rename, TvfArg.renames_back as]
  | .orderBy _ i _ | .limit _ i _ _ => by simp only [Scan.rename, Scan.rename_back i]
theorem Expr.columns_back : ∀ as : List (Col × Expr), Expr.columns τ (Expr.columns σ as) = as
  | [] => by simp only [Expr.columns]
  | (_, a) :: as => by simp only [Expr.columns, Expr.rename_back a, Expr.columns_back as]
theorem Agg.columns_back : ∀ as : List (Col × Agg), Agg.columns τ (Agg.columns σ as) = as
  | [] => by simp only [Agg.columns]
  | (_, a) :: as => by simp only [Agg.columns, Agg.rename_back a, Agg.columns_back as]
theorem Scan.sides_back : ∀ as : List (Scan × List Col), Scan.sides τ (Scan.sides σ as) = as
  | [] => by simp only [Scan.sides]
  | (a, _) :: as => by simp only [Scan.sides, Scan.rename_back a, Scan.sides_back as]
theorem Scan.entries_back : ∀ as : List (String × Scan), Scan.entries τ (Scan.entries σ as) = as
  | [] => by simp only [Scan.entries]
  | (_, a) :: as => by simp only [Scan.entries, Scan.rename_back a, Scan.entries_back as]
end

end Back

end Flowtract.GoogleSql.Tree
