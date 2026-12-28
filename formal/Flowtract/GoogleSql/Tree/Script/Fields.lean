import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.PlainSet

/-!
# Flowtract.GoogleSql.Tree.Script.Fields — several variables at once: `SET (a, b) = …` and `EXECUTE IMMEDIATE … INTO a, b`

`Scope.fieldsQuery` turns `SELECT (e)`, one column that is a STRUCT, into a query with a column for each field. `fields_permits` says that nothing `e` can give is lost on the way.

`INTO` runs its query once and keeps the rows in a table. Then every variable gets the scalar subquery that reads the column at its place. `Stmt.picks` compares the tree that was read with this
form, and `picks_permits` and `held_permits` say what such a query gives: NULL without a row, the value of the only row, and an error with more rows.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {M : Meaning} {T : Tables} {x : Ctx} {o r : Asn}

/-- Expressions, value by value. -/
theorem exprs_get : ∀ {es : List Expr} {vs : List Value}, es.length = vs.length → (∀ (k : Nat) e v, es[k]? = some e → vs[k]? = some v → Expr.Ev M x o r e (.ok v)) →
    Exprs.Ev M x o r es (.ok vs)
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | _ :: _, _ :: _, h, hv => .cons (hv 0 _ _ rfl rfl) (exprs_get (Nat.succ.inj h) fun k e v h1 h2 => hv (k + 1) e v h1 h2)

/-- The literals of a STRUCT that is one literal. -/
theorem literals_ev : ∀ {fs : List (String × Ty)} {ls : List Lit} {vs : List Value}, fs.length = ls.length → Lit.value?.all ls = some vs →
    Exprs.Ev M x o r (List.zipWith (fun f l => Expr.lit f.2 l false 0) fs ls) (.ok vs)
  | [], [], vs, _, h => by simp [Lit.value?.all] at h; subst h; exact .nil
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, l :: ls, vs, hl, h => by
    simp only [Lit.value?.all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, ws, hw, rfl⟩ := h
    exact .cons (.lit hv) (literals_ev (Nat.succ.inj hl) hw)

/-- The one row behind the one value of a query. -/
theorem one_row_value {q : Stmt} {n : String} {c : Col} {v : Value} (hq : q.output = [(n, c)]) (h : Stmt.Ev M T q (.ok [[v]])) :
    ∃ a, Scan.Ev M (.mk T []) .empty q.scan (.ok [a]) ∧ a c.id = some v := by
  cases h with
  | rows hs hv hp =>
    rename_i l vs
    cases List.singleton_perm.1 hp
    rw [hq] at hv
    match l, hv with
    | [], hv => cases hv
    | [a], hv =>
      refine ⟨a, hs, ?_⟩
      cases h1 : a c.id <;> simp_all [Asn.vals]
    | a :: b :: l, hv =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨_, _, _, ⟨_, _, _, _, rfl⟩, h2⟩ := hv
      cases h2

/-- The one row and the expression behind the one row of a projection with one column. -/
theorem one_computed {h : Head} {c : Col} {e : Expr} {i : Scan} {a : Asn} {v : Value} (hs : Scan.Ev M x o (.project h [(c, e)] i) (.ok [a])) (hv : a c.id = some v) :
    ∃ b, Scan.Ev M x o i (.ok [b]) ∧ Expr.Ev M x o b e (.ok v) := by
  cases hs with
  | project hi hc hd =>
    rename_i l k
    have hp := List.singleton_perm.1 (delivered_perm hd)
    match k, hp with
    | [k], hp =>
      cases hc with
      | cons h1 h2 =>
        cases h2
        cases h1 with
        | cons h3 h4 =>
          cases h4
          refine ⟨_, hi, ?_⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
          subst hp
          simp only [Asn.only, Asn.with, Asn.of, ite_true, Option.some_or] at hv
          split at hv
          · cases hv; exact h3
          · cases hv

/-- A projection of one row to new columns. -/
theorem columns_ev {cols : List Col} {as : List Expr} {i : Scan} {a : Asn} {vs : List Value} (hl : as.length = cols.length) (hn : (cols.map (·.id)).Nodup)
    (ht : ∀ c ∈ cols, c.type.sql?.isSome = true)
    (hi : Scan.Ev M (.mk T []) .empty i (.ok [a])) (he : Exprs.Ev M (.mk T []) .empty a as (.ok vs)) (hv : vs.length = cols.length) :
    Stmt.Ev M T ⟨cols.map fun c => (c.name, c), .project ⟨cols, false, []⟩ (cols.zip as) i, false⟩ (.ok [vs]) := by
  have h1 : (cols.zip as).map (·.2) = as := List.map_snd_zip (by omega)
  have h2 : (cols.zip as).map (·.1.id) = cols.map (·.id) := zip_firsts (f := Col.id) hl.symm
  have hk : Head.ids ⟨cols, false, []⟩ = cols.map (·.id) := by
    unfold Head.ids Head.cols
    rw [kept_all (List.all_eq_true.2 ht)]
  have hs : (cols.map (·.id)).length = vs.length := by simp [hv]
  refine .rows (.project hi (.cons (by rw [h1]; exact he) .nil) (delivered_self _ _)) (vs := [vs]) ?_ (.refl _)
  have h3 : (Asn.only (cols.map (·.id)) (a.with (.of (cols.map (·.id)) vs))).vals (cols.map (·.id)) = some vs := by
    rw [← of_vals hn hs]
    refine vals_congr fun j hj => ?_
    obtain ⟨w, hw⟩ : ∃ w, Asn.of (cols.map (·.id)) vs j = some w :=
      (Each.of_mem (Each.flip (vals_iff.1 (of_vals hn hs))) j hj).imp fun _ h => h.2
    simp [Asn.only, Asn.with, hj, hw]
  simp only [h2, hk, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.map_map, Function.comp_def, h3]
  rfl

/-- **`SET (a, b) = e` gives every variable the field at its place.** The query with one column per field permits the fields of every STRUCT that `SELECT (e)` permits, and its errors. Where `e` is
NULL it gives NULL for every variable; the reading refuses the forms in which this could happen.

題名: SET で STRUCT の値を複数の変数に入れるとき、式に許される STRUCT のどのフィールドの並びも、式に許されるどのエラーも、直した文に許される

変数:
* `s` — 文の前に見えるもの
* `q` — 式を 1 つの列として返す問い合わせ
* `p` — フィールドごとの列を返すように直した問い合わせ
* `M` — 関数の意味
* `T` — テーブルの中身 -/
theorem fields_permits {s : Scope} {q p : Stmt} (h : s.fieldsQuery q = .ok p) (ht : ∀ c ∈ p.output, c.2.type.sql?.isSome = true) :
    (∀ vs, vs.length = p.output.length → Stmt.Ev M T q (.ok [[some (.struct vs)]]) → Stmt.Ev M T p (.ok [vs])) ∧
      (Stmt.Ev M T q (.ok [[none]]) → Stmt.Ev M T p (.ok [p.output.map fun _ => none])) ∧
      ∀ e, Stmt.Ev M T q (.error e) → Stmt.Ev M T p (.error e) := by
  have ids : ∀ (c : Col) (as : List Expr), ((as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).map (·.id)).Nodup := by
    intro c as
    have : ((as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).map (·.id)) = (as.zipIdx.map (·.2)).map (c.id + 1 + ·) := by
      simp only [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      cases x; rfl
    have hr : (List.range' 0 as.length).Nodup := List.nodup_range'
    rw [this, List.zipIdx_map_snd]
    exact List.Pairwise.map _ (fun a b (hab : a ≠ b) h => hab (Nat.add_left_cancel h)) hr
  unfold Scope.fieldsQuery at h
  dsimp only at h
  split at h
  · rename_i n c hd c' e i hout hscan
    split at h
    · cases h
    · rename_i hcc
      have hcc : c = c' := Classical.byContradiction hcc
      subst hcc
      -- the statement fails as the expression or the rows below do
      have fails : ∀ err, Stmt.Ev M T q (.error err) → Scan.Ev M (.mk T []) .empty i (.error err) ∨
          ∃ l, Scan.Ev M (.mk T []) .empty i (.ok l) ∧ ∃ b ∈ l, Expr.Ev M (.mk T []) .empty b e (.error err) := by
        intro err he
        cases he with
        | err hs =>
          rw [hscan] at hs
          cases hs with
          | projectErr hi hc =>
            cases hc with
            | err hb hx =>
              cases hx with
              | err hm hx => rw [List.mem_singleton.1 hm] at hx; exact .inr ⟨_, hi, _, hb, hx⟩
          | input hm hi => rw [List.mem_singleton.1 hm] at hi; exact .inl hi
      have lift : ∀ {as : List Expr} {j : Scan} {err : Err}, (∃ l, Scan.Ev M (.mk T []) .empty j (.ok l) ∧ ∃ b ∈ l, Exprs.Ev M (.mk T []) .empty b as (.error err)) →
          Stmt.Ev M T ⟨(as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).map fun x => (x.name, x),
            .project ⟨as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col), false, []⟩
              ((as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).zip as) j, false⟩ (.error err) := by
        rintro as j err ⟨l, hl, b, hb, hx⟩
        exact .err (.projectErr hl (.err hb (by rw [List.map_snd_zip (by simp)]; exact hx)))
      split at h
      · rename_i as hf
        cases h
        have low : ∀ {err}, Scan.Ev M (.mk T []) .empty i (.error err) → Stmt.Ev M T ⟨(as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).map fun x => (x.name, x),
            .project ⟨as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col), false, []⟩
              ((as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)).zip as) i, false⟩ (.error err) :=
          fun hi => .err (.input (List.mem_singleton.2 rfl) hi)
        have fields : ∀ {b : Asn}, (∀ v, Expr.Ev M (.mk T []) .empty b e (.ok v) → ∃ vs, v = some (.struct vs) ∧ Exprs.Ev M (.mk T []) .empty b as (.ok vs)) ∧
            ∀ err, Expr.Ev M (.mk T []) .empty b e (.error err) → Exprs.Ev M (.mk T []) .empty b as (.error err) := by
          intro b
          unfold structFields at hf
          split at hf
          · cases hf
            exact ⟨fun v hv => by cases hv with | makeStruct hx => exact ⟨_, rfl, hx⟩, fun err hv => by cases hv with | makeErr hx => exact hx⟩
          · split at hf
            · rename_i hl
              cases hf
              refine ⟨fun v hv => ?_, fun err hv => by cases hv⟩
              cases hv with
              | lit h1 =>
                simp only [Lit.value?, Option.map_eq_some_iff] at h1
                obtain ⟨vs, h1, rfl⟩ := h1
                exact ⟨vs, rfl, literals_ev hl h1⟩
            · cases hf
          · cases hf
        have value : ∀ {v}, Stmt.Ev M T q (.ok [[v]]) → ∃ b vs, Scan.Ev M (.mk T []) .empty i (.ok [b]) ∧ v = some (.struct vs) ∧ Exprs.Ev M (.mk T []) .empty b as (.ok vs) := by
          intro v hv
          obtain ⟨a, h1, h2⟩ := one_row_value hout hv
          rw [hscan] at h1
          obtain ⟨b, h3, h4⟩ := one_computed h1 h2
          obtain ⟨vs, h5, h6⟩ := fields.1 v h4
          exact ⟨b, vs, h3, h5, h6⟩
        refine ⟨fun vs hl hv => ?_, fun hv => ?_, fun err he => ?_⟩
        · obtain ⟨b, ws, h1, h2, h3⟩ := value hv
          cases h2
          exact columns_ev (by simp) (ids c as) (fun k hk => ht (k.name, k) (List.mem_map.2 ⟨k, hk, rfl⟩)) h1 h3 (by simpa using hl)
        · obtain ⟨_, _, _, h2, _⟩ := value hv; cases h2
        · rcases fails err he with hi | ⟨l, hl, b, hb, hx⟩
          · exact low hi
          · exact lift ⟨l, hl, b, hb, fields.2 _ hx⟩
      · rename_i fs _ _ _
        cases h
        refine ⟨fun vs hl hv => ?_, fun hv => ?_, fun err he => ?_⟩
        · obtain ⟨a, h1, h2⟩ := one_row_value hout hv
          simp only [List.length_map, List.length_zipIdx] at hl
          refine columns_ev (by simp) (ids c _) (fun k hk => ht (k.name, k) (List.mem_map.2 ⟨k, hk, rfl⟩)) h1 (exprs_get (by simp [hl]) fun k e v hk hw => ?_) (by simp [hl])
          simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp] at hk
          obtain ⟨f, _, rfl⟩ := hk
          exact .getField (.col h2) (by simpa using hw)
        · obtain ⟨a, h1, h2⟩ := one_row_value hout hv
          refine columns_ev (by simp) (ids c _) (fun k hk => ht (k.name, k) (List.mem_map.2 ⟨k, hk, rfl⟩)) h1 (exprs_get (by simp) fun k e v hk hw => ?_) (by simp)
          simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp] at hk hw
          obtain ⟨f, _, rfl⟩ := hk
          obtain ⟨_, _, rfl⟩ := hw
          exact .getNull (.col h2)
        · cases he with
          | err hs => exact .err (.input (List.mem_singleton.2 rfl) hs)
      · cases h
  · cases h

/-! ## One field after the other -/

/-- What a subquery is handed does not change when the row gets more columns. -/
theorem params_more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {ps : List (Col × Bool)} {p : Asn} (h : Params o r ps p) : Params o r' ps p := by
  obtain ⟨vs, h1, h2⟩ := h
  refine ⟨vs, ?_, h2⟩
  rw [mapM_some] at h1 ⊢
  refine Each.mono (fun c v hv => ?_) h1
  by_cases hc : c.2 = true
  · rw [ite_eq_left hc] at hv ⊢; exact hv
  · rw [ite_eq_right hc] at hv ⊢; exact hr _ _ hv

mutual

/-- An expression gives on a row with more columns what it gives on the row. -/
theorem Expr.Ev.more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {e : Expr} {res} (h : Expr.Ev M x o r e res) : Expr.Ev M x o r' e res :=
  match h with
  | .lit h => .lit h
  | .col h => .col (hr _ _ h)
  | .outer h => .outer h
  | .call h1 h2 h3 => .call h1 (h2.more hr) h3
  | .callErr h1 h2 => .callErr h1 (h2.more hr)
  | .callForm h1 h2 h3 => .callForm h1 (h2.more hr) h3
  | .conn h1 h2 h3 => .conn h1 (h2.more hr) h3
  | .connBad h1 h2 h3 h4 => .connBad h1 (h2.more hr) h3 h4
  | .ifTrue h1 h2 h3 => .ifTrue h1 (h2.more hr) (h3.more hr)
  | .ifElse h1 h2 h3 h4 => .ifElse h1 (h2.more hr) h3 (h4.more hr)
  | .ifErr h1 h2 => .ifErr h1 (h2.more hr)
  | .ifBad h1 h2 h3 => .ifBad h1 (h2.more hr) h3
  | .first h1 h2 => .first h1 (h2.more hr)
  | .caseNo h1 h2 => .caseNo h1 (h2.more hr)
  | .caseWith h1 h2 h3 => .caseWith h1 (h2.more hr) (h3.more hr)
  | .caseErr h1 h2 => .caseErr h1 (h2.more hr)
  | .early h1 h2 h3 h4 => .early h1 h2 h3 (h4.more hr)
  | .cast h1 h2 => .cast (h1.more hr) h2
  | .castErr h1 => .castErr (h1.more hr)
  | .makeStruct h1 => .makeStruct (h1.more hr)
  | .makeErr h1 => .makeErr (h1.more hr)
  | .getField h1 h2 => .getField (h1.more hr) h2
  | .getNull h1 => .getNull (h1.more hr)
  | .getBad h1 h2 => .getBad (h1.more hr) h2
  | .getErr h1 => .getErr (h1.more hr)
  | .withExpr h1 => .withExpr (h1.more hr)
  | .exists h1 h2 => .exists (params_more hr h1) h2
  | .scalarNone h1 h2 => .scalarNone (params_more hr h1) h2
  | .scalarOne h1 h2 h3 => .scalarOne (params_more hr h1) h2 h3
  | .scalarMany h1 h2 => .scalarMany (params_more hr h1) h2
  | .array h1 h2 h3 => .array (params_more hr h1) h2 h3
  | .arrayMany h1 h2 h3 => .arrayMany (params_more hr h1) h2 h3
  | .in h1 h2 h3 h4 h5 => .in h1 (h2.more hr) (params_more hr h3) h4 h5
  | .inNone h1 h2 h3 h4 => .inNone h1 (h2.more hr) (params_more hr h3) h4
  | .inErr h1 h2 => .inErr h1 (h2.more hr)
  | .subErr h1 h2 => .subErr (params_more hr h1) h2
termination_by structural h

theorem Exprs.Ev.more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {es : List Expr} {res} (h : Exprs.Ev M x o r es res) : Exprs.Ev M x o r' es res :=
  match h with
  | .nil => .nil
  | .cons h1 h2 => .cons (h1.more hr) (h2.more hr)
  | .err h1 h2 => .err h1 (h2.more hr)
termination_by structural h

theorem Operands.Ev.more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {es : List Expr} {rs} (h : Operands.Ev M x o r es rs) : Operands.Ev M x o r' es rs :=
  match h with
  | .nil => .nil
  | .cons h1 h2 => .cons (h1.more hr) (h2.more hr)
termination_by structural h

theorem FirstNonNull.Ev.more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {es : List Expr} {res} (h : FirstNonNull.Ev M x o r es res) : FirstNonNull.Ev M x o r' es res :=
  match h with
  | .nil => .nil
  | .found h1 => .found (h1.more hr)
  | .next h1 h2 => .next (h1.more hr) (h2.more hr)
  | .err h1 => .err (h1.more hr)
termination_by structural h

theorem Case.Ev.more {r' : Asn} (hr : ∀ i v, r i = some v → r' i = some v) {v : Value} {es : List Expr} {res} (h : Case.Ev M x o r v es res) : Case.Ev M x o r' v es res :=
  match h with
  | .else h1 => .else (h1.more hr)
  | .hit h1 h2 h3 => .hit (h1.more hr) h2 (h3.more hr)
  | .miss h1 h2 h3 => .miss (h1.more hr) h2 (h3.more hr)
  | .err h1 => .err (h1.more hr)
  | .bad h1 h2 => .bad (h1.more hr) h2
termination_by structural h

end

/-- One more projection for every expression. -/
abbrev layers (cs : List (Col × Expr)) (p : List Col × Scan) : List Col × Scan :=
  cs.foldl (fun (x : List Col × Scan) c => (x.1 ++ [c.1], .project ⟨x.1 ++ [c.1], false, []⟩ [c] x.2)) p

theorem layers_error : ∀ {cs : List (Col × Expr)} {p : List Col × Scan} {e : Err}, Scan.Ev M x o p.2 (.error e) → Scan.Ev M x o (layers cs p).2 (.error e)
  | [], _, _, h => h
  | _ :: cs, _, _, h => layers_error (cs := cs) (.input (List.mem_singleton.2 rfl) h)

/-- The row after one more projection. -/
theorem layer_row {c : Col} {e : Expr} {pre : List Col} {j : Scan} {a : Asn} {us : List Value} {v : Value} (hj : Scan.Ev M x o j (.ok [a])) (ha : a.vals (pre.map (·.id)) = some us)
    (ht : ∀ k ∈ pre ++ [c], k.type.sql?.isSome = true) (hn : c.id ∉ pre.map (·.id)) (he : Expr.Ev M x o .empty e (.ok v)) :
    ∃ b, Scan.Ev M x o (.project ⟨pre ++ [c], false, []⟩ [(c, e)] j) (.ok [b]) ∧ b.vals ((pre ++ [c]).map (·.id)) = some (us ++ [v]) := by
  have hk : Head.ids ⟨pre ++ [c], false, []⟩ = (pre ++ [c]).map (·.id) := by
    unfold Head.ids Head.cols
    rw [kept_all (List.all_eq_true.2 ht)]
  refine ⟨_, .project hj (.cons (.cons (he.more fun _ _ h => by cases h) .nil) .nil) (delivered_self _ _), ?_⟩
  rw [hk, List.map_append]
  refine vals_app ?_ ?_
  · rw [← ha]
    refine vals_congr fun i hi => ?_
    have : i ≠ c.id := fun h => hn (h ▸ hi)
    simp only [Asn.only, List.mem_append, hi, true_or, ite_true, Asn.with, List.map_cons, List.map_nil, Asn.of, this, ite_false, Asn.empty, Option.none_or]
  · simp [Asn.vals, Asn.only, Asn.with, Asn.of]

theorem layers_ok : ∀ {cs : List (Col × Expr)} {pre : List Col} {j : Scan} {a : Asn} {us vs : List Value}, Scan.Ev M x o j (.ok [a]) → a.vals (pre.map (·.id)) = some us →
    (∀ k ∈ pre ++ cs.map (·.1), k.type.sql?.isSome = true) → ((pre ++ cs.map (·.1)).map (·.id)).Nodup → Exprs.Ev M x o .empty (cs.map (·.2)) (.ok vs) →
    ∃ b, Scan.Ev M x o (layers cs (pre, j)).2 (.ok [b]) ∧ b.vals ((pre ++ cs.map (·.1)).map (·.id)) = some (us ++ vs)
  | [], pre, j, a, us, vs, hj, ha, _, _, he => by
    cases he
    exact ⟨a, hj, by simpa using ha⟩
  | (c, e) :: cs, pre, j, a, us, vs, hj, ha, ht, hn, he => by
    cases he with
    | cons h1 h2 =>
      have e1 : pre ++ ((c, e) :: cs).map (·.1) = (pre ++ [c]) ++ cs.map (·.1) := by simp
      rw [e1] at ht hn
      obtain ⟨b, h3, h4⟩ := layer_row hj ha (fun k hk => ht k (List.mem_append_left _ hk)) (fun h => by
        rw [List.map_append, List.nodup_append] at hn
        have := hn.1
        rw [List.map_append, List.nodup_append] at this
        exact this.2.2 _ h _ (by simp) rfl) h1
      obtain ⟨d, h5, h6⟩ := layers_ok h3 h4 ht hn h2
      exact ⟨d, h5, by rw [e1, h6]; simp⟩

theorem layers_fail : ∀ {cs : List (Col × Expr)} {pre : List Col} {j : Scan} {a : Asn} {us : List Value} {err : Err}, Scan.Ev M x o j (.ok [a]) → a.vals (pre.map (·.id)) = some us →
    (∀ k ∈ pre ++ cs.map (·.1), k.type.sql?.isSome = true) → ((pre ++ cs.map (·.1)).map (·.id)).Nodup → (∀ c ∈ cs, ∃ res, Expr.Ev M x o .empty c.2 res) →
    (∃ c ∈ cs, Expr.Ev M x o .empty c.2 (.error err)) → ∃ err', Scan.Ev M x o (layers cs (pre, j)).2 (.error err')
  | [], _, _, _, _, _, _, _, _, _, _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | (c, e) :: cs, pre, j, a, us, err, hj, ha, ht, hn, hr, he => by
    have fails : ∀ {err}, Expr.Ev M x o .empty e (.error err) → ∃ err', Scan.Ev M x o (layers ((c, e) :: cs) (pre, j)).2 (.error err') := fun {err} h =>
      ⟨err, layers_error (cs := cs) (.projectErr hj (.err (List.mem_singleton.2 rfl) (.err (List.mem_singleton.2 rfl) (h.more fun _ _ h => by cases h))))⟩
    obtain ⟨d, hd, he⟩ := he
    rcases List.mem_cons.1 hd with rfl | hd
    · exact fails he
    · obtain ⟨res, h1⟩ := hr (c, e) (List.mem_cons_self ..)
      cases res with
      | error err' => exact fails h1
      | ok v =>
        have e1 : pre ++ ((c, e) :: cs).map (·.1) = (pre ++ [c]) ++ cs.map (·.1) := by simp
        rw [e1] at ht hn
        obtain ⟨b, h3, h4⟩ := layer_row hj ha (fun k hk => ht k (List.mem_append_left _ hk)) (fun h => by
          rw [List.map_append, List.nodup_append] at hn
          have := hn.1
          rw [List.map_append, List.nodup_append] at this
          exact this.2.2 _ h _ (by simp) rfl) h1
        exact layers_fail (cs := cs) (pre := pre ++ [c]) h3 h4 ht hn (fun c hc => hr c (List.mem_cons_of_mem _ hc)) ⟨d, hd, he⟩

/-- **To compute the values one after the other changes nothing.** No expression sees the values before it, and what a subquery is handed stays the same.

題名: 複数の式の値を 1 つずつ順に計算するように分けても、式に許される値の並びはどれも許され、式がエラーになりうるなら、エラーが許される

変数:
* `cs` — 列と、その値の式
* `g` — 1 行だけの走査の列
* `M` — 関数の意味
* `x` — テーブルの中身と WITH の名前
* `o` — 外側の行 -/
theorem layered_permits {cs : List (Col × Expr)} {g : Head} (hn : (cs.map (·.1.id)).Nodup) (ht : ∀ c ∈ cs, c.1.type.sql?.isSome = true) :
    (∀ vs, Exprs.Ev M x o .empty (cs.map (·.2)) (.ok vs) → ∃ a, Scan.Ev M x o (layered (.singleRow g) cs) (.ok [a]) ∧ a.vals (cs.map (·.1.id)) = some vs) ∧
      ∀ e, (∀ c ∈ cs, ∃ res, Expr.Ev M x o .empty c.2 res) → Exprs.Ev M x o .empty (cs.map (·.2)) (.error e) → ∃ e', Scan.Ev M x o (layered (.singleRow g) cs) (.error e') := by
  have ht' : ∀ k ∈ [] ++ cs.map (·.1), k.type.sql?.isSome = true := fun k hk => by
    have hk : k ∈ cs.map (·.1) := by simpa only [List.nil_append] using hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
    exact ht c hc
  have hn' : (((([] : List Col) ++ cs.map (·.1))).map (·.id)).Nodup := by simpa [Function.comp_def] using hn
  refine ⟨fun vs h => ?_, fun e hr h => ?_⟩
  · obtain ⟨a, h1, h2⟩ := layers_ok (us := []) (.singleRow (h := g)) rfl ht' hn' h
    exact ⟨a, h1, by simpa [Function.comp_def] using h2⟩
  · have one : ∀ {es : List Expr} {e : Err}, Exprs.Ev M x o .empty es (.error e) → ∃ a ∈ es, Expr.Ev M x o .empty a (.error e) := by
      intro es e h
      cases h with
      | err hm he => exact ⟨_, hm, he⟩
    obtain ⟨_, hm, he⟩ := one h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact layers_fail (us := []) (.singleRow (h := g)) rfl ht' hn' hr ⟨c, hc, he⟩

/-! ## INTO -/

/-- What a query around a scalar subquery gives. -/
theorem around {q : Stmt} {s : Scan} (h : q.inside? = some s) {res : Except Err Value} (hs : ∀ t, Expr.Ev M (.mk T []) .empty .empty (.subquery t "SCALAR" [] none s) res) :
    Stmt.Ev M T q (res.map fun v => [[v]]) := by
  unfold Stmt.inside? at h
  split at h
  · rename_i n c hd c' t s' g hout hscan
    split at h
    · rename_i hc
      obtain ⟨hc, hi⟩ := hc
      subst hc
      cases h
      cases res with
      | error e => exact .err (by rw [hscan]; exact .projectErr .singleRow (.err (List.mem_singleton.2 rfl) (.err (List.mem_singleton.2 rfl) (hs t))))
      | ok v =>
        refine .rows (by rw [hscan]; exact .project .singleRow (.cons (.cons (hs t) .nil) .nil) (delivered_self _ _)) (vs := [[v]]) ?_ (.refl _)
        rw [hout]
        simp [Asn.vals, hi, Asn.only, Asn.with, Asn.of]
    · cases h
  · cases h

/-- **`INTO`: NULL without a row, the value of the only row, an error with more rows.**

題名: 問い合わせの結果を変数に入れるために書いた文は、行が無ければ NULL を、1 行ならその値を、2 行以上ならエラーを許し、問い合わせに許されるエラーも許す

変数:
* `q` — 書いた文
* `s` — 元の問い合わせの走査
* `M` — 関数の意味
* `T` — テーブルの中身 -/
theorem picks_permits {q : Stmt} {s : Scan} (h : q.inside? = some s) :
    (Scan.Ev M (.mk T []) .empty s (.ok []) → Stmt.Ev M T q (.ok [[none]])) ∧
      (∀ a v, Scan.Ev M (.mk T []) .empty s (.ok [a]) → a.vals s.head.ids = some [v] → Stmt.Ev M T q (.ok [[v]])) ∧
      (∀ a b l, Scan.Ev M (.mk T []) .empty s (.ok (a :: b :: l)) → Stmt.Ev M T q (.error .manyRows)) ∧
      ∀ e, Scan.Ev M (.mk T []) .empty s (.error e) → Stmt.Ev M T q (.error e) := by
  have hp : Params .empty .empty [] .empty := ⟨[], rfl, rfl⟩
  exact ⟨fun h1 => around h (res := .ok none) fun _ => .scalarNone hp h1, fun a v h1 h2 => around h (res := .ok v) fun _ => .scalarOne hp h1 h2,
    fun a b l h1 => around h (res := .error .manyRows) fun _ => .scalarMany hp h1, fun e h1 => around h (res := .error e) fun _ => .subErr hp h1⟩

theorem held_total {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), held_total fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

theorem of_place {f : Nat → Value} {i : ColId} {k : Nat} : ∀ {ids : List ColId} {ks : List Nat}, (ids.zip ks).lookup i = some k → Asn.of ids (ks.map f) i = some (f k)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | j :: ids, m :: ks, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    simp only [List.map_cons, Asn.of]
    by_cases hj : i = j
    · subst hj; simp at h; subst h; simp
    · rw [beq_eq_false_iff_ne.2 hj] at h
      simp only [hj, ite_false]
      exact of_place h

theorem nothing_computed : ∀ l : List Asn, Computed.Ev M x o [] l (.ok (l.map fun r => r.with (.of [] [])))
  | [] => .nil
  | _ :: l => .cons .nil (nothing_computed l)

/-- The rows of the held table, seen through the scan that reads one place of it. -/
theorem held_rows {s : Scan} {p : Held} (h : s.isHeld p = true) {rows : List Stored} (hT : T p.table (.ok rows)) (hw : ∀ r ∈ rows, ∀ j < p.width, ∃ v, r j = some v) :
    ∃ l, Scan.Ev M (.mk T []) o s (.ok l) ∧ l.length = rows.length ∧
      ∀ (n : Nat) (a : Asn) (r : Stored) v, l[n]? = some a → rows[n]? = some r → r p.k = some v → a.vals s.head.ids = some [v] := by
  have key : ∀ (g : Head) (n nn : String) (is : List Nat), n = p.table → (g.at is).all (· < p.width) = true →
      ∃ l, Scan.Ev M (.mk T []) o (.table g n nn is) (.ok l) ∧ l.length = rows.length ∧
        ∀ i, (g.ids.zip (g.at is)).lookup i = some p.k → ∀ (n : Nat) (a : Asn) (r : Stored) v, l[n]? = some a → rows[n]? = some r → r p.k = some v → a i = some v := by
    intro g n nn is hn ha
    subst hn
    have hm : rows.mapM (fun r => (g.at is).mapM r) = some (rows.map fun r => (g.at is).map fun j => (r j).getD none) := by
      refine held_total fun r hr => held_total fun j hj => ?_
      obtain ⟨v, hv⟩ := hw r hr j (by simpa using List.all_eq_true.1 ha j hj)
      simp [hv]
    refine ⟨_, .table hT hm (.refl _), by simp, fun i hi n a r v h1 h2 h3 => ?_⟩
    simp only [List.map_map, List.getElem?_map, h2, Option.map_some, Function.comp, Option.some.injEq] at h1
    subst h1
    rw [of_place (f := fun j => (r j).getD none) hi, h3]; rfl
  unfold Scan.isHeld at h
  dsimp only at h
  split at h
  · rename_i hd g n nn is
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨l, h4, h5, h6⟩ := key g n nn is h1 h2
    split at h3
    · rename_i i hi
      refine ⟨_, .project h4 (nothing_computed _) (delivered_self _ _), by simp [h5], fun n a r v h7 h8 h9 => ?_⟩
      simp only [List.map_map, List.getElem?_map, Option.map_eq_some_iff, Function.comp] at h7
      obtain ⟨b, h7, rfl⟩ := h7
      have := h6 i (by simpa using h3) n b r v h7 h8 h9
      simp [Scan.head, Asn.vals, hi, Asn.only, Asn.with, Asn.of, Asn.empty, this]
    · cases h3
  · rename_i g n nn is
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨l, h4, h5, h6⟩ := key g n nn is h1 h2
    split at h3
    · rename_i i hi
      refine ⟨l, h4, h5, fun n a r v h7 h8 h9 => ?_⟩
      have := h6 i (by simpa using h3) n a r v h7 h8 h9
      simp [Scan.head, Asn.vals, hi, this]
    · cases h3
  · cases h

/-- **Several variables from one run of the query.** The rows of the query are in the table `p.table`; every variable is given the value at its place of the only row.

題名: EXECUTE IMMEDIATE … INTO で、控えたテーブルから変数の値を取る文は、行が無ければ NULL を、1 行ならその行の決まった場所の値を、2 行以上ならエラーを許す

変数:
* `q` — 書いた文
* `p` — 控えたテーブルと、その場所
* `rows` — 控えたテーブルの行
* `M` — 関数の意味
* `T` — テーブルの中身 -/
theorem held_permits {q : Stmt} {p : Held} (h : q.picks (some p) = true) {rows : List Stored} (hT : T p.table (.ok rows)) (hw : ∀ r ∈ rows, ∀ j < p.width, ∃ v, r j = some v) :
    (rows = [] → Stmt.Ev M T q (.ok [[none]])) ∧ (∀ (r : Stored) v, rows = [r] → r p.k = some v → Stmt.Ev M T q (.ok [[v]])) ∧
      (1 < rows.length → Stmt.Ev M T q (.error .manyRows)) := by
  unfold Stmt.picks at h
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨l, h3, h4, h5⟩ := held_rows (M := M) (o := .empty) (by simpa using h2) hT hw
  obtain ⟨p1, p2, p3, -⟩ := picks_permits (M := M) (T := T) h1
  refine ⟨fun e => ?_, fun r v e hv => ?_, fun e => ?_⟩
  · subst e
    cases List.length_eq_zero_iff.1 h4
    exact p1 h3
  · subst e
    match l, h4 with
    | [a], _ => exact p2 a v h3 (h5 0 a r v rfl rfl hv)
  · match l, h4 with
    | [], h4 => simp at h4; omega
    | [_], h4 => simp at h4; omega
    | a :: b :: l, _ => exact p3 a b l h3

/-- 題名: 読めた EXECUTE IMMEDIATE … INTO の文は、どれも、書いたとおりの形の問い合わせとして読まれている

変数:
* `env` — 読み取りの環境
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `n` — 変数の名前
* `p` — 控えたテーブルの場所。値が無ければ、元の問い合わせそのもの -/
theorem item_into {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {r : List Command × Scope} {n : String} {p : Option Held} (h : it.read env s m = .ok r)
    (hk : it.kind = .into n p) : ∃ q joined, it.raw env s m = .ok (.query q, joined) ∧ q.picks p = true ∧ s.sameTypes [n] q = true := by
  obtain ⟨x, h1, -, -⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st, joined⟩, e1, h1⟩ := bind_ok.1 h1
  obtain ⟨q, e2, h1⟩ := bind_ok.1 h1
  split at h1
  · cases h1
  rename_i h4
  split at h1
  · rename_i h3
    cases st with
    | query q' => cases e2; exact ⟨_, _, e1, h3, by simpa using h4⟩
    | _ => cases e2
  · cases h1

/-- 題名: 2 つ以上の変数への INTO の問い合わせが読めたら、その列は、変数と同じ数で、順に、変数と同じ型である

変数:
* `env` — 読み取りの環境
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `ns` — 変数の名前 -/
theorem item_fits {env : Env} {s : Scope} {it : Script.Item} {m : Proto.Msg} {r : List Command × Scope} {ns : List String} (h : it.read env s m = .ok r)
    (hk : it.kind = .fits ns) : ∃ q joined, it.raw env s m = .ok (.query q, joined) ∧ s.sameTypes ns q = true := by
  obtain ⟨x, h1, -, -⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st, joined⟩, e1, h1⟩ := bind_ok.1 h1
  obtain ⟨q, e2, h1⟩ := bind_ok.1 h1
  split at h1
  · rename_i h3
    cases st with
    | query q' => cases e2; exact ⟨_, _, e1, h3⟩
    | _ => cases e2
  · cases h1

end Flowtract.GoogleSql.Tree
