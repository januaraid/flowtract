import Flowtract.GoogleSql.Tree.ProgressParts
import Flowtract.GoogleSql.Tree.SimRec
import Flowtract.GoogleSql.Tree.TablesSim

/-!
# Flowtract.GoogleSql.Tree.Progress — a converted statement has an outcome

`Tree.Preserve` speaks about every outcome the meaning of a tree permits. A node, a function or an
option without a rule in `Tree.Sem` has none, and the theorem would say nothing about it. This file
shows that this does not happen: **whatever the conversion accepts has at least one outcome**, a
result or an error, on every content of the tables (`Scan.run`), and the rows of a result have every
column the scan passes on. So an occurrence of a column that the conversion accepted has a value where
it is read: the accepted tree is well scoped.

It does not say that an outcome without an error exists: that depends on the data and is what a
verification shows.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Contract Each Rel Table)

/-! ## What is asked of the declarations, the world and the tables -/

/-- 意味: 登録のどの契約も、契約の一覧にある、同じ相手の契約と同じであること。 -/
def Decls.Known (D : Decls) : Prop := ∀ e ∈ D.externs, ∀ c', D.core.contract? e.contract.callee = some c' → c' = e.contract

/-- 題名: 表関数の呼び出しに対して見つかる契約は、登録のどれかの契約である -/
theorem Decls.tvf_mem {D : Decls} {n : String} {k : Sig} {m : Option String} {rs : List Kept} {vs : Row} {c : Contract} (h : D.tvf? n k m rs vs = some c) :
    ∃ e ∈ D.externs, e.contract = c := by
  obtain ⟨e, h1, h2, -⟩ := D.tvf_only h
  exact ⟨e, h1, h2⟩

theorem Decls.Known.tvf {D : Decls} (hk : D.Known) {n : String} {k : Sig} {m : Option String} {rs : List Kept} {vs : Row} {c c' : Contract}
    (h : D.tvf? n k m rs vs = some c) (h' : D.core.contract? c.callee = some c') : c' = c := by
  obtain ⟨e, h1, rfl⟩ := Decls.tvf_mem h; exact hk e h1 c' h'

/-- 意味: 登録と契約の一覧が食い違わず、外部の表関数の成功した答えのどの行も、契約の列の数を持つこと。

契約に従う世界では、型の合う呼び出しの答えについて、列の数はいつも契約のとおりである（`Contract.Shape`）。 -/
structure Regular (D : Decls) (w : World) : Prop where
  known : D.Known
  width : ∀ c, D.core.contract? c.callee = some c → ∀ s a t, w.ext s c.callee a = .ok t → ∀ r ∈ t, r.length = c.form.output.length

/-- 意味: 名前を読むと必ず結果かエラーがあり、結果のどの行にも、値の意味を持つ列の値があること。 -/
def TablesRun (D : Decls) (T : Tables) : Prop := ∀ n l, D.tables n = some l → ∃ res, T n res ∧
  ∀ t, res = .ok t → ∀ r ∈ t, ∀ i p, l.pos[i]? = some (some p) → ∃ v, r i = some v

def CtxRun (D : Decls) (w : World) (node : String) (W : Withs) (x : Ctx) : Prop :=
  TablesRun D x.tables ∧
    Each (fun (e : String × Plan) (c : String × Scan × Asn × Ctx) => e.1 = c.1 ∧ e.2.cols = c.2.1.head.cols ∧ SRun (meaning D w node) c.2.2.2 c.2.2.1 c.2.1) W x.withs

variable {D : Decls} {w : World} {node : String}

/-! ## Inside a recursion -/

theorem Regular.bind (h : Regular D w) (ts : List Core.SqlType) : Regular (D.bind ts) w := ⟨h.known, h.width⟩

theorem CtxRun.bind {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {ts : List Core.SqlType} {rows : Table} (hl : ∀ v ∈ rows, v.length = ts.length) :
    CtxRun (D.bind ts) w node W (x.bind rows) := by
  refine ⟨fun n l hn => ?_, by rw [meaning_bind]; exact hx.2⟩
  by_cases e : n = Core.workName
  · subst e
    rw [bind_work] at hn; cases hn
    refine ⟨.ok (rows.map fun v i => v[i]?), by simp only [Ctx.bind, Ctx.tables, ↓reduceIte], ?_⟩
    rintro _ ⟨⟩ r hr i p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    exact ⟨_, List.getElem?_eq_getElem (hl v hv ▸ (work_pos hp).2)⟩
  · rw [bind_tables e] at hn
    simpa only [Ctx.bind, Ctx.tables, ite_eq_right e] using hx.1 n l hn

/-- The iterations always come to an end: no new row, an error, or the limit. -/
theorem rounds_run {M : Meaning} {x : Ctx} {o : Asn} {st : List (Scan × List Col)} {n : Nat}
    (hs : ∀ new : Table, (∀ v ∈ new, v.length = n) → ∃ res, Inputs.Ev M (x.bind new) o st res ∧ ∀ vs, res = .ok vs → ∀ v ∈ vs, v.length = n) :
    ∀ (f : Nat) {seen new : Table}, (∀ v ∈ seen, v.length = n) → (∀ v ∈ new, v.length = n) →
      ∃ res, Rounds.Ev M x o st f seen new res ∧ ∀ r, res = .ok r → ∀ v ∈ r, v.length = n := by
  intro f
  induction f with
  | zero =>
    intro seen new h1 _
    by_cases hn : new = []
    · subst hn; exact ⟨_, .done, by rintro _ ⟨⟩; exact h1⟩
    · exact ⟨_, .limit hn (Nat.zero_le _), nofun⟩
  | succ f ih =>
    intro seen new h1 h2
    by_cases hn : new = []
    · subst hn; exact ⟨_, .done, by rintro _ ⟨⟩; exact h1⟩
    · obtain ⟨res, h3, h4⟩ := hs new h2
      cases res with
      | error e => exact ⟨_, .err hn h3, nofun⟩
      | ok vs =>
        obtain ⟨res, h5, h6⟩ := ih (seen := seen ++ vs) (fun v hv => (List.mem_append.1 hv).elim (h1 v) (h4 vs rfl v)) (h4 vs rfl)
        exact ⟨res, .next hn h3 h5, h6⟩

/-! ## The columns and types of a converted scan -/

theorem checked_type {O : Outer} {P P' : Plan} (h : checked D O P = .ok P') :
    ∃ ts, P.rel.type? D.core O.types = some ts ∧ Each (fun c t => sqlType c.type = .ok t) P.cols ts := by
  unfold checked at h
  rw [bind_ok] at h
  obtain ⟨ts, h1, h⟩ := h
  split at h
  · exact ⟨ts, by assumption, mapM_ok h1⟩
  · simp at h

theorem checked_type' {O : Outer} {P P' : Plan} (h : checked D O P = .ok P') :
    ∃ ts, P'.rel.type? D.core O.types = some ts ∧ Each (fun c t => sqlType c.type = .ok t) P'.cols ts := by
  obtain rfl := checked_ok h; exact checked_type h

/-- **A converted scan has the types of its columns.**

題名: 変換した走査の計画の型は、走査の列の型を、順に並べたものである -/
theorem conv_exact {O : Outer} : ∀ {W : Withs} (s : Scan) {P : Plan}, s.conv D W O = .ok P →
    ∃ ts, P.rel.type? D.core O.types = some ts ∧ Each (fun c t => sqlType c.type = .ok t) P.cols ts
  | _, .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    split at h
    · cases h; exact ⟨[], by simp [Rel.type?, Core.Row.Typed, Core.Datum.FieldsHaveType], trivial⟩
    · simp at h
  | _, .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .project hd cs i, _, h => by
    cases cs with
    | nil =>
      simp only [Scan.conv, bind_ok] at h
      obtain ⟨_, _, _, _, h⟩ := h; exact checked_type' h
    | cons c cs =>
      simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h
    rcases joinPlan_ok h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ <;> exact checked_type' h
  | _, .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · exact checked_type' h
    · split at h
      · exact checked_type' h
      · simp at h
  | _, .array hd i as cs off on out, _, h => by
    match as, cs with
    | [a], [c] =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
    | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp [Scan.conv, bind_ok] at h
  | _, .pivot .., _, h | _, .unpivot .., _, h | _, .sample .., _, h => by simp [Scan.conv] at h
  | _, .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    split at h
    · cases h; exact conv_exact b h1
    · simp at h
  | _, .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    split at h
    · cases h; exact conv_exact b h1
    · simp at h
  | _, .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, h1, h⟩ := h
    split at h
    · cases h; exact conv_exact q h1
    · simp at h
  | _, .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, h⟩ := h; exact checked_type' h
  | _, .recursive hd b st, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := recursive_ok h; exact checked_type' h
  | _, .recursiveRef hd, _, h => by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := recursiveRef_ok h; exact checked_type' h
  | _, .tvf hd n a rs out args is sig, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h; exact checked_type' h
  | _, .limit hd i c off, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_type' h
    · split at h <;> simp only [bind_ok] at h
      all_goals obtain ⟨_, _, _, _, h⟩ := h; exact checked_type' h

/-- A converted scan has a type, one for each of its columns. -/
theorem conv_type {O : Outer} {W : Withs} (s : Scan) {P : Plan} (h : s.conv D W O = .ok P) : ∃ ts, P.rel.type? D.core O.types = some ts ∧ ts.length = P.cols.length :=
  let ⟨ts, h1, h2⟩ := conv_exact s h; ⟨ts, h1, h2.length.symm⟩

theorem types_length {os ts : List Core.SqlType} : ∀ {es : List Core.Expr} {us : List Core.SqlType}, Core.Expr.types? os ts es = some us → us.length = es.length
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    simp only [Core.Expr.types?] at h
    split at h
    · cases h; simp [types_length (by assumption)]
    · cases h

theorem uniteRow_length {i : Nat} {b ts rest : List Core.SqlType} : (uniteRow i b ts rest).length = 1 + (b.length + (ts.length + rest.length)) := by
  simp [uniteRow, Nat.add_comm]

/-- The number of columns of the one table. -/
theorem handed_type {C : Core.Decls} {os : List Core.SqlType} {f : Core.Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m))
    (hq : ∀ r ∈ qs, ∀ ts, r.1.type? C os = some ts → ts.length = r.2) {ts : List Core.SqlType} (ht : q.type? C os = some ts) : ts.length = m := by
  unfold handedRel at h
  split at h
  · split at h
    · rename_i is _ hl
      cases h
      match is, qs, hl with
      | [], [], _ => simp only [uniteRel, Rel.type?] at ht; split at ht <;> cases ht; simp [Core.Form.united]
      | t :: is, q :: qs, _ =>
        simp only [uniteRel, Rel.type?] at ht
        split at ht
        · rename_i h1 _
          split at ht <;> cases ht
          split at h1
          · have e := types_length h1
            rw [uniteRow_length] at e; simp [Core.Form.united, List.length_flatten] at e ⊢; omega
          · cases h1
        · cases ht
    · cases h
  · cases h; exact hq _ (.head _) ts ht
  · cases h

theorem cols_types {os ts : List Core.SqlType} : ∀ {is : List Nat} {us : List Core.SqlType}, Core.Expr.types? os ts (is.map .col) = some us → ∀ i ∈ is, i < ts.length
  | [], _, _, _, hi => by cases hi
  | j :: is, _, h, i, hi => by
    simp only [List.map_cons, Core.Expr.types?] at h
    split at h
    · rename_i h1 h2
      rcases List.mem_cons.1 hi with rfl | hi
      · simp only [Core.Expr.type?] at h1; exact (List.getElem?_eq_some_iff.1 h1).1
      · exact cols_types h2 i hi
    · cases h

/-- The type of the columns `is` of a plan with `n` columns. -/
theorem select_type {C : Core.Decls} {os us : List Core.SqlType} {is : List Nat} {n : Nat} {r : Rel}
    (h : (if is = List.range n then r else .project (is.map .col) r).type? C os = some us) :
    ∃ ts, r.type? C os = some ts ∧ (ts.length = n → (∀ i ∈ is, i < n) ∧ us.length = is.length) := by
  split at h
  · rename_i e; subst e; exact ⟨us, h, fun h => ⟨fun i hi => List.mem_range.1 hi, by simp [h]⟩⟩
  · simp only [Rel.type?] at h
    split at h
    · exact ⟨_, by assumption, fun e => ⟨fun i hi => e ▸ cols_types h i hi, by simpa using types_length h⟩⟩
    · cases h

/-- The tables handed to a table function have as many columns as the conversion says. -/
theorem TvfArgs.types {W : Withs} {O : Outer} : ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : List (Rel × Nat)},
    TvfArgs.conv D W O as = .ok (vs, m, q) → ∀ r ∈ q, ∀ ts, r.1.type? D.core O.types = some ts → ts.length = r.2
  | [], _, _, _, h => by cases h; exact nofun
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h; exact TvfArgs.types as h2
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h; exact TvfArgs.types as h2
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h⟩ := h
    cases h
    intro r hr ts ht
    rcases List.mem_cons.1 hr with rfl | hr
    rotate_left; · exact TvfArgs.types as h3 r hr ts ht
    obtain ⟨tp, h5, h6⟩ := conv_type s h1
    obtain ⟨tp', h7, h8⟩ := select_type ht
    rw [h5] at h7; cases h7
    exact (h8 h6).2

/-! ## Rows of a plan's columns -/

theorem pick_filled {cur : Slots} {cols : List Col} {q : Rel} {P : Plan} (h : pick cur cols q = .ok P) {r : Asn} (hr : Filled cur r) :
    ∀ c ∈ cols, ∃ v, r c.id = some v := fun c hc => by
  obtain ⟨_, is, h1, _⟩ := pick_ok h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  obtain ⟨i, _, h2⟩ := Each.get h1 hj
  exact hr.place h2

theorem place_filled {cur : Slots} {cs : List Col} {is : List Nat} (h : cs.mapM (place cur) = .ok is) {r : Asn} (hr : Filled cur r) :
    ∃ vs, r.vals (cs.map (·.id)) = some vs ∧ vs.length = cs.length := by
  obtain ⟨vs, h1, h2⟩ := vals_some (r := r) (ids := cs.map (·.id)) fun i hi => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨i, _, h2⟩ := Each.get (mapM_ok h) hj
    exact hr.place h2
  exact ⟨vs, h1, by simpa using h2⟩

/-- The values of the columns `cs` on every row. -/
theorem rows_vals {ids : List ColId} {l : List Asn} (h : ∀ r ∈ l, ∃ vs, r.vals ids = some vs ∧ vs.length = ids.length) :
    ∃ vs, l.mapM (Asn.vals · ids) = some vs ∧ ∀ v ∈ vs, v.length = ids.length := by
  obtain ⟨vs, h1, h2⟩ := mapM_total (f := (Asn.vals · ids)) fun r hr => let ⟨v, h1, _⟩ := h r hr; ⟨v, h1⟩
  refine ⟨vs, h1, fun v hv => ?_⟩
  obtain ⟨r, hr, e⟩ := h2 v hv
  obtain ⟨v', h3, h4⟩ := h r hr
  rw [show r.vals ids = some v from e] at h3; cases h3; exact h4

theorem filled_vals {cs : List Col} {r : Asn} (h : Filled (slots cs) r) : ∃ vs, r.vals (cs.map (·.id)) = some vs ∧ vs.length = (cs.map (·.id)).length :=
  vals_some fun i hi => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi; exact filled_slots.1 h c hc

theorem filled_of {cs : List Col} {v : List Value} (h : cs.length = v.length) : Filled (slots cs) (.of (cs.map (·.id)) v) :=
  filled_slots.2 fun c hc => of_filled (List.mem_map.2 ⟨c, hc, rfl⟩) (by simp [h])

theorem filled_append {a b : Slots} {r r' : Asn} (h : Filled a r) (h' : ∀ c, some c ∈ b → ∃ v, r' c.id = some v) : Filled (a ++ b) (r.with r') := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact with_left (h c hc)
  · exact with_right (h' c hc)

theorem elem_filled {c : Col} {off : Option Col} {v i : Value} : ∀ d, some d ∈ [some c, off] → ∃ u, Asn.of (c.id :: (off.map (·.id)).toList) [v, i] d.id = some u := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hd
  rcases hd with rfl | rfl
  · exact ⟨v, by simp [Asn.of]⟩
  · by_cases e : d.id = c.id <;> simp [Asn.of, e]

/-! ## Constants -/

section
variable {x : Ctx} {o : Asn} {M : Meaning}

mutual
theorem const_run : ∀ {e : Expr} {v : Value}, constOf e = some v → ∀ r, Expr.Ev M x o r e (.ok v)
  | .lit .., _, h, _ => .lit h
  | .makeStruct _ as, _, h, r => by
    simp only [constOf, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, rfl⟩ := h
    exact .makeStruct (consts_run h r)
  | .col .., _, h, _ | .call .., _, h, _ | .cast .., _, h, _ | .getField .., _, h, _ | .subquery .., _, h, _ | .withExpr .., _, h, _ => by simp [constOf] at h
theorem consts_run : ∀ {as : List Expr} {vs : List Value}, constsOf as = some vs → ∀ r, Exprs.Ev M x o r as (.ok vs)
  | [], _, h, _ => by cases h; exact .nil
  | a :: as, _, h, r => by
    simp only [constsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, rfl⟩ := h
    exact .cons (const_run h1 r) (consts_run h2 r)
end

end

/-! ## The theorem -/

theorem Each.self {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, Each R l l
  | [] => trivial
  | a :: l => ⟨h a, Each.self h l⟩

/-- What a call of a table function gives. -/
theorem tvf_run {n : String} {k : Sig} {c : Contract} {vs : Row} {rs : List Kept} {nout m : Nat} {q r : Rel} {ags : List ArgVal} {us' : List Table} {rows : Table} {os ts us : List Core.SqlType}
    (hw : Regular D w) (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c (givenOf vs) rs nout q m = some r)
    (h0 : c.form.handed us' = some rows)
    (hq : q.type? D.core os = some ts) (hm : ts.length = m) (hl : ∀ r ∈ rows, r.length = m) (ht : r.type? D.core os = some us)
    (ha : meaning.Given D ags = some (vs, c.callee.model, us')) :
    us.length = nout ∧ ∃ res, (meaning D w node).tvf n k rs ags res ∧ ∀ t, res = .ok t → ∀ r ∈ t, r.length = nout := by
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · rename_i p is hp his
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨hn, hr⟩ := hr
      obtain ⟨tr, ht, hu⟩ := select_type (hr ▸ ht)
      have hk : D.core.contract? c.callee = some c := by
        cases h : D.core.contract? c.callee with
        | none => simp [Rel.type?, hq, h] at ht
        | some c' => rw [hw.known.tvf he h]
      have hwd := hw.width c hk
      simp only [Rel.type?, hq, hk, hform] at ht
      split at ht
      · split at ht
        · cases ht
          refine ⟨by rw [(hu (by simp [hm])).2, placing_length, hn], ?_⟩
          let out := rows.map fun r => w.ext (.top node) c.callee ⟨givenOf vs, [Core.Den.argRow is r]⟩
          have hE : Each (fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨givenOf vs, [Core.Den.argRow is r]⟩) rows out :=
            Each.map_right.1 (Each.self (fun r => ⟨_, rfl, rfl⟩) rows)
          by_cases h2 : ∃ e, Except.error e ∈ out
          · obtain ⟨e, h2⟩ := h2
            exact ⟨.error .external, ⟨(.top node), c, vs, us', rows, rfl, he, ha, ⟨_, h0, .refl _⟩, by simp only [hform]; exact ⟨p, is, hp, his, out, hE, .inl ⟨e, h2, trivial⟩⟩⟩, nofun⟩
          · have h3 : ∀ l : List (Except Err Table), (¬ ∃ e, Except.error e ∈ l) → ∃ ts : List Table, l = ts.map .ok := by
              intro l h
              induction l with
              | nil => exact ⟨[], rfl⟩
              | cons a l ih =>
                obtain ⟨ts, rfl⟩ := ih fun ⟨e, he⟩ => h ⟨e, .tail _ he⟩
                cases a with
                | error e => exact absurd ⟨e, .head _⟩ h
                | ok t => exact ⟨t :: ts, rfl⟩
            obtain ⟨tts, h3⟩ := h3 out h2
            refine ⟨_, ⟨(.top node), c, vs, us', rows, rfl, he, ha, ⟨_, h0, .refl _⟩, by simp only [hform]; exact ⟨p, is, hp, his, out, hE, .inr ⟨tts, h3, rfl⟩⟩⟩, ?_⟩
            intro t e r hr
            cases e
            obtain ⟨l, hl', hr⟩ := List.mem_flatten.1 hr
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hl'
            rw [List.getElem?_zipWith] at hi
            split at hi
            · rename_i a t h4 h5
              cases hi
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
              have h6 : w.ext (.top node) c.callee ⟨givenOf vs, [Core.Den.argRow is a]⟩ = .ok t := by
                have : out[i]? = some (.ok t) := by rw [h3, List.getElem?_map, h5]; rfl
                simpa [out, List.getElem?_map, h4] using this
              have h7 := hwd _ _ _ h6 b hb
              simp only [hform, Core.Form.output, List.length_map] at h7
              cases p <;> simp [placed, hl a (List.mem_of_getElem? h4), h7, hn, Nat.add_comm]
            · cases hi
        · cases ht
      · cases ht
    · cases hr
  · split at hr
    · rename_i ti to hform
      split at hr
      · rename_i hn
        cases hr
        obtain ⟨-, e2, -⟩ := Core.Form.whole_spec hform
        have hk : D.core.contract? c.callee = some c := by
          cases h : D.core.contract? c.callee with
          | none => simp [Rel.type?, hq, h] at ht
          | some c' => rw [hw.known.tvf he h]
        have hwd := hw.width c hk
        simp only [Rel.type?, hq, hk, hform] at ht
        split at ht
        · split at ht
          · cases ht
            refine ⟨by simp [hn], (w.ext (.top node) c.callee ⟨givenOf vs, rows⟩).mapError fun _ => .external, ⟨(.top node), c, vs, us', rows, rfl, he, ha, ⟨_, h0, .refl _⟩, by
              split
              · rename_i e; rw [e] at hform; cases hform
              · exact ⟨by simp [hform], rfl⟩⟩, fun t h r hr => ?_⟩
            cases h1 : w.ext (.top node) c.callee ⟨givenOf vs, rows⟩ with
            | error e => rw [h1] at h; cases h
            | ok t' =>
              rw [h1] at h; cases h
              have := hwd _ _ _ h1 r hr
              simpa [e2, hn] using this
          · cases ht
        · cases ht
      · cases hr
    · cases hr

/-- The columns handed to a subquery exist. -/
theorem handed_run {O : Outer} {cur : Slots} {k : Nat} {ps : List (Col × Bool)} {y : List (Col × Nat) × List Hoist} {types : List Core.SqlType} {r o : Asn}
    (hr : Filled cur r) (hO : FilledOuter O o) (h : handed O cur (cur.length + k) ps = .ok y) : ∃ p, Params o r ps p ∧ FilledOuter ⟨y.1, types⟩ p := by
  obtain ⟨ρ, hρ⟩ := hr.reads
  obtain ⟨ρo, hO⟩ := hO
  obtain ⟨vs, _, h1⟩ := handed_ok h hO
  have h2 := h1 r ρ (List.replicate k none) hρ (by simp [hρ.1])
  obtain ⟨p, hp⟩ := h2.exists
  exact ⟨p, hp, _, h2.sees hp⟩

/-- The values of one column that every row has. -/
theorem column_run {c : Col} : ∀ {l : List Asn}, (∀ r ∈ l, ∃ v, r c.id = some v) → ∃ vs : List Value, l.mapM (Asn.vals · [c.id]) = some (vs.map fun v => [v])
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨vs, h1⟩ := column_run fun r hr => h r (.tail _ hr)
    obtain ⟨v, h2⟩ := h a (.head _)
    exact ⟨v :: vs, by simp only [List.mapM_cons, h1]; simp [Asn.vals, h2]⟩

theorem Filled.shown {cols : List Col} {cur : Slots} {r : Asn} (h : Filled cur r) : Filled (shown cols cur) (Asn.only (cols.map (·.id)) r) := fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  obtain ⟨h1, h2⟩ := shown_get hi
  rw [Asn.only, ite_eq_left (List.mem_map.2 ⟨c, h2, rfl⟩)]
  exact h c (List.mem_of_getElem? h1)

theorem ones_run {cs : List Col} (hl : cs.length = 1) : ∀ {l : List Asn}, (∀ r ∈ l, Filled (slots cs) r) →
    ∃ vs : List Value, l.mapM (Asn.vals · (cs.map (·.id))) = some (vs.map fun v => [v])
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨vs, h1⟩ := ones_run hl fun r hr => h r (.tail _ hr)
    obtain ⟨v, h2, h3⟩ := filled_vals (h a (.head _))
    match v, h3 with
    | [v], _ => exact ⟨v :: vs, by simp [List.mapM_cons, h1, h2]⟩
    | [], h3 => simp [hl] at h3
    | _ :: _ :: _, h3 => simp [hl] at h3

/-- A table, or the working table of a recursion. -/
theorem table_run {x : Ctx} {o : Asn} {hd : Head} {n a : String} {is ps : List Nat} {lay : Layout} {M : Meaning} (hx : TablesRun D x.tables) (h1 : D.tables n = some lay)
    (hl : hd.cols.length = (hd.at is).length) (hp : Each (fun i p => lay.pos[i]? = some (some p)) (hd.at is) ps) : SRun M x o (.table hd n a is) := by
  obtain ⟨res, h5, h6⟩ := hx n lay h1
  cases res with
  | error e => exact .err (.tableErr h5)
  | ok t =>
    obtain ⟨rows, h7, h8⟩ := mapM_total (f := fun r : Stored => (hd.at is).mapM r) (l := t) fun r hr => by
      obtain ⟨vs, h7, _⟩ := mapM_total (f := r) (l := hd.at is) fun i hi => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
        obtain ⟨p, _, h7⟩ := Each.get hp hj
        exact h6 t rfl r hr i p h7
      exact ⟨vs, h7⟩
    refine ⟨_, .table h5 h7 (.refl _), ?_⟩
    rintro _ ⟨⟩ r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    obtain ⟨r', _, e⟩ := h8 v hv
    exact filled_of (hl.trans (Each.length (mapM_some.1 e)))

mutual

theorem Expr.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (a : Expr) {e : Core.Expr} {hs : List Hoist}, a.conv D W O cur = .ok (e, hs) → ERun (meaning D w node) x o cur a
  | .lit t l _ _, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨s, _, h⟩ := h
    split at h
    · exact ⟨_, .lit (by assumption)⟩
    · simp at h
  | .col c k, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    obtain ⟨_, hO⟩ := hO
    obtain ⟨_, hr⟩ := hr.reads
    have := col_val (w := w) h1 hO hr
    cases k with
    | false => exact ⟨_, .col this⟩
    | true => exact ⟨_, .outer this⟩
  | .call f t as, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨es, hs⟩, h1, s, h2, h⟩ := h
    obtain ⟨L, hl⟩ := Exprs.run hw hx hO as h1
    split at h
    · simp only [refuse_else, bind_ok, orRefuse_ok] at h
      obtain ⟨h3, e, h4, h⟩ := h
      rw [lazy_parts h3] at L hl
      exact lazy_run (by assumption) h4 hl fun a ha => L a ha r hr
    · rename_i hn
      obtain ⟨res, h5, h6⟩ := exprs_run fun a ha => L a ha r hr
      cases res with
      | error e => exact ⟨_, .callErr hn h5⟩
      | ok vs =>
        split at h
        · rename_i c hc
          exact ⟨_, .call hn h5 (by simp only [meaning, hc]; exact ⟨(.top node), rfl, rfl⟩)⟩
        · rename_i hc
          split at h
          · rename_i g hg
            exact ⟨_, .call hn h5 (by simp only [meaning, hc, hg]; exact ⟨_, g.value_allowed none, rfl⟩)⟩
          rename_i hg
          simp only [bind_ok, orRefuse_ok, Option.bind_eq_some_iff] at h
          obtain ⟨e, ⟨op, h3, _⟩, _⟩ := h
          exact ⟨_, .call hn h5 (by simp only [meaning, hc, hg]; exact ⟨op, by rw [h6 vs rfl, ← hl, sqlType_ok h2]; exact h3, rfl⟩)⟩
  | .cast t a s, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    obtain ⟨res, h2⟩ := Expr.run hw hx hO a h1 r hr
    cases res with
    | error e => exact ⟨_, .castErr h2⟩
    | ok v =>
      split at h
      · rename_i h3; exact ⟨_, .cast h2 (by simp only [meaning, h3, ↓reduceIte]; rfl)⟩
      · rename_i h3
        split at h
        · rename_i h4; exact ⟨_, .cast h2 (by simp only [meaning, h3, ↓reduceIte]; exact ⟨_, h4, rfl⟩)⟩
        · simp at h
  | .makeStruct t as, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok, bad_else] at h
    obtain ⟨⟨es, hs⟩, h1, h2, _⟩ := h
    obtain ⟨L, hl⟩ := Exprs.run hw hx hO as h1
    rw [valueArgs_all (by simpa [hl] using h2)] at L
    obtain ⟨res, h5, h6⟩ := exprs_run fun a ha => L a ha r hr
    cases res with
    | error e => exact ⟨_, .makeErr h5⟩
    | ok vs => exact ⟨_, .makeStruct h5⟩
  | .getField t a i, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    obtain ⟨res, h2⟩ := Expr.run hw hx hO a h1 r hr
    match res, h2 with
    | .error _, h2 => exact ⟨_, .getErr h2⟩
    | .ok none, h2 => exact ⟨_, .getNull h2⟩
    | .ok (some d), h2 =>
      by_cases h3 : ∀ xs, d = .struct xs → xs[i]? = none
      · exact ⟨_, .getBad h2 h3⟩
      · simp only [Classical.not_forall] at h3
        obtain ⟨xs, rfl, h3⟩ := h3
        obtain ⟨v, h3⟩ := Option.ne_none_iff_exists'.1 h3
        exact ⟨_, .getField h2 h3⟩
  | .withExpr t vs a b, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, -, h⟩ := h
    obtain ⟨res, h1⟩ := Expr.run hw hx hO b h r hr
    exact ⟨res, .withExpr h1⟩
  | .subquery t kind ps (some a) s, _, _, h => fun r hr => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨h1, ⟨e, hs⟩, h2, ⟨cols, outs⟩, h4, types, _, ty, _, more, _, P, h5, h6, h⟩ := h
    have hc : Compares kind := Decidable.not_not.1 h1
    obtain ⟨p, hp, ho⟩ := handed_run (k := hs.length + 1) (types := types ++ ty :: more) hr hO h4
    obtain ⟨res, h7, h8⟩ := Scan.run hw hx ho s h5
    match res, h7, h8, Expr.run hw hx hO a h2 r hr with
    | .error e, h7, _, _ => exact ⟨_, .subErr hp h7⟩
    | .ok l, h7, _, ⟨.error e, h9⟩ => exact ⟨_, .inErr hc h9⟩
    | .ok l, h7, h8, ⟨.ok v, h9⟩ =>
      obtain ⟨vs, h10⟩ := ones_run (by rw [← conv_cols h5]; simpa using h6) (h8 _ rfl)
      exact ⟨_, .in hc h9 hp h7 h10⟩
  | .subquery t kind ps none s, _, _, h => fun r hr => by
    rcases subquery_ok h with ⟨rfl, -, ⟨cols, outs⟩, h1, types, ty, P, h4, h5, -⟩ | ⟨rfl, ⟨cols, outs⟩, h1, types, ty, P, c, j, h4, h5, h5', -⟩ | ⟨k, hk, ⟨cols, outs⟩, h1, types, P, h4, h5, -⟩
    · obtain ⟨p, hp, ho⟩ := handed_run (k := 0) (types := types) hr hO h1
      obtain ⟨res, h6, h7⟩ := Scan.run hw hx ho s h4
      cases res with
      | error e => exact ⟨_, .subErr hp h6⟩
      | ok l =>
        obtain ⟨vs, h10⟩ := ones_run (by rw [← conv_cols h4]; exact h5) (h7 _ rfl)
        exact ⟨_, .array hp h6 h10⟩
    · obtain ⟨p, hp, ho⟩ := handed_run (k := 0) (types := types) hr hO h1
      obtain ⟨res, h6, h7⟩ := Scan.sorted_run hw hx ho s h4
      cases res with
      | error e => exact ⟨_, .subErr hp h6⟩
      | ok l =>
        obtain ⟨vs, h10⟩ := column_run (c := c) fun r hr => (h7 _ rfl r hr).place h5'
        exact ⟨_, .array hp h6 (by rw [Head.ids, h5]; exact h10)⟩
    · obtain ⟨p, hp, ho⟩ := handed_run (k := 0) (types := types) hr hO h1
      obtain ⟨res, h6, h7⟩ := Scan.run hw hx ho s h4
      cases res with
      | error e => exact ⟨_, .subErr hp h6⟩
      | ok l =>
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · match l, h6, h7 with
          | [], h6, _ => exact ⟨_, .scalarNone hp h6⟩
          | [a], h6, h7 =>
            obtain ⟨vs, h8, h9⟩ := filled_vals (h7 _ rfl a (.head _))
            have hl : s.head.cols.length = 1 := by rw [← conv_cols h4]; simpa using h5
            match vs, h9 with
            | [v], _ => exact ⟨_, .scalarOne hp h6 h8⟩
            | [], h9 => simp [hl] at h9
            | _ :: _ :: _, h9 => simp [hl] at h9
          | a :: b :: l, h6, _ => exact ⟨_, .scalarMany hp h6⟩
        · exact ⟨_, .exists hp h6⟩

theorem Exprs.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) →
      (∀ a ∈ valueArgs as, ERun (meaning D w node) x o cur a) ∧ es.length = (valueArgs as).length
  | [], _, _, h => by cases h; exact ⟨nofun, rfl⟩
  | a :: as, _, _, h => by
    rw [valueArgs_cons]
    simp only [Exprs.conv] at h
    split at h
    · rename_i hp; rw [ite_eq_left hp]; exact Exprs.run hw hx hO as h
    · rename_i hp; rw [ite_eq_right hp]
      simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      obtain ⟨L, hl⟩ := Exprs.run hw hx hO as h2
      have E := Expr.run hw hx hO a h1
      refine ⟨fun b hb => ?_, congrArg (· + 1) hl⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact E
      · exact (L b hb).nones

theorem Computed.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (cs : List (Col × Expr)) {es : List Core.Expr} {hs : List Hoist}, Computed.conv D W O cur cs = .ok (es, hs) →
      ∀ a ∈ cs.map (·.2), ERun (meaning D w node) x o cur a
  | [], _, _, _ => nofun
  | (_, a) :: as, _, _, h => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
    have E := Expr.run hw hx hO a h1
    have L := Computed.run hw hx hO as h2
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact E
    · exact (L b hb).nones

theorem Aggs.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (as : List (Col × Agg)) {gs : List Core.AggCall} {hs : List Hoist}, Aggs.conv D W O cur as = .ok (gs, hs) →
      ∀ a ∈ as, ∀ rows : List Asn, (∀ r ∈ rows, Filled cur r) → ∃ res, Agg.Ev (meaning D w node) x o a.2 rows res
  | [], _, _, _ => nofun
  | (c, .mk f t as d n hv is l) :: rest, _, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, h1, ⟨es, hs⟩, h4, h5, g, h6, ⟨gs, hs'⟩, h7, h⟩ := h
    obtain ⟨L, hl⟩ := Exprs.run hw hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    intro a ha rows hr
    rcases List.mem_cons.1 ha with rfl | ha
    · exact agg_run h1 h6 fun r hr' b hb => L b hb r (hr r hr')
    · exact Aggs.run hw hx hO rest h7 a ha rows fun r hr' => (hr r hr').nones

theorem Wins.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (fs : List (Col × Win)) {ess : List (List Core.Expr)} {hs : List Hoist}, Wins.conv D W O cur fs = .ok (ess, hs) →
      ∀ a ∈ fs.flatMap fun f => f.2.args, ERun (meaning D w node) x o cur a
  | [], _, _, _ => nofun
  | (c, .mk f t as d n fr) :: rest, _, _, h => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨⟨es, hs⟩, h4, h5, ⟨ess, hs'⟩, h7, h⟩ := h
    obtain ⟨L, hl⟩ := Exprs.run hw hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    intro a ha
    rw [List.flatMap_cons] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact L a ha
    · exact (Wins.run hw hx hO rest h7 a ha).nones

theorem Groups.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (gs : List WinGroup) {ess : List (List Core.Expr)} {hs : List Hoist}, Groups.conv D W O cur gs = .ok (ess, hs) →
      ∀ a ∈ (gs.flatMap WinGroup.flat).flatMap WinSpec.args, ERun (meaning D w node) x o cur a
  | [], _, _, _ => nofun
  | .mk p is fs :: rest, _, _, h => by
    simp only [Groups.conv, bind_ok] at h
    obtain ⟨⟨ess, hs⟩, h1, ⟨ess', hs'⟩, h2, h⟩ := h
    intro a ha
    rw [List.flatMap_cons, List.flatMap_append, winGroups_args] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact Wins.run hw hx hO fs h1 a ha
    · exact (Groups.run hw hx hO rest h2 a ha).nones

theorem On.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} :
    ∀ (on : Option Expr) {e : Core.Expr} {hs : List Hoist}, On.conv D W O cur on = .ok (e, hs) → ∀ p, on = some p → ERun (meaning D w node) x o cur p
  | none, _, _, _ => nofun
  | some p, _, _, h => by rintro _ ⟨⟩; exact Expr.run hw hx hO p h

theorem Cond.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) {cur : Slots} {outer : Bool} :
    ∀ (on : Option Expr) {p : Option Core.Expr}, Cond.conv D W O cur outer on = .ok p → ∀ p, on = some p → ERun (meaning D w node) x o cur p
  | none, _, _ => nofun
  | some p, _, h => by
    simp only [Cond.conv, bind_ok, refuse_else] at h
    obtain ⟨_, ⟨e, hs⟩, h1, _⟩ := h
    rintro _ ⟨⟩; exact Expr.run hw hx hO p h1

theorem Input.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) :
    ∀ (i : Option Scan) {q : Plan}, Input.conv D W O i = .ok q → (∃ e i', i = some i' ∧ Scan.Ev (meaning D w node) x o i' (.error e)) ∨
      ∃ l, InputOf.Ev (meaning D w node) x o i (.ok l) ∧ ∀ r ∈ l, Filled (slots q.cols) r
  | none, _, h => by cases h; exact .inr ⟨_, .none, fun r _ => by simp [Filled, slots]⟩
  | some i, _, h => by
    obtain ⟨res, h6, h7⟩ := Scan.run hw hx hO i h
    cases res with
    | error e => exact .inl ⟨e, i, rfl, h6⟩
    | ok l => rw [conv_cols h]; exact .inr ⟨l, .some h6, h7 l rfl⟩

theorem Entries.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) (o : Asn) :
    ∀ (es : List (String × Scan)) {W' : Withs}, Entries.conv D W es = .ok W' → CtxRun D w node W' (x.addAll o es)
  | [], _, h => by cases h; exact hx
  | (n, s) :: es, _, h => by
    simp only [Entries.conv, bind_ok] at h
    obtain ⟨p, h1, h⟩ := h
    exact Entries.run hw (x := x.add n s o) ⟨hx.1, show Each _ ((n, p) :: _) ((n, s, o, x) :: x.withs) from
      ⟨⟨rfl, conv_cols h1, Scan.run hw hx ⟨[], Sees.empty _ _⟩ s h1⟩, hx.2⟩⟩ o es h

theorem Inputs.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) :
    ∀ (is : List (Scan × List Col)) {qs : List Rel}, Inputs.conv D W O is = .ok qs →
      ∃ res, Inputs.Ev (meaning D w node) x o is res ∧ ∀ vs, res = .ok vs → ∀ v ∈ vs, ∃ i ∈ is, v.length = (kept i.2).length
  | [], _, _ => ⟨_, .nil, by rintro _ ⟨⟩ _ ⟨⟩⟩
  | (s, cs) :: is, _, h => by
    simp only [Inputs.conv, bind_ok, both_ok, pure_ok] at h
    obtain ⟨⟨r, qs⟩, ⟨⟨q, h1, ps, h2, h3⟩, h4⟩, h⟩ := h
    obtain ⟨res, h5, h6⟩ := Scan.run hw hx hO s h1
    cases res with
    | error e => exact ⟨_, .err (.head _) h5, nofun⟩
    | ok l =>
      obtain ⟨res, h7, h8⟩ := Inputs.run hw hx hO is h4
      cases res with
      | error e => cases h7 with | err hm h7 => exact ⟨_, .err (.tail _ hm) h7, nofun⟩
      | ok l' =>
        rw [conv_cols h1] at h2
        obtain ⟨vs, h9, h10⟩ := rows_vals (ids := (kept cs).map (·.id)) (l := l) fun r hr => by
          obtain ⟨v, h9, h10⟩ := place_filled h2 (h6 l rfl r hr); exact ⟨v, h9, by simpa using h10⟩
        refine ⟨_, .cons h5 h9 h7, ?_⟩
        rintro _ ⟨⟩ v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact ⟨_, .head _, by simpa using h10 v hv⟩
        · obtain ⟨i, hi, e⟩ := h8 l' rfl v hv; exact ⟨i, .tail _ hi, e⟩

theorem TvfArgs.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) :
    ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : List (Rel × Nat)}, TvfArgs.conv D W O as = .ok (vs, m, q) →
      ∃ res, TvfArgs.Ev (meaning D w node) x o as res ∧ ∀ ags, res = .ok ags → ∃ us, meaning.Given D ags = some (vs, m, us) ∧
        Each (fun (r : Rel × Nat) (t : Table) => True ∧ ∀ ρ ∈ t, ρ.length = r.2) q us
  | [], _, _, _, h => by cases h; exact ⟨_, .nil, by rintro _ ⟨⟩; exact ⟨[], rfl, trivial⟩⟩
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h
    obtain ⟨res, h3, h4⟩ := TvfArgs.run hw hx hO as h2
    cases res with
    | error e =>
      cases h3 with
      | scalarErr hm h3 => exact ⟨_, .scalarErr (.tail _ hm) h3, nofun⟩
      | relationErr hm h3 => exact ⟨_, .relationErr (.tail _ hm) h3, nofun⟩
    | ok ags =>
      refine ⟨_, .scalar (const_run h1 _) h3, ?_⟩
      rintro _ ⟨⟩
      obtain ⟨rows, h5, h6⟩ := h4 ags rfl
      exact ⟨rows, by simp [meaning.Given, h5], h6⟩
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h
    obtain rfl : m = none := by simpa using h3
    obtain ⟨res, h3, h5⟩ := TvfArgs.run hw hx hO as h2
    cases res with
    | error e =>
      cases h3 with
      | scalarErr hm h3 => exact ⟨_, .scalarErr (.tail _ hm) h3, nofun⟩
      | relationErr hm h3 => exact ⟨_, .relationErr (.tail _ hm) h3, nofun⟩
    | ok ags =>
      refine ⟨_, .model h3, ?_⟩
      rintro _ ⟨⟩
      obtain ⟨rows, h6, h7⟩ := h5 ags rfl
      exact ⟨rows, by simp [meaning.Given, h6, h4], h7⟩
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h⟩ := h
    cases h
    obtain ⟨res, h5, h6⟩ := Scan.run hw hx hO s h1
    cases res with
    | error e => exact ⟨_, .relationErr (.head _) h5, nofun⟩
    | ok l =>
      obtain ⟨res, h7, h8⟩ := TvfArgs.run hw hx hO as h3
      cases res with
      | error e =>
        cases h7 with
        | scalarErr hm h3 => exact ⟨_, .scalarErr (.tail _ hm) h3, nofun⟩
        | relationErr hm h3 => exact ⟨_, .relationErr (.tail _ hm) h3, nofun⟩
      | ok ags =>
        have hps := Each.length (mapM_ok h2)
        rw [conv_cols h1] at h2
        obtain ⟨rows, h9, h10⟩ := rows_vals (ids := cs.map (·.id)) (l := l) fun r hr => by
          obtain ⟨v, h9, h10⟩ := place_filled h2 (h6 l rfl r hr); exact ⟨v, h9, by simpa using h10⟩
        refine ⟨_, .relation h5 h9 (.refl _) h7, ?_⟩
        rintro _ ⟨⟩
        obtain ⟨us, h11, h12⟩ := h8 ags rfl
        refine ⟨rows :: us, by simp [meaning.Given, h11], ⟨trivial, fun r hr => ?_⟩, h12⟩
        rw [h10 r hr, ← hps]; simp

/-- **Every converted scan has an outcome**, a result or an error, and its rows have every column the scan passes on.

題名: 変換が受け付けた走査には、必ず結果かエラーがある

意味: 変換が受け付けたどの走査にも、解析木の意味で許される結果かエラーが少なくとも 1 つあり、結果のどの行にも、走査が渡す列の
値がすべてある。だから「木の意味で許されるどの結果も、計画の結果である」という定理は、受け付けた問い合わせについて空虚に
ならない。 -/
theorem Scan.run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) :
    ∀ (s : Scan) {P : Plan}, s.conv D W O = .ok P → SRun (meaning D w node) x o s
  | .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    split at h
    · rename_i e
      refine ⟨_, .singleRow, ?_⟩
      rintro _ ⟨⟩ r _
      simp [Filled, Scan.head, e, slots]
    · simp at h
  | .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨lay, h1, _, h2, h3, _, ps, h4, h⟩ := h
    have hl : hd.cols.length = (hd.at is).length := by simpa using h2
    have hp := table_places (Nat.le_of_eq hl.symm) (mapM_ok h4)
    exact table_run hx.1 h1 hl hp
  | .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, P0, h3, h⟩ := h
    rw [conv_cols h1] at h2 h3
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h4 h5 => ?_
    obtain ⟨res, h6, h7⟩ := keep_run fun r hr => Expr.run hw hx hO p h2 r (h5 r hr)
    cases res with
    | error e => exact .err (.filterErr h4 h6)
    | ok k => exact .of (fun l' => .filter h4 h6) fun r hr => pick_filled h3 (h5 r (h7 k rfl r hr)).nones
  | .project hd [] i, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, P0, h3, h⟩ := h
    rw [conv_cols h1] at h3
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h4 h5 => ?_
    obtain ⟨res, h6, h7⟩ := computed_run (M := meaning D w node) (x := x) (o := o) (cs := []) (l := l) fun _ _ => nofun
    cases res with
    | error e => exact .err (.projectErr h4 h6)
    | ok k =>
      refine .of (fun l' => .project h4 h6) fun r' hr => ?_
      obtain ⟨r, hrl, vs, _, rfl⟩ := h7 k rfl r' hr
      exact fun c hc => with_left (pick_filled h3 (h5 r hrl) c hc)
  | .project hd (c :: cs) i, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨q, h1, ⟨es, hs⟩, h2, h4, h5, out, h6, h⟩ := h
    rw [conv_cols h1] at h2 h6
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h7 h8 => ?_
    obtain ⟨res, h9, h10⟩ := computed_run fun r hr a ha => Computed.run hw hx hO (c :: cs) h2 a ha r (h8 r hr)
    cases res with
    | error e => exact .err (.projectErr h7 h9)
    | ok k =>
      refine .of (fun l' => .project h7 h9) fun r' hr => ?_
      obtain ⟨r, hrl, vs, hl, rfl⟩ := h10 k rfl r' hr
      intro d hd'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
      obtain ⟨e, _, he⟩ := Each.get (mapM_ok h6) hj
      unfold outExpr at he
      split at he
      · rename_i i' hi
        split at he
        · split at he
          · rename_i hc
            refine with_right (of_filled (List.mem_map.2 ?_) (by simp [hl]))
            obtain ⟨a, ha, e⟩ := List.mem_map.1 (List.mem_of_getElem? hc)
            exact ⟨a, ha, by rw [e]⟩
          · simp at he
        · simp at he
      · simp only [bind_ok] at he
        obtain ⟨i', hi, _⟩ := he
        exact with_left ((h8 r hrl).place hi)
  | .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, both_ok, bad_else] at h
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, j, h3, h4, ⟨c, hs⟩, h5, hj⟩ := h
    have pass : ∀ r' : Asn, Filled (slots (j.2.1.cols ++ j.2.2.cols)) r' → ∀ c ∈ hd.cols, ∃ v, r' c.id = some v := fun r' hr => by
      rcases joinPlan_ok hj with ⟨_, _, h6, _⟩ | ⟨_, _, _, _, _, h6, h7, h8, _⟩
      · exact pick_filled h6 hr
      · rw [checked_pick h6 h7] at h8; exact pick_filled h8 hr.nones
    have hk : k ∈ ["INNER", "LEFT", "RIGHT", "FULL"] := by
      rcases joinOf_ok h3 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ <;> simp [h]
    -- the columns of both sides, in whatever order the plan has them
    have hj : ∀ r' : Asn, (∀ c ∈ l.head.cols, ∃ v, r' c.id = some v) → (∀ c ∈ r.head.cols, ∃ v, r' c.id = some v) →
        Filled (slots (j.2.1.cols ++ j.2.2.cols)) r' := fun r' ha hb => filled_slots.2 fun c hc => by
      have e1 := conv_cols h1
      have e2 := conv_cols h2
      rcases joinOf_ok h3 with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> rcases List.mem_append.1 hc with hc | hc <;>
        first | exact ha c (e1 ▸ hc) | exact hb c (e2 ▸ hc)
    have hnull : ∀ (h : Head), ∀ c ∈ h.cols, ∃ v, nullRow h c.id = some v := fun h c hc =>
      of_filled (List.mem_map.2 ⟨c, hc, rfl⟩) (by simp [Head.ids])
    refine .over (.head _) (Scan.run hw hx hO l h1) fun ls hl hl' => .over (.tail _ (.head _)) (Scan.run hw hx hO r h2) fun rs hr hr' => ?_
    obtain ⟨res, h7, h8⟩ := pairs_run (M := meaning D w node) (x := x) (o := o) (on := on) (k := decide (k = "LEFT" ∨ k = "FULL")) (n := nullRow r.head) (rs := rs) (ls := ls)
      fun e he a ha b hb => On.run hw hx hO on h5 e he _
        (hj _ (fun c hc => with_left (filled_slots.1 (hl' a ha) c hc)) (fun c hc => with_right (filled_slots.1 (hr' b hb) c hc)))
    cases res with
    | error e => exact .err (.joinErr hl hr h7)
    | ok lh =>
      refine .of (fun l' => .join (hits := lh.2) hk hl hr h7) fun r' hr2 => pass r' ?_
      rcases List.mem_append.1 hr2 with hr2 | hr2
      · obtain ⟨a, ha, ⟨b, hb, rfl⟩ | rfl⟩ := h8 lh.1 lh.2 rfl r' hr2
        · exact hj _ (fun c hc => with_left (filled_slots.1 (hl' a ha) c hc)) (fun c hc => with_right (filled_slots.1 (hr' b hb) c hc))
        · exact hj _ (fun c hc => with_left (filled_slots.1 (hl' a ha) c hc)) (fun c hc => with_right (hnull _ c hc))
      · split at hr2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr2
          have hb : b.1 ∈ rs := (List.mem_zipIdx' (List.mem_filter.1 hb).1).2 ▸ List.getElem_mem _
          exact hj _ (fun c hc => with_left (hnull _ c hc)) (fun c hc => with_right (filled_slots.1 (hr' b.1 hb) c hc))
        · cases hr2
  | .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨ks, hs⟩, h2, ⟨gs, hs'⟩, h3, h4, P0, h5, h⟩ := h
    rw [conv_cols h1] at h2 h3
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h6 h7 => ?_
    obtain ⟨res, h8, h9⟩ := argRows_run fun r hr a ha => Computed.run hw hx hO keys h2 a ha r (h7 r hr)
    cases res with
    | error e => exact .err (.keyErr h6 h8)
    | ok kv =>
      obtain ⟨hl, h9⟩ := h9 kv rfl
      have hks : ∃ ks : List (List Value), (if keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv) ∧ ∀ k ∈ ks, k.length = keys.length := by
        by_cases hk : keys = []
        · exact ⟨[[]], by rw [ite_eq_left hk], fun k hk' => by simp [List.mem_singleton.1 hk', hk]⟩
        · exact ⟨kv.eraseDups, by rw [ite_eq_right hk]; exact ⟨Core.nodup_eraseDups _ _ (Nat.le_refl _), fun _ => List.mem_eraseDups⟩,
            fun k hk' => by simpa using h9 k (List.mem_eraseDups.1 hk')⟩
      obtain ⟨ks, hks, hkl⟩ := hks
      obtain ⟨res, h10, h11⟩ := groups_run (M := meaning D w node) (x := x) (o := o) (cs := keys.map (·.1.id)) (as := as) (keyed := l.zip kv)
        (fun rows hr a ha => Aggs.run hw hx hO as h3 a ha rows fun r hr' => (h7 r (by
          rw [List.map_fst_zip (Nat.le_of_eq hl.symm)] at hr; exact hr r hr')).nones) ks
      cases res with
      | error e => exact .err (.aggErr h6 h8 hks h10)
      | ok g =>
        refine .of (fun l' => .aggregate h6 h8 hks h10) fun r hr => pick_filled h5 (filled_slots.2 fun c hc => ?_)
        obtain ⟨k, hk, vs, h12, rfl⟩ := h11 g rfl r hr
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
          exact with_left (of_filled (List.mem_map.2 ⟨a, ha, rfl⟩) (by simp [hkl k hk]))
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
          exact with_right (of_filled (List.mem_map.2 ⟨a, ha, rfl⟩) (by simp [h12]))
  | .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨ass, hs⟩, h2, ⟨cur, r⟩, h3, P0, h4, h⟩ := h
    rw [conv_cols h1] at h2 h3
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h5 h6 => ?_
    obtain ⟨res, h7, h8⟩ := wins_run (D := D) (w := w) (node := node) (x := x) hO h3 (fun r hr => (h6 r hr).nones) fun f hf a ha r hr =>
      Groups.run hw hx hO gs h2 a (List.mem_flatMap.2 ⟨f, hf, ha⟩) r fun c hc => hr c (List.mem_append_left _ hc)
    cases res with
    | error e => exact .err (.analyticErr h5 h7)
    | ok k => exact .of (fun l' => .analytic h5 h7) fun r hr => pick_filled h4 (h8 k rfl r hr)
  | .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨h1, _, _, h2, qs, h3, q, h4, h⟩ := h
    have hl : ∀ i ∈ is, (kept i.2).length = hd.cols.length := fun i hi => by
      have := h2; simp only [List.any_eq_true, not_exists, not_and] at this
      simpa using this i hi
    obtain ⟨res, h5, h6⟩ := Inputs.run hw hx hO is h3
    cases res with
    | error e => exact .err (.unionErr h5)
    | ok vs =>
      have hf : ∀ v ∈ vs, Filled (slots hd.cols) (Asn.of hd.ids v) := fun v hv => by
        obtain ⟨i, hi, e⟩ := h6 vs rfl v hv; exact filled_of ((hl i hi).symm.trans e.symm)
      split at h
      · rename_i hk; subst hk
        refine ⟨_, .unionAll h5 (.refl _), ?_⟩
        rintro _ ⟨⟩ r hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr; exact hf v hv
      · split at h
        · rename_i hk; subst hk
          refine ⟨_, .unionDistinct (ds := vs.eraseDups) h5 (Core.nodup_eraseDups _ _ (Nat.le_refl _)) (fun _ => List.mem_eraseDups), ?_⟩
          rintro _ ⟨⟩ r hr
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr; exact hf v (List.mem_eraseDups.1 hv)
        · simp at h
  | .array hd i [a] [c] off on out, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, h3, p, h4, P0, h5, h⟩ := h
    rcases Input.run hw hx hO i h1 with ⟨e, i', rfl, h6⟩ | ⟨l, h6, h7⟩
    · exact .err (.input (.head _) h6)
    · obtain ⟨res, h8, h9⟩ := unnest_run (M := meaning D w node) (x := x) (o := o) (a := a) (cs := c.id :: (off.map (·.id)).toList) (on := on) (out := out) (l := l)
        (fun r hr => Expr.run hw hx hO a h2 r (h7 r hr))
        (fun p e r hr v i => Cond.run hw hx hO on h4 p e _ (filled_append (h7 r hr).nones elem_filled))
      cases res with
      | error e => exact .err (.arrayErr h6 h8)
      | ok k =>
        refine .of (fun l' => .array h6 h8) fun r' hr => ?_
        obtain ⟨r, hrl, v, j, rfl⟩ := h9 k rfl r' hr
        exact pick_filled h5 (filled_append (h7 r hrl).nones elem_filled)
  | .array hd i [] _ off on out, _, h | .array hd i (_ :: _ :: _) _ off on out, _, h | .array hd i [_] [] off on out, _, h
  | .array hd i [_] (_ :: _ :: _) off on out, _, h => by simp [Scan.conv, bind_ok] at h
  | .pivot .., _, h | .unpivot .., _, h | .sample .., _, h => by simp [Scan.conv] at h
  | .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨res, h3, h4⟩ := Scan.run hw hx hO b h2
      refine ⟨res, ?_, fun l e r hr => ?_⟩
      · cases res with
        | error => exact .groupingErr h3
        | ok => exact .grouping h3 (by split <;> first | rfl | exact .refl _)
      · have := h4 l e r hr
        rwa [← conv_cols h2, hc] at this
    · simp at h
  | .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨res, h3, h4⟩ := Scan.run hw hx hO b h2
      refine ⟨res, ?_, fun l e r hr => ?_⟩
      · cases res with
        | error => exact .keyedErr h3
        | ok => exact .keyed h3 (by split <;> first | rfl | exact .refl _)
      · have := h4 l e r hr
        rwa [← conv_cols h2, hc] at this
    · simp at h
  | .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨W', h1, p, h2, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨res, h3, h4⟩ := Scan.run hw (Entries.run hw hx o es h1) hO q h2
      refine ⟨res, ?_, fun l e r hr => ?_⟩
      · cases res with
        | error => exact .withsErr h3
        | ok => exact .withs h3 (by split <;> first | rfl | exact .refl _)
      · have := h4 l e r hr
        rwa [← conv_cols h2, hc] at this
    · simp at h
  | .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨p, h1, h2, h3, h⟩ := h
    obtain ⟨c, hc⟩ : ∃ c, x.withs.lookup n = some c := by
      have := hx.2
      generalize x.withs = ws at this
      clear h h3 hx
      induction W generalizing ws with
      | nil => cases h1
      | cons e W ih =>
        match ws, this with
        | c :: ws, hE =>
          obtain ⟨⟨h4, _⟩, hE⟩ := hE
          obtain ⟨m, p'⟩ := e; obtain ⟨m', c⟩ := c
          simp only at h4; subst h4
          simp only [List.lookup_cons] at h1 ⊢
          split at h1
          · exact ⟨_, rfl⟩
          · exact ih h1 ws hE
    obtain ⟨h4, res, h5, h6⟩ := lookup_each (R := fun (e : Plan) (c : Scan × Asn × Ctx) => e.cols = c.1.head.cols ∧ SRun (meaning D w node) c.2.2 c.2.1 c.1) hx.2 h1 hc
    cases res with
    | error e => exact .err (.withErr hc h5)
    | ok l =>
      obtain ⟨vs, h7, h8⟩ := rows_vals (ids := c.1.head.ids) (l := l) fun r hr => filled_vals (h6 l rfl r hr)
      refine ⟨_, .withRef hc h5 h7 (.refl _), ?_⟩
      rintro _ ⟨⟩ r hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      have h3 : hd.cols.length = p.cols.length := by simpa using h3
      exact filled_of (h3.trans (by rw [h4, h8 v hv]; simp [Head.ids]))
  | .recursive hd b st, _, h => by
    obtain ⟨_, _, _, h3, ts, ps, p, qs, q, h4, h5, h6, h7, h8, _⟩ := recursive_ok h
    obtain ⟨res, h9, h10⟩ := Inputs.run hw hx hO b h5
    cases res with
    | error e => exact .err (.recursiveBaseErr h9)
    | ok vs =>
      have hv : ∀ v ∈ vs, v.length = ts.length := fun v hv => by
        obtain ⟨i, hi, e⟩ := h10 vs rfl v hv; rw [e, h3 i (List.mem_append_left _ hi), h4]
      obtain ⟨res, h11, h12⟩ := rounds_run (x := x) (o := o) (st := st) (M := meaning D w node) (n := ts.length) (fun new hl => by
        obtain ⟨res, h11, h12⟩ := Inputs.run (D := D.bind ts) (hw.bind ts) (hx.bind hl) hO st h7
        exact ⟨res, meaning_bind (D := D) (ts := ts) ▸ h11, fun us e v hv => by obtain ⟨i, hi, e⟩ := h12 us e v hv; rw [e, h3 i (List.mem_append_right _ hi), h4]⟩) Core.iterationLimit hv hv
      cases res with
      | error e => exact .err (.recursiveErr h9 h11)
      | ok r =>
        refine ⟨_, .recursive h9 h11 (.refl _), ?_⟩
        rintro _ ⟨⟩ r' hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
        exact filled_of (h4.symm.trans (h12 r rfl v hv).symm)
  | .recursiveRef hd, _, h => by
    obtain ⟨_, _, h1, _, h3, _, h4, _⟩ := recursiveRef_ok h
    obtain ⟨res, h5, h6⟩ := table_run (a := "") hx.1 h1 h3 h4
    exact ⟨res, .recursiveRef h5, h6⟩
  | .tvf hd n a rs out as is sig, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨⟨vs, m, q0⟩, h2, c, h1, _, ⟨q, wd⟩, h3, _, h4, h5, h6, r, h7, h⟩ := h
    obtain rfl : c.callee.model = m := by simpa using h6
    have hl : hd.cols.length = is.length := by simpa using h5
    obtain ⟨res, h8, h9⟩ := TvfArgs.run hw hx hO as h2
    cases res with
    | error e => exact .err (.tvfArgErr h8)
    | ok ags =>
      obtain ⟨us', h10, h11⟩ := h9 ags rfl
      obtain ⟨rows, h22, h21⟩ := handed_some h3 h11
      obtain ⟨us, h12, _⟩ := checked_type h
      obtain ⟨tr, h13, h14⟩ := select_type h12
      obtain ⟨tq, h15⟩ : ∃ tq, q.type? D.core O.types = some tq := by
        unfold tvfRel at h7
        split at h7
        · split at h7
          · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h7
            obtain ⟨_, h13, _⟩ := select_type (h7.2 ▸ h13)
            simp only [Rel.type?] at h13
            split at h13
            · exact ⟨_, by assumption⟩
            · cases h13
          · cases h7
        · split at h7
          · split at h7
            · cases h7; simp only [Rel.type?] at h13
              split at h13
              · exact ⟨_, by assumption⟩
              · cases h13
            · cases h7
          · cases h7
      obtain ⟨h16, res, h17, h18⟩ := tvf_run (node := node) hw h1 h7 h22 h15 (handed_type h3 (TvfArgs.types as h2) h15) h21 h13 h10
      cases res with
      | error e => exact .err (.tvfErr h8 h17)
      | ok t =>
        have h18 := h18 t rfl
        obtain ⟨rows', h19, h20⟩ := mapM_total (f := fun r : List Value => is.mapM (r[·]?)) (l := t) fun r hr => by
          obtain ⟨vs, h, _⟩ := mapM_total (f := (r[·]?)) (l := is) fun i hi =>
            ⟨_, List.getElem?_eq_getElem (h18 r hr ▸ (h14 h16).1 i hi)⟩
          exact ⟨vs, h⟩
        refine ⟨_, .tvf h8 h17 h18 h19 (.refl _), ?_⟩
        rintro _ ⟨⟩ r hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
        obtain ⟨r', _, e⟩ := h20 v hv
        exact filled_of (hl.trans (Each.length (mapM_some.1 e)))
  | .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, os, h2, P0, h3, h⟩ := h
    rw [conv_cols h1] at h2 h3
    refine .over (.head _) (Scan.run hw hx hO i h1) fun l h4 h5 => ?_
    obtain ⟨k, h6⟩ := arranged_run h2 hO h5
    exact .of (fun l' => .orderBy h4 h6) fun r hr => pick_filled h3 (h5 r (h6.1.mem_iff.1 hr))
  | .limit hd i c off, P, hi => by
    have rest : ∀ {n : Core.Span} {i : Scan} {q : Rel} {P0 : Plan}, SRun (meaning D w node) x o i → limitSpan c off = .ok n →
        pick (slots i.head.cols) hd.cols q = .ok P0 → SRun (meaning D w node) x o (.limit hd i c off) := fun {n i q P0} h1 h3 h4 => by
      obtain ⟨h3, m, h2, -⟩ := limitSpan_run h3
      refine .over (.head _) h1 fun l h5 h6 => .of (fun l' => .limit h5 h3 h2) fun r hr => pick_filled h4 (h6 r ?_)
      exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
    match i, hi with
    | .orderBy h' i is, h =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨n, h3, q, h4, os, h5, h6, p, h7, P0, h8, h⟩ := h
      rw [conv_cols h4] at h5 h7
      rw [pick_cols h7] at h8
      refine rest (.over (.head _) (Scan.run hw hx hO i h4) fun l h9 h10 => ?_) h3 h8
      obtain ⟨k, h11⟩ := arranged_run h5 hO h10
      exact .of (fun l' => .orderBy h9 h11) fun r hr => pick_filled h7 (h10 r (h11.1.mem_iff.1 hr))
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .pivot .., h | .unpivot .., h | .sample .., h | .analytic .., h | .setOp .., h
    | .array .., h | .withs .., h | .withRef .., h | .recursive .., h | .recursiveRef .., h | .tvf .., h | .limit .., h =>
      rw [Scan.conv.eq_def] at h
      simp only [bind_ok] at h
      obtain ⟨n, h3, h⟩ := h
      split at h
      · simp only [bind_ok] at h
        obtain ⟨r, h4, P0, h5, h⟩ := h
        obtain ⟨h6, m, h7, -⟩ := limitSpan_run h3
        obtain ⟨res, h8, h9⟩ := Scan.sorted_run hw hx hO _ h4
        cases res with
        | error e => exact .err (.input (.head _) h8)
        | ok l =>
          exact .of (fun l' => .limit h8 h6 h7) fun r hr => pick_filled h5 (h9 l rfl r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))
      simp only [bind_ok] at h
      obtain ⟨q, h4, P0, h5, h⟩ := h
      rw [conv_cols h4] at h5
      exact rest (Scan.run hw hx hO _ h4) h3 h5

/-- What a scan with an order needs: an outcome, and in every row the values of the columns of the plan. -/
theorem Scan.sorted_run {D : Decls} (hw : Regular D w) {W : Withs} {x : Ctx} (hx : CtxRun D w node W x) {O : Outer} {o : Asn} (hO : FilledOuter O o) :
    ∀ (s : Scan) {P : OrderedPlan}, s.sorted D W O = .ok P →
      ∃ res, Scan.Ev (meaning D w node) x o s res ∧ ∀ l, res = .ok l → ∀ r ∈ l, Filled P.cur r
  | .orderBy hd i is, _, h => by
    obtain ⟨hh, q, h1, os, h2, rfl⟩ := sorted_order_ok h
    rw [conv_cols h1] at h2 ⊢
    obtain ⟨res, h3, h4⟩ := Scan.run hw hx hO i h1
    cases res with
    | error e => exact ⟨_, .input (.head _) h3, nofun⟩
    | ok l =>
      obtain ⟨k, h6⟩ := arranged_run h2 hO (h4 l rfl)
      refine ⟨_, .orderBy h3 h6 (by rw [Delivered, ite_eq_left hh]), ?_⟩
      rintro _ ⟨⟩ r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      exact (h4 l rfl a (h6.1.mem_iff.1 ha)).shown
  | .limit hd i c off, _, h => by
    obtain ⟨hh, n, r, h1, h2, rfl⟩ := sorted_limit_ok h
    obtain ⟨res, h3, h4⟩ := Scan.sorted_run hw hx hO i h2
    cases res with
    | error e => exact ⟨_, .input (.head _) h3, nofun⟩
    | ok l =>
      obtain ⟨hm, m, hm', -⟩ := limitSpan_run h1
      refine ⟨_, .limit h3 hm hm' (by rw [Delivered, ite_eq_left hh]), ?_⟩
      rintro _ ⟨⟩ r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      exact (h4 l rfl a (List.mem_of_mem_drop (List.mem_of_mem_take ha))).shown
  | .project hd cs i, _, h => by
    obtain ⟨hh, r, es, hs, h1, h2, h5, h6, rfl⟩ := sorted_project_ok h
    obtain ⟨res, h3, h4⟩ := Scan.sorted_run hw hx hO i h1
    cases res with
    | error e => exact ⟨_, .input (.head _) h3, nofun⟩
    | ok l =>
      obtain ⟨res, h7, h8⟩ := computed_run fun r hr a ha => Computed.run hw hx hO cs h2 a ha r (h4 l rfl r hr)
      cases res with
      | error e => exact ⟨_, .projectErr h3 h7, nofun⟩
      | ok k =>
        refine ⟨_, .project h3 h7 (by rw [Delivered, ite_eq_left hh]), ?_⟩
        rintro _ ⟨⟩ r hr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
        obtain ⟨b, hb, vs, hl, rfl⟩ := h8 k rfl a ha
        refine Filled.shown (filled_append (h4 l rfl b hb) fun c hc => ?_)
        obtain ⟨y, hy⟩ : ∃ y, (c, y) ∈ cs := by simpa [slots] using hc
        exact of_filled (List.mem_map.2 ⟨(c, y), hy, rfl⟩) (by simp [hl])
  | .singleRow .., _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .analytic .., _, h | .setOp .., _, h
  | .array .., _, h | .withs .., _, h | .withRef .., _, h | .recursive .., _, h | .recursiveRef .., _, h | .tvf .., _, h => by simp [Scan.sorted] at h

end

end Flowtract.GoogleSql.Tree
