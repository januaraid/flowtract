import Flowtract.GoogleSql.Core.NameEq
import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Groups
import Flowtract.GoogleSql.Core.Stored

/-!
# Flowtract.GoogleSql.Core.Check — types of plans, and which errors a type check excludes

* `Expr.type?`, `Rel.type?` — the types of a plan for the declared types of the tables and the
  declared contracts. The conversion delivers only plans that have the types the analyzer
  states. `Rel.typed`: every row, kept or early, has them.
* `Expr.static`, `Rel.Risks` — comparing, joining, filtering and picking columns cannot fail
  on typed values. What can fail for some values — overflow, division by zero, an index, SUM, a
  scalar subquery with more than one row, an external call — is a **risk**. `Rel.no_errors`: if
  the risks are excluded, and no size exceeds INT64, no error is possible at all. So only the
  risks are left to the author.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Typed cells -/

/-- 意味: 行のどの列も、まだ無いか、対応する型の値を持つこと。 -/
def CellsTyped : Cells → List SqlType → Prop
  | [], [] => True
  | c :: cs, t :: ts => (∀ v, c = some v → v.HasType t) ∧ CellsTyped cs ts
  | _, _ => False

theorem cellsTyped_full : ∀ {r : Row} {ts : List SqlType}, CellsTyped r.full ts ↔ r.Typed ts
  | [], [] => by simp [CellsTyped, Row.Typed, Datum.FieldsHaveType]
  | [], _ :: _ | _ :: _, [] => by simp [CellsTyped, Row.Typed, Datum.FieldsHaveType]
  | v :: r, t :: ts => by
    have := cellsTyped_full (r := r) (ts := ts)
    simp only [Row.full, List.map_cons, CellsTyped, Row.Typed, Datum.FieldsHaveType, Option.some.injEq, forall_eq',
      Datum.optHasType_iff] at this ⊢
    rw [this]

theorem CellsTyped.append : ∀ {a b : Cells} {ts us : List SqlType}, CellsTyped a ts → CellsTyped b us →
    CellsTyped (a ++ b) (ts ++ us)
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, CellsTyped.append h.2 h'⟩

theorem cellsTyped_absent : ∀ ts : List SqlType, CellsTyped (absent ts.length) ts
  | [] => trivial
  | _ :: ts => ⟨nofun, cellsTyped_absent ts⟩

theorem CellsTyped.length : ∀ {c : Cells} {ts : List SqlType}, CellsTyped c ts → c.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by simp [CellsTyped.length h.2]

theorem CellsTyped.get : ∀ {c : Cells} {ts : List SqlType} {i : Nat} {t : SqlType}, CellsTyped c ts → ts[i]? = some t →
    ∃ x, c[i]? = some x ∧ ∀ v, x = some v → v.HasType t
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim
  | x :: c, t' :: ts, i, t, h, hi => by
    cases i with
    | zero => simp at hi; subst hi; exact ⟨x, by simp, h.1⟩
    | succ i => simp at hi ⊢; exact CellsTyped.get h.2 hi

/-! ## Expressions -/

mutual
/-- 意味: 式の型。`os` は外側の行の列の型、`ts` は行の列の型。型が合わなければ無い。 -/
def Expr.type? (os ts : List SqlType) : Expr → Option SqlType
  | .col i => ts[i]?
  | .outer i => os[i]?
  | .lit t v => if v.HasType t then some t else none
  | .call f as | .safe f as => (Expr.types? os ts as).bind f.sig
  | .conn _ es => match Expr.types? os ts es with
    | some us => if us.all (· = .bool) then some .bool else none
    | none => none
  | .ite c a b => match c.type? os ts, a.type? os ts, b.type? os ts with
    | some .bool, some t, some u => if t = u then some t else none
    | _, _, _ => none
  | .ifNull a b => match a.type? os ts, b.type? os ts with
    | some t, some u => if t = u then some t else none
    | _, _ => none
def Expr.types? (os ts : List SqlType) : List Expr → Option (List SqlType)
  | [] => some []
  | e :: es => match e.type? os ts, Expr.types? os ts es with
    | some t, some us => some (t :: us)
    | _, _ => none
end

mutual
/-- 意味: 型の合う値の上では、大きさが INT64 を超えることのほかに、エラーが起こりえない式であること。 -/
def Expr.static : Expr → Bool
  | .col _ | .outer _ | .lit _ _ => true
  | .call f as => f.static && Expr.staticAll as
  | .safe _ as | .conn _ as => Expr.staticAll as
  | .ite c a b => c.static && a.static && b.static
  | .ifNull a b => a.static && b.static
def Expr.staticAll : List Expr → Bool
  | [] => true
  | e :: es => e.static && Expr.staticAll es
end

/-- The computed value has the type; without a success it is NULL. -/
structure EDen.Typed (d : EDen) (t : SqlType) : Prop where
  val : d.val.HasType t
  absent : d.ok = false → d.val = none

theorem EDen.Typed.none {errs : List Err} {t : SqlType} : (EDen.mk none false errs).Typed t :=
  ⟨Value.null_hasType _, fun _ => rfl⟩

theorem EDen.Typed.ofRes {errs : List Err} {ok : Bool} {r : Except Err Value} {t : SqlType}
    (h : ∀ v, r = .ok v → v.HasType t) : (EDen.ofRes errs ok r).Typed t := by
  unfold EDen.ofRes
  split
  · split
    · exact ⟨h _ rfl, fun h => nomatch h⟩
    · exact .none
  · exact .none

theorem EDen.Typed.boolish {d : EDen} (h : d.Typed .bool) : d.val.isBoolish = true := by
  rcases Value.bool_cases h.val with h | ⟨b, h⟩ <;> simp [h, Value.isBoolish]

theorem EDen.conn_typed (abs : Bool) (ds : List EDen) : (EDen.conn abs ds).Typed .bool := by
  unfold EDen.conn; simp only
  repeat' split
  all_goals first
    | exact .none
    | exact ⟨hasType_some.2 trivial, fun h => nomatch h⟩
    | exact ⟨Value.null_hasType _, fun h => nomatch h⟩

mutual
/-- 題名: 型の合う行の上で、式の値は式の型を持つ

**An expression has its type** on every typed row, complete or not.

**型の合う行の上で、式の値は式の型を持つ。** -/
theorem Expr.eval_typed (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (e : Expr) {t : SqlType}, e.type? os ts = some t → (e.eval env o c).Typed t
  | .col i, t, h => by
    obtain ⟨x, hx, ht⟩ := hc.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x with
    | none => exact .none
    | some v => exact ⟨ht v rfl, fun h => nomatch h⟩
  | .outer i, t, h => by
    obtain ⟨x, hx, ht⟩ := ho.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x with
    | none => exact .none
    | some v => exact ⟨ht v rfl, fun h => nomatch h⟩
  | .lit u v, t, h => by
    simp only [Expr.type?] at h
    split at h <;> cases h
    exact ⟨‹_›, fun h => nomatch h⟩
  | .call f as, t, h => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    unfold Expr.eval
    exact .ofRes fun v hv => f.app_typed env hs (Expr.evalList_typed env ho hc as hu) hv
  | .safe f as, t, h => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    unfold Expr.eval
    refine .ofRes fun v hv => ?_
    dsimp only at hv
    split at hv
    · cases hv
    · cases hv
      cases hr : f.app env ((Expr.evalList env o c as).map (·.val)) with
      | ok v => exact f.app_typed env hs (Expr.evalList_typed env ho hc as hu) hr
      | error e => exact Value.null_hasType _
  | .conn b es, t, h => by
    simp only [Expr.type?] at h
    split at h
    · split at h <;> cases h
      unfold Expr.eval; exact EDen.conn_typed _ _
    · cases h
  | .ite q a b, t, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i hq ha hb
      split at h <;> cases h
      rename_i he; subst he
      have ha := a.eval_typed env ho hc ha
      have hb := b.eval_typed env ho hc hb
      unfold Expr.eval EDen.ite
      repeat' split
      · exact .none
      · exact .none
      · exact ⟨ha.val, ha.absent⟩
      · exact ⟨hb.val, hb.absent⟩
    · cases h
  | .ifNull a b, t, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i ha hb
      split at h <;> cases h
      rename_i he; subst he
      have ha := a.eval_typed env ho hc ha
      have hb := b.eval_typed env ho hc hb
      unfold Expr.eval EDen.ifNull
      repeat' split
      · exact ha
      · exact ⟨hb.val, hb.absent⟩
      · exact ha
    · cases h
theorem Expr.evalList_typed (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os)
    (hc : CellsTyped c ts) : ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us →
    Row.Typed ((Expr.evalList env o c es).map (·.val)) us
  | [], us, h => by cases h; exact trivial
  | e :: es, us, h => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      cases h
      exact ⟨Datum.optHasType_iff.2 (e.eval_typed env ho hc he).val, Expr.evalList_typed env ho hc es hes⟩
    · cases h
end

/-- Every possible error is a size beyond INT64. -/
def SizeOnly (errs : List Err) : Prop := ∀ e ∈ errs, ∃ k, e = .size k

theorem SizeOnly.append {a b : List Err} (ha : SizeOnly a) (hb : SizeOnly b) : SizeOnly (a ++ b) := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)

theorem SizeOnly.flatMap {α : Type} {l : List α} {f : α → List Err} (h : ∀ x ∈ l, SizeOnly (f x)) : SizeOnly (l.flatMap f) :=
  fun e he => let ⟨x, hx, he⟩ := List.mem_flatMap.1 he; h x hx e he

theorem SizeOnly.nil : SizeOnly [] := nofun

theorem SizeOnly.ofRes {errs : List Err} {ok : Bool} {r : Except Err Value} (h : SizeOnly errs)
    (hr : ∀ e, r = .error e → ∃ k, e = .size k) : SizeOnly (EDen.ofRes errs ok r).errs := by
  unfold EDen.ofRes
  split
  · split
    · exact h
    · exact h.append fun e he => by rw [List.mem_singleton.1 he]; exact hr _ rfl
  · exact h

mutual
/-- **A static expression can fail with a size beyond INT64 only.** -/
theorem Expr.static_errs (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (e : Expr) {t : SqlType}, e.type? os ts = some t → e.static = true → SizeOnly (e.eval env o c).errs
  | .col i, t, h, _ => by
    obtain ⟨x, hx, ht⟩ := hc.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x <;> exact .nil
  | .outer i, t, h, _ => by
    obtain ⟨x, hx, ht⟩ := ho.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x <;> exact .nil
  | .lit u v, t, h, _ => .nil
  | .call f as, t, h, hs => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hf⟩ := h
    simp only [Expr.static, Bool.and_eq_true] at hs
    unfold Expr.eval
    exact .ofRes (.flatMap (Expr.staticAll_errs env ho hc as hu hs.2)) fun e he =>
      f.app_static env hf (Expr.evalList_typed env ho hc as hu) hs.1 he
  | .safe f as, t, h, hs => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hf⟩ := h
    unfold Expr.eval
    refine .ofRes (.flatMap (Expr.staticAll_errs env ho hc as hu hs)) fun e he => ?_
    dsimp only at he
    split at he
    · cases he; exact ⟨_, rfl⟩
    · cases he
  | .conn b es, t, h, hs => by
    simp only [Expr.type?] at h
    split at h
    · rename_i us hu
      split at h <;> cases h
      rename_i hall
      unfold Expr.eval
      rw [EDen.conn_errs]
      refine .flatMap fun d hd => (Expr.staticAll_errs env ho hc es hu hs d hd).append ?_
      rw [Expr.allBool env ho hc es hu (by simpa using hall) d hd]
      exact .nil
    · cases h
  | .ite q a b, t, h, hs => by
    simp only [Expr.type?] at h
    split at h
    · rename_i hq ha hb
      split at h <;> cases h
      rename_i he; subst he
      simp only [Expr.static, Bool.and_eq_true] at hs
      have hq' := (q.eval_typed env ho hc hq).boolish
      have hq := q.static_errs env ho hc hq hs.1.1
      have ha := a.static_errs env ho hc ha hs.1.2
      have hb := b.static_errs env ho hc hb hs.2
      unfold Expr.eval EDen.ite
      simp only [hq', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact hq
      · exact hq.append ha
      · exact hq.append hb
    · cases h
  | .ifNull a b, t, h, hs => by
    simp only [Expr.type?] at h
    split at h
    · rename_i ha hb
      simp only [Expr.static, Bool.and_eq_true] at hs
      have ha := a.static_errs env ho hc ha hs.1
      have hb := b.static_errs env ho hc hb hs.2
      unfold Expr.eval EDen.ifNull
      repeat' split
      · exact ha
      · exact ha.append hb
      · exact ha
    · cases h
theorem Expr.staticAll_errs (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os)
    (hc : CellsTyped c ts) : ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us →
    Expr.staticAll es = true → ∀ d ∈ Expr.evalList env o c es, SizeOnly d.errs
  | [], us, h, _, d, hd => by simp [Expr.evalList] at hd
  | e :: es, us, h, hs, d, hd => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      simp only [Expr.staticAll, Bool.and_eq_true] at hs
      simp only [Expr.evalList, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact e.static_errs env ho hc he hs.1
      · exact Expr.staticAll_errs env ho hc es hes hs.2 d hd
    · cases h
theorem Expr.allBool (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os)
    (hc : CellsTyped c ts) : ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us →
    (∀ u ∈ us, u = .bool) → ∀ d ∈ Expr.evalList env o c es, d.val.isBoolish = true
  | [], us, h, _, d, hd => by simp [Expr.evalList] at hd
  | e :: es, us, h, hs, d, hd => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      cases h
      simp only [Expr.evalList, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := hs _ List.mem_cons_self
        subst this
        exact (e.eval_typed env ho hc he).boolish
      · exact Expr.allBool env ho hc es hes (fun u hu => hs u (List.mem_cons_of_mem _ hu)) d hd
    · cases h
end

/-! ## Plans -/

/-- What a plan is typed against: the column types of the tables and the declared contracts.

意味: 実行計画の型を決めるもの。テーブルごとの列の型と、宣言された契約。 -/
structure Decls where
  tables : String → Option (List SqlType)
  contracts : List Contract := []

def Decls.contract? (D : Decls) (f : Callee) : Option Contract := D.contracts.find? fun c => c.callee = f

/-- The declarations with one more table. -/
def Decls.set (D : Decls) (n : String) (cols : List SqlType) : Decls :=
  { D with tables := fun m => @ite _ (m = n) (nameEq m n) (some cols) (D.tables m) }

/-- 意味: 結果が `d` のとおりに渡されたテーブル `n` の後の、問い合わせが読んでよい表。保存されたテーブルだけが加わる。読まれるだけの結果は、後のノードからは
読めない。 -/
def Decls.left (D : Decls) (n : String) : Delivery → Decls
  | ⟨ts, false, _⟩ => D.set n ts
  | ⟨_, true, _⟩ => { D with tables := fun m => @ite _ (m = n) (nameEq m n) none (D.tables m) }

@[simp] theorem Decls.left_stored {D : Decls} {n : String} {ts : List SqlType} {g : Option Gate} : D.left n ⟨ts, false, g⟩ = D.set n ts := rfl

theorem Decls.left_tables {D : Decls} {n m : String} {d : Delivery} :
    (D.left n d).tables m = if m = n then (if d.asRead then none else some d.types) else D.tables m := by
  obtain ⟨ts, _ | _⟩ := d <;> simp [Decls.left, Decls.set]

theorem Decls.left_contracts {D : Decls} {n : String} {d : Delivery} : (D.left n d).contracts = D.contracts := by
  obtain ⟨ts, _ | _⟩ := d <;> rfl

theorem Decls.contract?_set {D : Decls} {n : String} {cols : List SqlType} {f : Callee} : (D.set n cols).contract? f = D.contract? f := rfl

/-- 意味: 集計関数の、引数の型に対する結果の型。 -/
def AggFn.type? (D : Decls) (ts : List SqlType) : AggFn → Option SqlType
  | .countStar => if ts = [] then some .int64 else none
  | .count => match ts with
    | [_] => some .int64
    | _ => none
  | .countDistinct => match ts with
    | [t] => if t.comparable then some .int64 else none
    | _ => none
  | .sum => if ts = [.int64] then some .int64 else none
  | .min | .max => match ts with
    | [t] => if t.groupable then some t else none
    | _ => none
  | .anyValue => match ts with
    | [t] => some t
    | _ => none
  | .arrayAgg => match ts with
    | [t] => if t.isArray then none else some (.array t)
    | _ => none
  | .arrayAggBy limit dirs => match ts with
    | t :: ks => if t.isArray = false ∧ ks.length = dirs.length ∧ ks.all SqlType.comparable ∧ limit ≠ some 0 then
        some (.array t) else none
    | _ => none
  | .stringAgg _ limit dirs => match ts with
    | .string :: ks => if ks.length = dirs.length ∧ ks.all SqlType.comparable ∧ limit ≠ some 0 then some .string else none
    | _ => none
  | .ext f consts => match D.contract? f with
    | some c => if consts.Typed c.consts then
        match c.form with
        | .aggregate ps r => if ps = ts then some r else none
        | _ => none
      else none
    | none => none
  | .of m a => if m.Accepts ts ∧ a.external = false then a.type? D (ts.take m.args) else none
  | .lib f => f.entry.sig ts

def WinFn.type? (D : Decls) (ts : List SqlType) : WinFn → Option SqlType
  | .rowNumber => if ts = [] then some .int64 else none
  | .lag | .lead => match ts with
    | [t] => some t
    | _ => none
  | .sumRows => if ts = [.int64] then some .int64 else none
  | .whole a => a.type? D ts
  | .ext f consts => match D.contract? f with
    | some c => if consts.Typed c.consts then
        match c.form with
        | .window ps r => if ps = ts then some r else none
        | _ => none
      else none
    | none => none
  | .frame a args fr dirs =>
    if args + dirs.length = ts.length ∧ fr.fits (ts.drop args) = true ∧ a.external = false then a.type? D (ts.take args) else none
  | .pos f args fr dirs =>
    if args + dirs.length = ts.length ∧ fr.all (·.fits (ts.drop args)) = true ∧ fr.isSome = f.framed then f.type? (ts.take args) else none

theorem WinFn.frame_type {D : Decls} {ts : List SqlType} {a : AggFn} {args : Nat} {fr : Frame} {dirs : List Dir} {t : SqlType}
    (h : (WinFn.frame a args fr dirs).type? D ts = some t) :
    args + dirs.length = ts.length ∧ a.external = false ∧ a.type? D (ts.take args) = some t := by
  simp only [WinFn.type?] at h
  split at h
  · rename_i h'; exact ⟨h'.1, h'.2.2, h⟩
  · cases h

theorem WinFn.pos_type {D : Decls} {ts : List SqlType} {f : PosFn} {args : Nat} {fr : Option Frame} {dirs : List Dir} {t : SqlType}
    (h : (WinFn.pos f args fr dirs).type? D ts = some t) : args + dirs.length = ts.length ∧ f.type? (ts.take args) = some t := by
  simp only [WinFn.type?] at h
  split at h
  · rename_i h'; exact ⟨h'.1, h⟩
  · cases h

theorem winArgs_typed {args : Nat} {rows : List Row} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed ts) : ∀ r ∈ winArgs args rows, r.Typed (ts.take args) :=
  fun r hr => by obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr; exact AggMods.Row.Typed.take _ (h r' hr')

theorem frameOf_typed {args : Nat} {fr : Frame} {dirs : List Dir} {rows : List Row} {i : Nat} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed ts) :
    ∀ r ∈ frameOf args fr dirs rows i, r.Typed (ts.take args) := fun r hr => by
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hr
  exact winArgs_typed h r (List.mem_of_getElem? hj)

def aggTypes? (D : Decls) (os ts : List SqlType) : List AggCall → Option (List SqlType)
  | [] => some []
  | a :: as => match (Expr.types? os ts a.args).bind (a.fn.type? D), aggTypes? D os ts as with
    | some t, some us => some (t :: us)
    | _, _ => none

/-- 意味: 実行計画の列の型。`os` は外側の問い合わせの行の型。型の合わない計画には無い。 -/
def Rel.type? (D : Decls) (os : List SqlType) : Rel → Option (List SqlType)
  | .scan n => D.tables n
  | .values ts rows => if ∀ r ∈ rows, r.Typed ts then some ts else none
  | .filter p q => match q.type? D os with
    | some ts => if p.type? os ts = some .bool then some ts else none
    | none => none
  | .project es q => match q.type? D os with
    | some ts => Expr.types? os ts es
    | none => none
  | .join _ wl wr on l r => match l.type? D os, r.type? D os with
    | some ts, some us => if wl = ts.length ∧ wr = us.length ∧ on.type? os (ts ++ us) = some .bool then some (ts ++ us) else none
    | _, _ => none
  | .agg keys aggs q => match q.type? D os with
    | some ts => match Expr.types? os ts keys, aggTypes? D os ts aggs with
      | some ks, some us => if ks.all SqlType.keyed then some (ks ++ us) else none
      | _, _ => none
    | none => none
  | .window part order f args q => match q.type? D os with
    | some ts => match Expr.types? os ts part, Expr.types? os ts (order.map (·.1)), (Expr.types? os ts args).bind (f.type? D) with
      | some ks, some us, some t =>
        if ks.all SqlType.groupable ∧ us.all SqlType.comparable then some (ts ++ [t]) else none
      | _, _, _ => none
    | none => none
  | .unnest e _ q => match q.type? D os with
    | some ts => match e.type? os ts with
      | some (.array t) => some (ts ++ [t, .int64])
      | _ => none
    | none => none
  | .union l r => match l.type? D os, r.type? D os with
    | some ts, some us => if ts = us then some ts else none
    | _, _ => none
  | .distinct q => match q.type? D os with
    | some ts => if ts.all SqlType.keyed then some ts else none
    | none => none
  | .limit order _ q => match q.type? D os with
    | some ts => match Expr.types? os ts (order.map (·.1)) with
      | some us => if us.all SqlType.comparable then some ts else none
      | none => none
    | none => none
  | .apply k n sub q => match q.type? D os with
    | some ts => if n = ts.length then
        match k, sub.type? D ts with
        | .exists, some _ => some (ts ++ [.bool])
        | .scalar, some [t] => some (ts ++ [t])
        | _, _ => none
      else none
    | none => none
  | .call f consts args q => match q.type? D os, D.contract? f with
    | some ts, some c => if consts.Typed c.consts then
        match c.form with
        | .scalar ps r => if Expr.types? os ts args = some ps then some (ts ++ [r]) else none
        | _ => none
      else none
    | _, _ => none
  | .rowwise f consts is n q => match q.type? D os, D.contract? f with
    | some ts, some c => if consts.Typed c.consts then
        match c.form with
        | .rowwise i o => if is.map (ts[·]?) = i.map some ∧ n = o.length then some (ts ++ o.map (·.2)) else none
        | _ => none
      else none
    | _, _ => none
  | .table f consts q => match q.type? D os, D.contract? f with
    | some ts, some c => if consts.Typed c.consts then
        match c.form.whole? with
        | some (i, o) => if i = ts then some (o.map (·.2)) else none
        | _ => none
      else none
    | _, _ => none
  | .recur d b st => match b.type? D os with
    | some ts => if st.type? (D.set workName ts) os = some ts ∧ (d = true → ts.all SqlType.keyed = true) then some ts else none
    | none => none

theorem Rel.type?_recur {D : Decls} {os ts : List SqlType} {d : Bool} {b st : Rel} (h : (Rel.recur d b st).type? D os = some ts) :
    b.type? D os = some ts ∧ st.type? (D.set workName ts) os = some ts ∧ (d = true → ts.all SqlType.keyed = true) := by
  simp only [Rel.type?] at h
  split at h
  · rename_i us hb
    split at h
    · rename_i hc; cases h; exact ⟨hb, hc.1, hc.2⟩
    · cases h
  · cases h

/-- **The input tables are as declared**: each exists, and each of its rows is one a table with
these column types can hold (`Row.Held`); of the rows of files only the types are known.

意味: 宣言されたどのテーブルも存在し、どの行も、宣言された型のテーブルに入っていることのできる行であること。宣言された型の
値を持ち、外部テーブルのファイルの行（`fromFiles`）でなければ、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も無い。後の 3 つは BigQuery のテーブルの性質で、スキーマの宣言から決まる。
作成者が前提として書く必要は無い。 -/
def Decls.Fits (D : Decls) (db : Database) : Prop :=
  ∀ n ts, D.tables n = some ts → ∃ t, db n = some t ∧ ∀ r ∈ t, r.Held n ts

/-- An input table and the types of its rows: what a proof reads that has no array to think about.
For an array column use the row of `Decls.Fits` itself, with `Row.Held.lasting` and `Row.Stored.array`. -/
theorem Decls.Fits.typed {D : Decls} {db : Database} (h : D.Fits db) (n : String) (ts : List SqlType)
    (hn : D.tables n = some ts) : ∃ t, db n = some t ∧ ∀ r ∈ t, r.Typed ts :=
  let ⟨t, h1, h2⟩ := h n ts hn
  ⟨t, h1, fun r hr => (h2 r hr).typed⟩

/-- The tables have rows of the declared types. Less than `Decls.Fits`: the working table of a recursion is not a stored table, so an
array in it may be NULL, or have a NULL element.

意味: 宣言されたどのテーブルも存在し、どの行も宣言された型の値を持つこと。`Decls.Fits` より弱く、NULL の配列が無いことは含まない。
再帰の作業テーブルは保存されたテーブルではなく、計算の途中の行を持つためである。 -/
def Decls.Given (D : Decls) (db : Database) : Prop :=
  ∀ n ts, D.tables n = some ts → ∃ t, db n = some t ∧ ∀ r ∈ t, r.Typed ts

theorem Decls.Fits.given {D : Decls} {db : Database} (h : D.Fits db) : D.Given db := fun n ts hn => h.typed n ts hn

theorem Decls.Given.set {D : Decls} {db : Database} {n : String} {ts : List SqlType} {t : Table} (h : D.Given db)
    (ht : ∀ r ∈ t, r.Typed ts) : (D.set n ts).Given (db.set n t) := by
  intro m us hm
  by_cases he : m = n
  · simp only [Decls.set, he, ↓reduceIte, Option.some.injEq] at hm
    exact ⟨t, by simp only [Database.set, he, ↓reduceIte], hm ▸ ht⟩
  · simp only [Decls.set, he, ↓reduceIte] at hm
    obtain ⟨u, h1, h2⟩ := h m us hm
    exact ⟨u, by simpa only [Database.set, he, ↓reduceIte] using h1, h2⟩

/-- Every row there is, kept or early, has the types. -/
def Den.Typed (d : Den) (ts : List SqlType) : Prop := ∀ c ∈ d.reach, CellsTyped c ts

theorem Den.Typed.rows {d : Den} {ts : List SqlType} (h : d.Typed ts) : ∀ r ∈ d.rows, r.Typed ts := fun _ hr =>
  cellsTyped_full.1 (h _ (rows_reach hr))

theorem EDen.Typed.cell {d : EDen} {t : SqlType} (h : d.Typed t) : ∀ v, d.cell = some v → v.HasType t := by
  intro v hv; unfold EDen.cell at hv; split at hv <;> cases hv; exact h.val

theorem cellsOf_typed {env : Env} {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ {es : List Expr} {us : List SqlType}, Expr.types? os ts es = some us → CellsTyped (cellsOf (exprsOf env o es) c) us
  | [], us, h => by cases h; trivial
  | e :: es, us, h => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      cases h
      exact ⟨(e.eval_typed env ho hc he).cell, cellsOf_typed ho hc hes⟩
    · cases h

theorem rowOf_typed {env : Env} {os ts : List SqlType} {o : Cells} {r : Row} (ho : CellsTyped o os) (hc : r.Typed ts)
    {es : List Expr} {us : List SqlType} (h : Expr.types? os ts es = some us) : (rowOf (exprsOf env o es) r).Typed us := by
  have := Expr.evalList_typed env ho (cellsTyped_full.2 hc) es h
  rw [Expr.evalList_eq, List.map_map] at this
  simp only [rowOf, exprsOf, List.map_map]
  exact this

theorem fullRow_typed : ∀ {c : Cells} {ts : List SqlType} {r : Row}, CellsTyped c ts → fullRow? c = some r → r.Typed ts
  | [], [], r, _, h => by cases h; trivial
  | [], _ :: _, _, h, _ => h.elim
  | none :: _, _, _, _, h => by simp [fullRow?] at h
  | some _ :: _, [], _, h, _ => h.elim
  | some v :: c, t :: ts, r, h, hr => by
    simp only [fullRow?, Option.map_eq_some_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨Datum.optHasType_iff.2 (h.1 v rfl), fullRow_typed h.2 hr'⟩

theorem fullRow_eq : ∀ {c : Cells} {r : Row}, fullRow? c = some r → r.full = c
  | [], r, h => by cases h; rfl
  | none :: _, _, h => by simp [fullRow?] at h
  | some v :: c, r, h => by
    simp only [fullRow?, Option.map_eq_some_iff] at h
    obtain ⟨r', hr', rfl⟩ := h
    simp only [Row.full, List.map_cons, ← fullRow_eq hr']

theorem fullRows_typed : ∀ {cs : List Cells} {ts : List SqlType} {rs : List Row}, (∀ c ∈ cs, CellsTyped c ts) →
    fullRows? cs = some rs → ∀ r ∈ rs, r.Typed ts
  | [], _, rs, _, h, r, hr => by cases h; cases hr
  | c :: cs, ts, rs, h, hr, r, hm => by
    simp only [fullRows?] at hr
    split at hr
    · rename_i r' rs' h1 h2
      cases hr
      rcases List.mem_cons.1 hm with rfl | hm
      · exact fullRow_typed (h c List.mem_cons_self) h1
      · exact fullRows_typed (fun c hc => h c (List.mem_cons_of_mem _ hc)) h2 r hm
    · cases hr

theorem fullRows_length : ∀ {cs : List Cells} {rs : List Row}, fullRows? cs = some rs → rs.length = cs.length
  | [], rs, h => by cases h; rfl
  | c :: cs, rs, h => by
    simp only [fullRows?] at h
    split at h
    · rename_i h2; cases h; simp [fullRows_length h2]
    · cases h

/-! ### External calls in a conforming world -/

theorem Decls.contract?_mem {D : Decls} {f : Callee} {c : Contract} (h : D.contract? f = some c) :
    c ∈ D.contracts ∧ c.callee = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- What a conforming world answers to a well-typed call. -/
theorem Decls.answer {D : Decls} {w : World} (hw : w.Conforms D.contracts) {f : Callee} {c : Contract}
    (h : D.contract? f = some c) (s : Site) (a : Args) (ha : c.TypedArgs a) : c.Permits a (w.ext s f a) := by
  obtain ⟨hm, rfl⟩ := D.contract?_mem h
  exact (hw c hm).permits s a ha

theorem oneValue_typed {o : Except Err Table} {t : SqlType} (h : ∀ u, o = .ok u → u.length = 1 ∧ ∀ r ∈ u, r.Typed [t]) :
    (oneValue o).Typed t := by
  cases o with
  | error e => exact .none
  | ok u =>
    obtain ⟨h1, h2⟩ := h u rfl
    match u, h1, h2 with
    | [r], _, h2 =>
      obtain ⟨v, rfl, hv⟩ := typed_one (h2 r List.mem_cons_self)
      exact ⟨hv, fun h => nomatch h⟩

/-! ### Every operator keeps the types -/

namespace Den

theorem typed_iff {d : Den} {ts : List SqlType} : d.Typed ts ↔
    (∀ r ∈ d.rows, r.Typed ts) ∧ (∀ c ∈ d.late, CellsTyped c ts) ∧ ∀ c ∈ d.lone, CellsTyped c ts := by
  constructor
  · intro h
    exact ⟨h.rows, fun c hc => h c (mem_reach.2 (.inr (.inl hc))), fun c hc => h c (mem_reach.2 (.inr (.inr hc)))⟩
  · rintro ⟨h1, h2, h3⟩ c hc
    rcases mem_reach.1 hc with ⟨r, hr, rfl⟩ | hc | hc
    · exact cellsTyped_full.2 (h1 r hr)
    · exact h2 c hc
    · exact h3 c hc

theorem Typed.full {d : Den} {ts : List SqlType} (h : d.Typed ts) : ∀ c ∈ d.rows.map Row.full, CellsTyped c ts := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact cellsTyped_full.2 (h.rows r hr)

theorem Typed.late {d : Den} {ts : List SqlType} (h : d.Typed ts) : ∀ c ∈ d.late, CellsTyped c ts := (typed_iff.1 h).2.1
theorem Typed.lone {d : Den} {ts : List SqlType} (h : d.Typed ts) : ∀ c ∈ d.lone, CellsTyped c ts := (typed_iff.1 h).2.2

theorem Typed.settle {d : Den} {ts : List SqlType} (h : d.Typed ts) (b : Bool) (p : Part) : (d.settle b p).Typed ts := by
  cases b
  · have he : ∀ c ∈ d.rows.map Row.full ++ d.late, CellsTyped c ts := fun c hc =>
      (List.mem_append.1 hc).elim (h.full c) (h.late c)
    refine typed_iff.2 ⟨nofun, fun c hc => he c ((p.sub _).subset hc), fun c hc => ?_⟩
    exact (List.mem_append.1 hc).elim (he c) (h.lone c)
  · exact h

theorem Typed.filter {d : Den} {ts : List SqlType} (h : d.Typed ts) (p : CellFn) (part : Nat → Part) :
    (d.filter p part).Typed ts := by
  have h := h.settle (d.ready [p]) (part 1)
  have he : ∀ c ∈ ((d.settle (d.ready [p]) (part 1)).rows.filter fun r => !(p r.full).val.isTrue).map Row.full ++
      (d.settle (d.ready [p]) (part 1)).late, CellsTyped c ts := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact cellsTyped_full.2 (h.rows r (List.mem_filter.1 hr).1)
    · exact h.late c hc
  exact typed_iff.2 ⟨fun r hr => h.rows r (List.mem_filter.1 hr).1, fun c hc => he c (((part 0).sub _).subset hc),
    fun c hc => (List.mem_append.1 hc).elim (he c) (h.lone c)⟩

theorem Typed.project {env : Env} {o : Cells} {os : List SqlType} (ho : CellsTyped o os) {d : Den} {ts us : List SqlType}
    (h : d.Typed ts) {es : List Expr} (he : Expr.types? os ts es = some us) (part : Nat → Part) :
    (d.project (exprsOf env o es) part).Typed us := by
  have h := h.settle (d.ready (exprsOf env o es)) (part 1)
  refine typed_iff.2 ⟨fun r hr => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; exact rowOf_typed ho (h.rows x hx) he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact cellsOf_typed ho (h.late x hx) he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact cellsOf_typed ho (h.lone x hx) he

theorem besideL_typed {cs : List Cells} {ts : List SqlType} (us : List SqlType) (h : ∀ c ∈ cs, CellsTyped c ts) :
    ∀ c ∈ besideL us.length cs, CellsTyped c (ts ++ us) := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact (h x hx).append (cellsTyped_absent us)

theorem besideR_typed {cs : List Cells} {us : List SqlType} (ts : List SqlType) (h : ∀ c ∈ cs, CellsTyped c us) :
    ∀ c ∈ besideR ts.length cs, CellsTyped c (ts ++ us) := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact (cellsTyped_absent ts).append (h x hx)

theorem onCells_typed {xs ys : List Cells} {ts us : List SqlType} (hx : ∀ c ∈ xs, CellsTyped c ts)
    (hy : ∀ c ∈ ys, CellsTyped c us) : ∀ c ∈ onCells ts.length us.length xs ys, CellsTyped c (ts ++ us) := by
  intro c hc
  simp only [onCells, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact (hx a ha).append (hy b hb)
  · exact besideL_typed us hx c hc
  · exact besideR_typed ts hy c hc

theorem cellsTyped_nulls (ts : List SqlType) : CellsTyped (nulls ts.length).full ts := cellsTyped_full.2 (nulls_typed ts)

theorem fillL_typed {keep : Bool} {on : CellFn} {ys : List Row} {c : Cells} {ts : List SqlType} (us : List SqlType) (h : CellsTyped c ts) :
    CellsTyped (fillL keep us.length on ys c) (ts ++ us) := by
  unfold fillL; split
  · exact h.append (cellsTyped_nulls us)
  · exact h.append (cellsTyped_absent us)

theorem fillR_typed {keep : Bool} {on : CellFn} {xs : List Row} {c : Cells} {us : List SqlType} (ts : List SqlType) (h : CellsTyped c us) :
    CellsTyped (fillR keep ts.length on xs c) (ts ++ us) := by
  unfold fillR; split
  · exact (cellsTyped_nulls ts).append h
  · exact (cellsTyped_absent ts).append h

theorem padded_typed {k : JoinKind} {on : CellFn} {gl gr : Bool} {l r : List Row} {xs ys : List Cells} {ts us : List SqlType} (hx : ∀ c ∈ xs, CellsTyped c ts)
    (hy : ∀ c ∈ ys, CellsTyped c us) : ∀ c ∈ padded k ts.length us.length on gl gr l r xs ys, CellsTyped c (ts ++ us) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc <;> split at hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc; exact (hx a (List.mem_filter.1 ha).1).append (cellsTyped_nulls us)
  · cases hc
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc; exact (cellsTyped_nulls ts).append (hy b (List.mem_filter.1 hb).1)
  · cases hc

theorem partners_typed {on : CellFn} {a : Cells} {bs : List Cells} {ts us : List SqlType} (ha : CellsTyped a ts) (hb : ∀ b ∈ bs, CellsTyped b us) :
    ∀ c ∈ partners on a bs, CellsTyped c (ts ++ us) := by
  intro c hc
  obtain ⟨b, hm, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
  exact ha.append (hb b hm)

theorem Typed.reordered {k : JoinKind} {on : CellFn} {l r : Den} {ts us : List SqlType} (hl : l.Typed ts) (hr : r.Typed us) :
    ∀ c ∈ Den.reordered k us.length on l r, CellsTyped c (ts ++ us) := by
  have hr' : ∀ b ∈ r.rows.map Row.full ++ r.late, CellsTyped b us := fun b hb => (List.mem_append.1 hb).elim (hr.full b) (hr.late b)
  intro c hc
  unfold Den.reordered at hc
  split at hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc; exact partners_typed (hl.full a ha) hr.late c hc
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc; exact partners_typed (hl.late a ha) hr' c hc
  · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_append.1 hc with hc | hc
    · exact partners_typed (hl.late a ha) hr.full c hc
    · split at hc
      · rw [List.mem_singleton.1 hc]; exact (hl.late a ha).append (cellsTyped_nulls us)
      · cases hc
  · cases hc

theorem Typed.join {k : JoinKind} {on : CellFn} {gl gr : Bool} {part : Nat → Part} {j : Bool} {l r : Den} {ts us : List SqlType} (hl : l.Typed ts)
    (hr : r.Typed us) : (join k ts.length us.length on gl gr part j l r).Typed (ts ++ us) := by
  have hj := Typed.reordered (k := k) (on := on) hl hr
  have hl := hl.settle (l.ok && r.ok && (pairs l.rows r.rows).all fun x => (on (Row.full x)).ok) (part 1)
  have hr := hr.settle (l.ok && r.ok && (pairs l.rows r.rows).all fun x => (on (Row.full x)).ok) (part 2)
  refine typed_iff.2 ⟨fun x hx => ?_, fun c hc => ?_,
    fun c hc => (List.mem_append.1 hc).elim (onCells_typed hl hr c) (padded_typed hl hr c)⟩
  · simp only [Den.join, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, hx⟩ | hx
    · unfold leftRows at hx
      split at hx
      · rw [List.mem_singleton.1 hx]; exact (hl.rows a ha).append (nulls_typed us)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (hl.rows a ha).append (hr.rows b (List.mem_filter.1 hb).1)
    · split at hx
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (nulls_typed ts).append (hr.rows b (List.mem_filter.1 hb).1)
      · cases hx
  · have hc := ((part 0).sub _).subset hc
    split at hc
    · exact hj c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      refine fillL_typed us ?_
      rcases List.mem_append.1 hx with hx | hx
      · split at hx
        · cases hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          exact cellsTyped_full.2 (hl.rows a (List.mem_filter.1 ha).1)
      · exact hl.late x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      refine fillR_typed ts ?_
      rcases List.mem_append.1 hx with hx | hx
      · split at hx
        · cases hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          exact cellsTyped_full.2 (hr.rows a (List.mem_filter.1 ha).1)
      · exact hr.late x hx

theorem Typed.union {l r : Den} {ts : List SqlType} (hl : l.Typed ts) (hr : r.Typed ts) : (union l r).Typed ts :=
  typed_iff.2 ⟨fun x hx => (List.mem_append.1 hx).elim (hl.rows x) (hr.rows x),
    fun x hx => (List.mem_append.1 hx).elim (hl.late x) (hr.late x),
    fun x hx => (List.mem_append.1 hx).elim (hl.lone x) (hr.lone x)⟩

theorem Typed.distinct {d : Den} {ts : List SqlType} (h : d.Typed ts) (part : Part) : (distinct part d).Typed ts :=
  typed_iff.2 ⟨fun x hx => h.rows x (List.mem_eraseDups.1 hx),
    fun x hx => h.late x (List.mem_eraseDups.1 ((part.sub _).subset hx)),
    fun x hx => (List.mem_append.1 hx).elim (h.late x) (h.lone x)⟩

theorem Typed.limit {d : Den} {ts : List SqlType} (h : d.Typed ts) (order : List CellFn) (dirs : List Dir) (n : Span)
    (sh : Shuffle Row) (part : Nat → Part) : (limit order dirs n sh part d).Typed ts := by
  have h := h.settle (d.ready order) (part 1)
  have hs : ∀ r ∈ sorted (rowOf order) dirs sh (d.settle (d.ready order) (part 1)).rows, r.Typed ts := fun r hr =>
    h.rows r ((sorted_perm _ _ _ _).mem_iff.1 hr)
  have he : ∀ c ∈ (n.rest (sorted (rowOf order) dirs sh (d.settle (d.ready order) (part 1)).rows)).map Row.full ++
      (d.settle (d.ready order) (part 1)).late, CellsTyped c ts := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc; exact cellsTyped_full.2 (hs r (Span.mem_rest hr))
    · exact h.late c hc
  exact typed_iff.2 ⟨fun r hr => hs r (Span.mem_cut hr), fun c hc => he c (((part 0).sub _).subset hc),
    fun c hc => (List.mem_append.1 hc).elim (he c) (h.lone c)⟩

theorem cell_append {c : Cells} {ts : List SqlType} {v : Cell} {t : SqlType} (h : CellsTyped c ts)
    (hv : ∀ x, v = some x → x.HasType t) : CellsTyped (c ++ [v]) (ts ++ [t]) := h.append ⟨hv, trivial⟩

theorem Typed.append {d : Den} {ts : List SqlType} {t : SqlType} (h : d.Typed ts) {one : Nat → Cells → EDen}
    {more : Nat → Cells → List Cell} (h1 : ∀ i c, CellsTyped c ts → (one i c).Typed t)
    (h2 : ∀ i c, CellsTyped c ts → ∀ v ∈ more i c, ∀ x, v = some x → x.HasType t) (part : Nat → Part) (place : Nat → Nat) :
    (append one more part place d).Typed (ts ++ [t]) := by
  have hs := h.settle (d.ok && d.rows.zipIdx.all fun x => (one x.2 x.1.full).ok) (part 1)
  refine typed_iff.2 ⟨fun r hr => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have hx := hs.rows _ (List.fst_mem_of_mem_zipIdx hx)
    exact hx.append ⟨Datum.optHasType_iff.2 (h1 _ _ (cellsTyped_full.2 hx)).val, trivial⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have hx := hs.late _ (List.fst_mem_of_mem_zipIdx hx)
    exact cell_append hx (h1 _ _ hx).cell
  · simp only [Den.append, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons] at hc
    rcases hc with (⟨x, hx, v, hv, rfl⟩ | ⟨x, hx, v, hv, rfl⟩) | ⟨x, hx, rfl⟩
    · have hx := hs _ (List.fst_mem_of_mem_zipIdx hx)
      rcases hv with rfl | hv
      · exact cell_append hx (h1 _ _ hx).cell
      · exact cell_append hx (h2 _ _ hx v hv)
    · have hx := cellsTyped_full.2 (h.rows _ (List.fst_mem_of_mem_zipIdx hx))
      exact cell_append hx (h2 _ _ hx v hv)
    · exact (hs x hx).append (cellsTyped_absent [t])

theorem onCellRows_typed {env : Env} {o : Cells} {os ts us : List SqlType} {t : SqlType} (ho : CellsTyped o os)
    {args : List Expr} (ha : Expr.types? os ts args = some us) {run : List Row → EDen} {g : List Cells}
    (hg : ∀ c ∈ g, CellsTyped c ts) (hr : ∀ rows, (∀ r ∈ rows, r.Typed us) → rows.length = g.length → (run rows).Typed t) :
    (onCellRows (exprsOf env o args) run g).Typed t := by
  unfold onCellRows
  split
  · rename_i rows h
    refine hr rows (fullRows_typed (fun c hc => ?_) h) (by simpa using fullRows_length h)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact cellsOf_typed ho (hg x hx) ha
  · exact .none

theorem Typed.apart {d : Den} {ts : List SqlType} (h : d.Typed ts) (us : List SqlType) :
    ∀ c ∈ d.reach.map (· ++ absent us.length), CellsTyped c (ts ++ us) := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact (h x hx).append (cellsTyped_absent us)

theorem elems_typed {v : Value} {t : SqlType} (h : v.HasType (.array t)) : ∀ r ∈ elems v, r.Typed [t, .int64] := by
  rcases h.cases with rfl | ⟨x, rfl, hx⟩
  · simp [elems]
  · cases x <;> simp only [Datum.HasType] at hx
    rename_i xs
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have hy := List.mk_mem_zipIdx_iff_getElem?.1 hy
    refine ⟨Datum.optHasType_iff.2 (allHaveType_get hx.2 hy), Datum.optHasType_iff.2 (hasType_some.2 ?_), trivial⟩
    have := (List.getElem?_eq_some_iff.1 hy).1
    have hl := hx.1
    simp only [Datum.HasType, InInt64, int64Min, int64Max] at hl ⊢
    omega

theorem leftRows_typed {outer : Bool} {a : Row} {ts us : List SqlType} {bs : List Row} (ha : a.Typed ts)
    (hb : ∀ r ∈ bs, r.Typed us) : ∀ r ∈ leftRows outer us.length a bs, r.Typed (ts ++ us) := by
  intro r hr
  unfold leftRows at hr
  split at hr
  · rw [List.mem_singleton.1 hr]; exact ha.append (nulls_typed us)
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.1 hr; exact ha.append (hb b hm)

theorem Typed.unnest {env : Env} {o : Cells} {os ts : List SqlType} {t : SqlType} (ho : CellsTyped o os) {d : Den}
    (h : d.Typed ts) {e : Expr} (he : e.type? os ts = some (.array t)) (outer gone : Bool) (part : Nat → Part) :
    (unnest (e.eval env o) outer gone part d).Typed (ts ++ [t, .int64]) := by
  have hs := h.settle (d.ready [e.eval env o]) (part 1)
  have hc : ∀ c, CellsTyped c ts → ∀ x ∈ unnestCells (e.eval env o) outer c, CellsTyped x (ts ++ [t, .int64]) := by
    intro c hc x hx
    unfold unnestCells at hx
    split at hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hc.append (cellsTyped_full.2 (leftRows_typed (ts := []) (us := [t, .int64]) (a := []) trivial
        (elems_typed (e.eval_typed env ho hc he).val) y hy))
    · cases hx
  refine typed_iff.2 ⟨fun r hr => ?_, fun c hm => ?_, fun c hm => ?_⟩
  · obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
    exact leftRows_typed (us := [t, .int64]) (hs.rows x hx)
      (elems_typed (e.eval_typed env ho (cellsTyped_full.2 (hs.rows x hx)) he).val) r hr
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm; exact hc x (hs.late x hx) c hm
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
        exact hc x ((List.mem_append.1 hx).elim (hs.late x) (hs.lone x)) c hm
      · exact hs.apart [t, .int64] c hm
    · split at hm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        exact (hs x hx).append (cellsTyped_nulls [t, .int64])
      · cases hm

theorem Typed.agg {env : Env} {o : Cells} {os ts ks us : List SqlType} (ho : CellsTyped o os) {d : Den} (h : d.Typed ts)
    {keys : List Expr} (hk : Expr.types? os ts keys = some ks) {aggs : AggSpec} (hl : aggs.length = us.length)
    (h1 : ∀ i g, (∀ r ∈ g, r.Typed ts) → Row.Typed ((aggs.kept i g).map (·.val)) us)
    (h2 : ∀ i g, (∀ c ∈ g, CellsTyped c ts) → CellsTyped ((aggs.early i g).map (·.cell)) us)
    (part : Nat → Part) (place : Nat → Nat) : (Den.agg (exprsOf env o keys) aggs part place d).Typed (ks ++ us) := by
  have hs := h.settle (d.ready (exprsOf env o keys ++ aggs.args)) (part 1)
  have he : ∀ c ∈ (Den.agg (exprsOf env o keys) aggs part place d).late, CellsTyped c (ks ++ us) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hx := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨⟨z, hz, he⟩, -⟩ := mem_groups hx
    rw [← he]
    exact (cellsOf_typed ho (hs.late z hz) hk).append
      (h2 _ _ fun c hc => hs.late c ((groups_sublist hx).subset hc))
  refine typed_iff.2 ⟨fun r hr => ?_, he, fun c hc => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hx := List.fst_mem_of_mem_zipIdx hx
    split at hx
    · unfold keptGroups at hx
      split at hx
      · rename_i hn
        rw [List.mem_singleton.1 hx]
        have : keys = [] := by simpa [exprsOf] using hn
        subst this
        cases hk
        exact h1 _ _ hs.rows
      · obtain ⟨⟨z, hz, he⟩, -⟩ := mem_groups hx
        rw [← he]
        exact (rowOf_typed ho (hs.rows z hz) hk).append (h1 _ _ fun r hr => hs.rows r ((groups_sublist hx).subset hr))
    · cases hx
  · rcases List.mem_append.1 hc with hc | hc
    · exact he c hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      rw [hl]
      exact (cellsOf_typed ho (hs x hx) hk).append (cellsTyped_absent us)

theorem Typed.window {d : Den} {ts : List SqlType} {t : SqlType} (h : d.Typed ts) {keys order : List CellFn} {dirs : List Dir}
    {args : List CellFn} {run : Nat → List Row → Nat → EDen} {sh : Nat → Shuffle Row} {sh' : Nat → Shuffle Cells}
    (h1 : ∀ j (g : List Row) i, (∀ r ∈ g, r.Typed ts) → i < g.length → (run j (g.map (rowOf args)) i).Typed t)
    (h2 : ∀ j g i, (∀ c ∈ g, CellsTyped c ts) → i < g.length → (onCellRows args (run j · i) g).Typed t)
    (part : Nat → Part) (place : Nat → Nat) : (Den.window keys order dirs args run sh sh' part place d).Typed (ts ++ [t]) := by
  have hs := h.settle (d.ready (keys ++ order ++ args)) (part 1)
  have he : ∀ c ∈ (Den.window keys order dirs args run sh sh' part place d).late, CellsTyped c (ts ++ [t]) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, k, g, i, hg, hi, hv⟩ := mem_windowOf hx
    rw [hv]
    exact cell_append (hs.late _ (sorted_group hg _ (List.mem_of_getElem? hi)))
      (h2 _ _ _ (fun c hc => hs.late c (sorted_group hg c hc)) (List.getElem?_eq_some_iff.1 hi).1).cell
  refine typed_iff.2 ⟨fun r hr => ?_, he, fun c hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨j, k, g, i, hg, hi, hv⟩ := mem_windowOf hx
    rw [hv]
    exact (hs.rows _ (sorted_group hg _ (List.mem_of_getElem? hi))).append ⟨Datum.optHasType_iff.2
      (h1 _ _ _ (fun r hr => hs.rows r (sorted_group hg r hr)) (List.getElem?_eq_some_iff.1 hi).1).val, trivial⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact he c hc
    · exact hs.apart [t] c hc

/-- The columns a function reads have the types of the contract. -/
theorem argCells_typed {c : Cells} {ts : List SqlType} (h : CellsTyped c ts) : ∀ {is : List Nat} {js : List SqlType},
    is.map (ts[·]?) = js.map some → CellsTyped (is.map (c.getD · (some none))) js
  | [], [], _ => trivial
  | [], _ :: _, e | _ :: _, [], e => by cases e
  | i :: is, j :: js, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    refine ⟨?_, argCells_typed h e.2⟩
    obtain ⟨x, hx, ht⟩ := h.get e.1
    simpa [List.getD_eq_getElem?_getD, hx] using ht

theorem argRow?_typed {c : Cells} {ts js : List SqlType} {is : List Nat} {r : Row} (h : CellsTyped c ts)
    (e : is.map (ts[·]?) = js.map some) (hr : argRow? is c = some r) : r.Typed js := fullRow_typed (argCells_typed h e) hr

theorem argRow_typed {r : Row} {ts js : List SqlType} {is : List Nat} (h : r.Typed ts)
    (e : is.map (ts[·]?) = js.map some) : (argRow is r).Typed js := argRow?_typed (cellsTyped_full.2 h) e (argRow_full is r)

theorem Typed.rowwise {d : Den} {ts us js : List SqlType} (h : d.Typed ts) {is : List Nat} (e : is.map (ts[·]?) = js.map some)
    {ext : Nat → Row → Except Err Table}
    (he : ∀ i r, r.Typed js → ∀ x ∈ outRows (ext i r), x.Typed us) (place : Nat → Nat) :
    (rowwise is us.length ext place d).Typed (ts ++ us) := by
  have hc : ∀ i c, CellsTyped c ts → ∀ x ∈ rowwiseCells is ext i c, CellsTyped x (ts ++ us) := by
    intro i c hc x hx
    unfold rowwiseCells at hx
    split at hx
    · rename_i r hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hc.append (cellsTyped_full.2 (he _ _ (argRow?_typed hc e hr) y hy))
    · cases hx
  refine typed_iff.2 ⟨fun r hr => ?_, fun c hm => ?_, fun c hm => ?_⟩
  · obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have hx := h.rows _ (List.fst_mem_of_mem_zipIdx hx)
    exact hx.append (he _ _ (argRow_typed hx e) y hy)
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
    exact hc _ _ (h.late _ (List.fst_mem_of_mem_zipIdx hx)) c hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
      exact hc _ _ (h _ (List.fst_mem_of_mem_zipIdx hx)) c hm
    · exact h.apart us c hm

theorem Typed.table {d : Den} {ts us : List SqlType} (h : d.Typed ts) {ext : Nat → List Row → Except Err Table}
    (he : ∀ i t, (∀ r ∈ t, r.Typed ts) → ∀ x ∈ outRows (ext i t), x.Typed us) (place : Nat → Nat) :
    (Den.table ext place d).Typed us := by
  have h2 : ∀ c ∈ (Den.table ext place d).late, CellsTyped c us := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    refine cellsTyped_full.2 ?_
    split at hr
    · rename_i r' rs hf; exact he _ _ (fullRows_typed h.late hf) r hr
    · cases hr
  refine typed_iff.2 ⟨fun r hr => ?_, h2, h2⟩
  simp only [Den.table] at hr
  split at hr
  · exact he _ _ h.rows r hr
  · cases hr

theorem Typed.subVal {s : Den} {k : SubKind} {us : List SqlType} {t : SqlType} (h : s.Typed us)
    (hk : (k = .exists ∧ t = .bool) ∨ (k = .scalar ∧ us = [t])) : (subVal k s).Typed t := by
  unfold Den.subVal
  split
  · exact .none
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hasType_some.2 trivial, fun h => nomatch h⟩
    · dsimp only
      split
      · exact ⟨Value.null_hasType _, fun h => nomatch h⟩
      · rename_i r hr
        obtain ⟨v, rfl, hv⟩ := typed_one (h.rows r (by simp [hr]))
        exact ⟨hv, fun h => nomatch h⟩
      · exact .none

theorem Typed.subMore {s : Den} {k : SubKind} {us : List SqlType} {t : SqlType} (h : s.Typed us)
    (hk : (k = .exists ∧ t = .bool) ∨ (k = .scalar ∧ us = [t])) : ∀ v ∈ subMore k s, ∀ x, v = some x → x.HasType t := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nofun
  · intro v hv x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    have := h c hc
    match c, this with
    | [y], this => exact this.1 x hx

end Den

/-! ### Aggregates, window functions and external calls -/

theorem firstCol_typed {rows : List Row} {t : SqlType} (h : ∀ r ∈ rows, r.Typed [t]) : ∀ v ∈ firstCol rows, v.HasType t := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  obtain ⟨x, rfl, hx⟩ := typed_one (h r hr)
  exact hx

theorem headD_typed {vs : List Value} {t : SqlType} (h : ∀ v ∈ vs, v.HasType t) : (vs.headD none).HasType t := by
  cases vs with
  | nil => exact Value.null_hasType _
  | cons v vs => exact h v List.mem_cons_self

theorem sizeDen_typed (k : SizeKind) (n : Nat) : (sizeDen k n).Typed .int64 := by
  unfold sizeDen; split
  · exact ⟨hasType_some.2 ‹_›, fun h => nomatch h⟩
  · exact .none

theorem sumDen_typed (vs : List Value) : (sumDen vs).Typed .int64 := by
  unfold sumDen
  simp only
  split
  · exact .none
  · split
    · exact ⟨Value.null_hasType _, fun h => nomatch h⟩
    · refine ⟨?_, fun h => ?_⟩
      · dsimp only; split
        · exact hasType_some.2 ‹_›
        · exact Value.null_hasType _
      · simpa using h

variable {D : Decls} {w : World} {db : Database}

theorem orderedCol_mem {dirs : List Dir} {limit : Option Nat} {rows : List Row} {v : Value}
    (h : v ∈ orderedCol dirs limit rows) : v ∈ firstCol rows := by
  have : v ∈ firstCol (sortBy (fun a b => keysLe dirs a.tail b.tail) rows) := by
    unfold orderedCol at h; simp only at h; split at h
    · exact List.mem_of_mem_take h
    · exact h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 this
  exact List.mem_map_of_mem ((sortBy_perm _ _).mem_iff.1 hr)

theorem firstCol_head {rows : List Row} {t : SqlType} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed (t :: ts)) :
    ∀ v ∈ firstCol rows, v.HasType t := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  match r, h r hr with
  | _ :: _, h => exact Datum.optHasType_iff.1 h.1

theorem AggFn.run_typed (hw : w.Conforms D.contracts) {a : AggFn} {ts : List SqlType} {t : SqlType} (ha : a.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) : (a.run w s ord rows).Typed t := by
  have pure : ∀ {v : Value} {t : SqlType}, v.HasType t → (EDen.pure v).Typed t := fun h => ⟨h, fun h => nomatch h⟩
  induction a generalizing ts ord rows <;> simp only [AggFn.type?] at ha <;>
    have ho : ∀ r ∈ ord.run rows, r.Typed ts := fun r hr => h r ((ord.perm rows).mem_iff.1 hr)
  case of m a ih =>
    split at ha
    · rename_i hm
      simp only [AggFn.run, hm.2, Bool.false_eq_true, ↓reduceIte]
      have h1 := ih ha ord.still (rows := m.apply (a.given m (ord.free []) (ord.run rows))) (AggMods.apply_typed fun r hr => ho r (AggFn.given_mem hr))
      exact ⟨h1.1, h1.2⟩
    · cases ha
  case lib f => exact ⟨(f.ok.typed ha ho).1, (f.ok.typed ha ho).2⟩
  case ext f consts =>
    split at ha
    · rename_i c hc
      split at ha
      · split at ha
        · rename_i ps r hform
          split at ha <;> cases ha
          rename_i hp; subst hp
          refine oneValue_typed fun u hu => ?_
          have := D.answer hw hc s ⟨consts, ord.run rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact ho, by simp [hform, Form.oneRow]⟩
          rw [hu] at this
          have hs := this.1
          simp only [Contract.Shape, hform, Form.output] at hs
          exact ⟨hs.2, hs.1⟩
        · cases ha
      · cases ha
    · cases ha
  case min | max =>
    split at ha
    · split at ha <;> cases ha
      refine pure (headD_typed fun v hv => ?_)
      exact firstCol_typed ho v (List.mem_filter.1 ((sortBy_perm _ _).mem_iff.1 hv)).1
    · cases ha
  case anyValue =>
    split at ha <;> cases ha
    exact pure (headD_typed fun v hv => firstCol_typed ho v (List.mem_filter.1 hv).1)
  case arrayAggBy limit dirs =>
    split at ha <;> (try split at ha) <;> cases ha
    simp only [AggFn.run]
    split
    · exact pure (Value.null_hasType _)
    · split
      · refine pure (hasType_some.2 ⟨‹_›, allHaveType_iff.2 fun v hv => ?_⟩)
        exact firstCol_head ho v (orderedCol_mem hv)
      · exact .none
  case stringAgg sep limit dirs =>
    split at ha <;> (try split at ha) <;> cases ha
    refine pure ?_
    unfold joinText
    split
    · exact Value.null_hasType _
    · exact hasType_some.2 trivial
  case arrayAgg =>
    split at ha <;> (try split at ha) <;> cases ha
    simp only [AggFn.run]
    split
    · exact pure (Value.null_hasType _)
    · split
      · exact pure (hasType_some.2 ⟨‹_›, allHaveType_iff.2 (firstCol_typed ho)⟩)
      · exact .none
  all_goals (try split at ha) <;> (try split at ha) <;> cases ha
  all_goals first
    | exact sizeDen_typed _ _
    | exact sumDen_typed _

theorem WinFn.run_typed (hw : w.Conforms D.contracts) {f : WinFn} {ts : List SqlType} {t : SqlType} (hf : f.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) (i : Nat) :
    (f.run w s ord rows i).Typed t := by
  cases f <;> simp only [WinFn.type?] at hf
  case whole a => exact a.run_typed hw hf s _ h
  case frame a args fr dirs => exact a.run_typed hw (WinFn.frame_type (D := D) hf).2.2 s _ (frameOf_typed h)
  case pos f args fr dirs =>
    refine ⟨?_, PosFn.run_ran⟩
    have hf := (WinFn.pos_type (D := D) hf).2
    simp only [WinFn.run, PosFn.run]
    split
    · split
      · rename_i n hn
        cases PosFn.number_int hf hn
        exact (sizeDen_typed _ _).1
      · exact PosFn.value_typed hf (winArgs_typed h) _ ‹_›
    · exact Value.null_hasType _
  case ext f consts =>
    split at hf
    · rename_i c hc
      split at hf
      · split at hf
        · rename_i ps r hform
          split at hf <;> cases hf
          rename_i hp; subst hp
          have := D.answer hw hc s ⟨consts, rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact h, by simp [hform, Form.oneRow]⟩
          show EDen.Typed (match w.ext s f ⟨consts, rows⟩ with
            | .ok t => match t[i]? with
              | some [v] => .pure v
              | _ => ⟨none, false, [.typeMismatch]⟩
            | .error _ => ⟨none, false, [.external]⟩) _
          split
          · rename_i u hu
            rw [hu] at this
            have hs := this.1
            simp only [Contract.Shape, hform, Form.output] at hs
            split
            · rename_i v hv
              obtain ⟨x, hx, hv⟩ := typed_one (hs.1 _ (List.mem_of_getElem? hv))
              cases hx
              exact ⟨hv, fun h => nomatch h⟩
            · exact .none
          · exact .none
        · cases hf
      · cases hf
    · cases hf
  case lag =>
    split at hf <;> cases hf
    refine ⟨?_, fun h => nomatch h⟩
    show Value.HasType (if _ then _ else _) _
    split
    · exact Value.null_hasType _
    · cases hr : rows[i - 1]? with
      | none => exact Value.null_hasType _
      | some r => exact firstCol_typed h _ (List.mem_map_of_mem (List.mem_of_getElem? hr))
  case lead =>
    split at hf <;> cases hf
    refine ⟨?_, fun h => nomatch h⟩
    show Value.HasType (((rows[i + 1]?).map (·.headD none)).getD none) _
    cases hr : rows[i + 1]? with
    | none => exact Value.null_hasType _
    | some r => exact firstCol_typed h _ (List.mem_map_of_mem (List.mem_of_getElem? hr))
  all_goals split at hf <;> cases hf
  all_goals first
    | exact sizeDen_typed _ _
    | exact sumDen_typed _

/-- An external function that gives one value, called with typed arguments. -/
theorem scalar_typed (hw : w.Conforms D.contracts) {f : Callee} {c : Contract} {consts : Row} {ps : List SqlType} {r : SqlType}
    (hc : D.contract? f = some c) (hform : c.form = .scalar ps r) (ht : consts.Typed c.consts) (s : Site) (i : Nat) {x : Row}
    (hx : x.Typed ps) : (oneValue (extRun w f consts s i [x])).Typed r := by
  refine oneValue_typed fun u hu => ?_
  have := D.answer hw hc ((s.at 1).at i) ⟨consts, [x]⟩ ⟨ht, by rw [hform]; simpa [Form.input] using hx, fun _ => rfl⟩
  rw [show w.ext ((s.at 1).at i) f ⟨consts, [x]⟩ = .ok u from hu] at this
  have hs := this.1
  simp only [Contract.Shape, hform, Form.output] at hs
  exact ⟨hs.2, hs.1⟩

/-- The rows an external table function returns. -/
theorem outRows_typed (hw : w.Conforms D.contracts) {f : Callee} {c : Contract} {consts : Row}
    (hc : D.contract? f = some c) (s : Site) (i : Nat) {rows : List Row} (ht : c.TypedArgs ⟨consts, rows⟩) :
    ∀ x ∈ Den.outRows (extRun w f consts s i rows), x.Typed c.form.output := by
  intro x hx
  have := D.answer hw hc ((s.at 1).at i) _ ht
  unfold extRun at hx
  cases hu : w.ext ((s.at 1).at i) f ⟨consts, rows⟩ with
  | error e => rw [hu] at hx; cases hx
  | ok u => rw [hu] at hx this; exact this.1.1 x hx

theorem aggSpec_typed (hw : w.Conforms D.contracts) {os ts : List SqlType} {o : Cells} (ho : CellsTyped o os) (ch : Choice)
    (s : Site) : ∀ {aggs : List AggCall} {us : List SqlType}, aggTypes? D os ts aggs = some us →
    ∀ (k n i : Nat), (∀ g : List Row, (∀ r ∈ g, r.Typed ts) → Row.Typed (((aggs.zipIdx k).map fun a =>
        (a.1.fn.run w ((s.at (1 + a.2)).at i) (ch.here.order (i * n + a.2)) (g.map (rowOf (exprsOf w.env o a.1.args))))).map (·.val)) us) ∧
      ∀ g : List Cells, (∀ c ∈ g, CellsTyped c ts) → CellsTyped (((aggs.zipIdx k).map fun a =>
        Den.onCellRows (exprsOf w.env o a.1.args)
          (a.1.fn.run w ((s.at (1 + a.2)).at i) (ch.here.order (i * n + a.2)) ·) g).map (·.cell)) us
  | [], us, h, k, n, i => by cases h; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | a :: aggs, us, h, k, n, i => by
    simp only [aggTypes?] at h
    split at h
    · rename_i t us' ha hr
      cases h
      obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨h1, h2⟩ := aggSpec_typed hw ho ch s hr (k + 1) n i
      refine ⟨fun g hg => ⟨Datum.optHasType_iff.2 (a.fn.run_typed hw hat _ _ fun r hr => ?_).val, h1 g hg⟩,
        fun g hg => ⟨(Den.onCellRows_typed ho has hg fun rows hr _ => a.fn.run_typed hw hat _ _ hr).cell, h2 g hg⟩⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact rowOf_typed ho (hg x hx) has
    · cases h

theorem aggTypes?_length {os ts : List SqlType} : ∀ {aggs : List AggCall} {us : List SqlType}, aggTypes? D os ts aggs = some us →
    aggs.length = us.length
  | [], us, h => by cases h; rfl
  | a :: aggs, us, h => by
    simp only [aggTypes?] at h
    split at h
    · rename_i hr; cases h; simp [aggTypes?_length hr]
    · cases h

/-- What a query gives over no row has the types of the query. -/
theorem Rel.hollow_typed {w : World} (hw : w.Conforms D.contracts) : ∀ (q : Rel) {os ts : List SqlType}, q.type? D os = some ts →
    ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → ∀ c ∈ q.hollow w ch s o, CellsTyped c ts
  | .filter p q, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact q.hollow_typed hw hq _ _ ho c (List.mem_filter.1 hc).1
    · cases h
  | .project es q, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      exact cellsOf_typed ho (q.hollow_typed hw hq _ _ ho x hx) h
    · cases h
  | .agg [] aggs q, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us hk ha
        cases hk
        split at h <;> cases h
        rw [Rel.hollow] at hc
        cases List.mem_singleton.1 hc
        have := (aggSpec_typed hw ho ch s ha 0 aggs.length 1).2 _ (q.hollow_typed hw hq (ch.kid 0) (s.at 0) ho)
        simp only [Den.AggSpec.early, aggSpec, List.map_map] at this ⊢; exact this
      · cases h
    · cases h
  | .distinct q, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact q.hollow_typed hw hq _ _ ho c hc
    · cases h
  | .limit order m q, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · split at h <;> cases h
        exact q.hollow_typed hw hq _ _ ho c (Span.mem_cut hc)
      · cases h
    · cases h
  | .union l r, os, ts, h, ch, s, o, ho, c, hc => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr
      split at h <;> cases h
      rename_i he; subst he
      exact (List.mem_append.1 hc).elim (l.hollow_typed hw hl _ _ ho c) (r.hollow_typed hw hr _ _ ho c)
    · cases h
  | .agg (_ :: _) _ _, _, _, _, _, _, _, _, _, hc | .scan _, _, _, _, _, _, _, _, _, hc | .values _ _, _, _, _, _, _, _, _, _, hc
  | .join _ _ _ _ _ _, _, _, _, _, _, _, _, _, hc | .window _ _ _ _ _, _, _, _, _, _, _, _, _, hc | .unnest _ _ _, _, _, _, _, _, _, _, _, hc
  | .apply _ _ _ _, _, _, _, _, _, _, _, _, hc | .call _ _ _ _, _, _, _, _, _, _, _, _, hc | .rowwise _ _ _ _ _, _, _, _, _, _, _, _, _, hc
  | .table _ _ _, _, _, _, _, _, _, _, _, hc | .recur _ _ _, _, _, _, _, _, _, _, _, hc => by simp [Rel.hollow] at hc

theorem subGone_typed {w : World} (hw : w.Conforms D.contracts) {k : SubKind} {sub : Rel} {os us : List SqlType} {t : SqlType}
    (h : sub.type? D os = some us) (hk : (k = .exists ∧ t = .bool) ∨ (k = .scalar ∧ us = [t])) {ch : Choice} {s : Site} {o : Cells}
    (ho : CellsTyped o os) : ∀ v ∈ subGone w k sub ch s o, ∀ x, v = some x → x.HasType t := by
  intro v hv x hx
  unfold subGone at hv
  split at hv
  · have hv := List.mem_singleton.1 hv
    subst hv
    have hh := sub.hollow_typed hw h ch s ho
    generalize sub.hollow w ch s o = rows at hx hh
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases rows <;> cases hx <;> exact hasType_some.2 trivial
    · cases rows with
      | nil => cases hx; exact Value.null_hasType _
      | cons c rows =>
        have := hh c List.mem_cons_self
        match c, this with
        | [y], this => exact this.1 x hx
  · cases hv

/-- `Rel.den_typed` for tables of which the rows are typed only, such as the working table of a recursion. -/
theorem Rel.den_given {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → (q.den w db ch s o).Typed ts
  | .scan n, os, ts, h, ch, s, o, ho => by
    obtain ⟨t, ht, hr⟩ := hdb n ts h
    unfold Rel.den; rw [ht]
    exact Den.typed_iff.2 ⟨fun r hm => hr r (((ch.here.order 0).perm t).mem_iff.1 hm), nofun, nofun⟩
  | .values us rows, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h <;> cases h
    exact Den.typed_iff.2 ⟨‹_›, nofun, nofun⟩
  | .filter p q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact (q.den_given hw hdb hq _ _ ho).filter _ _
    · cases h
  | .project es q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; exact (q.den_given hw hdb hq _ _ ho).project ho h _
    · cases h
  | .join k wl wr on l r, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr
      split at h <;> cases h
      rename_i hc
      obtain ⟨rfl, rfl, -⟩ := hc
      exact (l.den_given hw hdb hl _ _ ho).join (r.den_given hw hdb hr _ _ ho)
    · cases h
  | .agg keys aggs q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us hk ha
        split at h <;> cases h
        refine (q.den_given hw hdb hq _ _ ho).agg ho hk (by simp [aggSpec, aggTypes?_length ha]) (fun i g hg => ?_)
          (fun i g hg => ?_) _ _
        · have := (aggSpec_typed hw ho ch s ha 0 aggs.length i).1 g hg
          simp only [Den.AggSpec.kept, aggSpec, List.map_map] at this ⊢; exact this
        · have := (aggSpec_typed hw ho ch s ha 0 aggs.length i).2 g hg
          simp only [Den.AggSpec.early, aggSpec, List.map_map] at this ⊢; exact this
      · cases h
    · cases h
  | .window part order f args q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us t hk hu hf
        split at h <;> cases h
        obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 hf
        refine (q.den_given hw hdb hq _ _ ho).window (fun j g i hg _ => ?_) (fun j g i hg _ => ?_) _ _
        · refine f.run_typed hw hat _ _ (fun r hr => ?_) i
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
          exact rowOf_typed ho (hg x hx) has
        · exact Den.onCellRows_typed ho has hg fun rows hr _ => f.run_typed hw hat _ _ hr i
      · cases h
    · cases h
  | .unnest e outer q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact (q.den_given hw hdb hq _ _ ho).unnest ho ‹_› _ _ _
    · cases h
  | .union l r, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr
      split at h <;> cases h
      rename_i he; subst he
      exact (l.den_given hw hdb hl _ _ ho).union (r.den_given hw hdb hr _ _ ho)
    · cases h
  | .distinct q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      exact (q.den_given hw hdb hq _ _ ho).distinct _
    · cases h
  | .limit order n q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · split at h <;> cases h
        exact (q.den_given hw hdb hq _ _ ho).limit _ _ _ _ _
      · cases h
    · cases h
  | .apply k n sub q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · rename_i hn; subst hn
        have key : ∀ {vs : List SqlType} {t : SqlType}, sub.type? D us = some vs →
            ((k = .exists ∧ t = .bool) ∨ (k = .scalar ∧ vs = [t])) →
            ((Rel.apply k us.length sub q).den w db ch s o).Typed (us ++ [t]) := by
          intro vs t hs hk
          have hsub := fun i c (hc : CellsTyped c us) => sub.den_given hw hdb hs (ch.kid (i + 1)) ((s.at 1).at i) hc
          have ha := (q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho).append (fun i c hc => (hsub (i + 1) c hc).subVal hk)
            (more := fun i c => Den.subMore k (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
              subGone w k sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
            (fun i c hc v hv => (List.mem_append.1 hv).elim ((hsub (i + 1) c hc).subMore hk v) (subGone_typed hw hs hk hc v))
            ch.here.part ch.here.place
          refine Den.typed_iff.2 ⟨ha.rows, ha.late, fun c hc => ?_⟩
          rcases List.mem_append.1 hc with hc | hc
          · exact ha.lone c hc
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
            exact Den.cell_append (cellsTyped_absent us) ((hsub 0 _ (cellsTyped_absent us)).subMore hk v hv)
        split at h <;> cases h
        · exact key ‹_› (.inl ⟨rfl, rfl⟩)
        · exact key ‹_› (.inr ⟨rfl, rfl⟩)
      · cases h
    · cases h
  | .call f consts args q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          have := (q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho).append (t := ‹SqlType›)
            (one := callAt w f consts (exprsOf w.env o args) s) (more := fun _ _ => []) (fun i c hc' => ?_) (fun _ _ _ => nofun)
            ch.here.part ch.here.place
          exact Den.typed_iff.2 (Den.typed_iff.1 this)
          show EDen.Typed (match fullRow? _ with | some r => _ | none => _) _
          split
          · rename_i r hr
            exact scalar_typed hw hc hform ‹_› s i (fullRow_typed (cellsOf_typed ho hc' ha) hr)
          · exact .none
        · cases h
      · cases h
    · cases h
  | .rowwise f consts is n q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          obtain ⟨ha, rfl⟩ := ha
          have := (q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho).rowwise ha (us := (‹List (String × SqlType)›).map (·.2))
            (ext := fun i r => extRun w f consts s i [r])
            (fun i r hr => ?_) ch.here.place
          · rw [List.length_map] at this; exact this
          · have := outRows_typed hw hc s i (consts := consts) (rows := [r]) ⟨‹_›, by rw [hform]; simpa [Form.input] using hr, fun _ => rfl⟩
            rwa [hform] at this
        · cases h
      · cases h
    · cases h
  | .table f consts q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          subst ha
          refine (q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho).table (fun i t ht => ?_) ch.here.place
          have ho : ∀ r ∈ (ch.here.order i).run t, r.Typed _ := fun r hr => ht r (((ch.here.order i).perm t).mem_iff.1 hr)
          obtain ⟨e1, e2, e3⟩ := Form.whole_spec hform
          have := outRows_typed hw hc s i (consts := consts) (rows := (ch.here.order i).run t)
            ⟨‹_›, by rw [e1]; exact ho, by simp [e3]⟩
          rwa [e2] at this
        · cases h
      · cases h
    · cases h
  | .recur d b st, os, ts, h, ch, s, o, ho => by
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    rw [Rel.den]
    refine Den.typed_iff.2 ⟨Den.recur_rows_inv (P := fun r => r.Typed ts) (Den.typed_iff.1 (b.den_given hw hdb hb _ _ ho)).1 fun i t ht _ =>
      (Den.typed_iff.1 (st.den_given (D := D.set workName ts) hw (hdb.set ht) hs (ch.kid (i + 1)) ((s.at 1).at i) ho)).1, ?_, ?_⟩
    · rw [Den.recur_late]; nofun
    · rw [Den.recur_lone]; nofun

/-- 題名: 型の付いた問い合わせの結果の行は、早く計算された行も含めて、その型を持つ

**Types are preserved by every plan.** In a world that conforms to the declared contracts
and for tables of the declared types, every row there is — kept or early — has the types of the
plan.

**契約に従う世界で、宣言どおりの型のテーブルに対して、型の付いた実行計画のどの行も（早い行も含めて）、その型を
持つ。** -/
theorem Rel.den_typed (hw : w.Conforms D.contracts) (hdb : D.Fits db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → (q.den w db ch s o).Typed ts := by
  intro q os ts h ch s o ho; exact q.den_given hw hdb.given h ch s ho

/-! ## Risks -/

/-- What is left to prove about one aggregate over the argument rows of a group.

意味: 集計が失敗しないために示すこと。SUM は、足す順序によらず桁あふれしないこと。外部の集計は、行をどの
順序で渡しても、契約の `fails` に当たらないこと。`HAVING MAX`、`HAVING MIN` の付いた集計では、最後に選ばれる行に加えて、値ごとの行の
どの組でも失敗しないこと。ほかの集計には無い。 -/
def AggFn.Safe (D : Decls) (rows : List Row) : AggFn → Prop
  | .sum => InInt64 (posSum (nonNull (firstCol rows))) ∧ InInt64 (negSum (nonNull (firstCol rows)))
  | .ext f consts => ∀ c, D.contract? f = some c → ∀ rows' : List Row, rows'.Perm rows → ¬ c.fails ⟨consts, rows'⟩
  | .of m a => ∀ rows' : List Row, rows'.Perm rows → a.Safe D (m.apply rows') ∧ ∀ g ∈ m.tried rows', a.Safe D g
  | .lib f => f.entry.safe rows
  | _ => True

/-- What is left to prove of a function with modifiers but without `HAVING MAX` or `HAVING MIN`: the function on the rows they leave. -/
theorem AggFn.safe_free {D : Decls} {rows : List Row} {m : AggMods} {a : AggFn} (h : m.having = none)
    (hs : ∀ rows' : List Row, rows'.Perm rows → a.Safe D (m.apply rows')) : (AggFn.of m a).Safe D rows := fun rows' hp =>
  ⟨hs rows' hp, by rw [AggMods.tried_none h]; exact nofun⟩

/-- 意味: ウィンドウ関数が失敗しないために、区画の引数の行について示すこと。 -/
def WinFn.Safe (D : Decls) (rows : List Row) : WinFn → Prop
  | .rowNumber | .lag | .lead => True
  | .sumRows => InInt64 (posSum (nonNull (firstCol rows))) ∧ InInt64 (negSum (nonNull (firstCol rows)))
  | .whole a => a.Safe D rows
  | .ext f consts => ∀ c, D.contract? f = some c → ¬ c.fails ⟨consts, rows⟩
  | .frame a args fr dirs => ∀ i < rows.length, a.Safe D (frameOf args fr dirs rows i)
  | .pos f args _ _ => ∀ r ∈ rows, f.fits (r.take args) = true

/-- What is left to prove about expressions: only those that can fail on some values, on every
row they may be evaluated on.

意味: 式が失敗しないために示すこと。失敗しうる式だけが、評価されうるどの行でもエラーにならないこと。 -/
def ExprsSafe (env : Env) (out : Cells) (es : List Expr) (cs : List Cells) : Prop :=
  ∀ e ∈ es, e.static = false → ∀ c ∈ cs, SizeOnly (e.eval env out c).errs

/-- At most one row whatever the tables contain.

意味: 問い合わせの行が高々 1 つであることが、形だけから分かること。キーの無い集計、LIMIT 1 など。 -/
def Rel.single : Rel → Bool
  | .agg keys _ _ => keys.isEmpty
  | .limit _ n q => decide (n.count ≤ 1) || q.single
  | .filter _ q | .project _ q | .window _ _ _ _ q | .distinct q | .apply _ _ _ q | .call _ _ _ q => q.single
  | .values _ rows => decide (rows.length ≤ 1)
  | _ => false

mutual
/-- The expression has no value without the outer row.

意味: 外側の行が無ければ、式の値が得られないことが、形だけから分かること。 -/
def Expr.stuck : Expr → Bool
  | .outer _ => true
  | .call _ as | .safe _ as => Expr.anyStuck as
  | .ite c _ _ => c.stuck
  | .ifNull a _ => a.stuck
  | .col _ | .lit _ _ | .conn _ _ => false
def Expr.anyStuck : List Expr → Bool
  | [] => false
  | e :: es => e.stuck || Expr.anyStuck es
end

mutual
/-- The condition is TRUE on no row while the outer row is missing. -/
def Expr.waits : Expr → Bool
  | .conn false es => Expr.anyWaits es
  | e => e.stuck
def Expr.anyWaits : List Expr → Bool
  | [] => false
  | e :: es => e.waits || Expr.anyWaits es
end

/-- Without its outer row the subquery keeps no row, whatever the tables contain: a condition
on the outer row, such as `u.k = t.k`, stands on the way of every row.

意味: 外側の行を使う条件があるため、外側の行が無ければサブクエリの行が 1 つも残らないことが、形だけから分かること。
このようなサブクエリは、単独で評価されても「2 行以上」のエラーにならない。 -/
def Rel.waits : Rel → Bool
  | .filter p q => p.waits || q.waits
  | .project _ q | .window _ _ _ _ q | .distinct q | .limit _ _ q | .apply _ _ _ q | .call _ _ _ q => q.waits
  | .agg keys _ q => !keys.isEmpty && q.waits
  | .join .inner _ _ on l r => on.waits || l.waits || r.waits
  | _ => false

/-- **What is left to prove for normal execution**, by the operators of a plan.

意味: 型の付いた実行計画が正常に実行されるために、残る証明の対象。比較、結合、絞り込み、列の選択には何も無い。
桁あふれや 0 除算が起こりうる式、合計、2 行以上になりうるスカラーサブクエリ、失敗しうる外部呼び出しだけが残る。 -/
def Rel.Risks (D : Decls) (w : World) (db : Database) : Rel → Choice → Site → Cells → Prop
  | .scan _, _, _, _ | .values _ _, _, _, _ => True
  | .filter p q, ch, s, out => q.Risks D w db (ch.kid 0) (s.under p.drops) out ∧ ExprsSafe w.env out [p] (q.den w db (ch.kid 0) (s.under p.drops) out).reach
  | .project es q, ch, s, out =>
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧ ExprsSafe w.env out es (q.den w db (ch.kid 0) (s.at 0) out).reach
  | .join k wl wr on l r, ch, s, out =>
    l.Risks D w db (ch.kid 0) (s.left k) out ∧ r.Risks D w db (ch.kid 1) (s.right k) out ∧
      ExprsSafe w.env out [on] (Den.onCells wl wr (l.den w db (ch.kid 0) (s.left k) out).reach
        (r.den w db (ch.kid 1) (s.right k) out).reach)
  | .agg keys aggs q, ch, s, out =>
    let d := q.den w db (ch.kid 0) (s.at 0) out
    let fs := exprsOf w.env out (keys ++ aggs.flatMap (·.args))
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧ ExprsSafe w.env out (keys ++ aggs.flatMap (·.args)) d.reach ∧
      ∀ a ∈ aggs, (d.ready fs = true → ∀ g ∈ Den.keptGroups (exprsOf w.env out keys) d.rows,
          a.fn.Safe D (g.2.map (rowOf (exprsOf w.env out a.args)))) ∧
        ∀ g ∈ Den.groups (cellsOf (exprsOf w.env out keys)) (d.settle (d.ready fs) (ch.here.part 1)).late,
          ∀ rows, fullRows? (g.2.map (cellsOf (exprsOf w.env out a.args))) = some rows → a.fn.Safe D rows
  | .window part order f args q, ch, s, out =>
    let d := q.den w db (ch.kid 0) (s.at 0) out
    let fs := exprsOf w.env out (part ++ order.map (·.1) ++ args)
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧ ExprsSafe w.env out (part ++ order.map (·.1) ++ args) d.reach ∧
      (d.ready fs = true → ∀ g ∈ Den.groups (rowOf (exprsOf w.env out part)) d.rows, ∀ g' : List Row, g'.Perm g.2 →
        f.Safe D (g'.map (rowOf (exprsOf w.env out args)))) ∧
      ∀ g ∈ Den.groups (cellsOf (exprsOf w.env out part)) (d.settle (d.ready fs) (ch.here.part 1)).late,
        ∀ g' : List Cells, g'.Perm g.2 → ∀ rows, fullRows? (g'.map (cellsOf (exprsOf w.env out args))) = some rows →
          f.Safe D rows
  | .unnest e outer q, ch, s, out =>
    q.Risks D w db (ch.kid 0) ((s.at 0).under (!outer)) out ∧ ExprsSafe w.env out [e] (q.den w db (ch.kid 0) ((s.at 0).under (!outer)) out).reach
  | .union l r, ch, s, out => l.Risks D w db (ch.kid 0) (s.at 0) out ∧ r.Risks D w db (ch.kid 1) (s.at 1) out
  | .distinct q, ch, s, out => q.Risks D w db (ch.kid 0) (s.at 0) out
  | .limit order _ q, ch, s, out =>
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧ ExprsSafe w.env out (order.map (·.1)) (q.den w db (ch.kid 0) (s.at 0) out).reach
  | .apply k n sub q, ch, s, out =>
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧
      sub.Risks D w db (ch.kid 1) ((s.at 1).at 0) (absent n) ∧
      (k = .scalar → sub.single = false → sub.waits = false → (sub.den w db (ch.kid 1) ((s.at 1).at 0) (absent n)).ok = true →
        (sub.den w db (ch.kid 1) ((s.at 1).at 0) (absent n)).rows.length ≤ 1) ∧
      ∀ i, ∀ c ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach,
        sub.Risks D w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c ∧
        (k = .scalar → sub.single = false → (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c).ok = true →
          (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c).rows.length ≤ 1)
  | .call f consts args q, ch, s, out =>
    let d := q.den w db (ch.kid 0) (s.at 0) out
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧ ExprsSafe w.env out args d.reach ∧
      ∀ c, D.contract? f = some c → ∀ x ∈ d.reach, ∀ r, fullRow? (cellsOf (exprsOf w.env out args) x) = some r →
        ¬ c.fails ⟨consts, [r]⟩
  | .rowwise f consts is _ q, ch, s, out =>
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧
      ∀ c, D.contract? f = some c → ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∀ r, Den.argRow? is x = some r →
        ¬ c.fails ⟨consts, [r]⟩
  | .table f consts q, ch, s, out =>
    let d := q.den w db (ch.kid 0) (s.at 0) out
    q.Risks D w db (ch.kid 0) (s.at 0) out ∧
      ∀ c, D.contract? f = some c → 
        (d.ok = true → ∀ rows : List Row, rows.Perm d.rows → ¬ c.fails ⟨consts, rows⟩) ∧
        ∀ rows, fullRows? d.late = some rows → ∀ rows' : List Row, rows'.Perm rows → ¬ c.fails ⟨consts, rows'⟩
  -- the base, and every iteration that starts with a new row; none of them near the limit of the iterations
  | .recur d b st, ch, s, out =>
    b.Risks D w db (ch.kid 0) (s.at 0) out ∧ ∀ i seen new, Rel.Turns w db d b st ch s out i seen new → new ≠ [] →
      i + 2 < iterationLimit ∧ st.Risks D w (db.set workName new) (ch.kid (i + 1)) ((s.at 1).at i) out

theorem AggFn.safe_set {D : Decls} {n : String} {ts : List SqlType} : ∀ {a : AggFn} {rows : List Row},
    a.Safe (D.set n ts) rows ↔ a.Safe D rows := by
  intro a
  induction a with
  | «of» m a ih => intro rows; simp only [AggFn.Safe, ih]
  | _ => exact fun {_} => .rfl

theorem WinFn.safe_set {D : Decls} {n : String} {ts : List SqlType} {f : WinFn} {rows : List Row} :
    f.Safe (D.set n ts) rows ↔ f.Safe D rows := by
  cases f <;> first | exact .rfl | simp only [WinFn.Safe, AggFn.safe_set]

/-- The risks do not depend on the declared tables. -/
theorem Rel.risks_set {D : Decls} {w : World} {n : String} {ts : List SqlType} : ∀ {q : Rel} {db : Database} {ch : Choice} {s : Site}
    {out : Cells}, q.Risks (D.set n ts) w db ch s out ↔ q.Risks D w db ch s out := by
  intro q
  induction q with
  | scan | values => exact fun {_ _ _ _} => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr => intro db ch s out; simp only [Rel.Risks, ihl, ihr]
  | apply k n sub q ihs ih => intro db ch s out; simp only [Rel.Risks, ihs, ih]
  | recur d b st ihb ihs => intro db ch s out; simp only [Rel.Risks, ihb, ihs]
  | _ => rename_i ih; intro db ch s out; simp only [Rel.Risks, ih, AggFn.safe_set, WinFn.safe_set, Decls.contract?_set]

theorem AggFn.Safe.errs (hw : w.Conforms D.contracts) {a : AggFn} {ts : List SqlType} {t : SqlType} (ha : a.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) (hs : a.Safe D rows) :
    SizeOnly (a.run w s ord rows).errs := by
  have size : ∀ k n, SizeOnly (sizeDen k n).errs := by
    intro k n; unfold sizeDen; split
    · exact .nil
    · intro e he; exact ⟨k, List.mem_singleton.1 he⟩
  induction a generalizing ts ord rows
  case of m a ih =>
    simp only [AggFn.type?] at ha
    split at ha
    · rename_i hm
      simp only [AggFn.run, hm.2, Bool.false_eq_true, ↓reduceIte]
      have ht : ∀ r ∈ a.given m (ord.free []) (ord.run rows), r.Typed ts := fun r hr => h r ((ord.perm rows).mem_iff.1 (AggFn.given_mem hr))
      have hs : a.Safe D (m.apply (a.given m (ord.free []) (ord.run rows))) ∧ ∀ g ∈ m.tried (a.given m (ord.free []) (ord.run rows)), a.Safe D g := by
        cases a <;> first | exact hs _ (ord.perm rows) | exact ⟨trivial, fun _ _ => trivial⟩
      exact .append (ih ha _ (AggMods.apply_typed ht) hs.1) (.flatMap fun g hg => ih ha _ (AggMods.tried_typed ht hg) (hs.2 g hg))
    · cases ha
  case lib f => exact f.ok.safe ha h hs (ord.perm rows)
  case ext f consts =>
    simp only [AggFn.type?] at ha
    split at ha
    · rename_i c hc
      split at ha
      · split at ha
        · rename_i ps r hform
          split at ha <;> cases ha
          rename_i hp; subst hp
          have := D.answer hw hc s ⟨consts, ord.run rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact fun r hr => h r ((ord.perm rows).mem_iff.1 hr), by simp [hform, Form.oneRow]⟩
          show SizeOnly (oneValue (w.ext s f ⟨consts, ord.run rows⟩)).errs
          cases hu : w.ext s f ⟨consts, ord.run rows⟩ with
          | error e => rw [hu] at this; exact absurd this.2 (hs c hc _ (ord.perm rows))
          | ok u =>
            rw [hu] at this
            have hs := this.1
            simp only [Contract.Shape, hform, Form.output] at hs
            obtain ⟨h1, h2⟩ := hs
            match u, h1, h2 with
            | [x], h1, _ =>
              obtain ⟨v, rfl, -⟩ := typed_one (h1 x List.mem_cons_self)
              exact .nil
        · cases ha
      · cases ha
    · cases ha
  case sum =>
    simp only [AggFn.type?] at ha
    split at ha <;> cases ha
    rename_i hts; subst hts
    have hint : ((nonNull (firstCol rows)).any (!·.isInt)) = false := by
      rw [List.any_eq_false]
      intro v hv
      obtain ⟨hv, hn⟩ := List.mem_filter.1 hv
      rcases (firstCol_typed h v hv).cases with rfl | ⟨d, rfl, hd⟩
      · cases hn
      · cases d <;> simp only [Datum.HasType] at hd <;> simp [Value.isInt]
    simp only [AggFn.run, sumDen, hint, Bool.false_eq_true, ↓reduceIte]
    split
    · exact .nil
    · simp only [show InInt64 _ ∧ InInt64 _ from hs, and_self, ↓reduceIte]; exact .nil
  case arrayAgg | arrayAggBy =>
    simp only [AggFn.run]
    split
    · exact .nil
    · split
      · exact .nil
      · intro e he; exact ⟨_, List.mem_singleton.1 he⟩
  all_goals first
    | exact size _ _
    | exact .nil

theorem sum_mono : ∀ {vs us : List Value}, vs.Sublist us → posSum vs ≤ posSum us ∧ negSum us ≤ negSum vs := by
  intro vs us h
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [posSum, negSum, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons a _ ih => simp only [posSum, negSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem sum_signs (vs : List Value) : 0 ≤ posSum vs ∧ negSum vs ≤ 0 := by
  have := sum_mono (List.nil_sublist vs); simpa [posSum, negSum] using this

/-- A part of values whose sum is safe has a safe sum: early aggregates of a part of the rows
need nothing of their own.

**合計が桁あふれしない値の並びなら、その一部の合計も桁あふれしない。** -/
theorem sum_safe_sublist {vs us : List Value} (h : vs.Sublist us) (hs : InInt64 (posSum us) ∧ InInt64 (negSum us)) :
    InInt64 (posSum vs) ∧ InInt64 (negSum vs) := by
  have h1 := sum_mono h
  have h2 := sum_signs vs
  simp only [InInt64, int64Min, int64Max] at *
  omega

theorem WinFn.Safe.errs (hw : w.Conforms D.contracts) {f : WinFn} {ts : List SqlType} {t : SqlType} (hf : f.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) (hs : f.Safe D rows) {i : Nat}
    (hi : i < rows.length) : SizeOnly (f.run w s ord rows i).errs := by
  cases f with
  | rowNumber =>
    show SizeOnly (sizeDen _ _).errs
    unfold sizeDen; split
    · exact .nil
    · intro e he; exact ⟨_, List.mem_singleton.1 he⟩
  | lag => exact .nil
  | lead => exact .nil
  | sumRows =>
    refine AggFn.Safe.errs hw (a := .sum) (ts := ts) (t := t) hf s ord (rows := rows.take (i + 1))
      (fun r hr => h r (List.mem_of_mem_take hr)) ?_
    exact sum_safe_sublist (((List.take_sublist _ _).map _).filter _) hs
  | whole a => exact AggFn.Safe.errs hw hf s _ h hs
  | frame a args fr dirs => exact AggFn.Safe.errs hw (WinFn.frame_type hf).2.2 s _ (frameOf_typed h) (hs i hi)
  | pos f args fr dirs =>
    intro x hx
    rcases PosFn.run_errs hx with ⟨_, h1⟩ | ⟨rfl, _⟩
    · have : ((winArgs args rows)[i]?).getD [] = rows[i].take args := by simp [winArgs, hi]
      simp only [spotOf, this, hs _ (List.getElem_mem hi), Bool.true_eq_false] at h1
    · exact ⟨_, rfl⟩
  | ext f consts =>
    simp only [WinFn.type?] at hf
    split at hf
    · rename_i c hc
      split at hf
      · split at hf
        · rename_i ps r hform
          split at hf <;> cases hf
          rename_i hp; subst hp
          have := D.answer hw hc s ⟨consts, rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact h, by simp [hform, Form.oneRow]⟩
          show SizeOnly (EDen.errs (match w.ext s f ⟨consts, rows⟩ with
            | .ok t => match t[i]? with
              | some [v] => .pure v
              | _ => ⟨none, false, [.typeMismatch]⟩
            | .error _ => ⟨none, false, [.external]⟩))
          cases hu : w.ext s f ⟨consts, rows⟩ with
          | error e => rw [hu] at this; exact absurd this.2 (hs c hc)
          | ok u =>
            rw [hu] at this
            have hs := this.1
            simp only [Contract.Shape, hform, Form.output] at hs
            obtain ⟨h1, h2⟩ := hs
            have hlt : i < u.length := by rw [h2]; exact hi
            obtain ⟨v, hv, -⟩ := typed_one (h1 _ (List.getElem_mem hlt))
            simp only [List.getElem?_eq_getElem hlt, hv]
            exact .nil
        · cases hf
      · cases hf
    · cases hf

theorem sizeOnly_nil {errs : List Err} (h : SizeOnly errs) (hn : ∀ k, Err.size k ∉ errs) : errs = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun e he => by obtain ⟨k, rfl⟩ := h e he; exact hn k he

theorem ExprsSafe.errs {os ts us : List SqlType} {o : Cells} (ho : CellsTyped o os) {es : List Expr}
    (he : Expr.types? os ts es = some us) {cs : List Cells} (hc : ∀ c ∈ cs, CellsTyped c ts)
    (hs : ExprsSafe w.env o es cs) : SizeOnly (errsOn (exprsOf w.env o es) cs) := by
  refine .flatMap fun c hm => .flatMap fun f hf => ?_
  obtain ⟨e, hem, rfl⟩ := List.mem_map.1 hf
  cases h : e.static
  · exact hs e hem h c hm
  · obtain ⟨t, ht⟩ : ∃ t, e.type? os ts = some t := by
      clear hs hf
      induction es generalizing us with
      | nil => cases hem
      | cons a es ih =>
        simp only [Expr.types?] at he
        split at he
        · rename_i h1 h2
          rcases List.mem_cons.1 hem with rfl | hem
          · exact ⟨_, h1⟩
          · exact ih h2 hem
        · cases he
    exact e.static_errs w.env ho (hc c hm) ht h

theorem Rel.single_rows : ∀ {q : Rel} {ch : Choice} {s : Site} {out : Cells}, q.single = true →
    (q.den w db ch s out).rows.length ≤ 1
  | .agg keys aggs q, ch, s, out, h => by
    have hk : keys = [] := by simpa [Rel.single] using h
    subst hk
    simp only [Rel.den, Den.agg, List.length_map, List.length_zipIdx]
    split <;> simp [Den.keptGroups, exprsOf]
  | .limit order n q, ch, s, out, h => by
    simp only [Rel.single, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Rel.den, Den.limit, Span.length_cut]
    rcases h with h | h
    · omega
    · have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
      rw [(Den.sorted_perm _ _ _ _).length_eq, Den.settle_rows]
      split
      · omega
      · simp
  | .filter p q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.under p.drops) (out := out) h
    simp only [Rel.den, Den.filter, Den.settle_rows]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    split <;> simp [this]
  | .project es q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
    simp only [Rel.den, Den.project, Den.settle_rows, List.length_map]
    split <;> simp [this]
  | .window part order f args q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
    simp only [Rel.den, Den.window, List.length_map]
    have hp := (Den.windowOf_perm (rows := ((q.den w db (ch.kid 0) (s.at 0) out).settle
      ((q.den w db (ch.kid 0) (s.at 0) out).ready (exprsOf w.env out part ++ exprsOf w.env out (order.map (·.1)) ++
        exprsOf w.env out args)) (ch.here.part 1)).rows) (part := rowOf (exprsOf w.env out part))
      (order := rowOf (exprsOf w.env out (order.map (·.1)))) (dirs := order.map (·.2)) (sh := fun j => ch.here.order (2 * j))
      (f := fun j g i => winRun w f ch s j (g.map (rowOf (exprsOf w.env out args))) i) (n := id)).length_eq
    rw [List.length_map] at hp
    refine Nat.le_trans (Nat.le_of_eq hp) ?_
    rw [Den.settle_rows]
    split <;> simp [this]
  | .distinct q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
    simp only [Rel.den, Den.distinct]
    match hq : (q.den w db (ch.kid 0) (s.at 0) out).rows with
    | [] => simp
    | [r] => simp [List.eraseDups_cons]
    | _ :: _ :: _ => rw [hq] at this; simp at this
  | .apply k n sub q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
    simp only [Rel.den, Den.apply, Den.append, Den.settle_rows, List.length_map, List.length_zipIdx]
    split <;> simp [this]
  | .call f consts args q, ch, s, out, h => by
    have := q.single_rows (ch := ch.kid 0) (s := s.at 0) (out := out) h
    simp only [Rel.den, Den.call, Den.append, Den.settle_rows, List.length_map, List.length_zipIdx]
    split <;> simp [this]
  | .values ts rows, ch, s, out, h => by simpa [Rel.single, Rel.den] using h
  | .scan _, _, _, _, h | .join .., _, _, _, h | .unnest .., _, _, _, h | .union .., _, _, _, h | .rowwise .., _, _, _, h
  | .table .., _, _, _, h | .recur .., _, _, _, h => by cases h

mutual
theorem Expr.stuck_ok {env : Env} {n : Nat} {c : Cells} : ∀ {e : Expr}, e.stuck = true → (e.eval env (absent n) c).ok = false
  | .outer i, _ => by
    simp only [Expr.eval, cellAt, absent, List.getElem?_replicate]
    split
    · rename_i h; split at h <;> cases h
    · rfl
    · rfl
  | .call f as, h => by
    simp only [Expr.eval, EDen.call, EDen.ofRes, Expr.anyStuck_ok (as := as) h, Bool.false_eq_true, ↓reduceIte]
  | .safe f as, h => by
    simp only [Expr.eval, EDen.safeCall, EDen.call, EDen.ofRes, Expr.anyStuck_ok (as := as) h, Bool.false_eq_true, ↓reduceIte]
  | .ite q a b, h => by simp [Expr.eval, EDen.ite, q.stuck_ok (env := env) (n := n) (c := c) h]
  | .ifNull a b, h => by simp [Expr.eval, EDen.ifNull, a.stuck_ok (env := env) (n := n) (c := c) h]
  | .col _, h | .lit _ _, h | .conn _ _, h => by cases h
theorem Expr.anyStuck_ok {env : Env} {n : Nat} {c : Cells} : ∀ {as : List Expr}, Expr.anyStuck as = true →
    (Expr.evalList env (absent n) c as).all (·.ok) = false
  | [], h => by cases h
  | e :: es, h => by
    simp only [Expr.anyStuck, Bool.or_eq_true] at h
    simp only [Expr.evalList, List.all_cons, Bool.and_eq_false_iff]
    exact h.imp (fun h => e.stuck_ok h) fun h => Expr.anyStuck_ok h
end

mutual
theorem Expr.waits_val {env : Env} {n : Nat} {c : Cells} : ∀ {e : Expr}, e.waits = true →
    (e.eval env (absent n) c).ok = true → (e.eval env (absent n) c).val.isTrue = false
  | .conn false es, h, _ => by
    obtain ⟨d, hd, hv⟩ := Expr.anyWaits_val (env := env) (n := n) (c := c) (es := es) h
    simp only [Expr.eval, EDen.conn]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i hall
            have := List.all_eq_true.1 hall d hd
            simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at this
            have hv := hv this.1
            rw [this.2] at hv
            cases hv
          · rfl
  | .conn true _, h, _ => by cases h
  | .outer i, h, ho | .call f as, h, ho | .safe f as, h, ho | .ite q a b, h, ho | .ifNull a b, h, ho
  | .col _, h, ho | .lit _ _, h, ho => by rw [Expr.stuck_ok h] at ho; cases ho
theorem Expr.anyWaits_val {env : Env} {n : Nat} {c : Cells} : ∀ {es : List Expr}, Expr.anyWaits es = true →
    ∃ d ∈ Expr.evalList env (absent n) c es, d.ok = true → d.val.isTrue = false
  | [], h => by cases h
  | e :: es, h => by
    simp only [Expr.anyWaits, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, e.waits_val h⟩
    · obtain ⟨d, hd, hv⟩ := Expr.anyWaits_val (env := env) (n := n) (c := c) h
      exact ⟨d, List.mem_cons_of_mem _ hd, hv⟩
end

/-- **A subquery that waits for its outer row keeps no row without it.**

**外側の行を待つサブクエリは、外側の行が無ければ 1 行も残さない。** -/
theorem Rel.waits_rows {n : Nat} : ∀ {q : Rel} {ch : Choice} {s : Site}, q.waits = true →
    (q.den w db ch s (absent n)).rows = []
  | .filter p q, ch, s, h => by
    simp only [Rel.den, Den.filter, Den.settle_rows]
    simp only [Rel.waits, Bool.or_eq_true] at h
    rcases h with h | h
    · split
      · rename_i hr
        simp only [Den.ready, rowOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at hr
        exact List.filter_eq_nil_iff.2 fun r hm => by simp [Expr.waits_val h (hr.2 r hm)]
      · rfl
    · simp [q.waits_rows h]
  | .project es q, ch, s, h => by simp [Rel.den, Den.project, Den.settle_rows, q.waits_rows h]
  | .window part order f args q, ch, s, h => by
    simp [Rel.den, Den.window, Den.windowOf, Den.groups, Den.keysOf, Den.settle_rows, q.waits_rows h]
  | .distinct q, ch, s, h => by simp [Rel.den, Den.distinct, q.waits_rows h]
  | .limit order k q, ch, s, h => by
    have e : ∀ l : List Row, l = [] → k.cut l = [] := by simp
    simp only [Rel.den, Den.limit]
    exact e _ (List.length_eq_zero_iff.1 (by rw [(Den.sorted_perm _ _ _ _).length_eq, Den.settle_rows, q.waits_rows h]; simp))
  | .apply k m sub q, ch, s, h => by simp [Rel.den, Den.apply, Den.append, Den.settle_rows, q.waits_rows h]
  | .call f consts args q, ch, s, h => by simp [Rel.den, Den.call, Den.append, Den.settle_rows, q.waits_rows h]
  | .agg keys aggs q, ch, s, h => by
    simp only [Rel.waits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    simp [Rel.den, Den.agg, Den.keptGroups, Den.groups, Den.keysOf, Den.settle_rows, q.waits_rows h.2, exprsOf, h.1]
  | .join .inner wl wr on l r, ch, s, h => by
    simp only [Rel.waits, Bool.or_eq_true] at h
    simp only [Rel.den, Den.join, Den.settle_rows, JoinKind.outerRight, JoinKind.outerLeft, Den.leftRows, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine List.flatMap_eq_nil_iff.2 fun a ha => List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun b hb => ?_)
    split at ha
    · rename_i hr
      rw [ite_eq_left hr] at hb
      rcases h with (h | h) | h
      · simp only [Bool.and_eq_true, List.all_eq_true] at hr
        rw [Expr.waits_val h (hr.2 _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩))]
        exact Bool.false_ne_true
      · rw [l.waits_rows h] at ha; cases ha
      · rw [r.waits_rows h] at hb; cases hb
    · cases ha
  | .join .left .., _, _, h | .join .full .., _, _, h
  | .scan _, _, _, h | .values .., _, _, h | .unnest .., _, _, h | .union .., _, _, h | .rowwise .., _, _, h
  | .table .., _, _, h | .recur .., _, _, h => by cases h

/-- No error of a size among the errors. -/
def NoSize (errs : List Err) : Prop := ∀ k, Err.size k ∉ errs

theorem NoSize.left {a b : List Err} (h : NoSize (a ++ b)) : NoSize a := fun k hk => h k (List.mem_append_left _ hk)
theorem NoSize.right {a b : List Err} (h : NoSize (a ++ b)) : NoSize b := fun k hk => h k (List.mem_append_right _ hk)
theorem NoSize.flatMap {α : Type} {l : List α} {f : α → List Err} (h : NoSize (l.flatMap f)) : ∀ x ∈ l, NoSize (f x) :=
  fun x hx k hk => h k (List.mem_flatMap.2 ⟨x, hx, hk⟩)

theorem ExprsSafe.nil {os ts us : List SqlType} {o : Cells} (ho : CellsTyped o os) {es : List Expr}
    (he : Expr.types? os ts es = some us) {cs : List Cells} (hc : ∀ c ∈ cs, CellsTyped c ts)
    (hs : ExprsSafe w.env o es cs) (hn : NoSize (errsOn (exprsOf w.env o es) cs)) :
    errsOn (exprsOf w.env o es) cs = [] := sizeOnly_nil (hs.errs ho he hc) hn

theorem exprsOf_append (env : Env) (o : Cells) (a b : List Expr) : exprsOf env o (a ++ b) = exprsOf env o a ++ exprsOf env o b :=
  List.map_append

theorem Expr.types?_append {os ts : List SqlType} : ∀ {a b : List Expr} {us vs : List SqlType}, Expr.types? os ts a = some us →
    Expr.types? os ts b = some vs → Expr.types? os ts (a ++ b) = some (us ++ vs)
  | [], b, us, vs, h, h' => by cases h; exact h'
  | e :: a, b, us, vs, h, h' => by
    simp only [Expr.types?] at h
    split at h
    · rename_i h1 h2
      cases h
      simp only [List.cons_append, Expr.types?, h1, Expr.types?_append h2 h']
    · cases h

theorem aggTypes?_args {os ts : List SqlType} : ∀ {aggs : List AggCall} {us : List SqlType}, aggTypes? D os ts aggs = some us →
    (∃ vs, Expr.types? os ts (aggs.flatMap (·.args)) = some vs) ∧
      ∀ a ∈ aggs, ∃ as t, Expr.types? os ts a.args = some as ∧ a.fn.type? D as = some t
  | [], us, h => ⟨⟨[], rfl⟩, nofun⟩
  | a :: aggs, us, h => by
    simp only [aggTypes?] at h
    split at h
    · rename_i t us' ha hr
      obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨⟨vs, hv⟩, hall⟩ := aggTypes?_args hr
      exact ⟨⟨_, Expr.types?_append has hv⟩, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨as, t, has, hat⟩) (hall x)⟩
    · cases h

theorem Den.settle_late_mem {b : Bool} {p : Part} {d : Den} {c : Cells} (h : c ∈ (d.settle b p).late) : c ∈ d.reach := by
  cases b
  · have := (p.sub _).subset h
    simp only [reach, List.mem_append] at this ⊢; exact .inl this
  · exact mem_reach.2 (.inr (.inl h))

theorem Den.settle_reach_mem {b : Bool} {p : Part} {d : Den} {c : Cells} (h : c ∈ (d.settle b p).reach) : c ∈ d.reach := by
  cases b
  · rcases mem_reach.1 h with ⟨r, hr, -⟩ | h | h
    · cases hr
    · exact settle_late_mem h
    · simpa only [settle, reach, Bool.false_eq_true, ↓reduceIte] using h
  · exact h

theorem Den.append_errs_nil {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} (hd : d.errs = [])
    (h1 : ∀ i, ∀ c ∈ d.reach, NoSize (one i c).errs → (one i c).errs = []) (hn : NoSize (append one more part place d).errs) :
    (append one more part place d).errs = [] := by
  simp only [append, settle_errs, List.append_eq_nil_iff] at hn ⊢
  exact ⟨⟨hd, List.flatMap_eq_nil_iff.2 fun x hx =>
      h1 _ _ (rows_reach (List.fst_mem_of_mem_zipIdx hx)) (hn.left.right.flatMap x hx)⟩,
    List.flatMap_eq_nil_iff.2 fun x hx => h1 _ _ (settle_reach_mem (List.fst_mem_of_mem_zipIdx hx)) (hn.right.flatMap x hx)⟩

theorem Den.errs_subVal {k : SubKind} {d : Den} : ∀ e ∈ d.errs, e ∈ (subVal k d).errs := by
  intro e he
  unfold subVal
  split
  · exact he
  · cases k
    · exact he
    · dsimp only; split
      · exact he
      · exact he
      · exact List.mem_append_left _ he

theorem Den.subVal_nil {k : SubKind} {d : Den} (h : d.errs = []) (h1 : k = .scalar → d.ok = true → d.rows.length ≤ 1) :
    (subVal k d).errs = [] := by
  unfold subVal
  split
  · exact h
  · rename_i hok
    cases k
    · exact h
    · have := h1 rfl (by simpa using hok)
      dsimp only
      split
      · exact h
      · exact h
      · rename_i x h2 h3
        match hr : d.rows, this with
        | [], _ => exact absurd hr h2
        | [r], _ => exact absurd hr (h3 r)

/-- `Rel.no_errors` for tables of which the rows are typed only, such as the working table of a recursion. -/
theorem Rel.no_errors_given {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → q.Risks D w db ch s o →
    NoSize (q.den w db ch s o).errs → (q.den w db ch s o).errs = []
  | .scan n, os, ts, h, ch, s, o, ho, _, hn => by
    obtain ⟨t, ht, -⟩ := hdb n ts h
    unfold Rel.den; rw [ht]
  | .values us rows, os, ts, h, ch, s, o, ho, _, hn => rfl
  | .filter p q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h <;> cases h
      rename_i hp
      simp only [Rel.den, Den.filter, Den.settle_errs, List.append_eq_nil_iff] at hn ⊢
      have hd := q.den_given hw hdb hq (ch.kid 0) (s.under p.drops) ho
      exact ⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left,
        hr.2.nil ho (es := [p]) (us := [.bool]) (by simp [Expr.types?, hp]) hd hn.right⟩
    · cases h
  | .project es q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      simp only [Rel.den, Den.project, Den.settle_errs, List.append_eq_nil_iff] at hn ⊢
      exact ⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left, hr.2.nil ho h (q.den_given hw hdb hq _ _ ho) hn.right⟩
    · cases h
  | .join k wl wr on l r, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr'
      split at h <;> cases h
      rename_i hc
      obtain ⟨rfl, rfl, hon⟩ := hc
      simp only [Rel.den, Den.join, List.append_eq_nil_iff] at hn ⊢
      exact ⟨⟨l.no_errors_given hw hdb hl _ _ ho hr.1 hn.left.left, r.no_errors_given hw hdb hr' _ _ ho hr.2.1 hn.left.right⟩,
        hr.2.2.nil ho (es := [on]) (us := [.bool]) (by simp [Expr.types?, hon])
          (Den.onCells_typed (l.den_given hw hdb hl _ _ ho) (r.den_given hw hdb hr' _ _ ho)) hn.right⟩
    · cases h
  | .agg keys aggs q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · rename_i ks as hk ha
        obtain ⟨⟨vs, hv⟩, hall⟩ := aggTypes?_args ha
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        obtain ⟨hr1, hr2, hr3⟩ := hr
        simp only [exprsOf_append] at hr3
        simp only [Rel.den, Den.agg, Den.settle_errs, aggSpec_args] at hn ⊢
        have h1 := q.no_errors_given hw hdb hq _ _ ho hr1 hn.left.left.left
        have h2 := hr2.nil ho (Expr.types?_append hk hv) ht (by rw [exprsOf_append]; exact hn.left.left.right)
        rw [exprsOf_append] at h2
        rw [h1, h2, List.nil_append, List.nil_append]
        refine sizeOnly_nil (.append (.flatMap fun x hx => .flatMap fun d hd => ?_) (.flatMap fun x hx => .flatMap fun d hd => ?_))
          (fun k hk => hn k (by
            rw [h1, h2, List.nil_append, List.nil_append]; exact hk))
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have hy := List.fst_mem_of_mem_zipIdx hy
          obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hd
          obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hz'
          have hz := List.fst_mem_of_mem_zipIdx ha'
          obtain ⟨as', t, has, hat⟩ := hall _ hz
          split at hy
          · rename_i hok
            rw [Den.settle_ok, Bool.and_eq_true] at hok
            rw [hok.1, Den.settle_true] at hy
            have hsub : y.1.2.Sublist (q.den w db (ch.kid 0) (s.at 0) o).rows := by
              unfold Den.keptGroups at hy
              split at hy
              · rw [List.mem_singleton.1 hy]; exact List.Sublist.refl _
              · exact Den.groups_sublist hy
            refine AggFn.Safe.errs hw hat _ _ (fun r hr => ?_) ((hr3 _ hz).1 hok.1 _ hy)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
            exact rowOf_typed ho (ht.rows x (hsub.subset hx)) has
          · cases hy
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have hy := List.fst_mem_of_mem_zipIdx hy
          obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hd
          obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hz'
          have hz := List.fst_mem_of_mem_zipIdx ha'
          obtain ⟨as', t, has, hat⟩ := hall _ hz
          show SizeOnly (Den.onCellRows _ _ _).errs
          unfold Den.onCellRows
          split
          · rename_i rows hrows
            refine AggFn.Safe.errs hw hat _ _ (fullRows_typed (fun c hc => ?_) hrows) ((hr3 _ hz).2 _ hy _ hrows)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
            exact cellsOf_typed ho (ht x (Den.settle_late_mem ((Den.groups_sublist hy).subset hx))) has
          · exact .nil
      · cases h
    · cases h
  | .window part order f args q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us t hk hu hf
        obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 hf
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
        simp only [exprsOf_append] at hr3 hr4
        simp only [Rel.den, Den.window, Den.settle_errs] at hn ⊢
        have h1 := q.no_errors_given hw hdb hq _ _ ho hr1 hn.left.left.left
        have h2 := hr2.nil ho (Expr.types?_append (Expr.types?_append hk hu) has) ht
          (by rw [exprsOf_append, exprsOf_append]; exact hn.left.left.right)
        rw [exprsOf_append, exprsOf_append] at h2
        rw [h1, h2, List.nil_append, List.nil_append]
        refine sizeOnly_nil (.append (.flatMap fun x hx => ?_) (.flatMap fun x hx => ?_))
          (fun k hk => hn k (by
            rw [h1, h2, List.nil_append, List.nil_append]; exact hk))
        · obtain ⟨j, k, g, i, hg, hi, hv⟩ := Den.mem_windowOf hx
          rw [hv]
          rw [Den.settle_rows] at hg
          split at hg
          · rename_i hrd
            refine WinFn.Safe.errs hw hat _ _ (fun r hr => ?_) (hr3 hrd _ hg _ (Den.sorted_perm _ _ _ _))
              (by simpa using (List.getElem?_eq_some_iff.1 hi).1)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
            exact rowOf_typed ho (ht.rows x (Den.sorted_group hg x hx)) has
          · cases hg
        · obtain ⟨j, k, g, i, hg, hi, hv⟩ := Den.mem_windowOf hx
          rw [hv]
          unfold Den.onCellRows
          split
          · rename_i rows hrows
            refine WinFn.Safe.errs hw hat _ _ (fullRows_typed (fun c hc => ?_) hrows) (hr4 _ hg _ (Den.sorted_perm _ _ _ _) _ hrows)
              (by rw [fullRows_length hrows, List.length_map]; exact (List.getElem?_eq_some_iff.1 hi).1)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
            exact cellsOf_typed ho (ht x (Den.settle_late_mem (Den.sorted_group hg x hx))) has
          · exact .nil
      · cases h
    · cases h
  | .unnest e outer q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      rename_i he
      simp only [Rel.den, Den.unnest, Den.settle_errs, List.append_eq_nil_iff] at hn ⊢
      exact ⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left,
        hr.2.nil ho (es := [e]) (us := [_]) (by simp [Expr.types?, he]; rfl) (q.den_given hw hdb hq _ _ ho) hn.right⟩
    · cases h
  | .union l r, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr'
      split at h <;> cases h
      rename_i he; subst he
      simp only [Rel.den, Den.union, List.append_eq_nil_iff] at hn ⊢
      exact ⟨l.no_errors_given hw hdb hl _ _ ho hr.1 hn.left, r.no_errors_given hw hdb hr' _ _ ho hr.2 hn.right⟩
    · cases h
  | .distinct q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; exact q.no_errors_given hw hdb hq _ _ ho hr hn
    · cases h
  | .limit order n q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i hu
        simp only [Rel.den, Den.limit, Den.settle_errs, List.append_eq_nil_iff] at hn ⊢
        exact ⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left, hr.2.nil ho hu (q.den_given hw hdb hq _ _ ho) hn.right⟩
      · cases h
    · cases h
  | .apply k n sub q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · rename_i hnl; subst hnl
        obtain ⟨vs, hs⟩ : ∃ vs, sub.type? D us = some vs := by
          split at h
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases h
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        simp only [Rel.den, Den.apply] at hn ⊢
        have hq0 : (q.den w db (ch.kid 0) (s.at 0) o).errs = [] := by
          refine q.no_errors_given hw hdb hq _ _ ho hr.1 ?_
          have := hn.left
          simp only [Den.append, Den.settle_errs] at this
          exact this.left.left
        have alone : (Den.subVal k (sub.den w db (ch.kid (0 + 1)) ((s.at 1).at 0) (absent us.length))).errs = [] := by
          have he := sub.no_errors_given hw hdb hs _ _ (cellsTyped_absent us) hr.2.1 fun k hk => hn.right k (Den.errs_subVal _ hk)
          refine Den.subVal_nil he fun hk hok => ?_
          cases hsg : sub.single
          · cases hw' : sub.waits
            · exact hr.2.2.1 hk hsg hw' hok
            · simp [Rel.waits_rows hw']
          · exact Rel.single_rows hsg
        rw [alone, List.append_nil]
        refine Den.append_errs_nil hq0 (fun i c hc hni => ?_) hn.left
        obtain ⟨h1, h2⟩ := hr.2.2.2 i c hc
        have he := sub.no_errors_given hw hdb hs _ _ (ht c hc) h1 fun k hk => hni k (Den.errs_subVal _ hk)
        refine Den.subVal_nil he fun hk hok => ?_
        cases hsg : sub.single
        · exact h2 hk hsg hok
        · exact Rel.single_rows hsg
      · cases h
    · cases h
  | .call f consts args q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
          simp only [Rel.den, Den.call] at hn ⊢
          have hq0 : (q.den w db (ch.kid 0) (s.at 0) o).errs = [] := by
            refine q.no_errors_given hw hdb hq _ _ ho hr.1 ?_
            have := hn.left
            simp only [Den.append, Den.settle_errs] at this
            exact this.left.left
          rw [hr.2.1.nil ho ha ht hn.right, List.append_nil]
          refine Den.append_errs_nil hq0 (fun i c hm hni => sizeOnly_nil ?_ hni) hn.left
          split
          · rename_i r hrow
            have hx : r.Typed _ := fullRow_typed (cellsOf_typed ho (ht c hm) ha) hrow
            have := D.answer hw hc ((s.at 1).at i) ⟨consts, [r]⟩ ⟨‹consts.Typed _›, by rw [hform]; simpa [Form.input] using hx, fun _ => rfl⟩
            show SizeOnly (oneValue (w.ext ((s.at 1).at i) f ⟨consts, [r]⟩)).errs
            cases hu : w.ext ((s.at 1).at i) f ⟨consts, [r]⟩ with
            | error e => rw [hu] at this; exact absurd this.2 (hr.2.2 _ hc c hm r hrow)
            | ok u =>
              rw [hu] at this
              have hs := this.1
              simp only [Contract.Shape, hform, Form.output] at hs
              obtain ⟨h1, h2⟩ := hs
              match u, h1, h2 with
              | [x], h1, _ =>
                obtain ⟨v, rfl, -⟩ := typed_one (h1 x List.mem_cons_self)
                exact .nil
          · exact .nil
        · cases h
      · cases h
    · cases h
  | .rowwise f consts is n q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          obtain ⟨ha, rfl⟩ := ha
          have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
          have key : ∀ i (r : Row), ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o).reach, Den.argRow? is x = some r →
              Den.extErrs (extRun w f consts s i [r]) = [] := by
            intro i r x hm hx
            have := D.answer hw hc ((s.at 1).at i) ⟨consts, [r]⟩ ⟨‹consts.Typed _›,
              by rw [hform]; simpa [Form.input] using Den.argRow?_typed (ht _ hm) ha hx, fun _ => rfl⟩
            unfold extRun
            cases hu : w.ext ((s.at 1).at i) f ⟨consts, [r]⟩ with
            | error e => rw [hu] at this; exact absurd this.2 (hr.2 _ hc x hm r hx)
            | ok u => rfl
          simp only [Rel.den, Den.rowwise, List.append_eq_nil_iff] at hn ⊢
          refine ⟨⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left.left, List.flatMap_eq_nil_iff.2 fun x hx =>
            key _ _ _ (Den.rows_reach (List.fst_mem_of_mem_zipIdx hx)) (Den.argRow_full _ _)⟩, List.flatMap_eq_nil_iff.2 fun x hx => ?_⟩
          unfold Den.rowwiseErrs
          split
          · rename_i r hrow
            exact key _ _ _ (List.fst_mem_of_mem_zipIdx hx) hrow
          · rfl
        · cases h
      · cases h
    · cases h
  | .table f consts q, os, ts, h, ch, s, o, ho, hr, hn => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          subst ha
          have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
          have key : ∀ i (t : List Row), (∀ r ∈ t, r.Typed ‹List SqlType›) →
              (∀ t' : List Row, t'.Perm t → ¬ (‹Contract›).fails ⟨consts, t'⟩) → Den.extErrs (tableRun w f consts ch s i t) = [] := by
            intro i t htt hnf
            have hp := (ch.here.order i).perm t
            obtain ⟨e1, -, e3⟩ := Form.whole_spec hform
            have := D.answer hw hc ((s.at 1).at i) ⟨consts, (ch.here.order i).run t⟩ ⟨‹consts.Typed _›,
              by rw [e1]; exact fun r hr => htt r (hp.mem_iff.1 hr),
              by simp [e3]⟩
            unfold tableRun extRun
            cases hu : w.ext ((s.at 1).at i) f ⟨consts, (ch.here.order i).run t⟩ with
            | error e => rw [hu] at this; exact absurd this.2 (hnf _ hp)
            | ok u => rfl
          simp only [Rel.den, Den.table, List.append_eq_nil_iff] at hn ⊢
          refine ⟨⟨q.no_errors_given hw hdb hq _ _ ho hr.1 hn.left.left, ?_⟩, ?_⟩
          · split
            · exact key _ _ ht.rows ((hr.2 _ hc).1 ‹_›)
            · rfl
          · split
            · rename_i r rs hrows
              exact key _ _ (fullRows_typed ht.late hrows) ((hr.2 _ hc).2 _ hrows)
            · rfl
        · cases h
      · cases h
    · cases h
  | .recur d b st, os, ts, h, ch, s, o, ho, hr, hn => by
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    obtain ⟨hr1, hr2⟩ := hr
    rw [Rel.den] at hn ⊢
    have h1 := b.no_errors_given hw hdb hb _ _ ho hr1 fun k hk => hn k (Den.recur_errs_base hk)
    have htb := (b.den_given hw hdb hb (ch.kid 0) (s.at 0) ho).rows
    refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    rcases Den.recur_errs he with he | ⟨i, seen, new, ht, hne, hc⟩
    · rw [h1] at he; cases he
    · have hnew := (Den.Turns.all (P := fun r => r.Typed ts) ht htb fun i t ht _ =>
        (st.den_given (D := D.set workName ts) hw (hdb.set ht) hs (ch.kid (i + 1)) ((s.at 1).at i) ho).rows).2
      obtain ⟨hl, hr3⟩ := hr2 i seen new ht hne
      rcases hc with ⟨-, he⟩ | ⟨-, -, hc⟩
      · have h2 := st.no_errors_given (D := D.set workName ts) hw (hdb.set hnew) hs (ch.kid (i + 1)) ((s.at 1).at i) ho
          (Rel.risks_set.2 hr3) fun k hk => hn k (Den.recur_errs_turn ht hne (by omega) hk)
        have he : e ∈ (st.den w (db.set workName new) (ch.kid (i + 1)) ((s.at 1).at i) o).errs := he
        rw [h2] at he; cases he
      · omega

/-- 題名: 型の付いた問い合わせでは、挙げた危険が無ければ、大きさの超過のほかにエラーは起こりえない

**Only the risks are left to prove.** In a world that conforms to the contracts and for
tables of the declared types, a typed plan whose risks are excluded has no possible error —
unless a size exceeds INT64, which is a premise about the environment.

**型の付いた実行計画では、`Rel.Risks` に挙げたことを示せば、大きさが INT64 を超えることのほかに、起こりうる
エラーは無い。** -/
theorem Rel.no_errors (hw : w.Conforms D.contracts) (hdb : D.Fits db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → q.Risks D w db ch s o →
    NoSize (q.den w db ch s o).errs → (q.den w db ch s o).errs = [] := by
  intro q os ts h ch s o ho hr hn; exact q.no_errors_given hw hdb.given h ch s ho hr hn

end Flowtract.GoogleSql.Core
