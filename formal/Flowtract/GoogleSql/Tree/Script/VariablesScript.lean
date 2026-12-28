import Flowtract.GoogleSql.Tree.Script.VariablesDml
import Flowtract.GoogleSql.Tree.Script.Steps
import Flowtract.GoogleSql.Tree.Script.Limits
import Flowtract.GoogleSql.Tree.Script.Stored
import Flowtract.GoogleSql.Tree.Script.Number
import Flowtract.GoogleSql.Tree.Sim

/-!
# Flowtract.GoogleSql.Tree.Script.VariablesScript — a script that reads and sets variables

`Original.Ev` is the meaning of a script before its variables are replaced: a variable has a type and a value, an assignment gives it
the value of its expression, and an expression that reads it has that value and nothing else (`Meaning.reading`). `Original.Ev.reads`
says that the script over the tables of the variables permits what this one permits.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Datum SqlType Each)
open Build

variable {M : Meaning} {V : Values} {τ τ' : VarTypes} {x : Ctx} {o r : Asn}

/-- 意味: 式 `e` の値を、変数のテーブルに持つ形にした式。NULL の配列は、NULL の STRUCT にする。 -/
def heldValue (t : Ty) (e : Expr) : Expr := match t with
  | .array _ => Build.ifE (heldIn t) (.call (Build.fn "GoogleSQL:$is_null") Build.boolT [e]) (.lit (heldIn t) .null false 0) (.makeStruct (heldIn t) [e])
  | _ => e

/-- 題名: 変数のテーブルに入れる式は、元の式に許される値を、変数のテーブルでの形で許す -/
theorem heldValue_ok (hP : Helpers M) {t : Ty} {e : Expr} {v : Value} (hp : partOf e = none) (h : Expr.Ev M x o r e (.ok v)) :
    Expr.Ev M x o r (heldValue t e) (.ok (heldAs t v)) := by
  have hc : Expr.Ev M x o r (.call (fn "GoogleSQL:$is_null") boolT [e]) (.ok (some (.bool v.isNone))) :=
    (callEv_iff (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [hp])).2
      (.inl ⟨[v], .cons h .nil, (hP.isNull _ _ _).2 rfl⟩)
  cases t with
  | array u =>
    cases v with
    | none => exact if_iff.2 (.inl ⟨hc, (is_lit rfl _).2 rfl⟩)
    | some d => exact if_iff.2 (.inr (.inl ⟨_, hc, by simp, .makeStruct (.cons h .nil)⟩))
  | simple _ => exact h
  | range _ => exact h
  | struct _ => exact h
  | enum _ _ => exact h

theorem heldValue_err (hP : Helpers M) {t : Ty} {e : Expr} {err : Err} (hp : partOf e = none) (h : Expr.Ev M x o r e (.error err)) :
    Expr.Ev M x o r (heldValue t e) (.error err) := by
  cases t with
  | array u =>
    exact if_iff.2 (.inr (.inr (.inl ⟨_, (callEv_iff (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [hp])).2
      (.inr ⟨_, .err List.mem_cons_self h, rfl⟩), rfl⟩)))
  | simple _ => exact h
  | range _ => exact h
  | struct _ => exact h
  | enum _ _ => exact h

/-! ## Assignments -/

/-- **DECLARE and SET, as they are written.**

意味: 変数に値を入れる文。`tables` は変数、`cols` は変数ごとの列（型は変数の型）、`values` は変数ごとの値の式で、走査 `scan` の 1 行の上で計算する。 -/
structure Assign where
  tables : List String
  cols : List Col
  values : List Expr
  scan : Scan

/-- 意味: 変数の値を 1 行で返す問い合わせ。 -/
def Assign.query (a : Assign) : Stmt := ⟨a.cols.map fun c => (c.name, c), .project ⟨a.cols, false, []⟩ (a.cols.zip a.values) a.scan, false⟩

/-- 意味: 列を、変数のテーブルでの型にしたもの。 -/
def heldCol (c : Col) : Col := { c with type := heldIn c.type }

/-- 意味: 変数の値を、変数のテーブルでの形で返す問い合わせ。 -/
def Assign.held (a : Assign) : Stmt :=
  let cs := a.cols.map heldCol
  ⟨cs.map fun c => (c.name, c), .project ⟨cs, false, []⟩ (cs.zip (List.zipWith (fun c e => heldValue c.type e) a.cols a.values)) a.scan, false⟩

/-- 意味: 書き方の決まり。列の番号は重ならず、型には値の意味があり、値の式は列の数だけあって、どれも普通の値の式である。 -/
structure Assign.Fine (a : Assign) : Prop where
  ids : (a.cols.map (·.id)).Nodup
  count : a.values.length = a.cols.length
  types : ∀ c ∈ a.cols, c.type.sql?.isSome = true
  plain : ∀ e ∈ a.values, partOf e = none

theorem heldIn_sql {t : Ty} (h : t.sql?.isSome = true) : (heldIn t).sql?.isSome = true := by
  cases t with
  | array u =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
    simp [heldIn, Ty.sql?, Ty.sql?.fields] at hs ⊢
    obtain ⟨a, ha, _⟩ := hs
    simp [ha]
  | _ => exact h

private theorem held_ids {cols : List Col} (h : ∀ c ∈ cols, c.type.sql?.isSome = true) :
    (⟨cols.map heldCol, false, []⟩ : Head).ids = (⟨cols, false, []⟩ : Head).ids := by
  unfold Head.ids Head.cols kept
  rw [List.filter_eq_self.2 h, List.filter_eq_self.2 (by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact heldIn_sql (h d hd))]
  simp [heldCol]

private theorem held_all (hP : Helpers M) : ∀ {cs : List Col} {es : List Expr} {vs : List Value}, es.length = cs.length → (∀ e ∈ es, partOf e = none) →
    Exprs.Ev M x o r es (.ok vs) →
    Exprs.Ev M x o r (List.zipWith (fun c e => heldValue c.type e) cs es) (.ok (List.zipWith heldAs (cs.map (·.type)) vs))
  | [], [], _, _, _, h => by cases h; exact .nil
  | c :: cs, e :: es, _, hl, hp, h => by
    cases h with
    | cons h1 h2 =>
      have h3 := held_all hP (cs := cs) (by simpa using hl) (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact .cons (heldValue_ok hP (hp e List.mem_cons_self) h1) h3
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl

private theorem held_err (hP : Helpers M) : ∀ {cs : List Col} {es : List Expr} {e : Err}, es.length = cs.length → (∀ e ∈ es, partOf e = none) →
    (∃ a ∈ es, Expr.Ev M x o r a (.error e)) →
    ∃ a ∈ List.zipWith (fun (c : Col) e => heldValue c.type e) cs es, Expr.Ev M x o r a (.error e)
  | c :: cs, a :: es, e, hl, hp, ⟨b, hb, h⟩ => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, heldValue_err hP (hp _ List.mem_cons_self) h⟩
    · obtain ⟨d, h1, h2⟩ := held_err hP (by simpa using hl) (fun a ha => hp a (List.mem_cons_of_mem _ ha)) ⟨b, hb, h⟩
      exact ⟨d, List.mem_cons_of_mem _ h1, h2⟩
  | _, [], _, _, _, ⟨_, hb, _⟩ => by cases hb
  | [], _ :: _, _, hl, _, _ => by simp at hl

private theorem values_of_zip {α β : Type} : ∀ {l : List α} {m : List β}, m.length = l.length → (l.zip m).map (·.2) = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by simp [values_of_zip (l := l) (m := m) (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem ids_of_zip {β : Type} : ∀ {l : List Col} {m : List β}, m.length = l.length → (l.zip m).map (·.1.id) = l.map (·.id)
  | [], [], _ => rfl
  | a :: l, b :: m, h => by simp [ids_of_zip (l := l) (m := m) (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- The outcomes of the values, computed on the rows of the scan. -/
theorem Assign.query_iff {T : Tables} {cols : List Col} {es : List Expr} {s : Scan} (hi : (cols.map (·.id)).Nodup) (hl : es.length = cols.length)
    (ht : ∀ c ∈ cols, c.type.sql?.isSome = true) {vs : List Value} :
    Stmt.Ev M T ⟨cols.map fun c => (c.name, c), .project ⟨cols, false, []⟩ (cols.zip es) s, false⟩ (.ok [vs]) ↔
      ∃ r, Scan.Ev M (.mk T []) .empty s (.ok [r]) ∧ Exprs.Ev M (.mk T []) .empty r es (.ok vs) := by
  have hids : (⟨cols, false, []⟩ : Head).ids = cols.map (·.id) := by
    unfold Head.ids Head.cols kept; rw [List.filter_eq_self.2 ht]
  have hval : ∀ (r : Asn) (ws : List Value), ws.length = cols.length →
      ((r.with (.of (cols.map (·.id)) ws)).only (cols.map (·.id))).vals (cols.map (·.id)) = some ws := by
    intro r ws hw
    rw [vals_same (only_same fun _ h => h)]
    exact vals_with hi (by simpa using hw.symm)
  have hlen : ∀ {r ws}, Exprs.Ev M (.mk T []) .empty r es (.ok ws) → ws.length = cols.length := fun h => by rw [← hl]; exact Exprs.ev_length h
  constructor
  · intro h
    generalize hres : (Except.ok [vs] : Except Err (List (List Value))) = res at h
    cases h with
    | rows h1 h2 h3 =>
      cases hres
      cases h1 with
      | project h4 h5 h6 =>
        rename_i l l1 l2
        simp only [Delivered, hids, Bool.false_eq_true, ite_false] at h6
        have e3 := h3.length_eq
        have e2 := (Core.Each.length (each_mapM.1 h2)).symm
        have e6 := h6.length_eq
        cases h5 with
        | nil => simp at e6; subst e6; simp at h2; subst h2; simp at e3
        | cons h7 h8 =>
          rename_i r0 rs ws l3
          cases h8 with
          | cons => simp at e6; simp at e3; omega
          | nil =>
            rw [values_of_zip hl] at h7
            rw [ids_of_zip hl] at h6
            have h9 := List.perm_singleton.1 (by simpa using h6)
            subst h9
            refine ⟨r0, h4, ?_⟩
            simp only [List.map_map, Function.comp_def, List.mapM_cons, List.mapM_nil] at h2
            rw [hval _ _ (hlen h7)] at h2
            cases h2
            have := List.perm_singleton.1 h3
            cases this
            exact h7
    | err => cases hres
  · rintro ⟨r, h1, h2⟩
    refine .rows (l := [Asn.only (cols.map (·.id)) (r.with (.of (cols.map (·.id)) vs))]) (.project h1 (.cons (vs := vs) (by rw [values_of_zip hl]; exact h2) .nil) ?_) ?_ (.refl _)
    · simp [Delivered, hids, ids_of_zip hl]
    · simp only [List.map_map, Function.comp_def, List.mapM_cons, List.mapM_nil, hval _ _ (hlen h2)]; rfl

theorem Assign.held_ok (hP : Helpers M) {a : Assign} (ha : a.Fine) {T : Tables} {vs : List Value} (h : Stmt.Ev M T a.query (.ok [vs])) :
    Stmt.Ev M T a.held (.ok [List.zipWith heldAs (a.cols.map (·.type)) vs]) := by
  obtain ⟨r, h1, h2⟩ := (query_iff ha.ids ha.count ha.types).1 h
  refine (query_iff (by simpa [heldCol, Function.comp_def] using ha.ids) (by simp [ha.count]) ?_).2 ⟨r, h1, held_all hP ha.count ha.plain h2⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact heldIn_sql (ha.types d hd)

theorem Assign.held_err (hP : Helpers M) {a : Assign} (ha : a.Fine) {T : Tables} {e : Err} (h : Stmt.Ev M T a.query (.error e)) :
    Stmt.Ev M T a.held (.error e) := by
  cases h with
  | err h =>
    refine .err (project_err.2 ?_)
    rcases project_err.1 h with h | ⟨l, h1, r, h2, h3⟩
    · exact .inl h
    · refine .inr ⟨l, h1, r, h2, ?_⟩
      rw [values_of_zip ha.count] at h3
      rw [values_of_zip (by simp [ha.count])]
      exact exprs_err.2 (Tree.held_err hP ha.count ha.plain (exprs_err.1 h3))

/-! ## The state -/

/-- 意味: 変数のテーブルの値から取り出した、変数の値。 -/
def takenAs (t : Ty) (h : Value) : Value := match t with
  | .array _ => match h with
    | some (.struct [d]) => d
    | _ => none
  | _ => h

theorem takenAs_held (t : Ty) (v : Value) : takenAs t (heldAs t v) = v := by
  cases t <;> try rfl
  cases v <;> rfl

/-- 意味: スクリプトの途中の、変数の値。 -/
def State.values (τ : VarTypes) (st : State) : Values where
  value := fun n => match τ n, st.lookup n with
    | some t, some (some [[h]]) => some (t, takenAs t h)
    | _, _ => none
  defs := τ.defs

/-- 意味: どの変数のテーブルも、値を 1 つ、変数のテーブルでの形で持つこと。 -/
def State.Held (τ : VarTypes) (st : State) : Prop := ∀ n t, τ n = some t → ∃ v, st.lookup n = some (some [[heldAs t v]])

theorem held_values {st : State} {n t v} (ht : τ n = some t) (hl : st.lookup n = some (some [[heldAs t v]])) :
    st.values τ n = some (t, v) := by
  simp [State.values, ht, hl, takenAs_held]

theorem State.Held.typed {st : State} (h : st.Held τ) : Typed τ (st.values τ) := by
  refine ⟨fun n => ?_, rfl⟩
  cases ht : τ n with
  | none => simp [State.values, ht]
  | some t => obtain ⟨v, hv⟩ := h n t ht; rw [held_values ht hv]; rfl

theorem State.Held.keeps {st : State} (h : st.Held τ) (hw : τ Core.workName = none) (T : Tables) :
    Ctx.Keeps (st.values τ) (.mk (st.tables T) []) (.mk (st.tables T) []) := by
  refine .mk (fun _ => .mk T []) (by rw [← Option.map_eq_none_iff (f := (·.1)), ← h.typed.1, hw]) (fun _ _ _ h => h) (fun n x hx r => ?_) nofun nofun
  have ht : τ n = some x.1 := by rw [h.typed.1 n, hx]; rfl
  obtain ⟨v, hv⟩ := h n _ ht
  have := held_values ht hv
  rw [hx] at this
  have e : x = (x.1, v) := Option.some.inj this
  simp only [State.tables, hv]
  rw [e]
  exact Iff.rfl

/-- What is written of a variable's value is a variable's value again. -/
theorem written_held : ∀ {ts : List Ty} {ss : List SqlType} {vs ws : List Value}, vs.length = ts.length → ts.mapM Ty.sql? = some ss →
    Datum.writeFields (List.zipWith heldAs ts vs) (ts.filterMap fun t => (heldIn t).sql?) = some ws →
    ∃ us : List Value, us.length = ts.length ∧ ws = List.zipWith heldAs ts us
  | [], _, [], ws, _, _, h => by
    refine ⟨[], rfl, ?_⟩; simp [Datum.writeFields] at h; simp [h]
  | t :: ts, ss, v :: vs, ws, hl, hs, h => by
    rw [List.mapM_cons] at hs
    cases h1 : t.sql? with
    | none => simp [h1] at hs
    | some s =>
      cases h2 : ts.mapM Ty.sql? with
      | none => simp [h1, h2] at hs
      | some ss' =>
        have hl : vs.length = ts.length := by simpa using hl
        have hi : ∃ u, (heldIn t).sql? = some u := Option.isSome_iff_exists.1 (heldIn_sql (by simp [h1]))
        obtain ⟨u, hu⟩ := hi
        rw [List.zipWith_cons_cons, List.filterMap_cons_some (f := fun t => (heldIn t).sql?) hu] at h
        -- the first value
        have key : ∃ w ws', ws = heldAs t w :: ws' ∧ Datum.writeFields (List.zipWith heldAs ts vs) (ts.filterMap fun t => (heldIn t).sql?) = some ws' := by
          cases t with
          | array e =>
            have he : ∃ e', u = .struct [("value", .array e')] := by
              simp only [Ty.sql?, Option.map_eq_some_iff] at h1
              obtain ⟨e', h3, _⟩ := h1
              refine ⟨e', ?_⟩
              simp [heldIn, Ty.sql?, Ty.sql?.fields, h3] at hu
              exact hu.symm
            obtain ⟨e', rfl⟩ := he
            cases v with
            | none =>
              simp only [heldAs, Option.map_none, Datum.writeFields, SqlType.writtenNull, Option.map_eq_some_iff] at h
              obtain ⟨ws', h3, rfl⟩ := h
              exact ⟨none, ws', rfl, h3⟩
            | some d =>
              simp only [heldAs, Option.map_some, Datum.writeFields, Datum.write, List.map_cons, List.map_nil] at h
              cases h3 : d.write (.array e') with
              | none => simp [h3] at h
              | some d' =>
                simp only [h3, Option.map_some] at h
                split at h
                · rename_i h4 h5; cases h4; cases h; exact ⟨some d', _, rfl, h5⟩
                · cases h
          | _ =>
            cases v with
            | none =>
              simp only [heldAs, Datum.writeFields, Option.map_eq_some_iff] at h
              obtain ⟨ws', h3, rfl⟩ := h
              exact ⟨_, ws', rfl, h3⟩
            | some d =>
              simp only [heldAs, Datum.writeFields] at h
              split at h
              · rename_i h5; cases h; exact ⟨_, _, rfl, h5⟩
              · cases h
        obtain ⟨w, ws', rfl, h3⟩ := key
        obtain ⟨us, h4, rfl⟩ := written_held hl h2 h3
        exact ⟨w :: us, by simp [h4], rfl⟩
  | [], _, _ :: _, _, hl, _, _ | _ :: _, _, [], _, hl, _, _ => by simp at hl

/-- 意味: 型 `t` の変数の値 `v` を、変数のテーブルに書き込んでも、変わらないこと。変数が持つ値は、前に書き込んだもので、書き込んだ値はもう一度書き込んでも変わらない
（`Core.Row.write_again`）。 -/
def SettledValue (t : Ty) (v : Value) : Prop := ∀ u, (heldIn t).sql? = some u → Core.Row.write [heldAs t v] [u] = some [heldAs t v]

/-- 意味: `τ` に見える変数は、どれも `τ'` に、同じ型で見えること。 -/
def VarTypes.Within (τ τ' : VarTypes) : Prop := ∀ n t, τ n = some t → τ' n = some t

/-- 意味: どの変数も値を持ち、その値は、変数のテーブルにもう一度書き込んでも変わらないこと。 -/
def State.Settled (τ : VarTypes) (st : State) : Prop := ∀ n t, τ n = some t → ∃ v, st.lookup n = some (some [[heldAs t v]]) ∧ SettledValue t v

theorem State.Settled.held {τ : VarTypes} {st : State} (h : st.Settled τ) : st.Held τ := fun n t hn => (h n t hn).imp fun _ h => h.1

theorem State.Settled.within {τ σ : VarTypes} {st : State} (h : st.Settled σ) (hs : τ.Within σ) : st.Settled τ := fun n t hn => h n t (hs n t hn)

/-- Before the first DECLARE there is no variable. -/
theorem State.Settled.empty {τ : VarTypes} {st : State} (h : ∀ n, τ n = none) : st.Settled τ := fun n t hn => by rw [h n] at hn; cases hn

/-- A row is written field by field. -/
theorem writeFields_cons {x : Value} {xs ys : List Value} {t : SqlType} {ts : List SqlType} (h : Datum.writeFields (x :: xs) (t :: ts) = some ys) :
    ∃ y zs, ys = y :: zs ∧ Datum.writeFields [x] [t] = some [y] ∧ Datum.writeFields xs ts = some zs := by
  cases x with
  | none =>
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, zs, rfl, by simp [Datum.writeFields], hz⟩
  | some d =>
    unfold Datum.writeFields at h
    split at h
    · rename_i d' zs h1 h2
      cases h
      exact ⟨_, zs, rfl, by simp [Datum.writeFields, h1], h2⟩
    · cases h

/-- Values that were written together can each be written again. -/
theorem written_settled : ∀ {ts : List Ty} {us : List Value}, us.length = ts.length → (∀ t ∈ ts, t.sql?.isSome = true) →
    Core.Row.write (List.zipWith heldAs ts us) (ts.filterMap fun t => (heldIn t).sql?) = some (List.zipWith heldAs ts us) →
    ∀ p ∈ ts.zip us, SettledValue p.1 p.2
  | [], _, _, _, _ => by simp
  | _ :: _, [], hl, _, _ => by simp at hl
  | t :: ts, v :: us, hl, ht, h => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql (ht t List.mem_cons_self))
    unfold Core.Row.write at h
    rw [List.zipWith_cons_cons, List.filterMap_cons_some (f := fun t => (heldIn t).sql?) hu] at h
    obtain ⟨y, zs, h1, h2, h3⟩ := writeFields_cons h
    cases h1
    intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro u' hu'
      rw [hu] at hu'; cases hu'
      exact h2
    · exact written_settled (by simpa using hl) (fun t h => ht t (List.mem_cons_of_mem _ h)) h3 p hp

/-- As `lookup_set`, with the place of the value. -/
theorem lookup_put : ∀ {ns : List String} {ts : List Ty} {us : List Value} {n : String} {t : Ty}, us.length = ts.length → (ns.zip ts).lookup n = some t →
    ∃ v, (t, v) ∈ ts.zip us ∧ (ns.zip ((List.zipWith heldAs ts us).map fun v => some [[v]])).lookup n = some (some [[heldAs t v]])
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | m :: ns, t' :: ts, u :: us, n, t, hl, h => by
    simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨u, List.mem_cons_self, rfl⟩
    · obtain ⟨v, h1, h2⟩ := lookup_put (by simpa using hl) h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩

/-! ## Rows that are read and written again -/

section
variable {M : Meaning} {T : Tables} {t : Target}

theorem all_types : t.all.types = t.types := by
  unfold Stmt.types Target.all Target.types; simp [List.filterMap_map, Function.comp_def]

/-- Reading a whole table looks at nothing but this table, and asks for no function. -/
theorem all_same {M' : Meaning} {T' : Tables} (h : ∀ r, T t.name r ↔ T' t.name r) {res} (he : Stmt.Ev M T t.all res) : Stmt.Ev M' T' t.all res := by
  have key : ∀ {res}, Scan.Ev M (.mk T []) .empty t.scan res → Scan.Ev M' (.mk T' []) .empty t.scan res := by
    intro res h1
    cases h1 with
    | table h2 h3 h4 => exact .table ((h _).1 h2) h3 h4
    | tableErr h2 => exact .tableErr ((h _).1 h2)
    | input hm _ => simp [Target.scan, Scan.inputs] at hm
  cases he with
  | rows h1 h2 h3 => exact .rows (key h1) h2 h3
  | err h1 => exact .err (key h1)

/-- Rows that were written are read as they are. -/
theorem all_of {K : List (List Value)} (ha : AllKept t.cols) (hi : t.ids.Nodup) (hT : ∀ r, T t.name r ↔ r = .ok (K.map store))
    (hK : ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r) : Put t.types (Stmt.Ev M T t.all) (.ok K) := by
  have h1 : ∀ r ∈ K, (Head.at ⟨t.cols, false, []⟩ (List.range t.cols.length)).mapM (store r) = some (id r) := fun r hr => by
    rw [at_all ha, ← (hK r hr).1]; exact store_range
  have h2 : (⟨t.cols, false, []⟩ : Head).ids = t.ids := by
    unfold Head.ids Head.cols kept Target.ids; rw [List.filter_eq_self.2 ha]
  refine ⟨.ok K, .rows (l := K.map fun r => .of t.ids r) ?_ ?_ (.refl _), ?_⟩
  · have := (stored_ok (M := M) (x := .mk T []) (o := .empty) (h := ⟨t.cols, false, []⟩) (a := "") (is := List.range t.cols.length) hT h1
      (l := K.map fun r => .of t.ids r)).2 (by rw [h2]; exact .refl _)
    exact this
  · rw [List.mapM_map]
    refine mapM_id fun r hr => ?_
    simp only [Function.comp, Target.all, List.map_map]
    exact vals_of hi (by simpa [Target.ids] using (hK r hr).1.symm)
  · show _ = stored _ _
    unfold stored writeAll
    rw [mapM_id fun r hr => (hK r hr).2]

/-- Variables that keep their value: it is read from their tables and written again. -/
theorem unmoved_vars {st : State} : ∀ {ns : List String} {cs : List Col}, ns.length = cs.length →
    (∀ p ∈ ns.zip cs, p.2.type.sql?.isSome = true ∧ ∃ v, st.lookup p.1 = some (some [[heldAs p.2.type v]]) ∧ SettledValue p.2.type v) →
    ∃ rs, Unmoved M (st.tables T) ((ns.zip ((cs.map heldCol).map fun c => (c.name, c))).map fun p => ⟨p.1, [p.2.2], []⟩) (.ok rs) ∧ ns.mapM (fun n => st.lookup n) = some (rs.map some)
  | [], [], _, _ => ⟨[], .nil, rfl⟩
  | n :: ns, c :: cs, hl, h => by
    obtain ⟨hs, v, h1, h2⟩ := h (n, c) (by simp)
    obtain ⟨rs, h3, h4⟩ := unmoved_vars (ns := ns) (cs := cs) (by simpa using hl) fun p hp => h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql hs)
    refine ⟨[[heldAs c.type v]] :: rs, ?_, by rw [List.mapM_cons, h1, h4]; rfl⟩
    refine .cons (all_of (t := ⟨n, [heldCol c], []⟩) (fun d hd => ?_) (by simp [Target.ids]) (fun r => ?_) fun r hr => ?_) h3
    · cases List.mem_singleton.1 hd; exact heldIn_sql hs
    · unfold State.tables; rw [h1]
    · cases List.mem_singleton.1 hr
      exact ⟨rfl, by simpa [Target.types, heldCol, hu] using h2 u hu⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

end

/-! ## The script -/

/-- 意味: 変数を置き換える前の、スクリプトの文。変数に値を入れる文か、それを変数 `flag` が TRUE のときだけ行う文か、ほかの文。 -/
inductive Original where
  | set (a : Assign)
  | setIf (flag : String) (a : Assign)
  | other (c : Command)

/-- 意味: 文 `w` を、変数 `f` が TRUE のときだけ行う文。 -/
def Original.under (f : String) : Original → Original
  | .set a | .setIf _ a => .setIf f a
  | .other c => .other (.gated f c)

/-- 意味: `f` があれば、変数 `f` が TRUE のときだけ文 `w` を行う文。無ければ、`w` のまま。 -/
def Original.when (f : Option String) (w : Original) : Original := match f with
  | some f => w.under f
  | none => w

/-- 意味: 文から、それを行うかどうかを決める条件を除いたもの。条件が無ければ、文のまま。 -/
def Original.free : Original → Original
  | .setIf _ a => .set a
  | .other (.gated _ c) => .other c
  | w => w

/-- 意味: 条件を付けられる文であること。変数に値を入れる文と、行を変える文と、確かめるだけか、結果を誰も読まない問い合わせである。 -/
def Original.gates : Original → Bool
  | .set _ => true
  | .setIf .. => false
  | .other c => c.kept.isSome

/-- **One statement of a script with variables.** `τ`: the variables it may read, with their types.

意味: 変数を置き換える前の文 1 つの後の状態か、エラー。変数を読む式の値は、そのときの変数の値である。変数に入れる値は、テーブルに書き込むときと同じ形になる
（配列に NULL の要素があれば、エラー）。ただし NULL の配列は NULL のままである。条件の付いた代入は、条件の変数が TRUE でなければ、何も計算せず、変数の値を変えない。 -/
inductive Original.Step (M : Meaning) (τ : VarTypes) (E : String → Option Bool) (T : Tables) (st : State) : Original → Except Err State → Prop
  | set {a vs ws} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.ok [vs]) →
      Core.Row.write (List.zipWith heldAs (a.cols.map (·.type)) vs) a.held.types = some ws →
      Original.Step M τ E T st (.set a) (.ok (a.tables.zip (ws.map fun v => some [[v]]) ++ st))
  | unfit {a vs} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.ok [vs]) →
      Core.Row.write (List.zipWith heldAs (a.cols.map (·.type)) vs) a.held.types = none → Original.Step M τ E T st (.set a) (.error .nullElement)
  | setErr {a e} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.error e) → Original.Step M τ E T st (.set a) (.error e)
  | setOpen {f a l res} : st.tables T f (.ok l) → Opened l → Original.Step M τ E T st (.set a) res → Original.Step M τ E T st (.setIf f a) res
  | setShut {f a l vs} : st.tables T f (.ok l) → ¬ Opened l → a.tables.mapM (fun n => st.lookup n) = some vs → Original.Step M τ E T st (.setIf f a) (.ok (a.tables.zip vs ++ st))
  | setFlagErr {f a e} : st.tables T f (.error e) → Original.Step M τ E T st (.setIf f a) (.error e)
  | other {c res} : Step.Ev (M.reading (st.values τ)) E T st c res → Original.Step M τ E T st (.other c) res

/-- **A script with variables.**

意味: 変数を置き換える前のスクリプトの結果として許されるもの。後の状態と、エラーで終わったときはそのエラー。文ごとに、使う関数の意味と、見える変数を持つ。 -/
inductive Original.Ev (E : String → Option Bool) (S : Meaning → Tables) : State → List (Meaning × VarTypes × Original) → State × Option Err → Prop
  | done {st} : Original.Ev E S st [] (st, none)
  | next {st M τ w st' ws res} : Original.Step M τ E (S M) st w (.ok st') → Original.Ev E S st' ws res → Original.Ev E S st ((M, τ, w) :: ws) res
  | stop {st M τ w ws e} : Original.Step M τ E (S M) st w (.error e) → Original.Ev E S st ((M, τ, w) :: ws) (st, some e)

/-- 意味: 文 `c` が、元の文の変数を読む所を、変数のテーブルを使って書き直しただけのものであること。変数に値を入れる文では、値を変数のテーブルでの形にする。 -/
inductive Original.Reads (τ : VarTypes) : Original → Command → Prop
  | set {a b : Assign} : b.tables = a.tables → b.cols = a.cols → b.Fine → b.tables.length = b.cols.length →
      (∀ V, Typed τ V → Scan.Reads V a.query.scan b.query.scan) → Original.Reads τ (.set a) (.set b.tables b.held)
  | dml {t d d'} : τ t.name = none → (∀ V, Typed τ V → Dml.Reads V t d d') → Original.Reads τ (.other (.dml t d)) (.dml t d')
  | setIf {f a c} : Original.Reads τ (.set a) c → Original.Reads τ (.setIf f a) (.gated f c)
  | gated {f c c'} : Original.Reads τ (.other c) c' → c.kept.isSome = true → Original.Reads τ (.other (.gated f c)) (.gated f c')
  | create {n m p out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.create n m p ⟨out, s, false⟩)) (.create n m p ⟨out, s', false⟩)
  | empty {n m p cs} : Original.Reads τ (.other (.empty n m p cs)) (.empty n m p cs)
  | drop {n quiet} : Original.Reads τ (.other (.drop n quiet)) (.drop n quiet)
  | assert {out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.assert ⟨out, s, false⟩)) (.assert ⟨out, s', false⟩)
  | query {out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.query false ⟨out, s, false⟩)) (.query false ⟨out, s', false⟩)

/-- 意味: 文 `w` の後に変数 `τ'` が見えるとき、どれも、`w` が値を入れたものか、前から見えて、`w` が書きも消しもしないものであること。 -/
def Original.Leaves (τ : VarTypes) (w : Original) (τ' : VarTypes) : Prop := ∀ n t, τ' n = some t → match w with
  | .set a | .setIf _ a => (a.tables.zip (a.cols.map (·.type))).lookup n = some t ∨ (n ∉ a.tables ∧ τ n = some t)
  | .other c => n ∉ c.writes ∧ n ∉ c.dropped ∧ τ n = some t

/-- 意味: 条件の付いた代入なら、値を入れるどの変数も、変数 `τ` のうちにあって、同じ型の値を前から持つこと。条件が成り立たないとき、その値が残る。 -/
def Original.Known (τ : VarTypes) : Original → Prop
  | .setIf _ a => ∀ p ∈ a.tables.zip (a.cols.map (·.type)), τ p.1 = some p.2
  | _ => True

/-- 意味: 結果を誰も読まない問い合わせであること。条件が付いていてもよい。 -/
inductive Command.Made : Command → Prop
  | query {b q} : Command.Made (.query b q)
  | gated {f b q} : Command.Made (.gated f (.query b q))

/-- A query that nobody reads changes nothing. -/
theorem Command.Made.stays {c : Command} (hc : c.Made) {M : Meaning} {E T} {st st' : State} (h : Step.Ev M E T st c (.ok st')) : st' = st := by
  cases hc with
  | query => cases h <;> first | simp [Command.writes] | (rename_i h; cases h)
  | gated => cases h <;> first | simp [Command.writes] | (rename_i h; cases h)

/-- **A script, and the same over the tables of the variables.** `σ`: the variables that have a value before the first statement. A statement may see less than these (`τ`): the body of a
procedure does not see the variables of its caller, which keep their values meanwhile. `beside`: a query that the translation puts before a statement, for
errors that the statement may meet on rows it drops.

意味: 元のスクリプトと、変数をテーブルに置き換えたスクリプト。置き換えた方には、落とす行の上のエラーのための問い合わせが加わることがある。 -/
inductive Script.Reads : (σ : VarTypes) → List (Meaning × VarTypes × Original) → List (Meaning × Command) → Prop
  | nil {σ} : Script.Reads σ [] []
  | cons {σ σ' M τ w c ws cs} : Helpers M → τ Core.workName = none → τ.Within σ → Original.Reads τ w c → w.Known σ → w.Leaves σ σ' → Script.Reads σ' ws cs →
      Script.Reads σ ((M, τ, w) :: ws) ((M, c) :: cs)
  | beside {σ M c ws cs} : c.Made → Script.Reads σ ws cs → Script.Reads σ ws ((M, c) :: cs)

/-- More variables may have a value. -/
theorem Script.Reads.within {σ σ' : VarTypes} {ws cs} (h : Script.Reads σ ws cs) (hs : σ.Within σ') : Script.Reads σ' ws cs := by
  induction h generalizing σ' with
  | nil => exact .nil
  | beside hc _ ih => exact .beside hc (ih hs)
  | @cons _ _ _ _ w _ _ _ hP hw h1 h2 h0 h3 h4 _ =>
    refine .cons hP hw (fun n t hn => hs n t (h1 n t hn)) h2 (by cases w <;> first | trivial | exact fun p hp => hs _ _ (h0 p hp)) (fun n t hn => ?_) h4
    have := h3 n t hn
    cases w with
    | set | setIf => exact this.imp id fun h => ⟨h.1, hs n t h.2⟩
    | other => exact ⟨this.1, this.2.1, hs n t this.2.2⟩

theorem State.Held.within {st : State} {σ : VarTypes} (h : st.Held σ) (hs : τ.Within σ) : st.Held τ := fun n t hn => h n t (hs n t hn)

/-- 意味: スクリプトが、結果を誰も読まない問い合わせに着いて、それに、許される結果が 1 つも無いこと。変換が受け入れた問い合わせでは起きない
（`Tree.Progress`）が、ここでは、それを使わない。 -/
def Script.Stuck (E : String → Option Bool) (S : Meaning → Tables) (st : State) (cs : List (Meaning × Command)) : Prop :=
  ∃ before after M c st', cs = before ++ (M, c) :: after ∧ c.Made ∧ Script.Ev E S st before (st', none) ∧ ∀ res, ¬ Step.Ev M E (S M) st' c res

theorem Script.Stuck.next {E S st st' M c cs} (h1 : Step.Ev M E (S M) st c (.ok st')) (h : Script.Stuck E S st' cs) : Script.Stuck E S st ((M, c) :: cs) := by
  obtain ⟨b, a, M', q, st'', rfl, h0, h2, h3⟩ := h
  exact ⟨(M, c) :: b, a, M', q, st'', rfl, h0, .next h1 h2, h3⟩

theorem stmt_reads [M.Whole] {st : State} (h : st.Held τ) (hw : τ Core.workName = none) {T : Tables} {out : List (String × Col)} {s s' : Scan} {res}
    (hr : ∀ V, Typed τ V → Scan.Reads V s s') (he : Stmt.Ev (M.reading (st.values τ)) (st.tables T) ⟨out, s, false⟩ res) :
    Stmt.Ev M (st.tables T) ⟨out, s', false⟩ res := by
  cases he with
  | rows h1 h2 h3 => exact .rows (h1.reads (h.keeps hw T) (hr _ h.typed)) h2 h3
  | err h1 => exact .err (h1.reads (h.keeps hw T) (hr _ h.typed))

/-- 意味: 元の文が、`Dml.Idle` が述べるエラーで終わること。 -/
def Original.Idle (M : Meaning) (τ : VarTypes) (T : Tables) (st : State) (w : Original) (e : Err) : Prop :=
  ∃ t d, (w = .other (.dml t d) ∨ ∃ f, w = .other (.gated f (.dml t d))) ∧ Dml.Idle (M.reading (st.values τ)) (.mk (st.tables T) []) d e

/-- The statement is one of `ws`. Without that the claim would hold of every script: some statement somewhere always fails in this way.

意味: 文の並び `ws` のどれかの文が、その文に付いた意味 `x.1` で、`Original.Idle` の失敗をしうること。`S` は、前からあるものの内容。 -/
def Idles (S : Meaning → Tables) (ws : List (Meaning × VarTypes × Original)) : Prop := ∃ x ∈ ws, ∃ st e, x.2.2.Idle x.1 x.2.1 (S x.1) st e

/-- 題名: UPDATE、DELETE、MERGE の無い文の並びには、書かれた文だけに起きうる失敗は無い

変数:
* `S` — 前からあるものの内容
* `ws` — 文の並び。例: DECLARE と INSERT だけ -/
theorem no_idles {S : Meaning → Tables} {ws : List (Meaning × VarTypes × Original)}
    (h : ∀ x ∈ ws, ∀ t d, (x.2.2 = .other (.dml t d) ∨ ∃ f, x.2.2 = .other (.gated f (.dml t d))) → (∃ src, d = .insert src) ∨ d = .truncate) : ¬ Idles S ws := by
  rintro ⟨x, hx, st, e, t, d, h1, h2⟩
  rcases h x hx t d h1 with ⟨src, rfl⟩ | rfl <;> cases h2

theorem kept_runs {E : String → Option Bool} {st : State} : ∀ {c : Command}, c.kept.isSome = true → c.runs E st
  | .dml .., _ | .set .., _ | .assert _, _ | .query .., _ => trivial
  | .create .., h | .empty .., h | .drop .., h | .gated .., h => by cases h

/-- What a statement does that can stand under a condition is what it writes. -/
theorem step_kept {E : String → Option Bool} {T : Tables} {st : State} {c : Command} {res : Except Err State} (hk : c.kept.isSome = true) (h : Step.Ev M E T st c res) :
    (∃ rs, Command.Ev M (st.tables T) c (.ok rs) ∧ res = .ok (c.writes.zip (rs.map some) ++ st)) ∨ ∃ e, Command.Ev M (st.tables T) c (.error e) ∧ res = .error e := by
  cases h with
  | run _ h => exact .inl ⟨_, h, rfl⟩
  | fail _ h => exact .inr ⟨_, h, rfl⟩
  | there h | keep h => cases c <;> first | cases h; done | cases hk
  | drop | dropErr => cases hk

theorem step_open {E : String → Option Bool} {T : Tables} {st : State} {f : String} {l : List Stored} {c : Command} {res : Except Err State} (hk : c.kept.isSome = true)
    (h1 : st.tables T f (.ok l)) (h2 : Opened l) (h : Step.Ev M E T st c res) : Step.Ev M E T st (.gated f c) res := by
  rcases step_kept hk h with ⟨rs, h3, rfl⟩ | ⟨e, h3, rfl⟩
  · exact .run (c := .gated f c) trivial (.taken h1 h2 h3)
  · exact .fail trivial (.taken h1 h2 h3)

/-- 題名: 条件の変数が TRUE のとき、条件の付いた文は、条件の無い文の結果をどれも許す

変数:
* `M` — 関数の意味
* `τ` — 文が読める変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `f` — 条件の変数
* `l` — 条件の変数のテーブルの行
* `w` — 条件の無い文
* `res` — 結果 -/
theorem when_open {E : String → Option Bool} {T : Tables} {st : State} {f : String} {l : List Stored} {w : Original} {res : Except Err State} (hw : w.gates = true)
    (h1 : st.tables T f (.ok l)) (h2 : Opened l) (h : Original.Step M τ E T st w res) : Original.Step M τ E T st (w.under f) res := by
  cases w with
  | set => exact .setOpen h1 h2 h
  | setIf => cases hw
  | other => cases h with | other h => exact .other (step_open hw h1 h2 h)

theorem kept_lookup {st : State} : ∀ {ns : List String} {vs}, ns.mapM (fun n => st.lookup n) = some vs → ∀ n, (ns.zip vs ++ st : State).lookup n = st.lookup n
  | [], _, _, _ => by simp
  | m :: ns, vs, h, n => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ws, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    split
    · rename_i e; rw [beq_iff_eq.1 e]; exact h1.symm
    · exact kept_lookup h2 n

/-- 題名: 条件の変数が TRUE でないとき、条件の付いた SET は、必ず成功し、どの変数もテーブルも変えない

変数:
* `M` — 関数の意味
* `τ` — 文が読める変数の型
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `f` — 条件の変数
* `l` — 条件の変数のテーブルの行
* `a` — 条件の無い SET
* `res` — 結果 -/
theorem set_shut {E : String → Option Bool} {T : Tables} {st : State} {f : String} {l : List Stored} {a : Assign} {res : Except Err State}
    (hf : ∀ r, st.tables T f r ↔ r = .ok l) (ho : ¬ Opened l) (h : Original.Step M τ E T st (.setIf f a) res) : ∃ t, res = .ok t ∧ ∀ n, t.lookup n = st.lookup n := by
  cases h with
  | setOpen h1 h2 => cases (hf _).1 h1; exact absurd h2 ho
  | setShut _ _ h => exact ⟨_, rfl, kept_lookup h⟩
  | setFlagErr h => cases (hf _).1 h

theorem unmoved_any {M' : Meaning} {T : Tables} {ts : List Target} {res} (h : Unmoved M T ts res) : Unmoved M' T ts res := by
  have all {t : Target} {res} (h : Put t.types (Stmt.Ev M T t.all) res) : Put t.types (Stmt.Ev M' T t.all) res :=
    let ⟨r, h3, h4⟩ := h; ⟨r, all_same (fun _ => .rfl) h3, h4⟩
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (all h) ih
  | err h => exact .err (all h)
  | later h _ ih => exact .later (all h) ih

theorem Original.Reads.kept {w : Original} {c' : Command} (h : Original.Reads τ w c') : ∀ {c}, w = .other c → c'.kept = c.kept := by
  intro c e
  cases h <;> cases e <;> rfl

theorem Original.Reads.writes {w : Original} {c' : Command} (h : Original.Reads τ w c') : match w with | .other c => c'.writes = c.writes | _ => True := by
  induction h with
  | gated _ _ ih => exact ih
  | setIf | set => trivial
  | _ => rfl

/-- One statement. -/
theorem Original.Step.reads [M.Whole] {st : State} {σ : VarTypes} {E T w c res} (hP : Helpers M) (hσ : st.Settled σ) (h : st.Held τ) (hw : τ Core.workName = none)
    (hr : Original.Reads τ w c) (hk : w.Known σ) (he : Original.Step M τ E T st w res) :
    Step.Ev M E T st c res ∨ (∃ e, Step.Ev M E T st c (.error e)) ∨ ∃ e, res = .error e ∧ Original.Idle M τ T st w e := by
  have put {out s s' ts res} (hs : ∀ V, Typed τ V → Scan.Reads V s s') (hp : Put ts (Stmt.Ev (M.reading (st.values τ)) (st.tables T) ⟨out, s, false⟩) res) :
      Put ts (Stmt.Ev M (st.tables T) ⟨out, s', false⟩) res := by
    obtain ⟨r, h1, h2⟩ := hp; exact ⟨r, stmt_reads h hw hs h1, h2⟩
  induction hr generalizing res with
  | @set a b e1 e2 hf hl hs =>
    have hq : ∀ {res}, Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query res → Stmt.Ev M (st.tables T) b.query res := by
      intro res h1
      have : b.query = ⟨a.query.output, b.query.scan, false⟩ := by unfold Assign.query; rw [e2]
      rw [this]; exact stmt_reads h hw hs h1
    have ht : a.held.types = b.held.types := by unfold Assign.held Stmt.types; dsimp only; rw [e2]
    cases he with
    | @set _ vs ws h1 h2 =>
      left
      have h3 := Assign.held_ok hP hf (hq h1)
      rw [← e1]
      rw [ht, ← e2] at h2
      have := Step.Ev.run (M := M) (E := E) (T := T) (st := st) (c := .set b.tables b.held) (rs := ws.map fun v => [[v]]) trivial
        (.set ⟨_, h3, by show _ = stored _ _; simp [stored, writeAll, h2]⟩)
      simpa [Command.writes, Function.comp_def] using this
    | @unfit _ vs h1 h2 =>
      left
      have h3 := Assign.held_ok hP hf (hq h1)
      rw [ht, ← e2] at h2
      exact .fail trivial (.setErr ⟨_, h3, by show _ = stored _ _; simp [stored, writeAll, h2]⟩)
    | setErr h1 => exact .inl (.fail trivial (.setErr ⟨_, Assign.held_err hP hf (hq h1), rfl⟩))
  | @dml t d d' h1 h2 =>
    have hn : st.values τ t.name = none := by rw [← Option.map_eq_none_iff (f := (·.1)), ← h.typed.1, h1]
    have hv : st.values τ Core.workName = none := by rw [← Option.map_eq_none_iff (f := (·.1)), ← h.typed.1, hw]
    cases he with
    | other he =>
      cases he with
      | run _ h3 =>
        cases h3 with
        | dml h3 =>
          obtain ⟨r, h3, h4⟩ := h3
          rcases h3.reads (h.keeps hw T) hn hv (h2 _ h.typed) with h5 | h5 | ⟨e, rfl, _⟩
          · exact .inl (.run trivial (.dml ⟨_, h5, h4⟩))
          · exact .inr (.inl ⟨_, .fail trivial (.dmlErr ⟨_, h5, rfl⟩)⟩)
          · cases h4
      | fail _ h3 =>
        cases h3 with
        | dmlErr h3 =>
          obtain ⟨r, h3, h4⟩ := h3
          rcases h3.reads (h.keeps hw T) hn hv (h2 _ h.typed) with h5 | h5 | ⟨e, rfl, h5⟩
          · exact .inl (.fail trivial (.dmlErr ⟨_, h5, h4⟩))
          · exact .inr (.inl ⟨_, .fail trivial (.dmlErr ⟨_, h5, rfl⟩)⟩)
          · cases h4; exact .inr (.inr ⟨_, rfl, _, _, .inl rfl, h5⟩)
      | there h3 | keep h3 => cases h3
  | @setIf f a c hr ih =>
    have hc : c.kept.isSome = true := by cases hr; rfl
    cases he with
    | setOpen h1 h2 he =>
      rcases ih trivial he with h3 | ⟨e, h3⟩ | ⟨e, _, t, d, h3 | ⟨_, h3⟩, _⟩
      · exact .inl (step_open hc h1 h2 h3)
      · exact .inr (.inl ⟨e, step_open hc h1 h2 h3⟩)
      · cases h3
      · cases h3
    | setFlagErr h1 => exact .inl (.fail trivial (.flagErr h1))
    | @setShut _ _ l vs h1 h2 h3 =>
      left
      cases hr with
      | @set _ b e1 e2 hf hl hs =>
        have hz : ∀ p ∈ b.tables.zip b.cols, p.2.type.sql?.isSome = true ∧ ∃ v, st.lookup p.1 = some (some [[heldAs p.2.type v]]) ∧ SettledValue p.2.type v := by
          intro p hp
          refine ⟨hf.types _ (List.of_mem_zip hp).2, hσ _ _ (hk (p.1, p.2.type) ?_)⟩
          rw [← e1, ← e2, List.zip_map_right]
          exact List.mem_map.2 ⟨p, hp, rfl⟩
        obtain ⟨rs, h4, h5⟩ := unmoved_vars (M := M) (T := T) hl hz
        rw [← e1, h5] at h3
        cases h3
        rw [← e1]
        exact .run (c := .gated f _) trivial (.shut h1 h2 rfl h4)
  | @gated f c c' hr hc ih =>
    have hc' : c'.kept.isSome = true := by rw [hr.kept rfl]; exact hc
    cases he with
    | other he =>
      have take {l r} (h1 : st.tables T f (.ok l)) (h2 : Opened l) (he : Step.Ev (M.reading (st.values τ)) E T st c r) :
          Step.Ev M E T st (.gated f c') r ∨ (∃ e, Step.Ev M E T st (.gated f c') (.error e)) ∨ ∃ e, r = .error e ∧ Original.Idle M τ T st (.other (.gated f c)) e := by
        rcases ih trivial (.other he) with h3 | ⟨e, h3⟩ | ⟨e, rfl, t, d, h3 | ⟨_, h3⟩, h4⟩
        · exact .inl (step_open hc' h1 h2 h3)
        · exact .inr (.inl ⟨e, step_open hc' h1 h2 h3⟩)
        · cases h3; exact .inr (.inr ⟨e, rfl, t, d, .inr ⟨f, rfl⟩, h4⟩)
        · cases h3; cases hc
      cases he with
      | run _ h3 =>
        cases h3 with
        | taken h1 h2 h3 => exact take h1 h2 (.run (kept_runs hc) h3)
        | shut h1 h2 h4 h3 =>
          have := Step.Ev.run (M := M) (E := E) (T := T) (st := st) (c := .gated f c') trivial (.shut h1 h2 ((hr.kept rfl).trans h4) (unmoved_any h3))
          rw [Command.writes, hr.writes] at this
          exact .inl this
      | fail _ h3 =>
        cases h3 with
        | taken h1 h2 h3 => exact take h1 h2 (.fail (kept_runs hc) h3)
        | shut h1 h2 h4 h3 => exact .inl (.fail trivial (.shut h1 h2 ((hr.kept rfl).trans h4) (unmoved_any h3)))
        | flagErr h1 => exact .inl (.fail trivial (.flagErr h1))
      | there h3 | keep h3 => cases h3
  | @create n m p out s s' h1 =>
    left
    cases he with
    | other he =>
      cases he with
      | run h2 h3 => cases h3 with | create h3 => exact .run h2 (.create (put h1 h3))
      | fail h2 h3 => cases h3 with | createErr h3 => exact .fail h2 (.createErr (put h1 h3))
      | there h2 h3 => cases h2; exact .there rfl h3
      | keep h2 h3 => cases h2; exact .keep rfl h3
  | empty =>
    left
    cases he with
    | other he =>
      cases he with
      | run h2 h3 => cases h3; exact .run h2 .empty
      | fail _ h3 => cases h3
      | there h2 h3 => exact .there h2 h3
      | keep h2 h3 => exact .keep h2 h3
  | drop =>
    left
    cases he with
    | other he =>
      cases he with
      | run h2 _ | fail h2 _ => exact h2.elim
      | there h2 | keep h2 => cases h2
      | drop h2 => exact .drop h2
      | dropErr h2 => exact .dropErr h2
  | assert h1 =>
    left
    cases he with
    | other he =>
      cases he with
      | run _ h3 => cases h3 with | assert h3 => exact .run trivial (.assert (stmt_reads h hw h1 h3))
      | fail _ h3 => cases h3 with
        | assertFails h3 h4 => exact .fail trivial (.assertFails (stmt_reads h hw h1 h3) h4)
        | assertErr h3 => exact .fail trivial (.assertErr (stmt_reads h hw h1 h3))
      | there h2 | keep h2 => cases h2
  | query h1 =>
    left
    cases he with
    | other he =>
      cases he with
      | run _ h3 => cases h3 with | query h3 => exact .run trivial (.query (put h1 h3))
      | fail _ h3 => cases h3 with | queryErr h3 => exact .fail trivial (.queryErr (put h1 h3))
      | there h2 | keep h2 => cases h2

theorem lookup_app {α : Type} {l m : List (String × α)} {n : String} : (l ++ m).lookup n = (l.lookup n).or (m.lookup n) := by
  induction l with
  | nil => simp
  | cons a l ih => obtain ⟨k, v⟩ := a; simp only [List.cons_append, List.lookup_cons]; split <;> simp [ih]

theorem lookup_miss {α : Type} : ∀ {ns : List String} {vs : List α} {n : String}, n ∉ ns → (ns.zip vs).lookup n = none
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | m :: ns, v :: vs, n, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 h.1]
    exact lookup_miss h.2

/-- 意味: 値を入れる文なら、どの変数の型も、値の意味を定めた型であること。読めた文では、確かめてある（`Original.Reads.holds`）。 -/
def Original.Holds : Original → Prop
  | .set a | .setIf _ a => ∀ c ∈ a.cols, c.type.sql?.isSome = true
  | .other _ => True

theorem Original.Reads.holds {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) : w.Holds := by
  cases h with
  | set _ e hf => exact fun c hc => hf.types c (e ▸ hc)
  | setIf h => cases h with | set _ e hf => exact fun c hc => hf.types c (e ▸ hc)
  | _ => trivial

variable {τ' : VarTypes}

private theorem pair_of_lookup {β : Type} {k : String} {b : β} : ∀ {l : List (String × β)}, l.lookup k = some b → (k, b) ∈ l
  | (m, c) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pair_of_lookup h)

theorem Original.Step.set_settled {st st' : State} {σ : VarTypes} {E T a} (h : st.Settled σ) (hr : (Original.set a).Holds)
    (he : Original.Step M τ E T st (.set a) (.ok st')) (hk : (Original.set a).Leaves σ τ') : st'.Settled τ' := by
  intro n t ht
  have hk := hk n t ht
  cases he with
  | @set _ vs ws h1 h2 =>
    have hlen : vs.length = (a.cols.map (·.type)).length := by
      cases h1 with
      | rows h3 h4 h5 =>
        obtain ⟨r, _, h7⟩ := Tree.Each.of_mem (each_mapM.1 h4) _ (h5.mem_iff.1 List.mem_cons_self)
        rw [vals_length h7]; simp [Assign.query]
    have hty : ∀ t ∈ a.cols.map (·.type), t.sql?.isSome = true := by
      intro u hu
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
      exact hr c hc
    obtain ⟨ss, hs⟩ : ∃ ss, (a.cols.map (·.type)).mapM Ty.sql? = some ss := by
      cases h : (a.cols.map (·.type)).mapM Ty.sql? with
      | some ss => exact ⟨ss, rfl⟩
      | none => obtain ⟨u, hu, h⟩ := mapM_none.1 h; have := hty u hu; rw [h] at this; cases this
    have ht : a.held.types = (a.cols.map (·.type)).filterMap fun t => (heldIn t).sql? := by
      unfold Assign.held Stmt.types; simp [List.filterMap_map, Function.comp_def, heldCol]
    rw [ht] at h2
    obtain ⟨us, h3, rfl⟩ := written_held hlen hs h2
    rw [lookup_app]
    rcases hk with hk | ⟨hk, h4⟩
    · obtain ⟨v, hm, hv⟩ := lookup_put h3 hk
      exact ⟨v, by rw [hv]; rfl, written_settled h3 hty (Core.Row.write_again h2) _ hm⟩
    · rw [lookup_miss hk]; exact h n t h4

/-- 題名: 文が成功した後も、変数の値は、もう一度書き込んでも変わらない値である

変数に入る値は、どれも書き込んだ結果で、書き込んだ結果は、もう一度書き込んでも変わらない。ほかの文は変数の値を変えない。

変数:
* `M` — 関数の意味
* `τ` — 文が読める変数の型
* `τ'` — 文の後に見える変数の型
* `σ` — 文の前に値を持つ変数
* `E` — テーブルが前からあるか
* `T` — 前の内容
* `st` — 文の前の状態
* `st'` — 文の後の状態
* `w` — 文 -/
theorem Original.Step.settled {st st' : State} {σ : VarTypes} {E T w} (h : st.Settled σ) (hr : w.Holds) (hn : w.Known σ)
    (he : Original.Step M τ E T st w (.ok st')) (hk : w.Leaves σ τ') : st'.Settled τ' := by
  cases he with
  | set h1 h2 => exact Original.Step.set_settled (E := E) h hr (.set h1 h2) hk
  | setOpen _ _ h1 => exact Original.Step.set_settled (a := _) h hr h1 hk
  | setShut _ _ h1 =>
    intro n t ht
    rw [kept_lookup h1 n]
    rcases hk n t ht with h2 | ⟨_, h2⟩
    · exact h n t (hn _ (pair_of_lookup h2))
    · exact h n t h2
  | @other c res he =>
    intro n t ht
    have hk := hk n t ht
    obtain ⟨h1, h2, h3⟩ := hk
    obtain ⟨v, hv, hs⟩ := h n t h3
    refine ⟨v, ?_, hs⟩
    cases he with
    | run _ _ => rw [lookup_app, lookup_miss h1]; exact hv
    | keep => exact hv
    | drop => simp only [Command.dropped, List.mem_singleton] at h2; rw [List.lookup_cons, beq_eq_false_iff_ne.2 h2]; exact hv

/-- **The script over the tables of the variables permits what the script with variables permits**, or it permits an error.

題名: 変数をテーブルに置き換えたスクリプトは、元のスクリプトに許される結果をどれも許すか、エラーで終わる実行を許す。元のスクリプトのエラーのうち、行を変える文の値と条件の中のサブクエリか外部の呼び出しが、テーブルに在るとは限らない何かの行の上で起こしうるものと、書き直しが加えた問い合わせか分岐の条件を付けた文に許される結果が無いときは除く

変数:
* `E` — スクリプトの前にテーブルがあるか
* `S` — スクリプトの前のテーブルの内容
* `ws` — 元のスクリプトの文
* `cs` — 変数をテーブルに置き換えた文
* `σ` — 最初の文の前に値を持つ変数
* `st` — 始まりの状態
* `res` — 終わりの状態と、エラーで終わったときはそのエラー
* `M` — 関数の意味
* `τ` — 変数の型
* `w` — 文
* `st'` — エラーで終わったときの状態
* `e` — エラー -/
theorem Original.Ev.reads {E : String → Option Bool} {S : Meaning → Tables} : ∀ {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)}
    {σ : VarTypes} {st : State} {res : State × Option Err}, Script.Reads σ ws cs → st.Settled σ → (∀ w ∈ ws, w.1.Whole) → Original.Ev E S st ws res →
    Script.Ev E S st cs res ∨ (∃ st' e, Script.Ev E S st cs (st', some e)) ∨ Script.Stuck E S st cs ∨
      ∃ M τ w st' e, (M, τ, w) ∈ ws ∧ res = (st', some e) ∧ Original.Idle M τ (S M) st' w e
  | _, _, _, st, res, .nil, _, _, he => by cases he; exact .inl .done
  | _, _, _, st, res, .beside (M := M) (c := c) (cs := cs) hc hr, hh, hM, he => by
    by_cases hq : ∃ r, Step.Ev M E (S M) st c r
    case neg => exact .inr (.inr (.inl ⟨[], cs, M, c, st, rfl, hc, .done, fun r h => hq ⟨r, h⟩⟩))
    obtain ⟨r, h1⟩ := hq
    cases r with
    | error e => exact .inr (.inl ⟨_, _, .stop h1⟩)
    | ok st' =>
      obtain rfl := hc.stays h1
      rcases Original.Ev.reads hr hh hM he with h4 | ⟨st', e, h4⟩ | h4 | h4
      · exact .inl (.next h1 h4)
      · exact .inr (.inl ⟨_, _, .next h1 h4⟩)
      · exact .inr (.inr (.inl (h4.next h1)))
      · exact .inr (.inr (.inr h4))
  | _, _, _, st, res, .cons hP hw hs h1 hn hk hr, hh, hM, he => by
    haveI := hM _ List.mem_cons_self
    have h0 := hh.held.within hs
    cases he with
    | next h2 h3 =>
      rcases h2.reads hP hh h0 hw h1 hn with h4 | ⟨e, h4⟩ | ⟨e, h4, _⟩
      · rcases Original.Ev.reads hr (h2.settled hh h1.holds hn hk) (fun w h => hM w (List.mem_cons_of_mem _ h)) h3 with h5 | ⟨st', e, h5⟩ | h5 | ⟨M, τ, w, st', e, h5, h6⟩
        · exact .inl (.next h4 h5)
        · exact .inr (.inl ⟨_, _, .next h4 h5⟩)
        · exact .inr (.inr (.inl (h5.next h4)))
        · exact .inr (.inr (.inr ⟨M, τ, w, st', e, List.mem_cons_of_mem _ h5, h6⟩))
      · exact .inr (.inl ⟨_, _, .stop h4⟩)
      · cases h4
    | stop h2 =>
      rcases h2.reads hP hh h0 hw h1 hn with h4 | ⟨e, h4⟩ | ⟨e, h4, h5⟩
      · exact .inl (.stop h4)
      · exact .inr (.inl ⟨_, _, .stop h4⟩)
      · cases h4; exact .inr (.inr (.inr ⟨_, _, _, _, _, List.mem_cons_self, rfl, h5⟩))

end Flowtract.GoogleSql.Tree
