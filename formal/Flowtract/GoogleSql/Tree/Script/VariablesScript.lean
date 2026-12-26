import Flowtract.GoogleSql.Tree.Script.VariablesDml
import Flowtract.GoogleSql.Tree.Script.Steps
import Flowtract.GoogleSql.Tree.Script.Limits
import Flowtract.GoogleSql.Tree.Script.Stored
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

/-! ## The script -/

/-- 意味: 変数を置き換える前の、スクリプトの文。変数に値を入れる文か、ほかの文。 -/
inductive Original where
  | set (a : Assign)
  | other (c : Command)

/-- **One statement of a script with variables.** `τ`: the variables it may read, with their types.

意味: 変数を置き換える前の文 1 つの後の状態か、エラー。変数を読む式の値は、そのときの変数の値である。変数に入れる値は、テーブルに書き込むときと同じ形になる
（配列に NULL の要素があれば、エラー）。ただし NULL の配列は NULL のままである。 -/
inductive Original.Step (M : Meaning) (τ : VarTypes) (E : String → Option Bool) (T : Tables) (st : State) : Original → Except Err State → Prop
  | set {a vs ws} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.ok [vs]) →
      Core.Row.write (List.zipWith heldAs (a.cols.map (·.type)) vs) a.held.types = some ws →
      Original.Step M τ E T st (.set a) (.ok (a.tables.zip (ws.map fun v => some [[v]]) ++ st))
  | unfit {a vs} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.ok [vs]) →
      Core.Row.write (List.zipWith heldAs (a.cols.map (·.type)) vs) a.held.types = none → Original.Step M τ E T st (.set a) (.error .nullElement)
  | setErr {a e} : Stmt.Ev (M.reading (st.values τ)) (st.tables T) a.query (.error e) → Original.Step M τ E T st (.set a) (.error e)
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
  | gated {f t d d'} : τ t.name = none → (∀ V, Typed τ V → Dml.Reads V t d d') → Original.Reads τ (.other (.gated f (.dml t d))) (.gated f (.dml t d'))
  | create {n m p out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.create n m p ⟨out, s, false⟩)) (.create n m p ⟨out, s', false⟩)
  | empty {n m p cs} : Original.Reads τ (.other (.empty n m p cs)) (.empty n m p cs)
  | drop {n quiet} : Original.Reads τ (.other (.drop n quiet)) (.drop n quiet)
  | assert {out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.assert ⟨out, s, false⟩)) (.assert ⟨out, s', false⟩)
  | query {out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.query false ⟨out, s, false⟩)) (.query false ⟨out, s', false⟩)
  | gatedQuery {f out s s'} : (∀ V, Typed τ V → Scan.Reads V s s') → Original.Reads τ (.other (.gated f (.query false ⟨out, s, false⟩))) (.gated f (.query false ⟨out, s', false⟩))

/-- 意味: `τ` に見える変数は、どれも `τ'` に、同じ型で見えること。 -/
def VarTypes.Within (τ τ' : VarTypes) : Prop := ∀ n t, τ n = some t → τ' n = some t

/-- 意味: 文 `w` の後に変数 `τ'` が見えるとき、どれも、`w` が値を入れたものか、前から見えて、`w` が書きも消しもしないものであること。 -/
def Original.Leaves (τ : VarTypes) (w : Original) (τ' : VarTypes) : Prop := ∀ n t, τ' n = some t → match w with
  | .set a => (a.tables.zip (a.cols.map (·.type))).lookup n = some t ∨ (n ∉ a.tables ∧ τ n = some t)
  | .other c => n ∉ c.writes ∧ n ∉ c.dropped ∧ τ n = some t

/-- 意味: 結果を誰も読まない問い合わせであること。条件が付いていてもよい。 -/
inductive Command.Made : Command → Prop
  | query {b q} : Command.Made (.query b q)
  | gated {f b q} : Command.Made (.gated f (.query b q))

/-- A query that nobody reads changes nothing. -/
theorem Command.Made.stays {c : Command} (hc : c.Made) {M : Meaning} {E T} {st st' : State} (h : Step.Ev M E T st c (.ok st')) : st' = st := by
  cases hc <;> cases h <;> first | simp [Command.writes] | (rename_i h; cases h)

/-- **A script, and the same over the tables of the variables.** `σ`: the variables that have a value before the first statement. A statement may see less than these (`τ`): the body of a
procedure does not see the variables of its caller, which keep their values meanwhile. `beside`: a query that the translation puts before a statement, for
errors that the statement may meet on rows it drops.

意味: 元のスクリプトと、変数をテーブルに置き換えたスクリプト。置き換えた方には、落とす行の上のエラーのための問い合わせが加わることがある。 -/
inductive Script.Reads : (σ : VarTypes) → List (Meaning × VarTypes × Original) → List (Meaning × Command) → Prop
  | nil {σ} : Script.Reads σ [] []
  | cons {σ σ' M τ w c ws cs} : Helpers M → τ Core.workName = none → τ.Within σ → Original.Reads τ w c → w.Leaves σ σ' → Script.Reads σ' ws cs →
      Script.Reads σ ((M, τ, w) :: ws) ((M, c) :: cs)
  | beside {σ M c ws cs} : c.Made → Script.Reads σ ws cs → Script.Reads σ ws ((M, c) :: cs)

/-- More variables may have a value. -/
theorem Script.Reads.within {σ σ' : VarTypes} {ws cs} (h : Script.Reads σ ws cs) (hs : σ.Within σ') : Script.Reads σ' ws cs := by
  induction h generalizing σ' with
  | nil => exact .nil
  | beside hc _ ih => exact .beside hc (ih hs)
  | @cons _ _ _ _ w _ _ _ hP hw h1 h2 h3 h4 _ =>
    refine .cons hP hw (fun n t hn => hs n t (h1 n t hn)) h2 (fun n t hn => ?_) h4
    have := h3 n t hn
    cases w with
    | set => exact this.imp id fun h => ⟨h.1, hs n t h.2⟩
    | other => exact ⟨this.1, this.2.1, hs n t this.2.2⟩

theorem State.Held.within {st : State} {σ : VarTypes} (h : st.Held σ) (hs : τ.Within σ) : st.Held τ := fun n t hn => h n t (hs n t hn)

/-- 意味: スクリプトが、結果を誰も読まない問い合わせに着いて、それに、許される結果が 1 つも無いこと。変換が受け入れた問い合わせでは起きない
（`Tree.Progress`）が、ここでは、それを使わない。 -/
def Script.Stuck (E : String → Option Bool) (S : Meaning → Tables) (st : State) (cs : List (Meaning × Command)) : Prop :=
  ∃ before after M c st', cs = before ++ (M, c) :: after ∧ c.Made ∧ Script.Ev E S st before (st', none) ∧ ∀ res, ¬ Step.Ev M E (S M) st' c res

theorem Script.Stuck.next {E S st st' M c cs} (h1 : Step.Ev M E (S M) st c (.ok st')) (h : Script.Stuck E S st' cs) : Script.Stuck E S st ((M, c) :: cs) := by
  obtain ⟨b, a, M', q, st'', rfl, h0, h2, h3⟩ := h
  exact ⟨(M, c) :: b, a, M', q, st'', rfl, h0, .next h1 h2, h3⟩

theorem stmt_reads {st : State} (h : st.Held τ) (hw : τ Core.workName = none) {T : Tables} {out : List (String × Col)} {s s' : Scan} {res}
    (hr : ∀ V, Typed τ V → Scan.Reads V s s') (he : Stmt.Ev (M.reading (st.values τ)) (st.tables T) ⟨out, s, false⟩ res) :
    Stmt.Ev M (st.tables T) ⟨out, s', false⟩ res := by
  cases he with
  | rows h1 h2 h3 => exact .rows (h1.reads (h.keeps hw T) (hr _ h.typed)) h2 h3
  | err h1 => exact .err (h1.reads (h.keeps hw T) (hr _ h.typed))

/-- 意味: 元の文が、`Dml.Idle` が述べるエラーで終わること。 -/
def Original.Idle (M : Meaning) (τ : VarTypes) (T : Tables) (st : State) (w : Original) (e : Err) : Prop :=
  ∃ t d, (w = .other (.dml t d) ∨ ∃ f, w = .other (.gated f (.dml t d))) ∧ Dml.Idle (M.reading (st.values τ)) (.mk (st.tables T) []) d e

/-- One statement. -/
theorem Original.Step.reads {st : State} {E T w c res} (hP : Helpers M) (h : st.Held τ) (hw : τ Core.workName = none) (hr : Original.Reads τ w c)
    (he : Original.Step M τ E T st w res) :
    Step.Ev M E T st c res ∨ (∃ e, Step.Ev M E T st c (.error e)) ∨ ∃ e, res = .error e ∧ Original.Idle M τ T st w e := by
  have put {out s s' ts res} (hs : ∀ V, Typed τ V → Scan.Reads V s s') (hp : Put ts (Stmt.Ev (M.reading (st.values τ)) (st.tables T) ⟨out, s, false⟩) res) :
      Put ts (Stmt.Ev M (st.tables T) ⟨out, s', false⟩) res := by
    obtain ⟨r, h1, h2⟩ := hp; exact ⟨r, stmt_reads h hw hs h1, h2⟩
  cases hr with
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
  | @gated f t d d' h1 h2 =>
    have hn : st.values τ t.name = none := by rw [← Option.map_eq_none_iff (f := (·.1)), ← h.typed.1, h1]
    have hv : st.values τ Core.workName = none := by rw [← Option.map_eq_none_iff (f := (·.1)), ← h.typed.1, hw]
    have all {res} (h : Stmt.Ev (M.reading (st.values τ)) (st.tables T) t.all res) : Stmt.Ev M (st.tables T) t.all res := by
      cases h with
      | rows h3 h4 h5 => exact .rows ((scan_target fun _ => .rfl).1 h3) h4 h5
      | err h3 => exact .err ((scan_target fun _ => .rfl).1 h3)
    have alls {res} (h : Put t.types (Stmt.Ev (M.reading (st.values τ)) (st.tables T) t.all) res) : Put t.types (Stmt.Ev M (st.tables T) t.all) res :=
      let ⟨r, h3, h4⟩ := h; ⟨r, all h3, h4⟩
    cases he with
    | other he =>
      cases he with
      | run _ h3 =>
        cases h3 with
        | passed h6 h7 h3 => exact .inl (.run trivial (.passed h6 h7 (alls h3)))
        | taken h6 h7 h3 =>
          cases h3 with
          | dml h3 =>
            obtain ⟨r, h3, h4⟩ := h3
            rcases h3.reads (h.keeps hw T) hn hv (h2 _ h.typed) with h5 | h5 | ⟨e, rfl, _⟩
            · exact .inl (.run trivial (.taken h6 h7 (.dml ⟨_, h5, h4⟩)))
            · exact .inr (.inl ⟨_, .fail trivial (.taken h6 h7 (.dmlErr ⟨_, h5, rfl⟩))⟩)
            · cases h4
      | fail _ h3 =>
        cases h3 with
        | flagErr h6 => exact .inl (.fail trivial (.flagErr h6))
        | passedErr h6 h7 h3 => exact .inl (.fail trivial (.passedErr h6 h7 (alls h3)))
        | taken h6 h7 h3 =>
          cases h3 with
          | dmlErr h3 =>
            obtain ⟨r, h3, h4⟩ := h3
            rcases h3.reads (h.keeps hw T) hn hv (h2 _ h.typed) with h5 | h5 | ⟨e, rfl, h5⟩
            · exact .inl (.fail trivial (.taken h6 h7 (.dmlErr ⟨_, h5, h4⟩)))
            · exact .inr (.inl ⟨_, .fail trivial (.taken h6 h7 (.dmlErr ⟨_, h5, rfl⟩))⟩)
            · cases h4; exact .inr (.inr ⟨_, rfl, _, _, .inr ⟨_, rfl⟩, h5⟩)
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
  | gatedQuery h1 =>
    left
    cases he with
    | other he =>
      cases he with
      | run _ h3 => cases h3 with
        | taken h6 h7 h3 => cases h3 with | query h3 => exact .run trivial (.taken h6 h7 (.query (put h1 h3)))
        | skipped h6 h7 => exact .run trivial (.skipped h6 h7)
      | fail _ h3 => cases h3 with
        | taken h6 h7 h3 => cases h3 with | queryErr h3 => exact .fail trivial (.taken h6 h7 (.queryErr (put h1 h3)))
        | flagErr h6 => exact .fail trivial (.flagErr h6)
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

/-- What `SET` puts into the tables of the variables is found there. -/
theorem lookup_set : ∀ {ns : List String} {ts : List Ty} {us : List Value} {n : String} {t : Ty}, us.length = ts.length → (ns.zip ts).lookup n = some t →
    ∃ v, (ns.zip ((List.zipWith heldAs ts us).map fun v => some [[v]])).lookup n = some (some [[heldAs t v]])
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | m :: ns, t' :: ts, u :: us, n, t, hl, h => by
    simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨u, rfl⟩
    · exact lookup_set (by simpa using hl) h

/-- The variables still have values after a statement that ran. -/
theorem Original.Step.held {st st' : State} {σ : VarTypes} {E T w c} (h : st.Held σ) (hr : Original.Reads τ w c) (he : Original.Step M τ E T st w (.ok st'))
    (hk : w.Leaves σ τ') : st'.Held τ' := by
  intro n t ht
  have hk := hk n t ht
  cases he with
  | @set a vs ws h1 h2 =>
    cases hr with
    | @set _ b e1 e2 hf hl hs =>
      have hlen : vs.length = (a.cols.map (·.type)).length := by
        cases h1 with
        | rows h3 h4 h5 =>
          have e5 := h5.length_eq
          have h6 := each_mapM.1 h4
          have : vs ∈ _ := h5.mem_iff.1 List.mem_cons_self
          obtain ⟨r, _, h7⟩ := Tree.Each.of_mem h6 _ this
          rw [vals_length h7]; simp [Assign.query]
      have hs : ∃ ss, (a.cols.map (·.type)).mapM Ty.sql? = some ss := by
        cases h : (a.cols.map (·.type)).mapM Ty.sql? with
        | some ss => exact ⟨ss, rfl⟩
        | none =>
          obtain ⟨u, hu, h⟩ := mapM_none.1 h
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
          have := hf.types c (e2 ▸ hc)
          rw [h] at this; cases this
      obtain ⟨ss, hs⟩ := hs
      have ht : a.held.types = (a.cols.map (·.type)).filterMap fun t => (heldIn t).sql? := by
        unfold Assign.held Stmt.types; simp [List.filterMap_map, Function.comp_def, heldCol]
      rw [ht] at h2
      obtain ⟨us, h3, rfl⟩ := written_held hlen hs h2
      rw [lookup_app]
      rcases hk with hk | ⟨hk, h4⟩
      · obtain ⟨v, hv⟩ := lookup_set h3 hk; exact ⟨v, by rw [hv]; rfl⟩
      · rw [lookup_miss hk]; exact h n t h4
  | @other c res he =>
    obtain ⟨h1, h2, h3⟩ := hk
    obtain ⟨v, hv⟩ := h n t h3
    refine ⟨v, ?_⟩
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
    {σ : VarTypes} {st : State} {res : State × Option Err}, Script.Reads σ ws cs → st.Held σ → Original.Ev E S st ws res →
    Script.Ev E S st cs res ∨ (∃ st' e, Script.Ev E S st cs (st', some e)) ∨ Script.Stuck E S st cs ∨
      ∃ M τ w st' e, (M, τ, w) ∈ ws ∧ res = (st', some e) ∧ Original.Idle M τ (S M) st' w e
  | _, _, _, st, res, .nil, _, he => by cases he; exact .inl .done
  | _, _, _, st, res, .beside (M := M) (c := c) (cs := cs) hc hr, hh, he => by
    by_cases hq : ∃ r, Step.Ev M E (S M) st c r
    case neg => exact .inr (.inr (.inl ⟨[], cs, M, c, st, rfl, hc, .done, fun r h => hq ⟨r, h⟩⟩))
    obtain ⟨r, h1⟩ := hq
    cases r with
    | error e => exact .inr (.inl ⟨_, _, .stop h1⟩)
    | ok st' =>
      obtain rfl := hc.stays h1
      rcases Original.Ev.reads hr hh he with h4 | ⟨st', e, h4⟩ | h4 | h4
      · exact .inl (.next h1 h4)
      · exact .inr (.inl ⟨_, _, .next h1 h4⟩)
      · exact .inr (.inr (.inl (h4.next h1)))
      · exact .inr (.inr (.inr h4))
  | _, _, _, st, res, .cons hP hw hs h1 hk hr, hh, he => by
    have h0 := hh.within hs
    cases he with
    | next h2 h3 =>
      rcases h2.reads hP h0 hw h1 with h4 | ⟨e, h4⟩ | ⟨e, h4, _⟩
      · rcases Original.Ev.reads hr (h2.held hh h1 hk) h3 with h5 | ⟨st', e, h5⟩ | h5 | ⟨M, τ, w, st', e, h5, h6⟩
        · exact .inl (.next h4 h5)
        · exact .inr (.inl ⟨_, _, .next h4 h5⟩)
        · exact .inr (.inr (.inl (h5.next h4)))
        · exact .inr (.inr (.inr ⟨M, τ, w, st', e, List.mem_cons_of_mem _ h5, h6⟩))
      · exact .inr (.inl ⟨_, _, .stop h4⟩)
      · cases h4
    | stop h2 =>
      rcases h2.reads hP h0 hw h1 with h4 | ⟨e, h4⟩ | ⟨e, h4, h5⟩
      · exact .inl (.stop h4)
      · exact .inr (.inl ⟨_, _, .stop h4⟩)
      · cases h4; exact .inr (.inr (.inr ⟨_, _, _, _, _, List.mem_cons_self, rfl, h5⟩))

end Flowtract.GoogleSql.Tree
