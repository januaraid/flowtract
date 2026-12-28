import Flowtract.GoogleSql.Tree.Script.Named
import Flowtract.GoogleSql.Tree.Script.SwapParts
import Flowtract.GoogleSql.Tree.Script.Swaps
import Flowtract.Translate.CopiesRun

/-!
# A MERGE that replaces the partitions a list names

dbt's `insert_overwrite` with `partitions`: the rows whose partition is in the list go, and the rows of the query come.
`names_ev` says it of one statement, `script_names` of a run of a script that holds it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World SqlType Res)

variable {D : Decls} {w : World} {n : String} {x : Ctx} {o r : Asn} {K : Core.Env → Prop}

theorem or_isTrue {cs : List Res} {v : Value} (h : Core.OutN true cs (.ok v)) :
    (v = some (.bool true) → .ok (some (.bool true)) ∈ cs) ∧ (v ≠ some (.bool true) → .ok (some (.bool true)) ∈ cs → ∃ e, .error e ∈ cs) := by
  rcases h with ⟨e, _, h⟩ | ⟨hm, h⟩ | ⟨hm, h1, h⟩ | ⟨hall, h⟩
  · cases h
  · cases h; exact ⟨fun _ => hm, fun h => absurd rfl h⟩
  · cases h; exact ⟨nofun, fun _ => h1⟩
  · cases h; exact ⟨nofun, fun _ hm => by cases hall _ hm⟩

/-- 意味: 結果の並び `rs` に、値 `b` と SQL の `=` で等しい値があること。 -/
def Among (rs : List Res) (b : Value) : Prop := ∃ u, .ok u ∈ rs ∧ Core.equal? b u = some true

theorem equal_true {a b : Value} : Core.equal [a, b] = .ok (some (.bool true)) ↔ Core.equal? a b = some true := by
  unfold Core.equal?
  split
  · rename_i h; rw [h]; simp
  · rename_i h; exact ⟨fun h1 => absurd h1 (h true), nofun⟩

theorem allOk_all : ∀ {rs : List Res} {vs : List Value}, allOk rs = .ok vs → rs = vs.map .ok
  | [], _, h => by cases h; rfl
  | .error e :: rs, vs, h => by cases h
  | .ok v :: rs, vs, h => by
    unfold allOk at h
    cases h1 : allOk rs with
    | error e => rw [h1] at h; cases h
    | ok us => rw [h1] at h; cases h; rw [allOk_all h1]; rfl

theorem anyTrue_iff {vs : List Value} : anyTrue vs = some (.bool true) ↔ some (.bool true) ∈ vs := by
  unfold anyTrue
  split
  · simp_all
  · split <;> simp_all

theorem exprs_oks {M : Meaning} : ∀ {as : List Expr} {vs : List Value}, Exprs.Ev M x o r as (.ok vs) → Each (Expr.Ev M x o r) as (vs.map .ok)
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by cases h with | cons h1 h2 => exact ⟨h1, exprs_oks h2⟩

theorem operands_oks {M : Meaning} : ∀ {as : List Expr} {rs : List Res}, Operands.Ev M x o r as rs → Each (Expr.Ev M x o r) as rs
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by cases h with | cons h1 h2 => exact ⟨h1, operands_oks h2⟩

theorem compared_each {b : Value} : ∀ {rs cs : List Res}, Each (fun r c => Compared Core.equal (.ok b) r c) rs cs →
    (.ok (some (.bool true)) ∈ cs ↔ Among rs b) ∧ ((∃ e, .error e ∈ cs) → (∃ e, .error e ∈ rs) ∨ ∃ u, .ok u ∈ rs ∧ ∃ e, Core.equal [b, u] = .error e)
  | [], [], _ => by simp [Among]
  | r :: rs, c :: cs, ⟨h1, h2⟩ => by
    obtain ⟨i1, i2⟩ := compared_each h2
    rcases h1 with ⟨_, h, _⟩ | ⟨e, rfl, rfl⟩ | ⟨v, u, hv, rfl, rfl⟩
    · cases h
    · refine ⟨?_, fun _ => .inl ⟨e, List.mem_cons_self⟩⟩
      simp only [List.mem_cons, reduceCtorEq, false_or, i1, Among]
    · cases hv
      constructor
      · simp only [List.mem_cons, i1, Among]
        constructor
        · rintro (h | ⟨u', h3, h4⟩)
          · exact ⟨u, .inl rfl, equal_true.1 h.symm⟩
          · exact ⟨u', .inr h3, h4⟩
        · rintro ⟨u', h3 | h3, h4⟩
          · cases h3; exact .inl (equal_true.2 h4).symm
          · exact .inr ⟨u', h3, h4⟩
      · rintro ⟨e, he⟩
        rcases List.mem_cons.1 he with he | he
        · exact .inr ⟨u, List.mem_cons_self, e, he.symm⟩
        · rcases i2 ⟨e, he⟩ with ⟨e', h⟩ | ⟨u', h, h'⟩
          · exact .inl ⟨e', List.mem_cons_of_mem _ h⟩
          · exact .inr ⟨u', List.mem_cons_of_mem _ h, h'⟩

/-- 意味: 値 `b` を並び `rs` の値と順に比べるとき、どこかでエラーになること。 -/
def Trips (rs : List Res) (b : Value) : Prop := (∃ e, .error e ∈ rs) ∨ ∃ u, .ok u ∈ rs ∧ ∃ e, Core.equal [b, u] = .error e

/-- What `x IN (…)` says of the outcomes of its operands. A NULL beside an error is permitted even if a value of the list is equal. -/
theorem in_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {f : Fn} {t : Ty} {p : Expr} {es : List Expr} {v : Value} (hf : f.isIn = true) (hp : valueArgs (p :: es) = p :: es) (h0 : es ≠ [])
    (hv : Expr.Ev (meaning D w n) x o r (.call f t (p :: es)) (.ok v)) :
    ∃ b rs, Expr.Ev (meaning D w n) x o r p (.ok b) ∧ Each (Expr.Ev (meaning D w n) x o r) es rs ∧
      (v = some (.bool true) → Among rs b) ∧ (v ≠ some (.bool true) → Among rs b → Trips rs b) := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hf
  have hn : f.name ∉ lazyNames := by rw [h1]; decide
  have callee : scalarCallee D f = none := by rw [scalarCallee, h1, swap_extern hD (by decide)]; rfl
  have fresh : freshOf f.name = none := by rw [h1]; decide +kernel
  have op_ : ∀ parts, ∀ op, (opOf f.name parts).bind (·.withSafe f.safe) = some op → op = .inList := fun parts op h => by
    rw [h1, h2] at h
    obtain ⟨op', h4, h5⟩ := Option.bind_eq_some_iff.1 h
    cases h5
    cases parts with
    | nil => rw [show opOf "GoogleSQL:$in" [] = some .inList by decide +kernel] at h4; cases h4; rfl
    | cons a as =>
      have : ("GoogleSQL:$in", a :: as) ∈ ops.map (·.1) := lookup_mem.1 (by unfold opOf at h4; rw [h4]; rfl)
      exact absurd (List.mem_map_of_mem (f := fun q : String × List Int => decide (q.1 = "GoogleSQL:$in" ∧ q.2 ≠ [])) this) (by
        simp only [ne_eq, true_and, reduceCtorEq, not_false_eq_true, decide_true]; decide +kernel)
  cases hv with
  | call _ h5 h6 =>
    rw [hp] at h5
    simp only [meaning, callee, fresh] at h6
    obtain ⟨op, h7, h8⟩ := h6
    rw [calledFor, h3] at h7
    obtain ⟨op', h9, h10⟩ := Option.bind_eq_some_iff.1 h7
    cases op_ _ _ h9
    have : op = .inList := by
      have h10 : some Op.inList = some op := h10
      cases h10; rfl
    subst this
    cases h5 with | @cons _ _ _ _ _ b us h5 h11 =>
    refine ⟨b, _, h5, exprs_oks h11, ?_⟩
    have h8 : (do .ok (anyTrue (← allOk (us.map (eqValue b)))) : Except Err Value) = .ok v := h8.symm
    cases h12 : allOk (us.map (eqValue b)) with
    | error e => rw [h12] at h8; cases h8
    | ok cs =>
      rw [h12] at h8
      cases h8
      have h13 := allOk_all h12
      have key : some (.bool true) ∈ cs ↔ Among (us.map .ok) b := by
        have : some (Core.Datum.bool true) ∈ cs ↔ (.ok (some (.bool true)) : Res) ∈ us.map (eqValue b) := by rw [h13]; simp
        rw [this]
        simp only [List.mem_map, eqValue, equal_true, Among, Except.ok.injEq, exists_eq_right]
      rw [ne_eq, anyTrue_iff, key]
      exact ⟨id, fun h h' => absurd h' h⟩
  | callForm _ h5 h6 =>
    rw [hp] at h5
    obtain ⟨-, -, -, op, h8, h9⟩ := h6
    cases op_ _ _ h8
    cases h5 with | @cons _ _ _ _ _ rb rs h5 h11 =>
    obtain ⟨cs, h10, h12⟩ := h9
    cases rb with
    | ok b =>
      obtain ⟨i1, i2⟩ := compared_each h10
      obtain ⟨j1, j2⟩ := or_isTrue h12
      exact ⟨b, rs, h5, operands_oks h11, fun h => i1.1 (j1 h), fun h h' => i2 (j2 h (i1.2 h'))⟩
    | error e =>
      -- without a value of the partition, every comparison fails
      have bad : ∀ c ∈ cs, ∃ e, c = .error e := fun c hc => by
        obtain ⟨_, -, -, h | h | h⟩ := each_mem (Each.flip h10) c hc
        · exact ⟨_, h.choose_spec.2⟩
        · exact ⟨_, h.choose_spec.2⟩
        · obtain ⟨_, _, h, -⟩ := h; cases h
      rcases h12 with ⟨_, _, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · cases h
      · obtain ⟨_, h⟩ := bad _ h; cases h
      · obtain ⟨_, h⟩ := bad _ h; cases h
      · cases rs with
        | nil => cases h11; exact absurd rfl h0
        | cons r rs =>
          cases cs with
          | nil => exact h10.elim
          | cons c cs =>
            obtain ⟨_, h13⟩ := bad c List.mem_cons_self
            rw [h c List.mem_cons_self] at h13; cases h13
  | conn h5 _ _ => rcases h5 with ⟨h5, -⟩ | ⟨h5, -⟩ <;> exact absurd (by simp_all [isAnd, isOr, lazyNames]) hn
  | ifTrue h5 | ifElse h5 | caseNo h5 | caseWith h5 => exact absurd (by simp [h5, lazyNames]) hn
  | first h5 => exact absurd (by rcases h5 with h5 | h5 <;> simp [h5, lazyNames]) hn

/-! ## What the statement leaves -/

/-- 意味: 行の値の並び `r` の、位置 `k` の列の値から仕方 `g` で決まる分割が、一覧の式 `vs` の結果のどれかと、SQL の `=` で等しいこと。 -/
def InList (M : Meaning) (T : Tables) (env : Core.Env) (vs : List Expr) (k : Nat) (g : Slicing) (r : List Value) : Prop :=
  ∃ a b rs, r[k]? = some a ∧ g.value env a = .ok b ∧ Each (Expr.Ev M (.mk T []) .empty .empty) vs rs ∧ Among rs b

/-- 意味: 行の値の並び `r` の分割が、一覧の式 `vs` の結果のどれとも、SQL の `=` で等しくないこと。一覧のどこかで式か比較がエラーになる場合は、等しいものがあってもよい。 -/
def OffList (M : Meaning) (T : Tables) (env : Core.Env) (vs : List Expr) (k : Nat) (g : Slicing) (r : List Value) : Prop :=
  ∃ a b rs, r[k]? = some a ∧ g.value env a = .ok b ∧ Each (Expr.Ev M (.mk T []) .empty .empty) vs rs ∧ (Among rs b → Trips rs b)

/-- **What a MERGE with a list of partitions leaves.**

意味: `d` が、対象 `t` の行 `old` から、分割の一覧にある行だけを消し、ソースの行をすべて加える MERGE であり、`after` が、書き込んだ後の行であること。
`left` は残る行、`gone` は消える行、`added` は、ソースの行ごとに、その列の値を並べたもの。
消す条件が、式を並べた一覧の `IN` なら、消える行の分割は一覧のどれかと等しく、残る行の分割はどれとも等しくない（分割が NULL の行は残る）。ほかの形の条件（一覧に書かれた問い合わせなど）では、どの行が消えるかを述べない。 -/
def Renewed (M : Meaning) (env : Core.Env) (T : Tables) (t : Target) (d : Dml) (k : Nat) (g : Slicing) (after : List (List Value)) : Prop :=
  ∃ s on c y es left gone ss added rows, d = .merge s on [⟨.target, c, none⟩, ⟨.source, y, some es⟩] ∧ HasRows T t.name t.cols.length (left ++ gone) ∧
    Source M (.mk T []) s ss ∧ (∃ ids, es.map colOf? = ids.map some ∧ Each (fun b v => b.vals ids = some v) ss added) ∧
    writeAll t.types rows = some after ∧ rows.Perm (left ++ added) ∧
    ∀ vs, c.inList? = some vs → (∀ r ∈ gone, InList M T env vs k g r) ∧ ∀ r ∈ left, OffList M T env vs k g r

theorem mapM_at {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β} {k : Nat} {a : α}, l.mapM f = some vs → l[k]? = some a → ∃ v, vs[k]? = some v ∧ f a = some v
  | [], _, _, _, _, h => by simp at h
  | b :: l, vs, k, a, h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, us, h2, rfl⟩ := h
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h' ⊢; subst h'; exact ⟨v, rfl, h1⟩
    | succ k => simpa using mapM_at h2 (by simpa using h')

/-- 補助定理: 列を読むだけの式の並びの値は、行のその列の値である。 -/
theorem cols_read {M : Meaning} {x : Ctx} {h : Head} : ∀ {es : List Expr}, (∀ e ∈ es, ((colOf? e).any fun c => !h.ids.contains c) = true) →
    ∃ ids, es.map colOf? = ids.map some ∧ ∀ (b : Asn) (v : List Value), Exprs.Ev M x .empty ((nullRow h).with b) es (.ok v) → b.vals ids = some v
  | [], _ => ⟨[], rfl, fun _ _ h => by cases h; rfl⟩
  | e :: es, hs => by
    obtain ⟨ids, h1, h2⟩ := cols_read (M := M) (x := x) fun e he => hs e (List.mem_cons_of_mem _ he)
    obtain ⟨c, h3, h4⟩ := (Option.any_eq_true _ _).1 (hs e List.mem_cons_self)
    refine ⟨c :: ids, by rw [List.map_cons, h3, h1]; rfl, fun b v hv => ?_⟩
    cases hv with | cons h5 h6 =>
    unfold colOf? at h3
    split at h3
    · cases h3
      cases h5 with | col h5 =>
      have none_ : nullRow h _ = none := of_absent (i := _) fun hm => by rw [List.contains_iff_mem.2 hm] at h4; cases h4
      rw [Asn.with, none_, Option.or_none] at h5
      have := h2 b _ h6
      unfold Asn.vals at this ⊢
      simp [List.mapM_cons, h5, this]
    · cases h3

/-- 補助定理: 行の列を読まない式の並びは、どの式も読まない。 -/
theorem each_ids {R : Expr → Res → Prop} : ∀ {es : List Expr} {rs : List Res}, (Expr.readsAll es).isEmpty = true → Each R es rs → Each (fun e r => e.reads = [] ∧ R e r) es rs
  | [], [], _, _ => trivial
  | e :: es, r :: rs, h, ⟨h1, h2⟩ => by
    simp only [Expr.readsAll, List.isEmpty_iff, List.append_eq_nil_iff] at h
    exact ⟨⟨h.1, h1⟩, each_ids (by simp [h.2]) h2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem names_ev (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {T : Tables} {t : Target} {k : Nat} {g : Slicing} {d : Dml} {rows after : List (List Value)} (h : d.names t k g = true)
    (hd : Dml.Ev (meaning D w n) (.mk T []) t d (.ok rows)) (ha : writeAll t.types rows = some after) : Renewed (meaning D w n) w.env T t d k g after := by
  unfold Dml.names at h
  split at h
  rotate_left
  · cases h
  rename_i s ty l b f c bt z es
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, rfl, rfl, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have ht := Target.sound_iff.1 h3
  have no : ∀ r, Is (meaning D w n) (.mk T []) .empty r (.lit ty l b f) (some (.bool false)) := fun r res =>
    ⟨fun h => by cases h with | lit h => rw [h1] at h; cases h; rfl, fun h => h ▸ .lit h1⟩
  obtain ⟨ts, vs, ss, new, k1, k2, k3, k4, k5⟩ := merge_replaces ht no hd
  let left := (ts.zip vs).filter (·.2 ≠ some (.bool true))
  let gone := (ts.zip vs).filter fun q => !decide (q.2 ≠ some (.bool true))
  have all : (left ++ gone).Perm (ts.zip vs) := List.filter_append_perm _ _
  have fst : (ts.zip vs).map (·.1) = ts := List.map_fst_zip (Nat.le_of_eq (Core.Each.length k2))
  have held : HasRows T t.name t.cols.length (left.map (fun q => t.val q.1) ++ gone.map fun q => t.val q.1) := by
    obtain ⟨tb, rs, m1, m2, m3⟩ := target_rows ht k1
    refine ⟨tb, rs, m1, m2, .trans ?_ m3⟩
    rw [← List.map_append]
    conv => rhs; rw [← fst, List.map_map]
    exact all.map _
  refine ⟨s, _, c, _, es, _, _, ss, new, rows, rfl, held, k3, ?_, ha, k5, fun us hu => ?_⟩
  · obtain ⟨ids, i1, i2⟩ := cols_read (fun e he => List.all_eq_true.1 h5 e he)
    exact ⟨ids, i1, fed_mono (fun {b v} hv => i2 b v hv) k4⟩
  · -- the condition of one row
    unfold Expr.inList? at hu
    split at hu
    rotate_left
    · cases hu
    rename_i f' ty' p us'
    split at hu
    rotate_left
    · cases hu
    rename_i hc
    cases hu
    obtain ⟨c1, c0, c2, c3, c4⟩ := hc
    have h6 : t.slices k g p = true := by simpa [c1, Expr.uncast_self c0] using h6
    unfold Target.slices at h6
    obtain ⟨i, c5, c6⟩ := (Option.any_eq_true _ _).1 h6
    have row : ∀ q ∈ ts.zip vs, ∃ a b rs, (t.val q.1)[k]? = some a ∧ g.value w.env a = .ok b ∧ Each (Expr.Ev (meaning D w n) (.mk T []) .empty .empty) us rs ∧
        (q.2 = some (.bool true) → Among rs b) ∧ (q.2 ≠ some (.bool true) → Among rs b → Trips rs b) := fun q hq => by
      obtain ⟨b, rs, e1, e2, e3⟩ := in_ev hD c1 (List.filter_eq_self.2 (List.all_eq_true.1 c2)) (by rintro rfl; cases c3) (each_zip k2 _ hq)
      obtain ⟨a, e4, e5⟩ := reads_value hD c6 e1
      have hm : i ∈ t.ids := List.mem_of_getElem? c5
      have none_ : nullRow s.head i = none := of_absent fun hm' => by
        have := List.all_eq_true.1 h4 i hm
        rw [List.contains_iff_mem.2 hm'] at this; cases this
      rw [Asn.with, none_, Option.none_or] at e4
      obtain ⟨a', e6, e7⟩ := mapM_at (ht.vals k1 (List.of_mem_zip hq).1) c5
      cases e4.symm.trans e7
      refine ⟨a, b, rs, e6, e5, ?_, e3⟩
      exact fed_mono (fun {e v} ⟨h0, hv⟩ => hv.on (r' := .empty) fun _ hi => absurd (h0 ▸ hi) List.not_mem_nil) (each_ids c4 e2)
    constructor
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hq, hq'⟩ := List.mem_filter.1 hq
      obtain ⟨a, b, rs, e1, e2, e3, e4, -⟩ := row q hq
      exact ⟨a, b, rs, e1, e2, e3, e4 (by simpa using hq')⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hq, hq'⟩ := List.mem_filter.1 hq
      obtain ⟨a, b, rs, e1, e2, e3, -, e4⟩ := row q hq
      exact ⟨a, b, rs, e1, e2, e3, e4 (by simpa using hq')⟩

/-! ## A run of a script that holds the statement -/

/-- **The script replaces the partitions a list names.**

意味: 成功して終わったスクリプト `cs` に、対象 `target` を変える次のような MERGE が在ること。その直前の対象の行から、一覧にある分割の行だけを消し、ソースの行をすべて加えたものが、その直後の対象の行である（`Renewed`）。
`X` は、分割を求める環境、`fin` は、終わりの状態。 -/
def Relisted (target : String) (k : Nat) (g : Slicing) (X : Core.Env) (E : String → Option Bool) (S : Meaning → Tables) (st : State) (cs : List (Meaning × Command)) (fin : State) : Prop :=
  ∃ a M t d b, ∃ st1 st2 : State, ∃ after, cs = a ++ (M, .dml t d) :: b ∧ t.name = target ∧ Script.Ev E S st a (st1, none) ∧ Script.Ev E S st2 b (fin, none) ∧
    st2.lookup target = some (some after) ∧ Renewed M X (st1.tables (S M)) t d k g after

/-- 補助定理: そのような MERGE を含むスクリプトが成功して終われば、`Relisted` が成り立つ。 -/
theorem script_relisted (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {target : String} {k : Nat} {g : Slicing} {X : Core.Env} (hX : ∀ E, K E → ∀ v, g.value E v = g.value X v)
    {E : String → Option Bool} {S : Meaning → Tables} {fin : State} : ∀ {cs : List (Meaning × Command)} {st : State}, namesAmong target k g (cs.map (·.2)) = true →
      (∀ c ∈ cs, ∃ E, Meant K D c.1 E) → Script.Ev E S st cs (fin, none) → Relisted target k g X E S st cs fin
  | [], _, h, _, _ => by cases h
  | (M, c) :: cs, st, h, hM, hr => by
    cases hr with | next h1 h2 =>
    simp only [namesAmong, List.map_cons, List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      rotate_left
      · cases h
      rename_i t d
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨_, hK, w, n, hw, rfl⟩ := hM _ List.mem_cons_self
      simp only at hw
      subst hw
      cases h1 with
      | keep h1 => cases h1
      | run _ h1 =>
        cases h1 with | @dml _ _ after h1 =>
        obtain ⟨res, h3, h4⟩ := h1
        cases res with
        | error => cases h4
        | ok rows =>
          change _ = stored t.types rows at h4
          unfold stored at h4
          split at h4
          rotate_left
          · cases h4
          rename_i e
          cases h4
          refine ⟨[], _, t, d, cs, st, _, after, rfl, rfl, .done, h2, ?_, ?_⟩
          · simp only [Command.writes, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
            exact List.lookup_cons_self
          · obtain ⟨s, on, c, y, es, left, gone, ss, added, rows, e1, e2, e3, e4, e5, e6, e7⟩ := names_ev hD h h3 e
            refine ⟨s, on, c, y, es, left, gone, ss, added, rows, e1, e2, e3, e4, e5, e6, fun vs hv => ?_⟩
            simpa only [InList, OffList, hX _ hK] using e7 vs hv
    · obtain ⟨a, M', t, d, b, st1, st2, after, e, g1, g2, g3⟩ := script_relisted hD hX h (fun c hc => hM c (List.mem_cons_of_mem _ hc)) h2
      exact ⟨_ :: a, M', t, d, b, st1, st2, after, by rw [e]; rfl, g1, .next h1 g2, g3⟩

end Flowtract.GoogleSql.Tree
