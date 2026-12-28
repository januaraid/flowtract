import Flowtract.GoogleSql.Tree.Script.ReferenceQuery
import Flowtract.GoogleSql.Tree.Script.Said.Blocks

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Fields — `SET (x, y) = …`, from what was read

* `fields_matched` — `SET (x, y) = (e, f)` and `SET (x, y) = STRUCT(e, f)`: the read statement computes one expression for each variable (`Lays`). It computes one after the other, so where one of them had no outcome at all, an
  error of another would be passed over; that each has an outcome is a premise (`Ready`).
* `picked_matched` — `SET (x, y) = (SELECT AS STRUCT …)`: the read statement computes the STRUCT once and takes its fields (`Picks`). That the STRUCT is not NULL is a premise; `struct_never` has it for a subquery that always has one row: without FROM, or an aggregate without GROUP BY.

`laysB`, `picksB`: the tests of the two forms, on the read statement alone.

In `Picks` either no variable is an array and a field may be converted, or every field has the type of its variable (`same_fields`: a NULL element of an array is refused by the table of the variable).

Variables whose type has a length or a precision are refused in this form (`Cut.item`), so the limit is `keep` everywhere.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-- 意味: `SET (x, y) = (e, f)` の変数 1 つ分。書かれた式、読んだ問い合わせがそれを計算する列と式、変数の型。 -/
structure Lay where
  written : Expr
  col : Col
  expr : Expr
  type : Ty

/-- 意味: 変数に入る値の式を、書かれた式の上で言ったもの。型が違えば CAST が付く。 -/
def Lay.whole (y : Lay) : Expr := if y.col.type = y.type then y.expr else .cast y.type y.expr false

/-- 意味: 変数に入る値の式。計算した列を、そのままか、変数の型に CAST して読む。 -/
def valueOf (c : Col) (u : Ty) : Expr := if c.type = u then .col c false else .cast u (.col c false) false

/-- 意味: 読んだ代入 `b` が、式を 1 つずつ、1 行だけの走査から計算して、変数に入れるものであること。 -/
structure Lays (b : Assign) (ls : List Lay) : Prop where
  scan : ∃ g, b.scan = layered (.singleRow g) (ls.map fun y => (y.col, y.expr))
  cols : b.cols.map (·.type) = ls.map (·.type)
  values : b.values = ls.map fun y => valueOf y.col y.type
  ids : (ls.map (·.col.id)).Nodup
  names : (b.cols.map (·.id)).Nodup
  fine : ∀ y ∈ ls, y.col.type.sql?.isSome = true ∧ y.expr.type = y.col.type ∧ (y.col.type = y.type ∨ ∀ f, y.expr ≠ .lit (.simple "INT64") .null false f)

theorem layers_meet {A : Tree.Asks} : ∀ {cs : List (Col × Expr)} {p : List Col × Scan}, (layers cs p).2.Meets A → p.2.Meets A ∧ ∀ c ∈ cs, c.2.Meets A
  | [], _, h => ⟨h, nofun⟩
  | c :: cs, p, h => by
    obtain ⟨h1, h2⟩ := layers_meet (cs := cs) h
    simp only [Scan.Meets, Computed.Meets] at h1
    exact ⟨h1.2, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h1.1.1) (h2 x)⟩

theorem layered_meets {A : Tree.Asks} {cs : List (Col × Expr)} {i : Scan} (h : (layered i cs).Meets A) : ∀ c ∈ cs, c.2.Meets A := (layers_meet h).2

theorem sql_of {ts : List Ty} {cs : List Col} (h : cs.map (·.type) = ts) (hq : ∀ t ∈ ts, t.sql?.isSome = true) : ∀ c ∈ cs, c.type.sql?.isSome = true := fun _ hc => hq _ (h ▸ List.mem_map_of_mem hc)

theorem Lays.computes {b : Assign} {ls : List Lay} (h : Lays b ls) (hq : ∀ y ∈ ls, y.type.sql?.isSome = true) : Computes b (ls.map Lay.whole) := by
  obtain ⟨g, hs⟩ := h.scan
  let cs := ls.map fun y => (y.col, y.expr)
  let q : Stmt := ⟨cs.map fun c => ("", c.1), .project ⟨cs.map (·.1), false, []⟩ cs (.singleRow g), false⟩
  have hv : Values? q cs g := ⟨⟨_, rfl, rfl⟩, by simp [q, Function.comp_def], by simpa [cs, Function.comp_def] using h.ids, fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc; exact ⟨(h.fine y hy).1, (h.fine y hy).2.1⟩⟩
  have hn : ∀ y ∈ ls, y.col.type ≠ y.type → q.nullAt y.col = false := fun y hy hne => by
    cases e : q.nullAt y.col with
    | false => rfl
    | true => obtain ⟨f, hf⟩ := null_expr hv (c := y.col) (e := y.expr) (List.mem_map.2 ⟨y, hy, rfl⟩) e; exact absurd hf ((h.fine y hy).2.2.resolve_left hne f)
  have hz : cs.zip (ls.map (·.type)) = ls.map fun y => ((y.col, y.expr), y.type) := by simp only [cs, List.zip_map']
  have hw : wrapped q cs (ls.map (·.type)) = ls.map Lay.whole := by
    unfold wrapped
    rw [hz, List.map_map]
    refine List.map_congr_left fun y hy => ?_
    simp only [Function.comp, wrappedAs, Lay.whole]
    split
    · rfl
    · rename_i hne; rw [hn y hy hne]; rfl
  rw [← hw]
  refine computes_given hv (by simp [cs]) hs (by simpa [cs] using congrArg List.length h.cols) ?_ h.names (sql_of h.cols fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact hq y hy)
  rw [h.values, hz, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp, Stmt.given, valueOf]
  split
  · rfl
  · rename_i hne; rw [hn y hy hne]; rfl

/-- 意味: 変数の値が `V`、テーブルの内容が `T` であるとき、変数に入る値の式の、どれにも結果があること。 -/
def Ready (M : Meaning) (V : Values) (T : Tables) (ls : List Lay) : Prop := ∀ y ∈ ls, ∃ r, Expr.Ev (M.reading V) (.mk T []) .empty .empty y.whole r

/-- What becomes of the fields, one by one: one of them can be refused, or no conversion fails and the read expressions have the converted values. -/
theorem converted {M : Meaning} {V : Values} {T : Tables} : ∀ {ls : List Lay} {vs : List Value} {xs : List Var} {rs : List (Option (Except Err Value))}, (∀ y ∈ ls, Takes M y.type .keep y.written y.whole) →
    xs.map (fun x : Var => (x.type, x.limit)) = ls.map (fun y => (y.type, Core.Conv.keep)) → Exprs.Ev (M.reading V) (.mk T []) .empty .empty (ls.map (·.written)) (.ok vs) →
    Each (fun (a : ((Ty × (Ty → Coercion)) × Value) × Var) => Converts M (a.1.1.2 a.2.type) a.1.1.1 a.2.type a.2.limit a.1.2) ((((ls.map (·.written)).map fun a => (a.type, a.coercion)).zip vs).zip xs) rs →
    (∃ y ∈ ls, Refused (M.reading V) T y.type y.whole) ∨
      ((∀ ws, rs = ws.map (fun v => some (.ok v)) → ∃ us, Exprs.Ev (M.reading V) (.mk T []) .empty .empty (ls.map Lay.whole) (.ok us) ∧ RestAll (ls.map (·.type)) us ws) ∧ ∀ e, some (.error e) ∉ rs)
  | [], vs, xs, rs, _, _, he, h => by
    cases he
    match rs, h with
    | [], _ => exact .inr ⟨fun ws hw => (by cases ws with | nil => exact ⟨[], .nil, rfl, nofun⟩ | cons => cases hw), fun _ h => (by cases h)⟩
  | y :: ls, _, x :: xs, rs, hT, hx, he, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨h1, h2⟩, hx⟩ := hx
    cases he with
    | cons he1 he2 =>
      match rs, h with
      | r0 :: rs, h =>
        obtain ⟨h3, h4⟩ := h
        dsimp only at h3
        rw [h1, h2] at h3
        rcases converted (fun y hy => hT y (List.mem_cons_of_mem _ hy)) hx he2 h4 with ⟨y, hy, h5⟩ | ⟨h5, h6⟩
        · exact .inl ⟨y, List.mem_cons_of_mem _ hy, h5⟩
        · match r0, h3 with
          | none, _ => exact .inr ⟨fun ws hw => (by cases ws <;> cases hw), fun e hm => (List.mem_cons.1 hm).elim (fun h => by cases h) (h6 e)⟩
          | some r, h3 =>
            rcases (hT y List.mem_cons_self V T).1 _ he1 r h3 with ⟨w, z, rfl, h7, h0⟩ | h7
            · refine .inr ⟨fun ws hw => ?_, fun e hm => (List.mem_cons.1 hm).elim (fun h => by cases h) (h6 e)⟩
              cases ws with
              | nil => cases hw
              | cons w' ws =>
                simp only [List.map_cons, List.cons.injEq, Option.some.injEq, Except.ok.injEq] at hw
                obtain ⟨rfl, hw⟩ := hw
                obtain ⟨us, h8, h9, h10⟩ := h5 ws hw
                exact ⟨z :: us, .cons h7 h8, congrArg (· + 1) h9, fun p hp => by
                  simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · exact h0
                  · exact h10 p hp⟩
            · exact .inl ⟨y, List.mem_cons_self, h7⟩

theorem one_fails {N : Meaning} {x : Ctx} {o r : Asn} {es : List Expr} {e : Err} (h : Exprs.Ev N x o r es (.error e)) : ∃ a ∈ es, Expr.Ev N x o r a (.error e) := by
  cases h with | err hm h => exact ⟨_, hm, h⟩

/-- 題名: 並べて書いた式を 1 つずつ計算する代入は、どの式にも結果がある所では、書かれた `SET (x, y) = (e, f)` のすることを許すか、失敗しうる

変数:
* `M` — 関数の意味
* `V` — 変数の値
* `T` — テーブルの内容
* `b` — 読んだ代入
* `ls` — 変数ごとの、書かれた式と、読んだもの
* `t` — 書かれた STRUCT の型 -/
theorem splits_lays {M : Meaning} {V : Values} {T : Tables} {b : Assign} {ls : List Lay} {t : Ty} (h : Lays b ls) (hq : ∀ y ∈ ls, y.type.sql?.isSome = true) (hT : ∀ y ∈ ls, Takes M y.type .keep y.written y.whole)
    (hr : Ready M V T ls) : Splits M V T (ls.map fun y => (y.type, .keep)) (.makeStruct t (ls.map (·.written))) b := by
  have hb := h.computes hq
  have ht := sql_of h.cols fun t ht => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact hq y hy
  have hl : b.cols.length = ls.length := by simpa using congrArg List.length h.cols
  have hr' : ∀ e ∈ ls.map Lay.whole, ∃ r, Expr.Ev (M.reading V) (.mk T []) .empty .empty e r := fun e he => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he; exact hr y hy
  have bad : ∀ y ∈ ls, Refused (M.reading V) T y.type y.whole → ∀ r, Gives (M.reading V) T b r := fun y hy h1 r => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have h2 : i < b.cols.length := hl ▸ hi
    refine gives_refused hb ht (by simp [hl]) hr' (c := b.cols[i]) (e := ls[i].whole) (List.mem_iff_getElem.2 ⟨i, by simp [hl, hi], by simp⟩) ?_ r
    have := List.getElem_of_eq h.cols (i := i) (by simpa using h2)
    simp only [List.getElem_map] at this
    rw [this]; exact h1
  refine ⟨fun v hv r h1 => ?_, fun x hx => ?_⟩
  · cases hv with
    | makeStruct hv =>
      rcases h1 with ⟨h1, _⟩ | ⟨vs, xs, h1, h2, rs, h3, h4⟩
      · cases h1
      · simp only [fieldValues] at h1
        split at h1
        · cases h1
          rcases converted hT h2 hv h3 with ⟨y, hy, h5⟩ | ⟨h5, h6⟩
          · exact bad y hy h5 r
          · rcases h4 with ⟨ws, rfl, h4⟩ | ⟨e, h4, _⟩ | ⟨_, h4⟩
            · cases h4
              obtain ⟨us, h7, h8⟩ := h5 ws rfl
              refine .inl ⟨ws, us, rfl, ?_, (hb _ _).1 us h7, h.cols ▸ h8⟩
              have := exprs_len h7
              simpa [hl, ← h8.1] using this
            · exact absurd h4 (h6 e)
            · cases h4
        · cases h1
  · cases hx with
    | makeErr hx =>
      obtain ⟨_, hm, hx⟩ := one_fails hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact bad y hy ((hT y hy V T).2 x hx) _

/-- 題名: `SET (x, y) = (e, f)` は、式を 1 つずつ計算して変数に入れると読んだ文に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 見えるもの
* `Can` — 場所ごとの、選べる意味
* `a` — 場所と、読んだもの
* `b` — 読んだ代入
* `ns` — 変数
* `ls` — 変数ごとの、書かれた式と、読んだもの
* `t` — 書かれた STRUCT の型 -/
theorem fields_matched {a : List Nat × Reading α} {b : Assign} {ns : List String} {ls : List Lay} {t : Ty} (ha : At W Γ Can a) (hL : ∀ k M, Can a k M → M.Limiting) (hu : a.2.Uses rd wr) (hb : a.2.stmt = .set b)
    (h : Lays b ls) (hw : ∀ y ∈ ls, Assigns y.type .keep y.written y.whole) (hn : b.tables = ns) (hd : ns.Nodup) (hv : Holds Γ.vars ns (ls.map fun y => (y.type, .keep))) (hP : ∀ n ∈ ns, P n = true)
    (hr : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Can a k M → Ready M (s.values a.2.vars) (s.tables (S M)) ls) :
    Matched W S P rd wr Can (places α) Γ (.fields ns (.makeStruct t (ls.map (·.written)))) (.stmt a .done) Γ := by
  have hq : ∀ y ∈ ls, y.type.sql?.isSome = true := fun y hy => (hw y hy).type
  refine .fields (us := ls.map fun y : Lay => (y.type, .keep)) ?_ (timely_all (W := W.frozen S) ha.can) ha.sees hb hn (by simpa [Function.comp_def] using h.cols)
    (fun k M hm hM => splits_lays h hq (fun y hy => (hw y hy).takes (hL _ _ hM)) (hr k M hm hM)) hd hv hP fun u hu => ?_
  · obtain ⟨g, hs⟩ := h.scan
    have h1 := (hu ha.on).2.2 _ hb
    rw [hs] at h1
    have h2 := layered_meets h1
    simp only [Expr.Meets]
    refine exprs_meet.2 fun e he => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    refine (hw y hy).reads ?_
    have h3 := h2 (y.col, y.expr) (List.mem_map.2 ⟨y, hy, rfl⟩)
    unfold Lay.whole
    split
    · exact h3
    · exact ⟨trivial, h3⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
    exact ⟨hq y hy, (hw y hy).steady⟩

/-! ## The fields of a STRUCT that is computed once -/

/-- 意味: 列 `c` の STRUCT の値から、フィールドを、順に取り出す式。 -/
def picks (c : Col) (cs : List Col) : List Expr := cs.zipIdx.map fun (d, k) => .getField d.type (.col c false) k

/-- An array can be refused by the table of the variable (a NULL element), and then every other field has to have a value; so with arrays no field is converted.

意味: 読んだ代入 `b` が、書かれた式 `e` の STRUCT を 1 回だけ計算し、そのフィールド `cs` を、型 `us` の変数に入れるものであること。フィールドは、値のまま書き込める型の変数に、必要なら CAST して入れるか、どれも、同じ型の変数に入れる。 -/
structure Picks (b : Assign) (e : Expr) (c : Col) (cs : List Col) (us : List Ty) : Prop where
  scan : ∃ g, b.scan = .project ⟨cs, false, []⟩ (cs.zip (picks c cs)) (.project ⟨[c], false, []⟩ [(c, e)] (.singleRow g))
  cols : b.cols.map (·.type) = us
  values : b.values = (cs.zip us).map fun x => valueOf x.1 x.2
  count : cs.length = us.length
  ids : (cs.map (·.id)).Nodup
  names : (b.cols.map (·.id)).Nodup
  types : c.type.sql?.isSome = true ∧ ∀ d ∈ cs, d.type.sql?.isSome = true
  kinds : fieldKinds e = cs.map fun d => (d.type, fieldCoercion d.type)
  coerced : (∀ x ∈ cs.zip us, (x.2.sql?.any fun s => s.storedAsIs) = true ∧ (x.1.type ≠ x.2 → fieldCoercion x.1.type x.2 = .cast)) ∨
    ∀ x ∈ cs.zip us, x.1.type = x.2 ∧ x.2.sql?.isSome = true ∧ Ty.steady x.2 = true

/-- One projection over one row: a row with exactly the computed values. -/
theorem one_row {N : Meaning} {T : Tables} {cs : List Col} {es : List Expr} {i : Scan} {a : Asn} {vs : List Value} (hl : es.length = cs.length) (hn : (cs.map (·.id)).Nodup) (ht : ∀ c ∈ cs, c.type.sql?.isSome = true)
    (hi : Scan.Ev N (.mk T []) .empty i (.ok [a])) (he : Exprs.Ev N (.mk T []) .empty a es (.ok vs)) : ∃ r, Scan.Ev N (.mk T []) .empty (.project ⟨cs, false, []⟩ (cs.zip es) i) (.ok [r]) ∧ r.vals (cs.map (·.id)) = some vs := by
  have h1 : (cs.zip es).map (·.2) = es := List.map_snd_zip (by omega)
  have h2 : (cs.zip es).map (·.1.id) = cs.map (·.id) := zip_firsts (f := Col.id) hl.symm
  have hk : Head.ids ⟨cs, false, []⟩ = cs.map (·.id) := by
    unfold Head.ids Head.cols
    rw [kept_all (List.all_eq_true.2 ht)]
  have hs : (cs.map (·.id)).length = vs.length := by simp [exprs_len he, hl]
  refine ⟨_, .project hi (.cons (by rw [h1]; exact he) .nil) (delivered_self _ _), ?_⟩
  rw [hk, h2, ← of_vals hn hs]
  refine vals_congr fun j hj => ?_
  obtain ⟨w, hw⟩ : ∃ w, Asn.of (cs.map (·.id)) vs j = some w := (Each.of_mem (Each.flip (vals_iff.1 (of_vals hn hs))) j hj).imp fun _ h => h.2
  simp [Asn.only, Asn.with, hj, hw]

theorem picks_ev {N : Meaning} {x : Ctx} {o a : Asn} {c : Col} {xs : List Value} (ha : a c.id = some (some (.struct xs))) : ∀ {cs : List Col} {n : Nat} {vs : List Value}, xs.drop n = vs → vs.length = cs.length →
    Exprs.Ev N x o a ((cs.zipIdx n).map fun (d, k) => .getField d.type (.col c false) k) (.ok vs)
  | [], _, [], _, _ => .nil
  | [], _, _ :: _, _, hl => by cases hl
  | _ :: _, _, [], _, hl => by cases hl
  | d :: cs, n, v :: vs, hd, hl => by
    have h1 : xs[n]? = some v := by rw [← List.head?_drop, hd]; rfl
    have h2 : xs.drop (n + 1) = vs := by rw [← List.drop_drop, hd]; rfl
    exact .cons (.getField (.col ha) h1) (picks_ev ha (cs := cs) h2 (by simpa using hl))

/-- The fields of the row, converted: an error of one of them, or the values. -/
theorem taken_fields {M : Meaning} {V : Values} {z : Ctx} {o a : Asn} : ∀ {cs : List Col} {us : List Ty} {vs : List Value} {xs : List Var} {rs : List (Option (Except Err Value))}, cs.length = us.length →
    (∀ x ∈ cs.zip us, (x.2.sql?.any fun s => s.storedAsIs) = true ∧ (x.1.type ≠ x.2 → fieldCoercion x.1.type x.2 = .cast)) →
    xs.map (fun x : Var => (x.type, x.limit)) = us.map (fun u => (u, Core.Conv.keep)) → a.vals (cs.map (·.id)) = some vs →
    Each (fun (a : ((Ty × (Ty → Coercion)) × Value) × Var) => Converts M (a.1.1.2 a.2.type) a.1.1.1 a.2.type a.2.limit a.1.2) (((cs.map fun d => (d.type, fieldCoercion d.type)).zip vs).zip xs) rs →
    (∀ ws, rs = ws.map (fun v => some (.ok v)) → Exprs.Ev (M.reading V) z o a ((cs.zip us).map fun x => valueOf x.1 x.2) (.ok ws)) ∧
      ∀ e, some (.error e) ∈ rs → Exprs.Ev (M.reading V) z o a ((cs.zip us).map fun x => valueOf x.1 x.2) (.error e)
  | [], [], vs, xs, rs, _, _, _, _, h => by
    match rs, h with
    | [], _ => exact ⟨fun ws hw => (by cases ws with | nil => exact .nil | cons => cases hw), fun _ h => (by cases h)⟩
  | c :: cs, u :: us, vs, x :: xs, rs, hl, hc, hx, hv, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨h1, h2⟩, hx⟩ := hx
    match vs, vals_iff.1 hv with
    | v :: vs, hv' =>
    obtain ⟨hv1, hv2⟩ := hv'
    match rs, h with
    | r0 :: rs, h =>
      obtain ⟨h3, h4⟩ := h
      dsimp only at h3
      rw [h1, h2] at h3
      obtain ⟨h5, h6⟩ := taken_fields (V := V) (z := z) (o := o) (by simpa using hl) (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hx (vals_iff.2 hv2) h4
      obtain ⟨hp, hk⟩ := hc (c, u) List.mem_cons_self
      -- the value of one field
      have one : ∀ r, r0 = some r → Expr.Ev (M.reading V) z o a (valueOf c u) r := fun r hr => by
        subst hr
        obtain ⟨s, hs, hp⟩ := (Option.any_eq_true ..).1 hp
        have kept : ∀ w, Kept u .keep w r → r = .ok w := fun w hw => by
          have : fitted .keep w = .ok w := by cases w <;> rfl
          simp only [Kept, this] at hw
          rcases hw with hw | hw
          · exact hw
          · rw [hw]; simp only [writtenAs, hs, write_same hp]; rfl
        unfold valueOf
        obtain ⟨y, h7, h8⟩ := h3
        split
        · rename_i e
          have : fieldCoercion c.type u = .same := by unfold fieldCoercion coercion; rw [ite_eq_left e]
          rw [this] at h7
          cases h7
          obtain ⟨q, h8, h9⟩ := h8
          cases h9
          rw [kept _ h8]; exact .col hv1
        · rename_i e
          rw [hk e] at h7
          match y, h7, h8 with
          | none, _, h8 => cases h8
          | some (.error _), h7, h8 => cases h8; exact .cast (.col hv1) h7
          | some (.ok w), h7, ⟨q, h8, h9⟩ => cases h9; rw [kept _ h8]; exact .cast (.col hv1) h7
      refine ⟨fun ws hw => ?_, fun e he => ?_⟩
      · cases ws with
        | nil => cases hw
        | cons w ws => simp only [List.map_cons, List.cons.injEq] at hw; exact .cons (one _ hw.1) (h5 ws hw.2)
      · rcases List.mem_cons.1 he with h | h
        · exact .err List.mem_cons_self (one _ h.symm)
        · obtain ⟨e', hm, h⟩ := one_fails (h6 e h); exact .err (List.mem_cons_of_mem _ hm) h

/-- Fields that have the types of their variables: each value is one the variable can hold, or the table of the variable refuses it. -/
theorem same_fields {M : Meaning} {V : Values} {z : Ctx} {o a : Asn} : ∀ {cs : List Col} {us : List Ty} {vs : List Value} {xs : List Var} {rs : List (Option (Except Err Value))}, cs.length = us.length →
    (∀ x ∈ cs.zip us, x.1.type = x.2 ∧ x.2.sql?.isSome = true ∧ Ty.steady x.2 = true) →
    xs.map (fun x : Var => (x.type, x.limit)) = us.map (fun u => (u, Core.Conv.keep)) → a.vals (cs.map (·.id)) = some vs →
    Each (fun (a : ((Ty × (Ty → Coercion)) × Value) × Var) => Converts M (a.1.1.2 a.2.type) a.1.1.1 a.2.type a.2.limit a.1.2) (((cs.map fun d => (d.type, fieldCoercion d.type)).zip vs).zip xs) rs →
    Exprs.Ev (M.reading V) z o a ((cs.zip us).map fun x => valueOf x.1 x.2) (.ok vs) ∧
      ((∃ x ∈ us.zip vs, Unfit x.1 x.2) ∨ ((∀ ws, rs = ws.map (fun v => some (.ok v)) → RestAll us vs ws) ∧ ∀ e, some (.error e) ∉ rs))
  | [], [], vs, xs, rs, _, _, _, hv, h => by
    match vs, hv with
    | [], _ =>
      match rs, h with
      | [], _ => exact ⟨.nil, .inr ⟨fun ws hw => (by cases ws with | nil => exact restAll_same _ _ | cons => cases hw), fun _ h => (by cases h)⟩⟩
  | c :: cs, u :: us, vs, x :: xs, rs, hl, hc, hx, hv, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨h1, h2⟩, hx⟩ := hx
    match vs, vals_iff.1 hv with
    | v :: vs, hv' =>
    obtain ⟨hv1, hv2⟩ := hv'
    match rs, h with
    | r0 :: rs, h =>
      obtain ⟨h3, h4⟩ := h
      dsimp only at h3
      rw [h1, h2] at h3
      obtain ⟨h5, h6⟩ := same_fields (V := V) (z := z) (o := o) (by simpa using hl) (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hx (vals_iff.2 hv2) h4
      obtain ⟨he, hq, hs⟩ := hc (c, u) List.mem_cons_self
      dsimp only at he hq hs
      refine ⟨.cons (by show Expr.Ev _ _ _ _ (valueOf c u) _; unfold valueOf; rw [ite_eq_left he]; exact .col hv1) h5, ?_⟩
      rcases h6 with ⟨y, hy, h6⟩ | ⟨h6, h7⟩
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy, h6⟩
      obtain ⟨y, h8, h9⟩ := h3
      have : fieldCoercion c.type u = .same := by unfold fieldCoercion coercion; rw [ite_eq_left he]
      rw [this] at h8
      cases h8
      obtain ⟨q, h8, h9⟩ := h9
      have kept : Stored u v q := by
        have : fitted .keep v = .ok v := by cases v <;> rfl
        simpa only [Kept, this] using h8
      have one : (∃ w, q = .ok w ∧ Tree.Rests u v w) ∨ Unfit u v := by
        rcases kept with rfl | rfl
        · exact .inl ⟨v, rfl, .inl rfl⟩
        · exact (settled_steady hq hs v).imp_right fun h => h.2
      rcases one with ⟨w, rfl, hw⟩ | hw
      · refine .inr ⟨fun ws hr => ?_, fun e hm => (List.mem_cons.1 hm).elim (fun h => by rw [h9] at h; cases h) (h7 e)⟩
        cases ws with
        | nil => cases hr
        | cons w' ws =>
          simp only [List.map_cons, List.cons.injEq] at hr
          obtain ⟨hr, hr'⟩ := hr
          rw [h9] at hr
          cases hr
          obtain ⟨h10, h11⟩ := h6 ws hr'
          exact ⟨congrArg (· + 1) h10, fun p hp => by
            simp only [List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hw
            · exact h11 p hp⟩
      · exact .inl ⟨(u, v), List.mem_cons_self, hw⟩

/-- 題名: STRUCT を 1 回だけ計算してフィールドを取り出す代入は、STRUCT が NULL にならない所では、書かれた `SET (x, y) = e` のすることを許す

変数:
* `M` — 関数の意味
* `V` — 変数の値
* `T` — テーブルの内容
* `b` — 読んだ代入
* `e` — 書かれた式
* `c` — STRUCT の列
* `cs` — フィールドの列
* `us` — 変数の型 -/
theorem splits_picks {M : Meaning} {V : Values} {T : Tables} {b : Assign} {e : Expr} {c : Col} {cs : List Col} {us : List Ty} (h : Picks b e c cs us) (hn : ¬ Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.ok none)) :
    Splits M V T (us.map fun u => (u, .keep)) e b := by
  obtain ⟨g, hs⟩ := h.scan
  have hq : ∀ d ∈ b.cols, d.type.sql?.isSome = true := sql_of h.cols fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hm : (cs[i]'(h.count ▸ hi), us[i]) ∈ cs.zip us := List.mem_iff_getElem.2 ⟨i, by simp [h.count, hi], by simp⟩
    rcases h.coerced with hc | hc
    · have h1 := (hc _ hm).1
      cases h2 : us[i].sql? with
      | none => rw [h2] at h1; cases h1
      | some => rfl
    · exact (hc _ hm).2.1
  have hl : b.values.length = b.cols.length := by
    have := congrArg List.length h.cols
    simp only [List.length_map] at this
    simp [h.values, this, h.count]
  refine ⟨fun v hv r h1 => ?_, fun x hx => .inr (.inl ⟨x, .err (.input (List.mem_singleton.2 rfl) ?_)⟩)⟩
  · rcases h1 with ⟨rfl, _⟩ | ⟨vs, xs, h1, h2, rs, h3, h4⟩
    · exact absurd hv hn
    · match v, h1 with
      | none, _ => exact absurd hv hn
      | some (.struct vs'), h1 =>
        simp only [fieldValues] at h1
        split at h1
        · rename_i hc
          cases h1
          -- the row of the STRUCT, and the row of its fields
          obtain ⟨a, h5, h6⟩ := one_row (cs := [c]) (es := [e]) (i := .singleRow g) rfl (by simp) (by simpa using h.types.1) .singleRow (.cons hv .nil)
          have h6 : a c.id = some (some (.struct vs)) := (vals_iff.1 h6).1
          obtain ⟨a', h7, h8⟩ := one_row (cs := cs) (es := picks c cs) (by simp [picks]) h.ids h.types.2 h5 (picks_ev h6 (n := 0) rfl (by simpa [h.count] using hc))
          rw [h.kinds] at h3
          rcases h.coerced with hk | hk
          case inr =>
            obtain ⟨h9, h10⟩ := same_fields (V := V) (z := .mk T []) (o := .empty) h.count hk h2 h8 h3
            rw [← h.values] at h9
            have h12 := (Assign.query_iff (s := b.scan) h.names hl hq).2 ⟨a', by rw [hs]; exact h7, h9⟩
            rcases h10 with ⟨y, hy, h10⟩ | ⟨h10, h13⟩
            · rw [← h.cols, List.zip_map_left] at hy
              obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
              exact .inr (.inr ⟨vs, h12, by rw [held_types]; exact write_none hq hy' h10⟩)
            · rcases h4 with ⟨ws, rfl, h4⟩ | ⟨e, h4, _⟩ | ⟨_, h4⟩
              · cases h4
                have h14 := h10 ws rfl
                exact .inl ⟨ws, vs, rfl, by rw [← h14.1, exprs_len h9, hl], h12, h.cols ▸ h14⟩
              · exact absurd h4 (h13 e)
              · cases h4
          obtain ⟨h9, h10⟩ := taken_fields (V := V) (z := .mk T []) (o := .empty) h.count hk h2 h8 h3
          rw [← h.values] at h9 h10
          rcases h4 with ⟨ws, rfl, h4⟩ | ⟨e, h4, h11⟩ | ⟨_, h4⟩
          · cases h4
            have h12 := h9 ws rfl
            exact .inl ⟨ws, ws, rfl, by rw [exprs_len h12, hl], (Assign.query_iff h.names hl hq).2 ⟨a', by rw [hs]; exact h7, h12⟩, restAll_same _ _⟩
          · cases h11
            exact .inr (.inl ⟨e, .err (.projectErr (by rw [hs]; exact h7) (.err List.mem_cons_self (by rw [List.map_snd_zip (Nat.le_of_eq hl)]; exact h10 e h4)))⟩)
          · cases h4
        · cases h1
  · rw [hs]
    exact .input (List.mem_singleton.2 rfl) (.projectErr .singleRow (.err List.mem_cons_self (.err List.mem_cons_self hx)))

/-- 意味: 走査が、いつもちょうど 1 行を返すと、形から分かること。FROM の無いものと、GROUP BY の無い集計と、それらに列を加えたもの。例: `SELECT COUNT(*) FROM t`。 -/
def oneRow : Scan → Bool
  | .singleRow _ | .aggregate _ _ [] _ => true
  | .project _ _ i => oneRow i
  | _ => false

theorem oneRow_ok {N : Meaning} {x : Ctx} : ∀ {i : Scan} {o : Asn} {l : List Asn}, oneRow i = true → Scan.Ev N x o i (.ok l) → ∃ a, l = [a]
  | .singleRow _, _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | .aggregate _ _ [] _, _, _, _, h => by
    cases h with
    | aggregate h1 h2 h3 h4 h5 =>
      cases (show _ = [[]] from h3)
      cases h4 with
      | cons h6 h7 => cases h7; exact ⟨_, List.perm_singleton.1 (delivered_perm h5)⟩
  | .project _ _ i, _, _, ho, h => by
    cases h with
    | project h1 h2 h3 =>
      obtain ⟨a, rfl⟩ := oneRow_ok (i := i) ho h1
      cases h2 with
      | cons h4 h5 => cases h5; exact ⟨_, List.perm_singleton.1 (delivered_perm h3)⟩

/-- 題名: いつも 1 行の問い合わせの `(SELECT AS STRUCT …)` の値は、NULL にならない

変数:
* `N` — 関数の意味
* `x` — 評価する場所
* `o`、`r` — 外側の行と、いまの行
* `t`、`t'` — 型
* `ps` — 渡す列
* `h` — 走査の列
* `c` — STRUCT の列
* `es` — フィールドの式
* `i` — FROM の無い走査か、GROUP BY の無い集計 -/
theorem struct_never {N : Meaning} {x : Ctx} {o r : Asn} {t t' : Ty} {ps : List (Col × Bool)} {h : Head} {c : Col} {es : List Expr} {i : Scan} (ho : oneRow i = true) (hc : h.ids = [c.id]) :
    ¬ Expr.Ev N x o r (.subquery t "SCALAR" ps none (.project h [(c, .makeStruct t' es)] i)) (.ok none) := by
  intro H
  have go : ∀ {p l}, Scan.Ev N x p (.project h [(c, .makeStruct t' es)] i) (.ok l) → ∃ a : Asn, l = [a] ∧ ∀ v, a.vals h.ids = some [v] → v ≠ none := by
    intro p l hl
    cases hl with
    | project h1 h2 h3 =>
      obtain ⟨a, rfl⟩ := oneRow_ok ho h1
      cases h2 with
      | cons h4 h5 =>
        cases h5
        cases h4 with
        | cons h6 h7 =>
          cases h7
          cases h6
          refine ⟨_, List.perm_singleton.1 (delivered_perm h3), fun v hv => ?_⟩
          rw [hc] at hv
          have h8 := (vals_iff.1 hv).1
          simp [Asn.only, Asn.with, Asn.of] at h8
          subst h8
          exact nofun
  generalize hk : "SCALAR" = k at H
  generalize hv : (Except.ok none : Except Err Value) = v at H
  cases H with
  | scalarNone _ h1 => obtain ⟨_, h2, _⟩ := go h1; cases h2
  | scalarOne _ h1 h3 => cases hv; obtain ⟨_, h2, h4⟩ := go h1; cases h2; exact h4 _ h3 rfl
  | _ => first | cases hv | exact absurd hk (by decide)

/-- 題名: `SET (x, y) = (SELECT AS STRUCT …)` は、STRUCT を 1 回だけ計算してフィールドを変数に入れると読んだ文に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 見えるもの
* `Can` — 場所ごとの、選べる意味
* `a` — 場所と、読んだもの
* `b` — 読んだ代入
* `ns` — 変数
* `e` — 書かれた式
* `c` — STRUCT の列
* `cs` — フィールドの列
* `us` — 変数の型 -/
theorem picked_matched {a : List Nat × Reading α} {b : Assign} {ns : List String} {e : Expr} {c : Col} {cs : List Col} {us : List Ty} (ha : At W Γ Can a) (hu : a.2.Uses rd wr) (hb : a.2.stmt = .set b)
    (h : Picks b e c cs us) (hn : b.tables = ns) (hd : ns.Nodup) (hv : Holds Γ.vars ns (us.map fun u => (u, .keep))) (hP : ∀ n ∈ ns, P n = true) (hs : ∀ u ∈ us, Ty.steady u = true ∧ u.sql?.isSome = true)
    (hr : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Can a k M → ¬ Expr.Ev (M.reading (s.values a.2.vars)) (.mk (s.tables (S M)) []) .empty .empty e (.ok none)) :
    Matched W S P rd wr Can (places α) Γ (.fields ns e) (.stmt a .done) Γ := by
  refine .fields (us := us.map fun u => (u, .keep)) ?_ (timely_all (W := W.frozen S) ha.can) ha.sees hb hn (by simpa [Function.comp_def] using h.cols)
    (fun k M hm hM => splits_picks h (hr k M hm hM)) hd hv hP fun u hu => ?_
  · obtain ⟨g, hs⟩ := h.scan
    have h1 := (hu ha.on).2.2 _ hb
    rw [hs] at h1
    simp only [Scan.Meets, Computed.Meets] at h1
    exact h1.2.1.1
  · obtain ⟨u, hm, rfl⟩ := List.mem_map.1 hu
    exact ⟨(hs u hm).2, (hs u hm).1⟩

/-! ## The tests -/

/-- 意味: 列を 1 つずつ計算する走査なら、その列と式。 -/
def unlayered : Scan → Option (List (Col × Expr))
  | .singleRow _ => some []
  | .project h [c] i => (unlayered i).bind fun cs => if h = ⟨cs.map (·.1) ++ [c.1], false, []⟩ then some (cs ++ [c]) else none
  | _ => none

theorem layers_cols : ∀ {cs : List (Col × Expr)} {p : List Col × Scan}, (layers cs p).1 = p.1 ++ cs.map (·.1)
  | [], _ => by simp
  | c :: cs, p => by
    have := layers_cols (cs := cs) (p := (p.1 ++ [c.1], .project ⟨p.1 ++ [c.1], false, []⟩ [c] p.2))
    simpa using this

theorem unlayered_ok : ∀ {i : Scan} {cs : List (Col × Expr)}, unlayered i = some cs → ∃ g, i = layered (.singleRow g) cs
  | .singleRow g, _, h => by cases h; exact ⟨g, rfl⟩
  | .project h [c] i, cs, hh => by
    simp only [unlayered, Option.bind_eq_some_iff] at hh
    obtain ⟨cs', h1, h2⟩ := hh
    split at h2
    · rename_i h3
      cases h2
      obtain ⟨g, rfl⟩ := unlayered_ok h1
      refine ⟨g, ?_⟩
      have h4 := layers_cols (cs := cs') (p := ([], .singleRow g))
      simp only [layers, List.nil_append] at h4
      simp only [layered, List.foldl_append, List.foldl_cons, List.foldl_nil, h4, h3]
    · cases h2
  | .project _ [] _, _, h | .project _ (_ :: _ :: _) _, _, h => by simp [unlayered] at h

/-- 意味: 式 `v` が、列 `c` の値を、型 `u` の変数に入れるものであること。 -/
def isValue (c : Col) (u : Ty) : Expr → Bool
  | .col d false => decide (d = c ∧ c.type = u)
  | .cast t (.col d false) false => decide (d = c ∧ t = u ∧ c.type ≠ u)
  | _ => false

theorem isValue_ok {c : Col} {u : Ty} {v : Expr} (h : isValue c u v = true) : v = valueOf c u := by
  unfold isValue at h
  split at h
  · obtain ⟨rfl, h⟩ := of_decide_eq_true h; unfold valueOf; rw [ite_eq_left h]
  · obtain ⟨rfl, rfl, h⟩ := of_decide_eq_true h; unfold valueOf; rw [ite_eq_right h]
  · cases h

/-- 意味: 型を書かない NULL であること。 -/
def isUntyped : Expr → Bool
  | .lit (.simple "INT64") .null false _ => true
  | _ => false

/-- 意味: 列と式、変数の列、値の式の並びから、変数ごとの組を作ったもの。書かれた式は、変数の型にした式とする。形が違えば「なし」。 -/
def laysOf : List (Col × Expr) → List Col → List Expr → Option (List Lay)
  | [], [], [] => some []
  | (c, e) :: cs, d :: ds, v :: vs =>
    let y : Lay := ⟨(Lay.mk e c e d.type).whole, c, e, d.type⟩
    if isValue c d.type v ∧ c.type.sql?.isSome = true ∧ e.type = c.type ∧ (c.type = d.type ∨ isUntyped e = false) ∧ (d.type.sql?.isSome = true ∧ Ty.steady d.type = true) ∧ y.whole.coercion d.type = .same then
      (laysOf cs ds vs).map (y :: ·)
    else none
  | _, _, _ => none

theorem laysOf_ok : ∀ {cs : List (Col × Expr)} {ds : List Col} {vs : List Expr} {ls : List Lay}, laysOf cs ds vs = some ls →
    cs = ls.map (fun y => (y.col, y.expr)) ∧ ds.map (·.type) = ls.map (·.type) ∧ vs = ls.map (fun y => valueOf y.col y.type) ∧
      ∀ y ∈ ls, (y.col.type.sql?.isSome = true ∧ y.expr.type = y.col.type ∧ (y.col.type = y.type ∨ ∀ f, y.expr ≠ .lit (.simple "INT64") .null false f)) ∧ Assigns y.type .keep y.written y.whole
  | [], [], [], _, h => by cases h; exact ⟨rfl, rfl, rfl, nofun⟩
  | (c, e) :: cs, d :: ds, v :: vs, _, h => by
    unfold laysOf at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      obtain ⟨ls, h7, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, h8, rfl, h9⟩ := laysOf_ok h7
      refine ⟨rfl, by simp [h8], by simp [isValue_ok h1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨⟨h2, h3, h4.imp_right fun h f hf => by dsimp only at hf; rw [hf] at h; cases h⟩, h5.1, h5.2, .inl h6, taken_keep (e := (Lay.mk e c e d.type).whole) h6⟩
      · exact h9 y hy
    · cases h
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [laysOf] at h

/-- The written expressions are taken from the read statement (`gaveB` says what this trusts).

意味: 読んだ代入が、式を 1 つずつ計算して変数に入れるものなら、変数ごとの組。 -/
def laysB (b : Assign) : Option (List Lay) := (unlayered b.scan).bind fun cs => (laysOf cs b.cols b.values).filter fun ls => decide ((ls.map (·.col.id)).Nodup ∧ (b.cols.map (·.id)).Nodup)

/-- 題名: 計算で確かめた代入は、式を 1 つずつ計算して変数に入れるものである

変数:
* `b` — 読んだ代入
* `ls` — 変数ごとの組 -/
theorem laysB_ok {b : Assign} {ls : List Lay} (h : laysB b = some ls) : Lays b ls ∧ ∀ y ∈ ls, Assigns y.type .keep y.written y.whole := by
  obtain ⟨cs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h2, h3⟩ := Option.filter_eq_some_iff.1 h2
  obtain ⟨h3, h4⟩ := of_decide_eq_true h3
  obtain ⟨g, hg⟩ := unlayered_ok h1
  obtain ⟨rfl, h5, h6, h7⟩ := laysOf_ok h2
  exact ⟨⟨⟨g, hg⟩, h5, h6, h3, h4, fun y hy => (h7 y hy).1⟩, fun y hy => (h7 y hy).2⟩

/-- 意味: `n` 番目からのフィールドを、列 `c` の STRUCT から取り出す式の並びであること。 -/
def arePicks (c : Col) : Nat → List Col → List (Col × Expr) → Bool
  | _, [], [] => true
  | n, d :: ds, (d', .getField t (.col c' false) k) :: cs => decide (d' = d ∧ t = d.type ∧ c' = c ∧ k = n) && arePicks c (n + 1) ds cs
  | _, _, _ => false

theorem arePicks_ok {c : Col} : ∀ {n : Nat} {ds : List Col} {cs : List (Col × Expr)}, arePicks c n ds cs = true → cs = ds.zip ((ds.zipIdx n).map fun (d, k) => .getField d.type (.col c false) k)
  | _, [], [], _ => rfl
  | n, d :: ds, (d', .getField t (.col c' false) k) :: cs, h => by
    simp only [arePicks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, h⟩ := h
    exact congrArg (List.cons _) (arePicks_ok h)

/-- 意味: 列の値を、値のまま書き込める型の変数に、必要なら CAST して入れるものであること。 -/
def fitPlain (c : Col) (u : Ty) : Bool := (u.sql?.any fun s => s.storedAsIs) && decide (c.type ≠ u → fieldCoercion c.type u = .cast)

/-- 意味: 列の値を、同じ型の変数に入れるもので、その型が、読み取りの受け付ける型であること。例: `ARRAY<DATE>` から `ARRAY<DATE>` へ。 -/
def fitSame (c : Col) (u : Ty) : Bool := decide (c.type = u ∧ u.sql?.isSome = true ∧ Ty.steady u = true)

/-- 意味: 値の式の並びが、列の値を、その型の変数に入れるものであること。どの列と型も、条件 `fit` を満たす。 -/
def areValues (fit : Col → Ty → Bool) : List Col → List Ty → List Expr → Bool
  | [], [], [] => true
  | c :: cs, u :: us, v :: vs => isValue c u v && fit c u && areValues fit cs us vs
  | _, _, _ => false

theorem areValues_ok {fit : Col → Ty → Bool} : ∀ {cs : List Col} {us : List Ty} {vs : List Expr}, areValues fit cs us vs = true → cs.length = us.length ∧ vs = (cs.zip us).map (fun x => valueOf x.1 x.2) ∧
    ∀ x ∈ cs.zip us, fit x.1 x.2 = true
  | [], [], [], _ => ⟨rfl, rfl, nofun⟩
  | c :: cs, u :: us, v :: vs, h => by
    simp only [areValues, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h4⟩ := h
    obtain ⟨h5, h6, h7⟩ := areValues_ok h4
    refine ⟨by simp [h5], by simp [isValue_ok h1, ← h6], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · exact h7 x hx

/-- The written expression is taken from the read statement (`gaveB` says what this trusts).

意味: 読んだ代入が、いつも 1 行の `(SELECT AS STRUCT …)`（FROM が無いか、GROUP BY の無い集計）を 1 回だけ計算してフィールドを変数に入れるものなら、その式と、STRUCT の列と、フィールドの列。 -/
def picksB (b : Assign) : Option (Expr × Col × List Col) := match b.scan with
  | .project ⟨ds, false, []⟩ cs (.project h [(c, .subquery t "SCALAR" ps none (.project h' [(c', .makeStruct t' es)] i))] (.singleRow _)) =>
    if oneRow i = true ∧ h'.ids = [c'.id] ∧ h = ⟨[c], false, []⟩ ∧ arePicks c 0 ds cs = true ∧ (areValues fitPlain ds (b.cols.map (·.type)) b.values = true ∨ areValues fitSame ds (b.cols.map (·.type)) b.values = true) ∧ (ds.map (·.id)).Nodup ∧ (b.cols.map (·.id)).Nodup ∧ c.type.sql?.isSome = true ∧
        (∀ d ∈ ds, d.type.sql?.isSome = true) ∧ fieldTypes t = ds.map (·.type) then
      some (.subquery t "SCALAR" ps none (.project h' [(c', .makeStruct t' es)] i), c, ds)
    else none
  | _ => none

/-- 題名: 計算で確かめた代入は、NULL にならない STRUCT を 1 回だけ計算して、フィールドを変数に入れるものである

変数:
* `b` — 読んだ代入
* `e` — 書かれた式
* `c` — STRUCT の列
* `cs` — フィールドの列 -/
theorem picksB_ok {b : Assign} {e : Expr} {c : Col} {cs : List Col} (h : picksB b = some (e, c, cs)) :
    Picks b e c cs (b.cols.map (·.type)) ∧ ∀ (N : Meaning) (x : Ctx) (o r : Asn), ¬ Expr.Ev N x o r e (.ok none) := by
  unfold picksB at h
  split at h
  · rename_i hs
    split at h
    · rename_i hc
      obtain ⟨ho, hc, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := hc
      cases h
      have h8 : cs.length = (b.cols.map (·.type)).length ∧ b.values = (cs.zip (b.cols.map (·.type))).map (fun x => valueOf x.1 x.2) := h2.elim (fun h => ⟨(areValues_ok h).1, (areValues_ok h).2.1⟩) fun h => ⟨(areValues_ok h).1, (areValues_ok h).2.1⟩
      refine ⟨⟨⟨_, by rw [hs, arePicks_ok h1]; rfl⟩, rfl, h8.2, h8.1, h3, h4, ⟨h5, h6⟩, ?_, h2.imp (fun h x hx => ?_) fun h x hx => of_decide_eq_true ((areValues_ok h).2.2 x hx)⟩, fun _ _ _ _ => struct_never ho hc⟩
      · simp only [fieldKinds, Expr.type, h7, List.map_map, Function.comp_def]
      · have h9 := (areValues_ok h).2.2 x hx
        simp only [fitPlain, Bool.and_eq_true] at h9
        exact ⟨h9.1, of_decide_eq_true h9.2⟩
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree.Reference
