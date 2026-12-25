import Flowtract.GoogleSql.Tree.View

/-!
# Flowtract.GoogleSql.Tree.Runs — the tables of the successful runs of a written plan

`Rel.Doc` says which tables a plan may give and nothing about errors. `Rel.Runs` adds what a
success of the run means: every expression has a value on every row it is computed on, and every
call has answered. The rows of a successful run of the core are such a table (`den_runs`, `Tree.Near`). From
here the way back to the outcomes of the tree is a matter of rows only (`Tree.Realized`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 計画の外から決まること。`gives n o t` は、外側の行 `o` の下で名前 `n` を読むと `t` が返りうること、`width f` は、表を返す
外部の関数の答えの列の数。 -/
structure Reading where
  gives : String → Row → Table → Prop
  width : Callee → Nat

/-- The width a declared contract states. -/
def Decls.width (D : Decls) (f : Callee) : Nat := ((D.contract? f).map (·.form.output.length)).getD 0

/-- The stored tables. -/
def Decls.reading (D : Decls) (db : Database) : Reading := ⟨fun n _ t => db n = some t, D.width⟩

/-- 意味: 再帰の 1 回の繰り返しが読む表。作業テーブルの名前は、直前の回の新しい行 `x` を、任意の順で返す。ほかは `G` のまま。 -/
def Reading.bind (G : Reading) (x : Table) : Reading where
  gives n o t := if n = workName then x.Perm t else G.gives n o t
  width := G.width

variable (w : World) (G : Reading) (node : String)

/-- 意味: 式 `es` が、テーブル `u` のどの行でも、エラーでない値を持つこと。 -/
def OkOn (w : World) (o : Row) (es : List Expr) (u : Table) : Prop := ∀ r ∈ u, ∀ e ∈ es, (e.eval w.env o.full r.full).ok = true

/-- 意味: 集約関数が、エラーなしに値 `v` を返すこと。 -/
def AggFn.Runs (rows : List Row) (v : Value) (f : AggFn) : Prop :=
  ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (f.run w s sh rows).ok = true ∧ (f.run w s sh rows).val = v

/-- 意味: 窓関数が、並べた区画のどの行にも、エラーなしに値を返すこと。 -/
def WinFn.Runs (rows : List Row) (vs : List Value) (f : WinFn) : Prop :=
  ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (∀ i < rows.length, (f.run w s sh rows i).ok = true) ∧
    vs = (List.range rows.length).map fun i => (f.run w s sh rows i).val

/-- **The tables a plan gives where it meets no error**, for the row `o` of the query outside.

意味: 書かれたとおりの実行計画が、成功したときに返しうるテーブル。計算するどの行でも式が値を持ち、どの呼び出しも答えること
を含む。 -/
def Rel.Runs (w : World) (G : Reading) (node : String) : Rel → Row → Table → Prop
  | .scan n, o, t => ∃ u, G.gives n o u ∧ u.Perm t
  | .values _ rows, _, t => rows.Perm t
  | .filter p q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o [p] u ∧ (u.filter fun r => (p.eval w.env o.full r.full).val.isTrue).Perm t
  | .project es q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o es u ∧ (u.map (rowOf (exprsOf w.env o.full es))).Perm t
  | .join k wl wr on l r, o, t => ∃ a b, l.Runs w G node o a ∧ r.Runs w G node o b ∧
      (∀ x ∈ a, ∀ y ∈ b, (on.eval w.env o.full (Row.full (x ++ y))).ok = true) ∧
      (joinRows k wl wr (on.eval w.env o.full) a b).Perm t
  | .agg keys aggs q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o (keys ++ aggs.flatMap (·.args)) u ∧ ∃ out : List Row,
      Each (fun (g : Row × List Row) (r : Row) => ∃ vs, r = g.1 ++ vs ∧
        Each (fun (a : AggCall) v => a.fn.Runs w node (g.2.map (rowOf (exprsOf w.env o.full a.args))) v) aggs vs)
        (Den.keptGroups (exprsOf w.env o.full keys) u) out ∧ out.Perm t
  | .window part order f args q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o (part ++ order.map (·.1) ++ args) u ∧ ∃ out : List (List Row),
      Each (fun (g : Row × List Row) (rs : List Row) => ∃ (p : List Row) (vs : List Value), p.Perm g.2 ∧
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧
        f.Runs w node (p.map (rowOf (exprsOf w.env o.full args))) vs ∧ rs = List.zipWith (fun r v => r ++ [v]) p vs)
        (Den.groups (rowOf (exprsOf w.env o.full part)) u) out ∧ out.flatten.Perm t
  | .unnest e outer q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o [e] u ∧ (u.flatMap (Den.unnestRow (e.eval w.env o.full) outer)).Perm t
  | .union l r, o, t => ∃ a b, l.Runs w G node o a ∧ r.Runs w G node o b ∧ (a ++ b).Perm t
  | .distinct q, o, t => ∃ u, q.Runs w G node o u ∧ u.eraseDups.Perm t
  | .limit order n q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o (order.map (·.1)) u ∧ ∃ p : Table, p.Perm u ∧
      p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
        (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧ (n.cut p).Perm t
  | .apply k _ sub q, o, t => ∃ u, q.Runs w G node o u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ s, sub.Runs w G node r s ∧ (Den.subVal k ⟨s, true, [], [], []⟩).ok = true ∧
        r' = r ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]) u out ∧ out.Perm t
  | .call f consts args q, o, t => ∃ u, q.Runs w G node o u ∧ OkOn w o args u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ v, w.Answers node f consts [rowOf (exprsOf w.env o.full args) r] (.ok [[v]]) ∧
        r' = r ++ [v]) u out ∧ out.Perm t
  | .rowwise f consts is _ q, o, t => ∃ u, q.Runs w G node o u ∧ ∃ out : List (List Row),
      Each (fun r rs => ∃ a, w.Answers node f consts [Den.argRow is r] (.ok a) ∧ (∀ v ∈ a, v.length = G.width f) ∧ rs = a.map (r ++ ·)) u out ∧ out.flatten.Perm t
  | .table f consts q, o, t => ∃ u, q.Runs w G node o u ∧ ∃ a, w.Answers node f consts u (.ok a) ∧ (∀ v ∈ a, v.length = G.width f) ∧ a.Perm t
  | .recur d b st, o, t => ∃ u, b.Runs w G node o u ∧ ∃ v, Den.Loop d (fun x y => st.Runs w (G.bind x) node o y) iterationLimit
      (Den.fresh d [] u) (Den.fresh d [] u) v ∧ v.Perm t

/-- The order of the rows says nothing. -/
theorem Rel.Runs.perm {q : Rel} {o : Row} {t t' : Table} (h : q.Runs w G node o t) (hp : t.Perm t') : q.Runs w G node o t' := by
  cases q <;> simp only [Rel.Runs] at h ⊢
  case scan | distinct => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2.trans hp⟩
  case values => exact h.trans hp
  case filter | project | unnest => obtain ⟨u, h1, h2, h3⟩ := h; exact ⟨u, h1, h2, h3.trans hp⟩
  case join => obtain ⟨a, b, h1, h2, h3, h4⟩ := h; exact ⟨a, b, h1, h2, h3, h4.trans hp⟩
  case union => obtain ⟨a, b, h1, h2, h3⟩ := h; exact ⟨a, b, h1, h2, h3.trans hp⟩
  case apply | rowwise | recur => obtain ⟨u, h1, x, h2, h3⟩ := h; exact ⟨u, h1, x, h2, h3.trans hp⟩
  case table => obtain ⟨u, h1, x, h2, h3, h4⟩ := h; exact ⟨u, h1, x, h2, h3, h4.trans hp⟩
  case agg | window | call => obtain ⟨u, h1, h0, x, h2, h3⟩ := h; exact ⟨u, h1, h0, x, h2, h3.trans hp⟩
  case limit => obtain ⟨u, h1, h0, p, h2, h3, h4⟩ := h; exact ⟨u, h1, h0, p, h2, h3, h4.trans hp⟩

/-- 意味: 名前を、ビューならその問い合わせの成功した結果として、ほかは保存された表として読むこと。 -/
def Decls.runsOver (D : Decls) (vs : Views) (db : Database) : Reading where
  gives n o t := ((vs.lookup n).getD (.scan n)).Runs w (D.reading db) node o t
  width := D.width

variable {w node}

@[simp] theorem Decls.reading_width {D : Decls} {db : Database} : (D.reading db).width = D.width := rfl
@[simp] theorem Decls.runsOver_width {D : Decls} {vs : Views} {db : Database} : (D.runsOver w node vs db).width = D.width := rfl

@[simp] theorem Reading.bind_width {G : Reading} {x : Table} : (G.bind x).width = G.width := rfl

/-- 意味: 名前 `n` が、行の順序を除いて、同じ表を返すこと。 -/
def Reading.GivesAt (G G' : Reading) (n : String) : Prop := ∀ o t, (∃ u, G.gives n o u ∧ u.Perm t) ↔ ∃ u, G'.gives n o u ∧ u.Perm t

theorem Reading.GivesAt.bind {G G' : Reading} {n : String} (x : Table) (h : n ≠ workName → G.GivesAt G' n) : (G.bind x).GivesAt (G'.bind x) n := by
  by_cases e : n = workName
  · intro o t; simp only [Reading.bind, ite_eq_left e]
  · intro o t; simpa only [Reading.bind, ite_eq_right e] using h e o t

/-- What a plan gives depends on what the names it reads give, and not on the order of their rows. -/
theorem Rel.runs_alike (q : Rel) : ∀ {G G' : Reading}, G.width = G'.width → (∀ n ∈ q.tables, G.GivesAt G' n) →
    ∀ o t, q.Runs w G node o t ↔ q.Runs w G' node o t := by
  induction q with
  | scan n => exact fun _ h o t => h n (List.mem_singleton.2 rfl) o t
  | values ts rows => exact fun _ _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro G G' hw h o t
    simp only [Rel.Runs, ihl hw fun n hn => h n (List.mem_append_left _ hn), ihr hw fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    intro G G' hw h o t
    simp only [Rel.Runs, ihs hw fun n hn => h n (List.mem_append_left _ hn), ih hw fun n hn => h n (List.mem_append_right _ hn)]
  | rowwise | table => rename_i ih; intro G G' hw h o t; simp only [Rel.Runs, ih hw h, hw]
  | recur d b st ihb ihs =>
    intro G G' hw h o t
    have hs : ∀ x o t, st.Runs w (G.bind x) node o t ↔ st.Runs w (G'.bind x) node o t := fun x => ihs hw fun n hn =>
      .bind x fun e => h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using e⟩))
    have hl : ∀ f seen new t, Den.Loop d (fun x y => st.Runs w (G.bind x) node o y) f seen new t ↔
        Den.Loop d (fun x y => st.Runs w (G'.bind x) node o y) f seen new t := fun _ _ _ _ => Den.Loop.congr fun x y => hs x o y
    simp only [Rel.Runs, ihb hw fun n hn => h n (List.mem_append_left _ hn), hl]
  | _ => rename_i ih; intro G G' hw h o t; simp only [Rel.Runs, ih hw h]

theorem Rel.runs_same {G G' : Reading} (hw : G.width = G'.width) (q : Rel) (h : ∀ n ∈ q.tables, ∀ o t, G.gives n o t ↔ G'.gives n o t) :
    ∀ o t, q.Runs w G node o t ↔ q.Runs w G' node o t :=
  q.runs_alike hw fun n hn o t => by simp only [h n hn]

/-- The working table of a run, and the same rows read without choices. -/
theorem Decls.reading_set {D : Decls} {db : Database} {ts : List SqlType} {x : Table} (n : String) :
    ((D.set workName ts).reading (db.set workName x)).GivesAt ((D.reading db).bind x) n := by
  intro o t
  by_cases e : n = workName
  · simp only [Decls.reading, Database.set, Reading.bind, ite_eq_left e, Option.some.injEq]
    exact ⟨fun ⟨u, hu, hp⟩ => ⟨x, .refl _, hu ▸ hp⟩, fun ⟨u, hu, hp⟩ => ⟨x, rfl, hu.trans hp⟩⟩
  · simp only [Decls.reading, Database.set, Reading.bind, ite_eq_right e]

theorem Reading.bind_gives {G : Reading} {x : Table} {n : String} (h : n ≠ workName) : G.GivesAt (G.bind x) n :=
  fun o t => by simp only [Reading.bind, ite_eq_right h]

/-- 意味: `S` が、`v` が問い合わせを決めている名前を、その問い合わせの成功した結果として、ほかの名前を `G` のとおりに読むこと。 -/
def Reading.Puts (w : World) (node : String) (v : String → Option Rel) (S G : Reading) : Prop :=
  ∀ n o t, (∃ u, S.gives n o u ∧ u.Perm t) ↔ ((v n).getD (.scan n)).Runs w G node o t

theorem Reading.Puts.bind {v : String → Option Rel} {S G : Reading} (hv : ∀ n p, v n = some p → workName ∉ p.tables) (h : S.Puts w node v G) (x : Table) :
    (S.bind x).Puts w node (fun n => if n = workName then none else v n) (G.bind x) := by
  intro n o t
  by_cases e : n = workName
  · subst e; simp only [↓reduceIte, Option.getD_none, Rel.Runs, Reading.bind]
  · simp only [ite_eq_right e]
    exact Iff.trans (by simp only [Reading.bind, ite_eq_right e]) ((h n o t).trans
      (Rel.runs_alike _ (G := G) (G' := G.bind x) rfl (fun m hm => Reading.bind_gives fun he => Rel.unread hv e (he ▸ hm)) o t))

/-- Reading a name is evaluating in its place what stands for it. -/
theorem Rel.runs_put (q : Rel) : ∀ {v : String → Option Rel} {S G : Reading}, S.width = G.width → (∀ n p, v n = some p → workName ∉ p.tables) →
    S.Puts w node v G → ∀ o t, (q.inline v).Runs w G node o t ↔ q.Runs w S node o t := by
  induction q with
  | scan n => exact fun _ _ h o t => (h n o t).symm
  | values ts rows => exact fun _ _ _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro v S G hw hv h o t; simp only [Rel.inline, Rel.Runs, ihl hw hv h, ihr hw hv h]
  | apply k n sub q ihs ih => intro v S G hw hv h o t; simp only [Rel.inline, Rel.Runs, ihs hw hv h, ih hw hv h]
  | rowwise | table => rename_i ih; intro v S G hw hv h o t; simp only [Rel.inline, Rel.Runs, ih hw hv h, hw]
  | recur d b st ihb ihs =>
    intro v S G hw hv h o t
    have hl : ∀ f seen new t, Den.Loop d (fun x y => (st.inline fun n => if n = workName then none else v n).Runs w (G.bind x) node o y) f seen new t ↔
        Den.Loop d (fun x y => st.Runs w (S.bind x) node o y) f seen new t :=
      fun _ _ _ _ => Den.Loop.congr fun x y => ihs (S := S.bind x) (G := G.bind x) hw (Rel.unread_step hv) (h.bind hv x) o y
    simp only [Rel.inline, Rel.Runs, ihb hw hv h, hl]
  | _ => rename_i ih; intro v S G hw hv h o t; simp only [Rel.inline, Rel.Runs, ih hw hv h]

theorem Decls.runsOver_puts {D : Decls} {vs : Views} {db : Database} : (D.runsOver w node vs db).Puts w node (fun n => vs.lookup n) (D.reading db) :=
  fun _ _ t => ⟨fun ⟨_, h, hp⟩ => h.perm _ _ _ hp, fun h => ⟨t, h, .refl _⟩⟩

/-- Reading a view is evaluating its query in its place, where no view reads the working table of a recursion. -/
theorem Rel.runs_inline {D : Decls} {vs : Views} {db : Database} (hv : ∀ n p, vs.lookup n = some p → workName ∉ p.tables) (q : Rel) : ∀ o t,
    (vs.plan q).Runs w (D.reading db) node o t ↔ q.Runs w (D.runsOver w node vs db) node o t :=
  q.runs_put (v := fun n => vs.lookup n) rfl hv Decls.runsOver_puts

/-! ## A successful run -/

theorem okOn_of_ready {o : Row} {es : List Expr} {d : Den} (h : d.ready (exprsOf w.env o.full es) = true) : OkOn w o es d.rows := by
  simp only [Den.ready, Bool.and_eq_true, List.all_eq_true, rowOk] at h
  exact fun r hr e he => h.2 r hr _ (List.mem_map_of_mem he)

theorem Each.of_zipIdx {α β : Type} {R : α → β → Prop} {f : α × Nat → β} : ∀ {l : List α} (n : Nat),
    (∀ x ∈ l.zipIdx n, R x.1 (f x)) → Each R l ((l.zipIdx n).map f)
  | [], _, _ => trivial
  | _ :: _, n, h => ⟨h _ (.head _), Each.of_zipIdx (n + 1) fun x hx => h x (.tail _ hx)⟩

theorem subVal_plain {k : SubKind} {d : Den} (h : (Den.subVal k d).ok = true) :
    d.ok = true ∧ (Den.subVal k ⟨d.rows, true, [], [], []⟩).ok = true ∧
      (Den.subVal k ⟨d.rows, true, [], [], []⟩).val = (Den.subVal k d).val := by
  cases hk : d.ok with
  | false => simp [Den.subVal, hk] at h
  | true =>
    refine ⟨rfl, ?_⟩
    unfold Den.subVal at h ⊢
    simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases k with
    | «exists» => exact ⟨rfl, rfl⟩
    | scalar =>
      simp only at h ⊢
      split at h <;> first | (simp at h; done) | simp only [and_self]

theorem oneValue_runs {r : Except Err Table} (h : (oneValue r).ok = true) : r = .ok [[(oneValue r).val]] := by
  unfold oneValue at h ⊢
  split at h <;> first | rfl | (simp at h; done)

theorem extErrs_ok {r : Except Err Table} (h : (Den.extErrs r).isEmpty = true) : r = .ok (Den.outRows r) := by
  cases r with
  | ok => rfl
  | error => simp [Den.extErrs] at h

theorem fullRow_ok {c : Cells} : ∀ {fs : List CellFn} {r : Row}, fullRow? (cellsOf fs c) = some r → ∀ g ∈ fs, (g c).ok = true
  | g :: fs, r, h, g', hg => by
    cases e : (g c).ok with
    | false => simp [cellsOf, fullRow?, EDen.cell, e] at h
    | true =>
      cases hg with
      | head => exact e
      | tail _ hg =>
        simp only [cellsOf, List.map_cons, EDen.cell, e, ↓reduceIte, fullRow?, Option.map_eq_some_iff] at h
        obtain ⟨r', h, _⟩ := h
        exact fullRow_ok h g' hg

/-- The typed input of a typed plan. -/
macro "kid " ht:ident " with " ts:ident hq:ident : tactic =>
  `(tactic| (simp only [Rel.type?] at $ht:ident; split at $ht:ident; rotate_left; (· cases $ht:ident); rename_i $ts:ident $hq:ident))

end Flowtract.GoogleSql.Core
