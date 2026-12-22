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
def Rel.Runs : Rel → Row → Table → Prop
  | .scan n, o, t => ∃ u, G.gives n o u ∧ u.Perm t
  | .values _ rows, _, t => rows.Perm t
  | .filter p q, o, t => ∃ u, q.Runs o u ∧ OkOn w o [p] u ∧ (u.filter fun r => (p.eval w.env o.full r.full).val.isTrue).Perm t
  | .project es q, o, t => ∃ u, q.Runs o u ∧ OkOn w o es u ∧ (u.map (rowOf (exprsOf w.env o.full es))).Perm t
  | .join k wl wr on l r, o, t => ∃ a b, l.Runs o a ∧ r.Runs o b ∧
      (∀ x ∈ a, ∀ y ∈ b, (on.eval w.env o.full (Row.full (x ++ y))).ok = true) ∧
      (joinRows k wl wr (on.eval w.env o.full) a b).Perm t
  | .agg keys aggs q, o, t => ∃ u, q.Runs o u ∧ OkOn w o (keys ++ aggs.flatMap (·.args)) u ∧ ∃ out : List Row,
      Each (fun (g : Row × List Row) (r : Row) => ∃ vs, r = g.1 ++ vs ∧
        Each (fun (a : AggCall) v => a.fn.Runs w node (g.2.map (rowOf (exprsOf w.env o.full a.args))) v) aggs vs)
        (Den.keptGroups (exprsOf w.env o.full keys) u) out ∧ out.Perm t
  | .window part order f args q, o, t => ∃ u, q.Runs o u ∧ OkOn w o (part ++ order.map (·.1) ++ args) u ∧ ∃ out : List (List Row),
      Each (fun (g : Row × List Row) (rs : List Row) => ∃ (p : List Row) (vs : List Value), p.Perm g.2 ∧
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧
        f.Runs w node (p.map (rowOf (exprsOf w.env o.full args))) vs ∧ rs = List.zipWith (fun r v => r ++ [v]) p vs)
        (Den.groups (rowOf (exprsOf w.env o.full part)) u) out ∧ out.flatten.Perm t
  | .unnest e outer q, o, t => ∃ u, q.Runs o u ∧ OkOn w o [e] u ∧ (u.flatMap (Den.unnestRow (e.eval w.env o.full) outer)).Perm t
  | .union l r, o, t => ∃ a b, l.Runs o a ∧ r.Runs o b ∧ (a ++ b).Perm t
  | .distinct q, o, t => ∃ u, q.Runs o u ∧ u.eraseDups.Perm t
  | .limit order n q, o, t => ∃ u, q.Runs o u ∧ OkOn w o (order.map (·.1)) u ∧ ∃ p : Table, p.Perm u ∧
      p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
        (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧ (p.take n).Perm t
  | .apply k _ sub q, o, t => ∃ u, q.Runs o u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ s, sub.Runs r s ∧ (Den.subVal k ⟨s, true, [], [], []⟩).ok = true ∧
        r' = r ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]) u out ∧ out.Perm t
  | .call f consts args q, o, t => ∃ u, q.Runs o u ∧ OkOn w o args u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ v, w.Answers node f consts [rowOf (exprsOf w.env o.full args) r] (.ok [[v]]) ∧
        r' = r ++ [v]) u out ∧ out.Perm t
  | .rowwise f consts is _ q, o, t => ∃ u, q.Runs o u ∧ ∃ out : List (List Row),
      Each (fun r rs => ∃ a, w.Answers node f consts [Den.argRow is r] (.ok a) ∧ (∀ v ∈ a, v.length = G.width f) ∧ rs = a.map (r ++ ·)) u out ∧ out.flatten.Perm t
  | .table f consts q, o, t => ∃ u, q.Runs o u ∧ ∃ a, w.Answers node f consts u (.ok a) ∧ (∀ v ∈ a, v.length = G.width f) ∧ a.Perm t

/-- The order of the rows says nothing. -/
theorem Rel.Runs.perm {q : Rel} {o : Row} {t t' : Table} (h : q.Runs w G node o t) (hp : t.Perm t') : q.Runs w G node o t' := by
  cases q <;> simp only [Rel.Runs] at h ⊢
  case scan | distinct => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2.trans hp⟩
  case values => exact h.trans hp
  case filter | project | unnest => obtain ⟨u, h1, h2, h3⟩ := h; exact ⟨u, h1, h2, h3.trans hp⟩
  case join => obtain ⟨a, b, h1, h2, h3, h4⟩ := h; exact ⟨a, b, h1, h2, h3, h4.trans hp⟩
  case union => obtain ⟨a, b, h1, h2, h3⟩ := h; exact ⟨a, b, h1, h2, h3.trans hp⟩
  case apply | rowwise => obtain ⟨u, h1, x, h2, h3⟩ := h; exact ⟨u, h1, x, h2, h3.trans hp⟩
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

/-- Reading a view is evaluating its query in its place. -/
theorem Rel.runs_inline {D : Decls} {vs : Views} {db : Database} (q : Rel) : ∀ o t,
    (vs.plan q).Runs w (D.reading db) node o t ↔ q.Runs w (D.runsOver w node vs db) node o t := by
  unfold Views.plan
  induction q with
  | scan n => exact fun o t => ⟨fun h => ⟨t, h, .refl _⟩, fun ⟨_, h, hp⟩ => h.perm _ _ _ hp⟩
  | values ts rows => exact fun _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr => exact fun o t => by simp only [Rel.inline, Rel.Runs, ihl, ihr]
  | apply k n sub q ihs ih => exact fun o t => by simp only [Rel.inline, Rel.Runs, ihs, ih]
  | rowwise | table => rename_i ih; exact fun o t => by simp only [Rel.inline, Rel.Runs, ih, Decls.reading_width, Decls.runsOver_width]
  | _ => rename_i ih; exact fun o t => by simp only [Rel.inline, Rel.Runs, ih]

/-- What a plan gives depends on what the names it reads give. -/
theorem Rel.runs_same {G G' : Reading} (hw : G.width = G'.width) (q : Rel) : (∀ n ∈ q.tables, ∀ o t, G.gives n o t ↔ G'.gives n o t) →
    ∀ o t, q.Runs w G node o t ↔ q.Runs w G' node o t := by
  induction q with
  | scan n => exact fun h o t => by simp only [Rel.Runs, h n (List.mem_singleton.2 rfl)]
  | values ts rows => exact fun _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    exact fun h o t => by simp only [Rel.Runs, ihl fun n hn => h n (List.mem_append_left _ hn), ihr fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    exact fun h o t => by simp only [Rel.Runs, ihs fun n hn => h n (List.mem_append_left _ hn), ih fun n hn => h n (List.mem_append_right _ hn)]
  | rowwise | table => rename_i ih; exact fun h o t => by simp only [Rel.Runs, ih h, hw]
  | _ => rename_i ih; exact fun h o t => by simp only [Rel.Runs, ih h]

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
