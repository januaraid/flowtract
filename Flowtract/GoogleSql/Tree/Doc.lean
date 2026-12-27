import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Tree.Clean
import Flowtract.GoogleSql.Tree.Vary

/-!
# Flowtract.GoogleSql.Tree.Doc — the tables a written plan may give, without choices and places

`Rel.den` computes one run from the choices of the engine and the answers of the world at every
place. The meaning of a tree has neither. `Rel.Doc` stands between the two: which tables a plan may
give, as a relation, where an external call gives any answer some call of the same node gets.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 2 つの並びが同じ長さで、同じ位置の要素どうしに `R` が成り立つこと。 -/
def Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: l' => R a b ∧ Each R l l'
  | _, _ => False

theorem Each.of_map {α β γ : Type} {R : α → β → Prop} (f : γ → α) (g : γ → β) : ∀ {l : List γ}, (∀ x ∈ l, R (f x) (g x)) →
    Each R (l.map f) (l.map g)
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, Each.of_map f g fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem Each.length {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (Each.length h.2)

theorem Each.get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → ∀ {i : Nat} {a : α},
    l[i]? = some a → ∃ b, l'[i]? = some b ∧ R a b
  | _ :: _, b :: _, h, 0, a, e => by cases e; exact ⟨b, rfl, h.1⟩
  | _ :: _, _ :: _, h, i + 1, a, e => by simpa using Each.get h.2 (i := i) (by simpa using e)

/-- Rows in another order have their partners in another order. -/
theorem Each.perm {α β : Type} {R : α → β → Prop} {l m : List α} (h : l.Perm m) : ∀ {l' : List β}, Each R l l' →
    ∃ m', l'.Perm m' ∧ Each R m m' := by
  induction h with
  | nil => intro l' h; exact ⟨l', .refl _, h⟩
  | cons x _ ih =>
    intro l' h
    match l', h with
    | b :: l', h => obtain ⟨m', h1, h2⟩ := ih h.2; exact ⟨b :: m', h1.cons b, h.1, h2⟩
  | swap x y l =>
    intro l' h
    match l', h with
    | a :: b :: l', h => exact ⟨b :: a :: l', .swap b a l', h.2.1, h.1, h.2.2⟩
  | trans _ _ ih ih' =>
    intro l' h
    obtain ⟨m', h1, h2⟩ := ih h
    obtain ⟨n', h3, h4⟩ := ih' h2
    exact ⟨n', h1.trans h3, h4⟩

/-- 意味: 名前から読む表。`gives n o t` は、外側の行 `o` の下で名前 `n` を読むと `t` が返りうること、`clean n o` は、読んでも
エラーに出会わないこと。保存された表は 1 つの内容を持つ。ビューは、読むたびに問い合わせとして評価される。 -/
structure Source where
  gives : String → Row → Table → Prop
  clean : String → Row → Prop
  total : ∀ {n o}, clean n o → ∃ t, gives n o t

instance : Coe Database Source := ⟨fun db => ⟨fun n _ t => db n = some t, fun n _ => ∃ t, db n = some t, id⟩⟩

/-- 意味: 再帰の 1 回の繰り返しが読む表。作業テーブルの名前は、直前の回の新しい行 `x` を、任意の順で返す。ほかの名前は `db` のまま。 -/
def Source.bind (db : Source) (x : Table) : Source where
  gives n o t := if n = workName then x.Perm t else db.gives n o t
  clean n o := if n = workName then True else db.clean n o
  total {n o} h := by
    by_cases e : n = workName
    · exact ⟨x, by simp only [ite_eq_left e]; exact .refl _⟩
    · simp only [ite_eq_right e] at h ⊢; exact db.total h

variable (w : World) (db : Source) (node : String)

/-- 意味: このノードの中のどこかの呼び出しが、この引数に対してする答え。 -/
def World.Answers (f : Callee) (consts : Row) (rows : List Row) (r : Except Err Table) : Prop :=
  ∃ s : Site, s.node = node ∧ w.ext s f ⟨consts, rows⟩ = r

/-- 意味: 集約関数が、グループの引数の行 `rows` に対して返しうる値。 -/
def AggFn.Gives (rows : List Row) (v : Value) (f : AggFn) : Prop :=
  ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ (f.run w s sh rows).val = v

/-- 意味: 窓関数が、並べた区画の引数の行に対して返しうる値の並び。1 つの区画の値は、同じ 1 回の呼び出しから得る。 -/
def WinFn.Gives (rows : List Row) (vs : List Value) (f : WinFn) : Prop :=
  ∃ (s : Site) (sh : Shuffle Row), s.node = node ∧ vs = (List.range rows.length).map fun i => (f.run w s sh rows i).val

/-- The rows of a join of two tables. -/
def joinRows (k : JoinKind) (wl wr : Nat) (on : CellFn) (l r : Table) : Table :=
  (l.flatMap fun a => Den.leftRows k.outerLeft wr a (Den.matched on a r)) ++
    if k.outerRight then (r.filter fun b => l.all fun a => !(on (Row.full (a ++ b))).val.isTrue).map (nulls wl ++ ·) else []

/-- **The tables a plan may give**, for the row `o` of the query outside. The order of the rows
says nothing.

意味: 書かれたとおりの実行計画が返しうるテーブル。外部呼び出しは、同じノードのどこかの呼び出しと同じ答えをする。行の順序は
意味を持たない。 -/
def Rel.Doc (w : World) (db : Source) (node : String) : Rel → Row → Table → Prop
  | .scan n, o, t => ∃ u, db.gives n o u ∧ u.Perm t
  | .values _ rows, _, t => rows.Perm t
  | .filter p q, o, t => ∃ u, q.Doc w db node o u ∧ (u.filter fun r => (p.eval w.env o.full r.full).val.isTrue).Perm t
  | .project es q, o, t => ∃ u, q.Doc w db node o u ∧ (u.map (rowOf (exprsOf w.env o.full es))).Perm t
  | .join k wl wr on l r, o, t => ∃ a b, l.Doc w db node o a ∧ r.Doc w db node o b ∧ (joinRows k wl wr (on.eval w.env o.full) a b).Perm t
  | .agg keys aggs q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ out : List Row,
      Each (fun (g : Row × List Row) (r : Row) => ∃ vs, r = g.1 ++ vs ∧
        Each (fun (a : AggCall) v => a.fn.Gives w node (g.2.map (rowOf (exprsOf w.env o.full a.args))) v) aggs vs)
        (Den.keptGroups (exprsOf w.env o.full keys) u) out ∧ out.Perm t
  | .window part order f args q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ out : List (List Row),
      Each (fun (g : Row × List Row) (rs : List Row) => ∃ (p : List Row) (vs : List Value), p.Perm g.2 ∧
        p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
          (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧
        f.Gives w node (p.map (rowOf (exprsOf w.env o.full args))) vs ∧ rs = List.zipWith (fun r v => r ++ [v]) p vs)
        (Den.groups (rowOf (exprsOf w.env o.full part)) u) out ∧ out.flatten.Perm t
  | .unnest e outer q, o, t => ∃ u, q.Doc w db node o u ∧ (u.flatMap (Den.unnestRow (e.eval w.env o.full) outer)).Perm t
  | .union l r, o, t => ∃ a b, l.Doc w db node o a ∧ r.Doc w db node o b ∧ (a ++ b).Perm t
  | .distinct q, o, t => ∃ u, q.Doc w db node o u ∧ u.eraseDups.Perm t
  | .limit order n q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ p : Table, p.Perm u ∧
      p.Pairwise (fun a b => keysLe (order.map (·.2)) (rowOf (exprsOf w.env o.full (order.map (·.1))) a)
        (rowOf (exprsOf w.env o.full (order.map (·.1))) b) = true) ∧ (n.cut p).Perm t
  | .apply k _ sub q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ s, sub.Doc w db node r s ∧ r' = r ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]) u out ∧ out.Perm t
  | .call f consts args q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ out : List Row,
      Each (fun r r' => ∃ v, w.Answers node f consts [rowOf (exprsOf w.env o.full args) r] (.ok [[v]]) ∧
        r' = r ++ [v]) u out ∧ out.Perm t
  | .rowwise f consts is _ q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ out : List (List Row),
      Each (fun r rs => ∃ a, w.Answers node f consts [Den.argRow is r] (.ok a) ∧ rs = a.map (r ++ ·)) u out ∧ out.flatten.Perm t
  | .table f consts q, o, t => ∃ u, q.Doc w db node o u ∧ ∃ a, w.Answers node f consts u (.ok a) ∧ a.Perm t
  | .recur d b st, o, t => ∃ u, b.Doc w db node o u ∧ ∃ v, Den.Loop d (fun x y => st.Doc w (db.bind x) node o y) iterationLimit
      (Den.fresh d [] u) (Den.fresh d [] u) v ∧ v.Perm t

/-- The order of the rows says nothing. -/
theorem Rel.Doc.perm {q : Rel} {o : Row} {t t' : Table} (h : q.Doc w db node o t)
    (hp : t.Perm t') : q.Doc w db node o t' := by
  cases q <;> simp only [Rel.Doc] at h ⊢
  case scan => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2.trans hp⟩
  case values => exact h.trans hp
  case filter | project | unnest | distinct => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2.trans hp⟩
  case join | union => obtain ⟨a, b, h1, h2, h3⟩ := h; exact ⟨a, b, h1, h2, h3.trans hp⟩
  case agg | window | apply | call | rowwise | table | recur => obtain ⟨u, h1, x, h2, h3⟩ := h; exact ⟨u, h1, x, h2, h3.trans hp⟩
  case limit => obtain ⟨u, h1, p, h2, h3, h4⟩ := h; exact ⟨u, h1, p, h2, h3, h4.trans hp⟩

/-! ## What a plan reads -/

/-- 意味: 名前 `n` が、行の順序を除いて、同じ表を返すこと。 -/
def Source.GivesAt (db db' : Source) (n : String) : Prop :=
  ∀ o t, (∃ u, db.gives n o u ∧ u.Perm t) ↔ ∃ u, db'.gives n o u ∧ u.Perm t

theorem Source.GivesAt.bind {db db' : Source} {n : String} (x : Table) (h : n ≠ workName → db.GivesAt db' n) :
    (db.bind x).GivesAt (db'.bind x) n := by
  by_cases e : n = workName
  · intro o t; simp only [Source.bind, ite_eq_left e]
  · intro o t; simpa only [Source.bind, ite_eq_right e] using h e o t

/-- **What a plan may give depends on the tables that are read only**, and not on the order of their rows. -/
theorem Rel.doc_alike {w : World} {node : String} (q : Rel) : ∀ {db db' : Source}, (∀ n ∈ q.tables, db.GivesAt db' n) →
    ∀ o t, q.Doc w db node o t ↔ q.Doc w db' node o t := by
  induction q with
  | scan n => exact fun h o t => h n (List.mem_singleton.2 rfl) o t
  | values ts rows => exact fun _ _ _ => .rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro db db' h o t
    simp only [Rel.Doc, ihl fun n hn => h n (List.mem_append_left _ hn), ihr fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    intro db db' h o t
    simp only [Rel.Doc, ihs fun n hn => h n (List.mem_append_left _ hn), ih fun n hn => h n (List.mem_append_right _ hn)]
  | recur d b st ihb ihs =>
    intro db db' h o t
    have hs : ∀ x o t, st.Doc w (db.bind x) node o t ↔ st.Doc w (db'.bind x) node o t := fun x => ihs fun n hn =>
      .bind x fun hw => h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using hw⟩))
    have hl : ∀ f seen new t, Den.Loop d (fun x y => st.Doc w (db.bind x) node o y) f seen new t ↔
        Den.Loop d (fun x y => st.Doc w (db'.bind x) node o y) f seen new t := fun _ _ _ _ => Den.Loop.congr fun x y => hs x o y
    simp only [Rel.Doc, ihb fun n hn => h n (List.mem_append_left _ hn), hl]
  | _ => rename_i ih; intro db db' h o t; simp only [Rel.Doc, ih h]

/-- The working table with the rows `y`, read by a run, and with the same rows in another order, read without choices. -/
theorem Source.set_gives {db : Database} {x y : Table} (h : y.Perm x) (n : String) :
    Source.GivesAt (db.set workName y : Database) ((db : Source).bind x) n := by
  intro o t
  by_cases e : n = workName
  · simp only [Database.set, Source.bind, ite_eq_left e, Option.some.injEq]
    exact ⟨fun ⟨u, hu, hp⟩ => ⟨x, .refl _, h.symm.trans (hu ▸ hp)⟩, fun ⟨u, hu, hp⟩ => ⟨y, rfl, h.trans (hu.trans hp)⟩⟩
  · simp only [Database.set, Source.bind, ite_eq_right e]

end Flowtract.GoogleSql.Core
