import Flowtract.GoogleSql.Tree.PlainEv
import Flowtract.GoogleSql.Tree.Script.Eval

/-!
# Flowtract.GoogleSql.Tree.Script.PlainCommand — a statement of a script, written with the scans the conversion has

`Stmt.plain` for the other statements: the queries and expressions of the statement are written anew, the statement stays. It permits exactly the same (`Command.plain_ev`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

/-! ## The way of writing -/

/-- 意味: MERGE の句の条件と値の式を、変換が持つ走査だけで書き直したもの。 -/
def Clause.plain (E : List Extern) (c : Clause) : Clause := ⟨c.side, c.cond.plain E, c.act.map (Exprs.plain E)⟩

/-- 意味: 行を変える文の問い合わせと式を、変換が持つ走査だけで書き直したもの。 -/
def Dml.plain (E : List Extern) : Dml → Dml
  | .insert src => .insert (src.map fun s => (s.1.plain E, Exprs.plain E s.2))
  | .update c sets => .update (c.plain E) (sets.map (·.map (Expr.plain E)))
  | .delete c => .delete (c.plain E)
  | .truncate => .truncate
  | .merge s on cs => .merge (s.plain E) (on.plain E) (cs.map (·.plain E))

/-- 意味: スクリプトの文の問い合わせと式を、変換が持つ走査だけで書き直したもの。書くテーブルも条件も変わらない。 -/
def Command.plain (E : List Extern) : Command → Command
  | .dml t d => .dml t (d.plain E)
  | .create n m p q => .create n m p (q.plain E)
  | .empty n m p cs => .empty n m p cs
  | .drop n q => .drop n q
  | .set ns q => .set ns (q.plain E)
  | .assert q => .assert (q.plain E)
  | .query b q => .query b (q.plain E)
  | .gated f c => .gated f (c.plain E)

theorem Command.plain_kept {E : List Extern} {c : Command} : (c.plain E).kept = c.kept := by cases c <;> rfl

theorem Command.plain_writes {E : List Extern} {c : Command} : (c.plain E).writes = c.writes := by
  induction c with
  | gated _ _ ih => exact ih
  | _ => rfl

/-! ## Statements whose parts permit the same -/

section
variable {M : Meaning} {x x' : Ctx}

/-- 意味: MERGE の 2 つの句の、条件と値の式が、それぞれ同じ結果を許すこと。 -/
def Clause.Same (M : Meaning) (x x' : Ctx) (c c' : Clause) : Prop :=
  c.side = c'.side ∧ Expr.Same M x x' c.cond c'.cond ∧ OptSame (Each (Expr.Same M x x')) c.act c'.act

/-- 意味: 行を変える 2 つの文の、対応する問い合わせと式が、それぞれ同じ結果を許すこと。 -/
def Dml.Same (M : Meaning) (x x' : Ctx) : Dml → Dml → Prop
  | .insert a, .insert b => Each (fun s s' : Scan × List Expr => Scan.Same M x x' s.1 s'.1 ∧ Each (Expr.Same M x x') s.2 s'.2) a b
  | .update c a, .update c' b => Expr.Same M x x' c c' ∧ Each (OptSame (Expr.Same M x x')) a b
  | .delete c, .delete c' => Expr.Same M x x' c c'
  | .truncate, .truncate => True
  | .merge s on a, .merge s' on' b => Scan.Same M x x' s s' ∧ Expr.Same M x x' on on' ∧ Each (Clause.Same M x x') a b
  | _, _ => False

theorem Dml.Same.symm {d d' : Dml} (h : Dml.Same M x x' d d') : Dml.Same M x' x d' d := by
  have es : ∀ {a b : List Expr}, Each (Expr.Same M x x') a b → Each (Expr.Same M x' x) b a := Each.symm fun _ _ h => h.symm
  cases d <;> cases d' <;> try exact h.elim
  · exact Each.symm (fun _ _ h => ⟨h.1.symm, es h.2⟩) h
  · exact ⟨h.1.symm, Each.symm (fun _ _ h => h.symm fun _ _ h => h.symm) h.2⟩
  · exact Expr.Same.symm h
  · trivial
  · exact ⟨h.1.symm, h.2.1.symm, Each.symm (fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm fun _ _ h => es h⟩) h.2.2⟩

theorem Added.Ev.same {a b : List (Scan × List Expr)} {res} (h : Each (fun s s' : Scan × List Expr => Scan.Same M x x' s.1 s'.1 ∧ Each (Expr.Same M x x') s.2 s'.2) a b)
    (hv : Added.Ev M x a res) : Added.Ev M x' b res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | scanErr h _ | err h _ _ _ => cases h
  | @cons a b l m r e ih =>
    obtain ⟨s', es'⟩ := b
    have all : Each (fun s s' : Scan × List Expr => Scan.Same M x x' s.1 s'.1 ∧ Each (Expr.Same M x x') s.2 s'.2) (a :: l) ((s', es') :: m) := ⟨r, e⟩
    cases hv with
    | cons h1 h2 h3 => exact .cons ((r.1.ev _ _).1 h1) (Each.mono (fun _ _ h => h.same r.2) h2) (ih h3)
    | scanErr hm h =>
      obtain ⟨⟨s2, es2⟩, hb, hr⟩ := Each.to_mem all _ hm
      exact .scanErr hb ((hr.1.ev _ _).1 h)
    | err hm h1 h2 h3 =>
      obtain ⟨⟨s2, es2⟩, hb, hr⟩ := Each.to_mem all _ hm
      exact .err hb ((hr.1.ev _ _).1 h1) h2 (h3.same hr.2)

theorem Chosen.Ev.same {r : Asn} {a b : List (Nat × Clause)} {res} (h : Each (fun c c' : Nat × Clause => c.1 = c'.1 ∧ Clause.Same M x x' c.2 c'.2) a b) (hv : Chosen.Ev M x r a res) :
    Chosen.Ev M x' r b res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv; exact .nil
  | @cons a b l m e _ ih =>
    obtain ⟨n', c'⟩ := b
    obtain ⟨e1, -, e2, -⟩ := e
    cases hv with
    | hit h => cases e1; exact .hit ((e2.ev ..).1 h)
    | miss h hv h2 => exact .miss ((e2.ev ..).1 h) hv (ih h2)
    | err h => exact .err ((e2.ev ..).1 h)
    | bad h hv => exact .bad ((e2.ev ..).1 h) hv

theorem numbered_same {a b : List Clause} (h : Each (Clause.Same M x x') a b) : Each (fun c c' : Nat × Clause => c.1 = c'.1 ∧ Clause.Same M x x' c.2 c'.2) (numbered a) (numbered b) := by
  have key : ∀ {a b : List Clause} (_ : Each (Clause.Same M x x') a b) (k : Nat),
      Each (fun c c' : Nat × Clause => c.1 = c'.1 ∧ Clause.Same M x x' c.2 c'.2) ((a.zipIdx k).map fun c => (c.2 + 1, c.1)) ((b.zipIdx k).map fun c => (c.2 + 1, c.1)) := by
    intro a b h
    induction h using Each.ind with
    | nil => exact fun _ => trivial
    | cons e _ ih => exact fun k => ⟨⟨rfl, e⟩, ih (k + 1)⟩
  exact key h 0

theorem clausesFor_same {a b : List Clause} (h : Each (Clause.Same M x x') a b) (side : Side) :
    Each (fun c c' : Nat × Clause => c.1 = c'.1 ∧ Clause.Same M x x' c.2 c'.2) (clausesFor side a) (clausesFor side b) := by
  unfold clausesFor
  have h := numbered_same h
  generalize numbered a = a at h
  generalize numbered b = b at h
  induction h using Each.ind with
  | nil => trivial
  | cons e _ ih =>
    simp only [List.filter_cons, e.2.1]
    split
    · exact ⟨e, ih⟩
    · exact ih

theorem written_alike {a b : List Clause} (h : Each (Clause.Same M x x') a b) (n : Nat) : OptSame (Each (Expr.Same M x x')) (written a n) (written b n) := by
  unfold written
  have h := numbered_same h
  generalize numbered a = a at h
  generalize numbered b = b at h
  induction h using Each.ind with
  | nil => trivial
  | @cons a b _ _ e _ ih =>
    obtain ⟨n1, c1⟩ := a
    obtain ⟨n2, c2⟩ := b
    obtain ⟨e1, e2⟩ := e
    cases e1
    simp only [List.lookup_cons]
    split
    · exact e2.2.2
    · exact ih

theorem Wrote.same {a b : List Clause} (h : Each (Clause.Same M x x') a b) {r n v} (hv : Wrote M x a r n v) : Wrote M x' b r n v := by
  have h := written_alike h n
  unfold Wrote at hv ⊢
  revert h hv
  cases written a n <;> cases written b n
  · exact fun h _ => h
  · exact fun _ h => h.elim
  · exact fun _ h => h.elim
  · exact fun ⟨vs, h1, h2⟩ h => ⟨vs, h1, h2.same h⟩

theorem OnEach.Ev.replaced {on on' : Expr} (h : Expr.Same M x x' on on') {a : Asn} {rs : List Asn} {res} (hv : OnEach.Ev M x .empty (some on) a rs res) : OnEach.Ev M x' .empty (some on') a rs res :=
  OnEach.Ev.alike (show OptSame (Expr.Same M x x') (some on) (some on') from h) hv

theorem Dml.Ev.same {t : Target} {d d' : Dml} {res} (ht : Scan.Same M x x' t.scan t.scan) (h : Dml.Same M x x' d d') (hv : Dml.Ev M x t d res) : Dml.Ev M x' t d' res := by
  have one : ∀ {c c' : Expr} {ts vs}, Expr.Same M x x' c c' → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs → Each (fun r v => Expr.Ev M x' .empty r c' (.ok v)) ts vs :=
    fun hc => Each.mono fun _ _ h => (hc.ev ..).1 h
  have zipped : ∀ {cols : List Col} {a b : List (Option Expr)}, Each (OptSame (Expr.Same M x x')) a b →
      Each (fun c c' : Col × Option Expr => c.1 = c'.1 ∧ OptSame (Expr.Same M x x') c.2 c'.2) (cols.zip a) (cols.zip b) := by
    intro cols a b h
    induction h using Each.ind generalizing cols with
    | nil => simp only [List.zip_nil_right]; trivial
    | cons e _ ih => cases cols with
      | nil => trivial
      | cons c cols => exact ⟨⟨rfl, e⟩, ih⟩
  have new : ∀ {a b : List (Option Expr)} {ps : List (Asn × Value)} {n}, Each (OptSame (Expr.Same M x x')) a b → Each (fun p r => Each (NewValue M x p.1 p.2) (t.cols.zip a) r) ps n →
      Each (fun p r => Each (NewValue M x' p.1 p.2) (t.cols.zip b) r) ps n := by
    refine fun h => Each.mono fun p r hr => ?_
    have h := zipped (cols := t.cols) h
    generalize t.cols.zip _ = a at h hr
    generalize t.cols.zip _ = b at h
    induction h using Each.ind generalizing r with
    | nil => cases r with | nil => trivial | cons => exact hr.elim
    | @cons a b _ _ e _ ih => cases r with
      | nil => exact hr.elim
      | cons w r =>
        refine ⟨?_, ih _ hr.2⟩
        have h1 := hr.1
        obtain ⟨k, a⟩ := a
        obtain ⟨k', b⟩ := b
        obtain ⟨rfl, e⟩ := e
        unfold NewValue at h1 ⊢
        cases a <;> cases b
        · exact h1
        · exact e.elim
        · exact e.elim
        · simp only at h1 ⊢
          split
          · rename_i hv; rw [ite_eq_left hv] at h1; exact ((Expr.Same.ev e ..).1 h1)
          · rename_i hv; rwa [ite_eq_right hv] at h1
  have pick : ∀ {a b : List (Option Expr)} {e : Expr}, Each (OptSame (Expr.Same M x x')) a b → some e ∈ (t.cols.zip a).map (·.2) → ∃ e', some e' ∈ (t.cols.zip b).map (·.2) ∧ Expr.Same M x x' e e' := by
    intro a b e h hm
    obtain ⟨c, h1, h2⟩ := List.mem_map.1 hm
    obtain ⟨c', h3, -, h4⟩ := Each.to_mem (zipped (cols := t.cols) h) _ h1
    rw [h2] at h4
    cases h5 : c'.2 with
    | none => rw [h5] at h4; exact h4.elim
    | some e' => rw [h5] at h4; exact ⟨e', List.mem_map.2 ⟨c', h3, h5⟩, h4⟩
  have src : ∀ {s s' : Scan} {ss}, Scan.Same M x x' s s' → Source M x s ss → Source M x' s' ss := fun h ⟨l, h1, h2⟩ => ⟨l, (h.ev _ _).1 h1, h.head ▸ h2⟩
  have hs : ∀ {res}, Scan.Ev M x .empty t.scan res → Scan.Ev M x' .empty t.scan res := fun h => (ht.ev _ _).1 h
  cases hv with
  | insert h1 h2 h3 h4 h5 => cases d' <;> first | exact h.elim | exact .insert (hs h1) h2 (h3.same h) h4 h5
  | insertErr h1 => cases d' <;> first | exact h.elim | exact .insertErr (h1.same h)
  | insertUnfit h1 h2 h3 => cases d' <;> first | exact h.elim | exact .insertUnfit (h1.same h) h2 h3
  | truncate => cases d' <;> first | exact h.elim | exact .truncate
  | scanErr h1 h2 => exact .scanErr (fun e => by subst e; cases d <;> first | exact h.elim | exact h1 rfl) (hs h2)
  | delete h1 h2 h3 h4 => cases d' <;> first | exact h.elim | exact .delete (hs h1) (one h h2) h3 h4
  | deleteCond h1 h2 h3 => cases d' <;> first | exact h.elim | exact .deleteCond (hs h1) h2 ((Expr.Same.ev h ..).1 h3)
  | deleteBad h1 h2 h3 h4 => cases d' <;> first | exact h.elim | exact .deleteBad (hs h1) (one h h2) h3 h4
  | update h1 h2 h3 h4 h5 => cases d' <;> first | exact h.elim | exact .update (hs h1) (one h.1 h2) (new h.2 h3) h4 h5
  | updateCond h1 h2 h3 => cases d' <;> first | exact h.elim | exact .updateCond (hs h1) h2 ((h.1.ev ..).1 h3)
  | updateErr h1 h2 h3 h4 h5 =>
    cases d' <;> try exact h.elim
    obtain ⟨e', h6, h7⟩ := pick h.2 h4
    exact .updateErr (hs h1) (one h.1 h2) h3 h6 ((h7.ev ..).1 h5)
  | updateEarly h1 h2 h3 h4 h5 h6 =>
    cases d' <;> try exact h.elim
    obtain ⟨e', h7, h8⟩ := pick h.2 h4
    obtain ⟨p, h9, h10⟩ := (h8.apart ..).1 ⟨_, h5, h6⟩
    exact .updateEarly (hs h1) (one h.1 h2) h3 h7 h9 h10
  | updateBad h1 h2 h3 h4 => cases d' <;> first | exact h.elim | exact .updateBad (hs h1) (one h.1 h2) h3 h4
  | updateUnfit h1 h2 h3 h4 h5 => cases d' <;> first | exact h.elim | exact .updateUnfit (hs h1) (one h.1 h2) (new h.2 h3) h4 h5
  | mergeMany h1 h2 => cases d' <;> first | exact h.elim | exact .mergeMany (hs h1) h2
  | mergeSource h0 h1 => cases d' <;> first | exact h.elim | exact .mergeSource (hs h0) ((h.1.ev _ _).1 h1)
  | mergeOn h1 h2 h3 h4 => cases d' <;> first | exact h.elim | exact .mergeOn (hs h1) (src h.1 h2) h3 (h4.replaced h.2.1)
  | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    cases d' <;> try exact h.elim
    refine .merge (hs h1) h2 (src h.1 h3) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h4) (h.1.head ▸ h5) (Each.mono (fun _ _ h' => h'.same (clausesFor_same h.2.2 _)) h6)
      (Each.mono (fun _ _ h' => h'.same h.2.2) h7) (fun hc => h8 ?_) h9 h10 h11
    obtain ⟨i, ⟨p, h12, h13, h14⟩, h15⟩ := hc
    refine ⟨i, ⟨p, h12, h13, ?_⟩, h15⟩
    have := written_alike h.2.2 p.2
    revert this h14
    cases written _ p.2 <;> cases written _ p.2 <;> first | exact fun h _ => h | exact fun _ h => h.elim | exact fun _ _ => rfl
  | mergeCond h1 h2 h3 h4 h5 =>
    cases d' <;> try exact h.elim
    exact .mergeCond (hs h1) (src h.1 h2) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h3) (h.1.head ▸ h4) (h5.same (clausesFor_same h.2.2 _))
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
    cases d' <;> try exact h.elim
    obtain ⟨c', h8, h9⟩ := Each.to_mem h.2.2 _ h5
    obtain ⟨p, h10, h11⟩ := (h9.2.1.apart ..).1 ⟨_, h6, h7⟩
    exact .mergeCondEarly (hs h1) (src h.1 h2) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h3) (h.1.head ▸ h4) h8 h10 h11
  | @mergeErr s on cs ts ss hits js ns j n es e h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases d' <;> try exact h.elim
    have h9 := written_alike h.2.2 n
    rw [h7] at h9
    cases h10 : written _ n with
    | none => rw [h10] at h9; exact h9.elim
    | some es' =>
      rw [h10] at h9
      exact .mergeErr (hs h1) (src h.1 h2) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h3) (h.1.head ▸ h4) (Each.mono (fun _ _ h' => h'.same (clausesFor_same h.2.2 _)) h5) h6 h10 (h8.same h9)
  | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases d' <;> try exact h.elim
    obtain ⟨c', h11, h12⟩ := Each.to_mem h.2.2 _ h7
    have h13 := h12.2.2
    unfold Clause.values at h8
    cases ha : Clause.act _ with
    | none => rw [ha] at h8; cases h8
    | some es =>
      rw [ha] at h8 h13
      cases hb : c'.act with
      | none => rw [hb] at h13; exact h13.elim
      | some es' =>
        rw [hb] at h13
        obtain ⟨a', h14, h15⟩ := Each.to_mem h13 _ h8
        obtain ⟨p, h16, h17⟩ := (h15.apart ..).1 ⟨_, h9, h10⟩
        exact .mergeEarly (hs h1) (src h.1 h2) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h3) (h.1.head ▸ h4) (Each.mono (fun _ _ h' => h'.same (clausesFor_same h.2.2 _)) h5) h6 h11
          (by unfold Clause.values; rw [hb]; exact h14) h16 h17
  | mergeUnfit h1 h2 h3 h4 h5 h6 h7 =>
    cases d' <;> try exact h.elim
    exact .mergeUnfit (hs h1) (src h.1 h2) (Each.mono (fun _ _ h' => h'.replaced h.2.1) h3) (h.1.head ▸ h4) (Each.mono (fun _ _ h' => h'.same (clausesFor_same h.2.2 _)) h5)
      (Each.mono (fun _ _ h' => h'.same h.2.2) h6) h7

end

/-! ## The same outcomes -/

variable {D : Decls} {w : World} {node : String}

theorem Dml.plain_same : ∀ (d : Dml) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' → Dml.Same (meaning D w node) x x' d (d.plain D.externs)
  | .insert src, _, _, h => by
    show Each _ src (src.map _)
    induction src with
    | nil => trivial
    | cons s src ih => exact ⟨⟨Scan.plain_same _ h, Exprs.plain_same _ h⟩, ih⟩
  | .update c sets, _, _, h => by
    refine ⟨Expr.plain_same c h, ?_⟩
    show Each _ sets (sets.map _)
    induction sets with
    | nil => trivial
    | cons s sets ih => exact ⟨by cases s with | none => trivial | some a => exact Expr.plain_same a h, ih⟩
  | .delete c, _, _, h => Expr.plain_same c h
  | .truncate, _, _, _ => trivial
  | .merge s on cs, _, _, h => by
    refine ⟨Scan.plain_same s h, Expr.plain_same on h, ?_⟩
    show Each _ cs (cs.map _)
    induction cs with
    | nil => trivial
    | cons c cs ih =>
      obtain ⟨side, cond, act⟩ := c
      refine ⟨⟨rfl, Expr.plain_same _ h, ?_⟩, ih⟩
      cases act with
      | none => trivial
      | some es => exact Exprs.plain_same es h

theorem Dml.plain_ev {T : Tables} {t : Target} {d : Dml} {res} :
    Dml.Ev (meaning D w node) (.mk T []) t d res ↔ Dml.Ev (meaning D w node) (.mk T []) t (d.plain D.externs) res := by
  have hx : Ctx.Same (meaning D w node) (.mk T []) (.mk T []) := ⟨rfl, fun _ => trivial⟩
  have ht : Scan.Same (meaning D w node) (.mk T []) (.mk T []) t.scan t.scan := ⟨rfl, fun _ _ => .rfl⟩
  exact ⟨fun h => h.same ht (d.plain_same hx), fun h => h.same ht (d.plain_same hx).symm⟩

theorem Command.plain_ev {T : Tables} : ∀ {c : Command} {res}, Command.Ev (meaning D w node) T c res ↔ Command.Ev (meaning D w node) T (c.plain D.externs) res := by
  have put : ∀ {ts} {E F : Except Err (List (List Value)) → Prop} {r}, (∀ res, E res ↔ F res) → (Put ts E r ↔ Put ts F r) := fun h => exists_congr fun _ => and_congr_left fun _ => h _
  have hq : ∀ {q : Stmt} {r}, Put q.types (Stmt.Ev (meaning D w node) T q) r ↔ Put q.types (Stmt.Ev (meaning D w node) T (q.plain D.externs)) r := put fun _ => Stmt.plain_ev
  intro c
  induction c with
  | dml t d =>
    intro res
    have h : ∀ {r}, Dml.Put (meaning D w node) (.mk T []) t d r ↔ Dml.Put (meaning D w node) (.mk T []) t (d.plain D.externs) r := put fun _ => Dml.plain_ev
    constructor <;> intro h1 <;> cases h1 with
    | dml h1 => first | exact .dml (h.1 h1) | exact .dml (h.2 h1)
    | dmlErr h1 => first | exact .dmlErr (h.1 h1) | exact .dmlErr (h.2 h1)
  | create n m p q =>
    intro res
    constructor <;> intro h1 <;> cases h1 with
    | create h1 => first | exact .create (hq.1 h1) | exact .create (hq.2 h1)
    | createErr h1 => first | exact .createErr (hq.1 h1) | exact .createErr (hq.2 h1)
  | set ns q =>
    intro res
    constructor <;> intro h1 <;> cases h1 with
    | set h1 => first | exact .set (hq.1 h1) | exact .set (hq.2 h1)
    | setErr h1 => first | exact .setErr (hq.1 h1) | exact .setErr (hq.2 h1)
  | query b q =>
    intro res
    constructor <;> intro h1 <;> cases h1 with
    | query h1 => first | exact .query (hq.1 h1) | exact .query (hq.2 h1)
    | queryErr h1 => first | exact .queryErr (hq.1 h1) | exact .queryErr (hq.2 h1)
  | assert q =>
    intro res
    constructor <;> intro h1 <;> cases h1 with
    | assert h1 => first | exact .assert (Stmt.plain_ev.1 h1) | exact .assert (Stmt.plain_ev.2 h1)
    | assertFails h1 h2 => first | exact .assertFails (Stmt.plain_ev.1 h1) h2 | exact .assertFails (Stmt.plain_ev.2 h1) h2
    | assertErr h1 => first | exact .assertErr (Stmt.plain_ev.1 h1) | exact .assertErr (Stmt.plain_ev.2 h1)
  | empty | drop => exact .rfl
  | gated f c ih =>
    intro res
    constructor <;> intro h1 <;> cases h1 with
    | taken h1 h2 h3 => first | exact .taken h1 h2 (ih.1 h3) | exact .taken h1 h2 (ih.2 h3)
    | shut h1 h2 h3 h4 => first | exact .shut h1 h2 (Command.plain_kept.trans h3) h4 | exact .shut h1 h2 (Command.plain_kept.symm.trans h3) h4
    | flagErr h1 => exact .flagErr h1

end Flowtract.GoogleSql.Tree
