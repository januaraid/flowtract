import Flowtract.GoogleSql.Tree.Script.Rename
import Flowtract.GoogleSql.Tree.Script.Eval

/-!
# Flowtract.GoogleSql.Tree.Script.Moved — a statement over tables with other names

A statement that changes rows has the same outcomes when every table it reads has another name with the same content
(`Dml.ev_rename`). The same for a query (`Stmt.ev_rename`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning} {p q : String → Bool} {σ τ : String → String}

/-! ## Queries -/

/-- 意味: 問い合わせ文が読むテーブルの名前を、`σ` で置き換えたもの。 -/
def Stmt.rename (σ : Swap) (s : Stmt) : Stmt := { s with scan := s.scan.rename σ }

/-- 意味: 名前 `n`（`p` を満たすもの）の、`T` での内容と、名前 `σ n` の、`T'` での内容が、同じであること。再帰の作業テーブルの名前は、
変わらない。 -/
structure SameTables (p : String → Bool) (σ : String → String) (T T' : Tables) : Prop where
  tables : ∀ n, p n = true → ∀ r, T n r ↔ T' (σ n) r
  work : p Core.workName = true
  stays : σ Core.workName = Core.workName

theorem SameTables.forth {T T' : Tables} (h : SameTables p σ T T') (hb : ∀ n, p n = true → τ (σ n) = n) : Ctx.Renamed M p σ (.mk T []) (.mk T' []) := by
  have hw : ∀ n, p n = true → σ n = Core.workName → n = Core.workName := fun n hn e =>
    (hb n hn).symm.trans ((congrArg τ (e.trans h.stays.symm)).trans (hb _ h.work))
  have ht : ∀ b n r, p n = true → T.working b n r → T'.working b (σ n) r := by
    intro b n r hp hr
    cases b with
    | none => exact (h.tables n hp r).1 hr
    | some rows =>
      by_cases hn : n = Core.workName
      · subst hn; simpa only [Tables.working, h.stays, ite_true] using hr
      · simp only [Tables.working, ite_eq_right hn] at hr
        simp only [Tables.working, ite_eq_right fun e => hn (hw n hp e)]
        exact (h.tables n hp r).1 hr
  refine .mk (fun _ => .mk T' []) (fun r hr => h.stays ▸ (h.tables _ h.work r).1 hr) (fun b _ n _ _ hp _ _ _ _ hr => ?_)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => .none)
    (fun _ _ _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h)
  cases hr with
  | table h1 h2 h3 => exact .table (ht b n _ hp h1) h2 h3
  | tableErr h1 => exact .tableErr (ht b n _ hp h1)
  | input hm _ => cases hm

/-- The names a renamed query reads. -/
def image (p : String → Bool) (σ τ : String → String) (m : String) : Bool := p (τ m) && decide (σ (τ m) = m)

theorem image_of (hb : ∀ n, p n = true → τ (σ n) = n) (n : String) (h : p n = true) : image p σ τ (σ n) = true := by simp [image, hb n h, h]

theorem SameTables.back {T T' : Tables} (h : SameTables p σ T T') (hb : ∀ n, p n = true → τ (σ n) = n) :
    Ctx.Renamed M (image p σ τ) τ (.mk T' []) (.mk T []) := by
  have hm : ∀ {m}, image p σ τ m = true → p (τ m) = true ∧ σ (τ m) = m := fun hm => by simpa [image] using hm
  refine SameTables.forth (τ := σ) ⟨fun m h1 r => ?_, h.stays ▸ image_of hb _ h.work, ?_⟩ fun m h1 => (hm h1).2
  · rw [h.tables _ (hm h1).1 r, (hm h1).2]
  · have := hb _ h.work
    rwa [h.stays] at this

section
variable {T T' : Tables} (hT : SameTables p σ T T') (hb : ∀ n, p n = true → τ (σ n) = n)
include hT hb

theorem Expr.ev_rename {o r : Asn} {e : Expr} (h : e.only p = true) {res} : Expr.Ev M (.mk T []) o r e res ↔ Expr.Ev M (.mk T' []) o r (e.rename σ) res :=
  ⟨fun h1 => h1.rename (hT.forth hb) h, fun h1 => by
    simpa only [Expr.rename_back hb e h] using h1.rename (hT.back hb) (Expr.rename_only (image_of hb) e h)⟩

theorem Exprs.ev_rename {o r : Asn} {e : List Expr} (h : Expr.onlys p e = true) {res} :
    Exprs.Ev M (.mk T []) o r e res ↔ Exprs.Ev M (.mk T' []) o r (Expr.renames σ e) res :=
  ⟨fun h1 => h1.rename (hT.forth hb) h, fun h1 => by
    simpa only [Expr.renames_back hb e h] using h1.rename (hT.back hb) (Expr.renames_only (image_of hb) e h)⟩

theorem Scan.ev_rename {o : Asn} {s : Scan} (h : s.only p = true) {res} : Scan.Ev M (.mk T []) o s res ↔ Scan.Ev M (.mk T' []) o (s.rename σ) res :=
  ⟨fun h1 => h1.rename (hT.forth hb) h, fun h1 => by
    simpa only [Scan.rename_back hb s h] using h1.rename (hT.back hb) (Scan.rename_only (image_of hb) s h)⟩

/-- 題名: 読むテーブルの名前を付け替えても、内容が同じなら、問い合わせに許される結果は変わらない

意味: 名前の対応 `σ` は、読む名前の上で元に戻せること（`hb`）。

変数:
* `T` — 元の名前でのテーブルの内容
* `T'` — 新しい名前でのテーブルの内容
* `σ` — 新しい名前
* `τ` — 元の名前
* `p` — 読んでよい名前 -/
theorem Stmt.ev_rename {s : Stmt} (h : s.scan.only p = true) {res} : Stmt.Ev M T s res ↔ Stmt.Ev M T' (s.rename σ) res := by
  constructor <;> intro h1 <;> cases h1 with
  | rows h1 h2 h3 => first | exact .rows ((Scan.ev_rename hT hb h).1 h1) h2 h3 | exact .rows ((Scan.ev_rename hT hb h).2 h1) h2 h3
  | err h1 => first | exact .err ((Scan.ev_rename hT hb h).1 h1) | exact .err ((Scan.ev_rename hT hb h).2 h1)

end

/-! ### Only the tables that are read matter -/

section
variable {T T' : Tables} (hT : SameTables p id T T')
include hT

theorem Expr.ev_same {o r : Asn} {e : Expr} (h : e.only p = true) {res} : Expr.Ev M (.mk T []) o r e res ↔ Expr.Ev M (.mk T' []) o r e res := by
  simpa only [Expr.rename_id] using Expr.ev_rename (τ := id) hT (fun _ _ => rfl) h

theorem Exprs.ev_same {o r : Asn} {e : List Expr} (h : Expr.onlys p e = true) {res} : Exprs.Ev M (.mk T []) o r e res ↔ Exprs.Ev M (.mk T' []) o r e res := by
  simpa only [Expr.renames_id] using Exprs.ev_rename (τ := id) hT (fun _ _ => rfl) h

theorem Scan.ev_same {o : Asn} {s : Scan} (h : s.only p = true) {res} : Scan.Ev M (.mk T []) o s res ↔ Scan.Ev M (.mk T' []) o s res := by
  simpa only [Scan.rename_id] using Scan.ev_rename (τ := id) hT (fun _ _ => rfl) h

end

/-! ## Statements that change rows -/

/-- 意味: 句の式が読むテーブルの名前を、`σ` で置き換えたもの。 -/
def Clause.rename (σ : Swap) (c : Clause) : Clause := ⟨c.side, c.cond.rename σ, c.act.map (Expr.renames σ)⟩

/-- 意味: テーブルの名前を、`σ` で置き換えたもの。 -/
def Target.rename (σ : String → String) (t : Target) : Target := { t with name := σ t.name }

/-- 意味: 文の式と走査が読むテーブルの名前を、`σ` で置き換えたもの。 -/
def Dml.rename (σ : Swap) : Dml → Dml
  | .insert src => .insert (src.map fun s => (s.1.rename σ, Expr.renames σ s.2))
  | .update c sets => .update (c.rename σ) (sets.map (·.map (Expr.rename σ)))
  | .delete c => .delete (c.rename σ)
  | .truncate => .truncate
  | .merge s on cs => .merge (s.rename σ) (on.rename σ) (cs.map (·.rename σ))

/-- 意味: 文の式と走査が読むテーブルの名前が、どれも `p` を満たすこと。 -/
def Dml.only (p : String → Bool) : Dml → Bool
  | .insert src => src.all fun s => s.1.only p && Expr.onlys p s.2
  | .update c sets => c.only p && sets.all fun e => (e.map (Expr.only p)).getD true
  | .delete c => c.only p
  | .truncate => true
  | .merge s on cs => s.only p && on.only p && cs.all fun c => c.cond.only p && Expr.onlys p c.values

theorem Clause.values_rename {σ : Swap} (c : Clause) : (c.rename σ).values = c.values.map (Expr.rename σ) := by
  cases h : c.act <;> simp [Clause.values, Clause.rename, h, Expr.renames_eq]

theorem numbered_rename {σ : Swap} (cs : List Clause) : numbered (cs.map (·.rename σ)) = (numbered cs).map fun c => (c.1, c.2.rename σ) := by
  simp [numbered, List.zipIdx_map, Function.comp_def]

theorem clausesFor_rename {σ : Swap} (side : Side) (cs : List Clause) :
    clausesFor side (cs.map (·.rename σ)) = (clausesFor side cs).map fun c => (c.1, c.2.rename σ) := by
  simp only [clausesFor, numbered_rename, List.filter_map]; rfl

theorem lookup_map {α β : Type} {f : α → β} {n : Nat} : ∀ {l : List (Nat × α)}, (l.map fun c => (c.1, f c.2)).lookup n = (l.lookup n).map f
  | [] => rfl
  | (m, a) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    cases n == m
    · exact lookup_map
    · rfl

theorem written_rename {σ : Swap} (cs : List Clause) (n : Nat) : written (cs.map (·.rename σ)) n = (written cs n).map (Expr.renames σ) := by
  simp only [written, numbered_rename, lookup_map (f := Clause.rename σ)]
  cases (numbered cs).lookup n <;> rfl

theorem mem_numbered {cs : List Clause} {c : Nat × Clause} (h : c ∈ numbered cs) : c.2 ∈ cs := by
  obtain ⟨d, h1, rfl⟩ := List.mem_map.1 h
  exact List.fst_mem_of_mem_zipIdx h1

theorem written_mem {cs : List Clause} {n : Nat} {es : List Expr} (h : written cs n = some es) : ∃ c ∈ cs, c.values = es := by
  obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, m, h3, _⟩ := List.lookup_eq_some_iff.1 h1
  exact ⟨c, mem_numbered (c := (n, c)) (h3 ▸ by simp), by simp [Clause.values, h2]⟩

section
variable {σ : Swap} {x y : Ctx} (hc : Ctx.Renamed M p σ x y)
include hc

theorem Source.rename {s : Scan} {ss} (h : Source M x s ss) (hn : s.only p = true) : Source M y (s.rename σ) ss := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, h1.rename hc hn, by rw [head_rename]; exact h2⟩

theorem Added.Ev.rename : ∀ {src : List (Scan × List Expr)} {res}, Added.Ev M x src res → (src.all fun s => s.1.only p && Expr.onlys p s.2) = true →
    Added.Ev M y (src.map fun s => (s.1.rename σ, Expr.renames σ s.2)) res := by
  intro src res h
  induction h with
  | nil => exact fun _ => .nil
  | cons h1 h2 _ ih =>
    intro hn
    simp only [List.all_cons, Bool.and_eq_true] at hn
    exact .cons (h1.rename hc hn.1.1) (each_imp (fun r _ v _ h => h.rename hc hn.1.2) h2) (ih hn.2)
  | scanErr hm h1 =>
    intro hn
    have h2 := List.all_eq_true.1 hn _ hm
    simp only [Bool.and_eq_true] at h2
    exact .scanErr (List.mem_map_of_mem hm) (h1.rename hc h2.1)
  | err hm h1 h2 h3 =>
    intro hn
    have h4 := List.all_eq_true.1 hn _ hm
    simp only [Bool.and_eq_true] at h4
    exact .err (List.mem_map_of_mem hm) (h1.rename hc h4.1) h2 (h3.rename hc h4.2)

theorem Chosen.Ev.rename {r : Asn} : ∀ {cs : List (Nat × Clause)} {res}, Chosen.Ev M x r cs res → (∀ c ∈ cs, c.2.cond.only p = true) →
    Chosen.Ev M y r (cs.map fun c => (c.1, c.2.rename σ)) res := by
  intro cs res h
  induction h with
  | nil => exact fun _ => .nil
  | hit h1 => exact fun hn => .hit (h1.rename hc (hn _ List.mem_cons_self))
  | miss h1 hv _ ih => exact fun hn => .miss (h1.rename hc (hn _ List.mem_cons_self)) hv (ih fun c hm => hn c (by simp [hm]))
  | err h1 => exact fun hn => .err (h1.rename hc (hn _ List.mem_cons_self))
  | bad h1 hv => exact fun hn => .bad (h1.rename hc (hn _ List.mem_cons_self)) hv

theorem Wrote.rename {cs : List Clause} (hn : ∀ c ∈ cs, Expr.onlys p c.values = true) {r n v} (h : Wrote M x cs r n v) :
    Wrote M y (cs.map (·.rename σ)) r n v := by
  unfold Wrote at h ⊢
  rw [written_rename]
  cases hw : written cs n with
  | none => rw [hw] at h; exact h
  | some es =>
    rw [hw] at h
    obtain ⟨c, h1, rfl⟩ := written_mem hw
    obtain ⟨vs, h2, h3⟩ := h
    exact ⟨vs, h2, h3.rename hc (hn c h1)⟩

/-- 意味: 文の式と走査を置き換えても、元の結果がそれぞれに許され、対象の行も、名前 `m` で同じように読めるなら、文に許される結果は、そのまま許される。 -/
theorem Dml.Ev.swap {t : Target} {d : Dml} {res} (h : Dml.Ev M x t d res) {m : String}
    (hs : ∀ {res}, Scan.Ev M x .empty t.scan res → Scan.Ev M y .empty ({ t with name := m } : Target).scan res) (hn : d.only p = true) :
    Dml.Ev M y { t with name := m } (d.rename σ) res := by
  have hsets : ∀ {sets : List (Option Expr)}, (t.cols.zip (sets.map (·.map (Expr.rename σ)))) = (t.cols.zip sets).map fun c => (c.1, c.2.map (Expr.rename σ)) := by
    intro sets; rw [List.zip_map_right]; rfl
  have hsub : ∀ {sets : List (Option Expr)} {a : Expr}, some a ∈ (t.cols.zip sets).map (·.2) →
      some (a.rename σ) ∈ (t.cols.zip (sets.map (·.map (Expr.rename σ)))).map (·.2) := by
    intro sets a h
    obtain ⟨c, h1, h2⟩ := List.mem_map.1 h
    rw [hsets, List.map_map]
    exact List.mem_map.2 ⟨c, h1, by simp [h2]⟩
  have hin : ∀ {sets : List (Option Expr)} {a : Expr}, (sets.all fun e => (e.map (Expr.only p)).getD true) = true → some a ∈ (t.cols.zip sets).map (·.2) →
      a.only p = true := by
    intro sets a h h1
    obtain ⟨c, h2, h3⟩ := List.mem_map.1 h1
    exact List.all_eq_true.1 h (some a) (h3 ▸ (List.of_mem_zip h2).2)
  have hnew : ∀ {sets : List (Option Expr)} {ps : List (Asn × Value)} {new}, (sets.all fun e => (e.map (Expr.only p)).getD true) = true →
      Each (fun p r => Each (NewValue M x p.1 p.2) (t.cols.zip sets) r) ps new →
      Each (fun p r => Each (NewValue M y p.1 p.2) (t.cols.zip (sets.map (·.map (Expr.rename σ)))) r) ps new := by
    intro sets ps new h h1
    refine each_imp (fun q _ r _ h2 => ?_) h1
    rw [hsets, each_map_left]
    refine each_imp (fun c hcm w _ h3 => ?_) h2
    unfold NewValue at h3 ⊢
    cases he : c.2 with
    | none => simpa [he] using h3
    | some e =>
      simp only [he, Option.map_some] at h3 ⊢
      split
      · rename_i hv
        rw [ite_eq_left hv] at h3
        exact h3.rename hc (hin h (he ▸ List.mem_map_of_mem hcm))
      · rename_i hv
        rwa [ite_eq_right hv] at h3
  cases h with
  | insert h1 h2 h3 h4 h5 => exact .insert (hs h1) h2 (h3.rename hc hn) h4 h5
  | insertErr h1 => exact .insertErr (h1.rename hc hn)
  | insertUnfit h1 h2 h3 => exact .insertUnfit (h1.rename hc hn) h2 h3
  | truncate => exact .truncate
  | scanErr h1 h2 => exact .scanErr (by cases d <;> simp_all [Dml.rename]) (hs h2)
  | delete h1 h2 h3 h4 => exact .delete (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn) h2) h3 h4
  | deleteCond h1 h2 h3 => exact .deleteCond (hs h1) h2 (h3.rename hc hn)
  | deleteBad h1 h2 h3 h4 => exact .deleteBad (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn) h2) h3 h4
  | update h1 h2 h3 h4 h5 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .update (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn.1) h2) (hnew hn.2 h3) h4 h5
  | updateCond h1 h2 h3 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .updateCond (hs h1) h2 (h3.rename hc hn.1)
  | updateErr h1 h2 h3 h4 h5 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .updateErr (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn.1) h2) h3 (hsub h4) (h5.rename hc (hin hn.2 h4))
  | updateEarly h1 h2 h3 h4 h5 h6 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .updateEarly (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn.1) h2) h3 (hsub h4) h5.rename (h6.rename hc (h5.only (hin hn.2 h4)))
  | updateBad h1 h2 h3 h4 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .updateBad (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn.1) h2) h3 h4
  | updateUnfit h1 h2 h3 h4 h5 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .updateUnfit (hs h1) (each_imp (fun _ _ _ _ h => h.rename hc hn.1) h2) (hnew hn.2 h3) h4 h5
  | mergeMany h1 h2 => exact .mergeMany (hs h1) h2
  | mergeSource h0 h1 => simp only [Dml.only, Bool.and_eq_true] at hn; exact .mergeSource (hs h0) (h1.rename hc hn.1.1)
  | mergeOn h1 h2 h3 h4 =>
    simp only [Dml.only, Bool.and_eq_true] at hn
    exact .mergeOn (hs h1) (h2.rename hc hn.1.1) h3 (h4.rename hc (by simpa using hn.1.2))
  | @merge s on cs ts ss hits js ns ws old rows h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    refine .merge (hs h1) h2 (h3.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h4) (by rw [head_rename]; exact h5)
      (each_imp (fun j _ n _ h => ?_) h6) (each_imp (fun _ _ _ _ h => h.rename hc fun c hm => (hn.2 c hm).2) h7)
      (by unfold Clash at h8 ⊢; simpa only [written_rename, Option.isSome_map] using h8) h9 h10 h11
    rw [clausesFor_rename]; exact h.rename hc fun c hm => (hn.2 _ (mem_numbered (List.mem_filter.1 hm).1)).1
  | mergeCond h1 h2 h3 h4 h5 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    refine .mergeCond (hs h1) (h2.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h3) (by rw [head_rename]; exact h4) ?_
    rw [clausesFor_rename]; exact h5.rename hc fun c hm => (hn.2 _ (mem_numbered (List.mem_filter.1 hm).1)).1
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    exact .mergeCondEarly (hs h1) (h2.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h3) (by rw [head_rename]; exact h4)
      (List.mem_map_of_mem h5) h6.rename (h7.rename hc (h6.only (hn.2 _ h5).1))
  | @mergeErr s on cs ts ss hits js ns j n es e h1 h2 h3 h4 h5 h6 h7 h8 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    obtain ⟨c, h9, h10⟩ := written_mem h7
    refine .mergeErr (hs h1) (h2.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h3) (by rw [head_rename]; exact h4)
      (each_imp (fun j _ n _ h => ?_) h5) h6 (by rw [written_rename, h7]; rfl) (h8.rename hc (h10 ▸ (hn.2 c h9).2))
    rw [clausesFor_rename]; exact h.rename hc fun c hm => (hn.2 _ (mem_numbered (List.mem_filter.1 hm).1)).1
  | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    refine .mergeEarly (hs h1) (h2.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h3) (by rw [head_rename]; exact h4)
      (each_imp (fun j _ n _ h => ?_) h5) h6 (List.mem_map_of_mem h7) (by rw [Clause.values_rename]; exact List.mem_map_of_mem h8) h9.rename
      (h10.rename hc (h9.only (Expr.onlys_iff.1 (hn.2 _ h7).2 _ h8)))
    rw [clausesFor_rename]; exact h.rename hc fun c hm => (hn.2 _ (mem_numbered (List.mem_filter.1 hm).1)).1
  | mergeUnfit h1 h2 h3 h4 h5 h6 h7 =>
    simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
    refine .mergeUnfit (hs h1) (h2.rename hc hn.1.1) (each_imp (fun _ _ _ _ h => h.rename hc (by simpa using hn.1.2)) h3) (by rw [head_rename]; exact h4)
      (each_imp (fun j _ n _ h => ?_) h5) (each_imp (fun _ _ _ _ h => h.rename hc fun c hm => (hn.2 c hm).2) h6) h7
    rw [clausesFor_rename]; exact h.rename hc fun c hm => (hn.2 _ (mem_numbered (List.mem_filter.1 hm).1)).1

end

theorem Dml.Ev.rename {x y : Ctx} (hc : Ctx.Renamed M p σ x y) {t : Target} {d : Dml} {res} (h : Dml.Ev M x t d res) (ht : p t.name = true)
    (hn : d.only p = true) : Dml.Ev M y (t.rename σ) (d.rename σ) res :=
  h.swap hc (fun h => h.rename hc (by simpa only [Target.scan, Scan.only] using ht)) hn

theorem Dml.rename_back (hb : ∀ n, p n = true → τ (σ n) = n) {d : Dml} (hn : d.only p = true) : (d.rename σ).rename τ = d := by
  have hl : ∀ {es : List Expr}, Expr.onlys p es = true → Expr.renames τ (Expr.renames σ es) = es := fun h => Expr.renames_back hb _ h
  cases d with
  | insert src =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, List.map_map, Dml.insert.injEq]
    exact (List.map_congr_left fun s hs => by simp [Scan.rename_back hb _ (hn s hs).1, hl (hn s hs).2]).trans (List.map_id _)
  | update c sets =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, List.map_map, Dml.update.injEq, Expr.rename_back hb _ hn.1, true_and]
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    cases s with
    | none => rfl
    | some e => simp [Expr.rename_back hb e (by simpa using hn.2 _ hs)]
  | delete c => simp only [Dml.rename, Expr.rename_back hb _ hn]
  | truncate => rfl
  | merge s on cs =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, List.map_map, Dml.merge.injEq, Scan.rename_back hb _ hn.1.1, Expr.rename_back hb _ hn.1.2, true_and]
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
    obtain ⟨side, cond, act⟩ := c
    have h1 := hn.2 _ hc
    cases act with
    | none => simp [Clause.rename, Expr.rename_back hb _ h1.1]
    | some es => simp [Clause.rename, Expr.rename_back hb _ h1.1, hl (es := es) (by simpa [Clause.values] using h1.2)]

theorem Dml.rename_only (hq : ∀ n, p n = true → q (σ n) = true) {d : Dml} (hn : d.only p = true) : (d.rename σ).only q = true := by
  cases d with
  | insert src =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true]
    exact fun s hs => ⟨Scan.rename_only hq _ (hn s hs).1, Expr.renames_only hq _ (hn s hs).2⟩
  | update c sets =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true]
    refine ⟨Expr.rename_only hq _ hn.1, fun s hs => ?_⟩
    cases s with
    | none => rfl
    | some e => simpa using Expr.rename_only hq e (by simpa using hn.2 _ hs)
  | delete c => exact Expr.rename_only hq _ hn
  | truncate => rfl
  | merge s on cs =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hn
    simp only [Dml.rename, Dml.only, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true]
    refine ⟨⟨Scan.rename_only hq _ hn.1.1, Expr.rename_only hq _ hn.1.2⟩, fun c hc => ⟨Expr.rename_only hq _ (hn.2 c hc).1, ?_⟩⟩
    rw [Clause.values_rename, ← Expr.renames_eq]
    exact Expr.renames_only hq _ (hn.2 c hc).2

/-- 題名: 読むテーブルの名前を付け替えても、内容が同じなら、行を変える文に許される結果は変わらない

変数:
* `T` — 元の名前でのテーブルの内容
* `T'` — 新しい名前でのテーブルの内容
* `σ` — 新しい名前
* `τ` — 元の名前
* `p` — 読んでよい名前
* `t` — 文が変えるテーブル
* `d` — 文 -/
theorem Dml.ev_rename {T T' : Tables} (hT : SameTables p σ T T') (hb : ∀ n, p n = true → τ (σ n) = n) {t : Target} {d : Dml} (ht : p t.name = true)
    (hn : d.only p = true) {res} : Dml.Ev M (.mk T []) t d res ↔ Dml.Ev M (.mk T' []) (t.rename σ) (d.rename σ) res := by
  refine ⟨fun h => h.rename (hT.forth hb) ht hn, fun h => ?_⟩
  have h1 := h.rename (hT.back hb) (image_of hb _ ht) (Dml.rename_only (image_of hb) hn)
  rw [Dml.rename_back hb hn] at h1
  have : (t.rename σ).rename τ = t := by simp only [Target.rename, hb _ ht]
  rwa [this] at h1

/-- 意味: 文が読むテーブルの内容が同じなら、文に許される結果も同じである。 -/
theorem Dml.ev_same {T T' : Tables} (hT : SameTables p id T T') {t : Target} {d : Dml} (ht : p t.name = true)
    (hn : d.only p = true) {res} : Dml.Ev M (.mk T []) t d res ↔ Dml.Ev M (.mk T' []) t d res := by
  have h := Dml.ev_rename (M := M) (τ := id) hT (fun _ _ => rfl) ht hn (res := res)
  have h1 : d.rename (id : String → String) = d := by
    have hc : ∀ c : Clause, c.rename (id : String → String) = c := fun c => by cases c with | mk a b d => cases d <;> simp [Clause.rename, Expr.rename_id, Expr.renames_id]
    have he : ∀ e : Option Expr, e.map (Expr.rename (id : String → String)) = e := fun e => by cases e <;> simp [Expr.rename_id]
    cases d <;> simp [Dml.rename, Scan.rename_id, Expr.rename_id, Expr.renames_id, hc, he]
  rwa [h1] at h

end Flowtract.GoogleSql.Tree
