import Flowtract.GoogleSql.Tree.Sim
import Flowtract.GoogleSql.Tree.Script.Settled

/-!
# Flowtract.GoogleSql.Tree.Handed — which rows a statement hands to a table function

A statement that only puts whole tables together, places constants beside their columns, converts columns to another type and calls one table function with the result can be read without evaluating anything:
`Stmt.handed?` says which cell of which table every value of the argument is. `handed_rows`: in every run the function gets exactly those rows, each as often as it is in its
table, and the statement returns exactly the rows the function answers.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning}

/-- 意味: 表関数に渡る値 1 つの出どころ。
* `at` — もとのテーブルの行の、位置 `i` の列の値
* `val` — 決まった値
* `cast` — 出どころ `c` の、型 `a` の値を、型 `t` に変換した値。`SAFE_CAST` ではなく、暗黙の変換か `CAST` である -/
inductive Fed where
  | at (i : Nat)
  | val (v : Value)
  | cast (a t : Ty) (c : Fed)
  deriving DecidableEq

/-- 意味: もとのテーブルの行 `r` について、`v` が、出どころ `c` の値であること。変換の意味は、意味 `M` の CAST のものである。 -/
def Fed.Of (M : Meaning) (r : Stored) : Fed → Value → Prop
  | .at i, v => r i = some v
  | .val w, v => v = w
  | .cast a t c, v => ∃ u, c.Of M r u ∧ M.cast a t false u (.ok v)

/-- 意味: テーブル `table` の行ごとに 1 行を作る部分。`cells` は、列の番号ごとの、値の出どころ。 -/
structure PartOf where
  table : String
  cells : List (ColId × Fed)

/-- 意味: 式が、定数か、行の列そのものか、それらを変換しただけのものであるときの、値の出どころ。 -/
def Expr.fed? (cs : List (ColId × Fed)) : Expr → Option Fed
  | .lit _ l _ _ => l.value?.map .val
  | .col c false => cs.lookup c.id
  | .cast t a false => (a.fed? cs).map (.cast a.type t)
  | _ => none

/-- 意味: 列を足して選ぶだけの走査が、部分 `p` から作るもの。 -/
def PartOf.project (ids : List ColId) (cs : List (Col × Expr)) (p : PartOf) : Option PartOf :=
  (cs.mapM fun c : Col × Expr => c.2.fed? p.cells).bind fun new =>
    (ids.mapM fun i => (((cs.map (·.1.id)).zip new).lookup i).or (p.cells.lookup i)).map fun l => ⟨p.table, ids.zip l⟩

/-- 意味: 部分 `p` の列 `cols` を、番号 `ids` の列として渡すもの。 -/
def PartOf.pass (ids cols : List ColId) (p : PartOf) : Option PartOf :=
  (cols.mapM (p.cells.lookup ·)).map fun l => ⟨p.table, ids.zip l⟩

/-- 意味: `LIMIT 0` で、OFFSET が無いこと。 -/
def limitZero : Option Expr → Option Expr → Bool
  | some (.lit _ (.int 0) _ _), none => true
  | _, _ => false

theorem limitZero_ev {c d : Option Expr} {n : Option Nat} (h : limitZero c d = true) (h1 : CountOf c n) : n = some 0 := by
  unfold limitZero at h
  split at h
  · exact h1.2
  · cases h

mutual
/-- 意味: 走査が、テーブルの行をそのまま集めて、列を選び、定数の列を足すだけのものであるときの、その部分の並び。`LIMIT 0` の走査には、部分が無い。 -/
def Scan.parts? : Scan → Option (List PartOf)
  | .table h n _ is => some [⟨n, h.ids.zip ((h.at is).map .at)⟩]
  | .project h cs i => (Scan.parts? i).bind fun ps => ps.mapM fun p : PartOf => p.project h.ids cs
  | .setOp h k is => if k = "UNION_ALL" then Inputs.parts? h.ids is else none
  | .limit _ _ c d => if limitZero c d then some [] else none
  | _ => none

def Inputs.parts? (ids : List ColId) : List (Scan × List Col) → Option (List PartOf)
  | [] => some []
  | (s, cs) :: rest => (Scan.parts? s).bind fun ps => (ps.mapM fun p : PartOf => p.pass ids ((kept cs).map (·.id))).bind fun qs => (Inputs.parts? ids rest).map (qs ++ ·)
end

/-- 意味: 走査から見て、行 `a` が、もとのテーブルの行 `r` から、`cells` のとおりにできていること。 -/
def FedBy (M : Meaning) (cells : List (ColId × Fed)) (r : Stored) (a : Asn) : Prop := ∀ i c, cells.lookup i = some c → ∃ v, a i = some v ∧ c.Of M r v

/-- 意味: 行の並び `l` が、部分ごとに、そのテーブルのすべての行から 1 行ずつできたものを、つなげたものであること。 -/
inductive FromParts (M : Meaning) (T : Tables) : List PartOf → List Asn → Prop
  | nil : FromParts M T [] []
  | cons {p ps t as l} : T p.table (.ok t) → Each (FedBy M p.cells) t as → FromParts M T ps l → FromParts M T (p :: ps) (as ++ l)

theorem FromParts.append {T : Tables} : ∀ {ps qs : List PartOf} {l m : List Asn}, FromParts M T ps l → FromParts M T qs m → FromParts M T (ps ++ qs) (l ++ m)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2 h3, h => by
    rw [List.cons_append, List.append_assoc]
    exact .cons h1 h2 (h3.append h)

theorem fed_append {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {m : List β}, Each R (a ++ b) m → ∃ x y, m = x ++ y ∧ Each R a x ∧ Each R b y
  | [], _, m, h => ⟨[], m, rfl, trivial, h⟩
  | _ :: a, _, [], h => h.elim
  | _ :: a, _, y :: m, ⟨h1, h2⟩ => by
    obtain ⟨x, z, rfl, h3, h4⟩ := fed_append h2
    exact ⟨y :: x, z, rfl, ⟨h1, h3⟩, h4⟩

theorem fed_trans {α β γ : Type} {P : α → β → Prop} {Q : β → γ → Prop} {R : α → γ → Prop} (h : ∀ a b c, P a b → Q b c → R a c) :
    ∀ {l : List α} {m : List β} {n : List γ}, Each P l m → Each Q m n → Each R l n
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨h _ _ _ h1 h3, fed_trans h h2 h4⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => h.elim

theorem fed_mono {α β : Type} {P Q : α → β → Prop} (h : ∀ {a b}, P a b → Q a b) : ∀ {l : List α} {m : List β}, Each P l m → Each Q l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h h1, fed_mono h h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fed_both {α β : Type} {P : α → Prop} {Q : α → β → Prop} : ∀ {l : List α} {m : List β}, (∀ a ∈ l, P a) → Each Q l m → Each (fun a b => P a ∧ Q a b) l m
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ⟨h1, h2⟩ => ⟨⟨h _ List.mem_cons_self, h1⟩, fed_both (fun a ha => h a (List.mem_cons_of_mem _ ha)) h2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

/-- A step that makes a row of every row. -/
theorem FromParts.step {T : Tables} {R : Asn → Asn → Prop} {f : PartOf → Option PartOf} (hf : ∀ p q, f p = some q → q.table = p.table ∧ ∀ r a b, FedBy M p.cells r a → R a b → FedBy M q.cells r b) :
    ∀ {ps qs : List PartOf} {l m : List Asn}, FromParts M T ps l → ps.mapM f = some qs → Each R l m → FromParts M T qs m
  | [], qs, _, m, .nil, h, hr => by
    cases h
    cases m with
    | nil => exact .nil
    | cons => exact hr.elim
  | p :: ps, qs, _, m, .cons h1 h2 h3, h, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, h4, qs', h5, rfl⟩ := h
    obtain ⟨x, y, rfl, h6, h7⟩ := fed_append hr
    obtain ⟨h8, h9⟩ := hf p q h4
    exact .cons (h8 ▸ h1) (fed_trans (fun a b c => h9 a b c) h2 h6) (h3.step hf h5 h7)

theorem fed_of_paired : ∀ (ids : List ColId) (vs : List Value) (i : ColId), Asn.of ids vs i = (ids.zip vs).lookup i
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, v :: vs, i => by
    simp only [Asn.of, List.zip_cons_cons, List.lookup_cons]
    by_cases h : i = c
    · simp [h]
    · have e : (i == c) = false := by simpa using h
      rw [ite_eq_right h, e, fed_of_paired cs vs i]

theorem fed_found {α : Type} {i : ColId} {a : α} : ∀ {l : List (ColId × α)}, l.lookup i = some a → (i, a) ∈ l
  | [], h => by cases h
  | (d, x) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fed_found h)

/-- A place of `ids` that has a cell has the value of the cell. -/
theorem fed_cells {r : Stored} : ∀ {ids : List ColId} {l : List Fed} {vs : List Value}, Each (fun c v => c.Of M r v) l vs → ∀ {i c}, (ids.zip l).lookup i = some c →
    ∃ v, (ids.zip vs).lookup i = some v ∧ c.Of M r v
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], h, _, _, _ => h.elim
  | d :: ids, x :: l, v :: vs, ⟨h1, h2⟩, i, c, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
    by_cases e : i = d
    · simp only [e, beq_self_eq_true, Option.some.injEq] at h ⊢
      exact ⟨v, rfl, h ▸ h1⟩
    · have e' : (i == d) = false := by simpa using e
      rw [e'] at h ⊢
      exact fed_cells h2 h

theorem fed_missing {α β : Type} {R : α → β → Prop} : ∀ {ids : List ColId} {l : List α} {m : List β}, Each R l m → ∀ {i}, (ids.zip l).lookup i = none → (ids.zip m).lookup i = none
  | [], _, _, _, _, _ => by simp
  | _ :: _, _, [], _, _, _ => by simp
  | _ :: _, [], _ :: _, h, _, _ => h.elim
  | d :: ids, x :: l, v :: vs, ⟨h1, h2⟩, i, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
    by_cases e : i = d
    · simp [e] at h
    · have e' : (i == d) = false := by simpa using e
      rw [e'] at h ⊢
      exact fed_missing h2 h

/-- The place of a value among chosen ones. -/
theorem fed_chosen {α : Type} {f : ColId → Option α} : ∀ {ids : List ColId} {l : List α}, ids.mapM f = some l → ∀ {i a}, (ids.zip l).lookup i = some a → f i = some a ∧ i ∈ ids
  | [], _, _, _, _, h => by simp at h
  | d :: ids, l, h, i, a, h1 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h2, l', h3, rfl⟩ := h
    simp only [List.zip_cons_cons, List.lookup_cons] at h1
    by_cases e : i = d
    · simp only [e, beq_self_eq_true, Option.some.injEq] at h1
      exact ⟨by rw [e, h2, h1], e ▸ List.mem_cons_self⟩
    · have e' : (i == d) = false := by simpa using e
      rw [e'] at h1
      exact (fed_chosen h3 h1).imp id (List.mem_cons_of_mem _)

theorem Expr.fed_ev {x : Ctx} {o a : Asn} {r : Stored} {cs : List (ColId × Fed)} (ha : FedBy M cs r a) : ∀ {e : Expr} {c : Fed} {v : Value},
    e.fed? cs = some c → Expr.Ev M x o a e (.ok v) → c.Of M r v
  | .lit .., c, v, h, h1 => by
    unfold Expr.fed? at h
    obtain ⟨w, h6, rfl⟩ := Option.map_eq_some_iff.1 h
    cases h1 with
    | lit h7 => exact Option.some.inj (h7.symm.trans h6)
  | .col d k, c, v, h, h1 => by
    cases k with
    | true => unfold Expr.fed? at h; cases h
    | false =>
      unfold Expr.fed? at h
      cases h1 with
      | col h7 =>
        obtain ⟨w, h8, h9⟩ := ha _ _ h
        cases h7.symm.trans h8
        exact h9
  | .cast t e k, c, v, h, h1 => by
    cases k with
    | true => unfold Expr.fed? at h; cases h
    | false =>
      unfold Expr.fed? at h
      obtain ⟨d, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      cases h1 with
      | cast h3 h4 => exact ⟨_, Expr.fed_ev ha h2 h3, h4⟩
  | .call .., _, _, h, _ | .makeStruct .., _, _, h, _ | .getField .., _, _, h, _ | .subquery .., _, _, h, _ | .withExpr .., _, _, h, _ => by unfold Expr.fed? at h; cases h

theorem Exprs.fed {x : Ctx} {o a : Asn} {r : Stored} {cs : List (ColId × Fed)} (ha : FedBy M cs r a) : ∀ {es : List Expr} {l : List Fed} {vs : List Value},
    es.mapM (·.fed? cs) = some l → Exprs.Ev M x o a es (.ok vs) → Each (fun c v => c.Of M r v) l vs
  | [], l, vs, h, h1 => by cases h; cases h1; trivial
  | e :: es, l, vs, h, h1 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, h2, l', h3, rfl⟩ := h
    cases h1 with
    | cons h4 h5 => exact ⟨Expr.fed_ev ha h2 h4, Exprs.fed ha h3 h5⟩

theorem Computed.each {x : Ctx} {o : Asn} {cs : List (Col × Expr)} : ∀ {l k : List Asn}, Computed.Ev M x o cs l (.ok k) →
    Each (fun a b => ∃ vs, Exprs.Ev M x o a (cs.map (·.2)) (.ok vs) ∧ b = a.with (.of (cs.map (·.1.id)) vs)) l k
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by cases h with | cons h1 h2 => exact ⟨⟨_, h1, rfl⟩, Computed.each h2⟩

theorem fed_snd {α β γ : Type} {f : β → Option γ} : ∀ (l : List (α × β)), (l.map (·.2)).mapM f = l.mapM fun c => f c.2
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, fed_snd l]

theorem project_shows {x : Ctx} {o : Asn} {ids : List ColId} {cs : List (Col × Expr)} (p q : PartOf) (h : p.project ids cs = some q) : q.table = p.table ∧ ∀ r a b, FedBy M p.cells r a →
    (∃ b', (∃ vs, Exprs.Ev M x o a (cs.map (·.2)) (.ok vs) ∧ b' = a.with (.of (cs.map (·.1.id)) vs)) ∧ b = Asn.only ids b') → FedBy M q.cells r b := by
  unfold PartOf.project at h
  obtain ⟨new, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, ?_⟩
  rintro r a _ ha ⟨_, ⟨vs, h3, rfl⟩, rfl⟩ i c hi
  obtain ⟨h4, hm⟩ := fed_chosen h2 hi
  have h5 := Exprs.fed ha (by rw [fed_snd]; exact h1) h3
  simp only [Asn.only, ite_eq_left hm, Asn.with, fed_of_paired]
  cases e : ((cs.map (·.1.id)).zip new).lookup i with
  | some c' =>
    rw [e] at h4
    cases h4
    obtain ⟨v, h6, h7⟩ := fed_cells h5 e
    exact ⟨v, by rw [h6]; rfl, h7⟩
  | none =>
    rw [e, Option.none_or] at h4
    rw [fed_missing h5 e, Option.none_or]
    exact ha i c h4

theorem fed_same {a : Option Value} {P : Value → Prop} {v : Value} (h : ∃ w, a = some w ∧ P w) (h1 : a = some v) : P v :=
  let ⟨_, h2, h3⟩ := h; Option.some.inj (h2.symm.trans h1) ▸ h3

theorem pass_shows {ids cols : List ColId} (p q : PartOf) (h : p.pass ids cols = some q) : q.table = p.table ∧ ∀ r a b, FedBy M p.cells r a →
    (∃ vs, a.vals cols = some vs ∧ b = Asn.of ids vs) → FedBy M q.cells r b := by
  unfold PartOf.pass at h
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, ?_⟩
  rintro r a _ ha ⟨vs, h2, rfl⟩ i c hi
  rw [fed_of_paired]
  exact fed_cells (fed_trans (P := fun c i => p.cells.lookup i = some c) (Q := fun i v => a i = some v) (fun c i v h3 h4 => fed_same (ha _ _ h3) h4)
    (Each.flip (mapM_some.1 h1)) (mapM_some.1 h2)) hi

/-- What a scan delivers of rows that were made part by part. -/
theorem delivered_each {h : Head} {k l L : List Asn} (hd : Delivered h k l) (hk : k.Perm L) : l.Perm (L.map (Asn.only h.ids)) := by
  unfold Delivered at hd
  split at hd
  · rw [hd]; exact hk.map _
  · exact hd.trans (hk.map _)

theorem fed_map {α β : Type} (f : α → β) : ∀ l : List α, Each (fun a b => b = f a) l (l.map f)
  | [] => trivial
  | _ :: l => ⟨rfl, fed_map f l⟩

mutual
theorem Scan.parts_ev {x : Ctx} {o : Asn} : ∀ {s : Scan} {ps : List PartOf} {l : List Asn}, s.parts? = some ps → Scan.Ev M x o s (.ok l) → ∃ L, l.Perm L ∧ FromParts M x.tables ps L
  | .table h n _ is, ps, l, hp, hl => by
    cases hp
    cases hl with
    | table h1 h2 h3 =>
      refine ⟨_, h3, ?_⟩
      rw [← List.append_nil (List.map (Asn.of h.ids) _)]
      have h2 := mapM_some.1 h2
      refine FromParts.cons (p := ⟨n, h.ids.zip ((h.at is).map .at)⟩) h1 (Each.map_right.1 (fed_mono (fun {r row} hr i c hi => ?_) h2)) .nil
      rw [fed_of_paired]
      refine fed_cells (r := r) (Each.map_left.1 ?_) hi
      exact fed_mono (fun h => h) (mapM_some.1 hr)
  | .project h cs i, ps, l, hp, hl => by
    unfold Scan.parts? at hp
    obtain ⟨qs, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
    cases hl with
    | project h3 h4 h5 =>
      obtain ⟨L, h6, h7⟩ := Scan.parts_ev h1 h3
      obtain ⟨K, h8, h9⟩ := each_perm h6.symm (Computed.each h4)
      exact ⟨_, delivered_each h5 h9.symm, h7.step (fun p q => project_shows (M := M) (x := x) (o := o) p q) h2 (fed_trans (fun a b c h h' => ⟨b, h, h'⟩) h8 (fed_map _ K))⟩
  | .setOp h k is, ps, l, hp, hl => by
    unfold Scan.parts? at hp
    split at hp
    · rename_i hk
      cases hl with
      | unionDistinct => exact absurd hk (by decide)
      | unionAll h1 h2 =>
        obtain ⟨L, h3, h4⟩ := Inputs.parts_ev hp h1
        exact ⟨L, h2.trans h3, h4⟩
      | setRows _ _ h1 => subst hk; exact h1.2.elim
    · cases hp
  | .limit h i c d, ps, l, hp, hl => by
    unfold Scan.parts? at hp
    split at hp
    · rename_i he
      cases hp
      cases hl with
      | limit _ h1 h2 h3 =>
        cases limitZero_ev he h1
        refine ⟨[], ?_, .nil⟩
        simpa [Delivered] using h3
    · cases hp
  | .singleRow .., _, _, hp, _ | .filter .., _, _, hp, _ | .join .., _, _, hp, _ | .aggregate .., _, _, hp, _ | .grouping .., _, _, hp, _ | .keyed .., _, _, hp, _
  | .analytic .., _, _, hp, _ | .array .., _, _, hp, _ | .withs .., _, _, hp, _ | .withRef .., _, _, hp, _ | .recursive .., _, _, hp, _ | .recursiveRef .., _, _, hp, _
  | .tvf .., _, _, hp, _ | .pivot .., _, _, hp, _ | .unpivot .., _, _, hp, _ | .sample .., _, _, hp, _ | .orderBy .., _, _, hp, _ => by simp [Scan.parts?] at hp

theorem Inputs.parts_ev {x : Ctx} {o : Asn} {ids : List ColId} : ∀ {is : List (Scan × List Col)} {ps : List PartOf} {vs : List (List Value)}, Inputs.parts? ids is = some ps →
    Inputs.Ev M x o is (.ok vs) → ∃ L, (vs.map (Asn.of ids)).Perm L ∧ FromParts M x.tables ps L
  | [], ps, vs, hp, hl => by cases hp; cases hl; exact ⟨[], .refl _, .nil⟩
  | (s, cs) :: rest, ps, vs, hp, hl => by
    unfold Inputs.parts? at hp
    obtain ⟨ps1, h1, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨qs, h2, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨rs, h3, rfl⟩ := Option.map_eq_some_iff.1 hp
    cases hl with
    | cons h4 h5 h6 =>
      obtain ⟨L, h7, h8⟩ := Scan.parts_ev h1 h4
      obtain ⟨L', h9, h10⟩ := Inputs.parts_ev h3 h6
      obtain ⟨K, h11, h12⟩ := each_perm h7.symm (mapM_some.1 h5)
      refine ⟨K.map (Asn.of ids) ++ L', ?_, ?_⟩
      · rw [List.map_append]; exact (h12.symm.map _).append h9
      · exact (h8.step (fun p q => pass_shows p q) h2 (fed_trans (fun a b c h h' => ⟨b, h, h'⟩) h11 (fed_map _ K))).append h10
end

/-- 意味: 表関数に渡す行の並び `rows` が、挙げた部分ごとに、テーブル `n` のすべての行から 1 行ずつ、`cells` のとおりに作ったものを、つなげたものであること。列の型を変換する所の値は、意味 `M` の CAST が許すもの。 -/
inductive HandedRows (M : Meaning) (T : Tables) : List (String × List Fed) → List (List Value) → Prop
  | nil : HandedRows M T [] []
  | cons {n cells ps t rows rest} : T n (.ok t) → Each (fun r row => Each (fun c v => c.Of M r v) cells row) t rows → HandedRows M T ps rest → HandedRows M T ((n, cells) :: ps) (rows ++ rest)

/-- 意味: 表関数の呼び出し 1 つと、その結果の列を選ぶことだけからなる走査の、読んだもの。関数の名前、シグネチャ、引数の型の記録、結果の列の数、列の番号ごとの結果の位置、引数の部分。 -/
structure Passing where
  fn : String
  sig : Sig
  resolved : List Kept
  width : Nat
  places : List (ColId × Nat)
  parts : List (String × List Fed)

def Scan.handed? : Scan → Option Passing
  | .tvf h n _ rs out as is sig => match as with
    | [.relation s cs] => (Scan.parts? s).bind fun ps =>
      (ps.mapM fun p : PartOf => ((cs.map (·.id)).mapM (p.cells.lookup ·)).map fun l => (p.table, l)).map fun l => ⟨n, sig, rs, out.length, h.ids.zip is, l⟩
    | _ => none
  | .project h cs i => if cs.isEmpty then (Scan.handed? i).map fun x => { x with places := x.places.filter fun p => h.ids.contains p.1 } else none
  | _ => none

/-- 意味: 問い合わせ文が、テーブルの行をそのまま集めたものを表関数に渡し、その結果の列を順にすべて返すだけのものであるときの、関数の名前と、渡す部分。 -/
def Stmt.handed? (s : Stmt) : Option Passing :=
  s.scan.handed?.filter fun x => (s.output.map fun c => x.places.lookup c.2.id) == (List.range x.width).map some

theorem fed_rows {T : Tables} {cols : List ColId} : ∀ {ps : List PartOf} {qs : List (String × List Fed)} {L : List Asn} {rows : List (List Value)}, FromParts M T ps L →
    (ps.mapM fun p => (cols.mapM (p.cells.lookup ·)).map fun l => (p.table, l)) = some qs → Each (fun a v => a.vals cols = some v) L rows → HandedRows M T qs rows
  | [], _, _, rows, .nil, h, hr => by
    cases h
    cases rows with
    | nil => exact .nil
    | cons => exact hr.elim
  | p :: ps, _, _, rows, .cons h1 h2 h3, h, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, h4, qs', h5, rfl⟩ := h
    obtain ⟨l, h6, rfl⟩ := Option.map_eq_some_iff.1 h4
    obtain ⟨x, y, rfl, h7, h8⟩ := fed_append hr
    refine .cons h1 (fed_trans (fun r a v ha hv => ?_) h2 h7) (fed_rows h3 h5 h8)
    exact fed_trans (P := fun c i => p.cells.lookup i = some c) (Q := fun i v => a i = some v) (fun c i v h3 h4 => fed_same (ha _ _ h3) h4)
      (Each.flip (mapM_some.1 h6)) (mapM_some.1 hv)

/-- 意味: 行 `a` が、関数の答えの行 `u` の値を、列の番号ごとの位置 `places` のとおりに持つこと。 -/
def HasPlaces (places : List (ColId × Nat)) (u : List Value) (a : Asn) : Prop := ∀ i j, places.lookup i = some j → a i = u[j]?

theorem fed_places {u : List Value} : ∀ {ids : List ColId} {is : List Nat} {vs : List Value}, is.mapM (u[·]?) = some vs → ∀ {i j}, (ids.zip is).lookup i = some j → Asn.of ids vs i = u[j]?
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | d :: ids, k :: is, vs, h, i, j, h1 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h2, vs', h3, rfl⟩ := h
    simp only [List.zip_cons_cons, List.lookup_cons] at h1
    unfold Asn.of
    by_cases e : i = d
    · simp only [e, beq_self_eq_true, Option.some.injEq] at h1
      rw [ite_eq_left e, ← h1, h2]
    · have e' : (i == d) = false := by simpa using e
      rw [e'] at h1
      rw [ite_eq_right e]
      exact fed_places h3 h1

theorem fed_kept {α : Type} {f : ColId → Bool} : ∀ {l : List (ColId × α)} {i a}, (l.filter fun p => f p.1).lookup i = some a → l.lookup i = some a ∧ f i = true
  | [], _, _, h => by simp at h
  | (d, x) :: l, i, a, h => by
    rw [List.filter_cons] at h
    by_cases e : i = d
    · subst e
      split at h
      · rename_i hf
        simp only [List.lookup_cons, beq_self_eq_true] at h ⊢
        exact ⟨h, hf⟩
      · rename_i hf
        exact absurd (fed_kept h).2 hf
    · have e' : (i == d) = false := by simpa using e
      split at h
      · simp only [List.lookup_cons, e'] at h ⊢
        exact fed_kept h
      · simp only [List.lookup_cons, e']
        exact fed_kept h

theorem Scan.handed_ev {x : Ctx} {o : Asn} : ∀ {s : Scan} {y : Passing} {l : List Asn}, s.handed? = some y → Scan.Ev M x o s (.ok l) →
    ∃ rows rows₀ u L, HandedRows M x.tables y.parts rows₀ ∧ rows.Perm rows₀ ∧ M.tvf y.fn y.sig y.resolved [.relation rows] (.ok u) ∧ (∀ r ∈ u, r.length = y.width) ∧
      l.Perm L ∧ Each (HasPlaces y.places) u L
  | .tvf h n _ rs out as is sig, y, l, hy, hl => by
    unfold Scan.handed? at hy
    split at hy <;> first | (cases hy; done) | skip
    · obtain ⟨ps, h1, hy⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨qs, h2, rfl⟩ := Option.map_eq_some_iff.1 hy
      cases hl with
      | tvf h3 h4 h5 h6 h7 =>
        cases h3 with
        | relation h8 h9 h10 h11 =>
          cases h11
          obtain ⟨L, h12, h13⟩ := Scan.parts_ev h1 h8
          obtain ⟨K, h14, h15⟩ := each_perm h12.symm (mapM_some.1 h9)
          have h6' := mapM_some.1 h6
          exact ⟨_, _, _, _, fed_rows h13 h2 h14, h10.trans h15.symm, h4, h5, h7,
            Each.map_right.1 (fed_mono (fun huv i j hi => fed_places huv hi) h6')⟩
  | .project h cs i, y, l, hy, hl => by
    unfold Scan.handed? at hy
    split at hy <;> first | (cases hy; done) | skip
    · rename_i he
      cases List.isEmpty_iff.1 he
      obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 hy
      cases hl with
      | project h3 h4 h5 =>
        obtain ⟨rows, rows₀, u, L, a1, a2, a3, a4, a5, a6⟩ := Scan.handed_ev h1 h3
        obtain ⟨K, h8, h9⟩ := each_perm a5.symm (Computed.each h4)
        refine ⟨rows, rows₀, u, K.map (Asn.only h.ids), a1, a2, a3, a4, delivered_each h5 h9.symm, Each.map_right.1 (fed_trans (fun r a b ha hb i j hi => ?_) a6 h8)⟩
        obtain ⟨vs, -, rfl⟩ := hb
        obtain ⟨h10, h11⟩ := fed_kept hi
        simp only [Asn.only, ite_eq_left (List.contains_iff_mem.1 h11), Asn.with, List.map_nil, Asn.of, Asn.empty, Option.none_or]
        exact ha i j h10
  | .singleRow .., _, _, hy, _ | .filter .., _, _, hy, _ | .join .., _, _, hy, _ | .aggregate .., _, _, hy, _ | .grouping .., _, _, hy, _ | .keyed .., _, _, hy, _
  | .analytic .., _, _, hy, _ | .array .., _, _, hy, _ | .withs .., _, _, hy, _ | .withRef .., _, _, hy, _ | .recursive .., _, _, hy, _ | .recursiveRef .., _, _, hy, _
  | .table .., _, _, hy, _ | .setOp .., _, _, hy, _ | .limit .., _, _, hy, _
  | .pivot .., _, _, hy, _ | .unpivot .., _, _, hy, _ | .sample .., _, _, hy, _ | .orderBy .., _, _, hy, _ => by simp [Scan.handed?] at hy

/-- 題名: 読んだとおりの形の文では、表関数は、挙げたテーブルの行のすべてを、読んだとおりの列の値で、同じ数だけ受け取り、文は、関数の答えの行をそのまま返す

渡る値は、テーブルの列の値か、それを CAST の意味で変換したものか、定数である（`Fed`）。渡る行の順序は決まらない。

変数:
* `T` — 読むテーブルの内容
* `s` — 問い合わせ文
* `y` — 文から読んだ、関数と、渡す部分
* `t` — 文が返した行 -/
theorem handed_rows {T : Tables} {s : Stmt} {y : Passing} {t : List (List Value)} (h : s.handed? = some y) (ht : Stmt.Ev M T s (.ok t)) :
    ∃ rows rows₀ u, HandedRows M T y.parts rows₀ ∧ rows.Perm rows₀ ∧ M.tvf y.fn y.sig y.resolved [.relation rows] (.ok u) ∧ t.Perm u := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  replace h2 := eq_of_beq h2
  cases ht with
  | rows h3 h4 h5 =>
    obtain ⟨rows, rows₀, u, L, a1, a2, a3, a4, a5, a6⟩ := Scan.handed_ev h1 h3
    refine ⟨rows, rows₀, u, a1, a2, a3, h5.trans ?_⟩
    obtain ⟨K, h6, h7⟩ := each_perm a5.symm (mapM_some.1 h4)
    refine h7.symm.trans (.of_eq ?_)
    have : Each (fun r v => v = r) u K := by
      refine fed_trans (P := fun r a => r.length = y.width ∧ HasPlaces y.places r a) (fun r a v ha hv => ?_) (fed_both a4 a6) h6
      refine List.ext_getElem? fun j => ?_
      have hl := Each.length (mapM_some.1 hv)
      have hw := congrArg List.length h2
      simp only [List.length_map, List.length_range] at hl hw
      by_cases hj : j < y.width
      · have h8 : (s.output.map (·.2.id))[j]? = (s.output[j]?).map (·.2.id) := List.getElem?_map
        obtain ⟨c, hc⟩ : ∃ c, s.output[j]? = some c := ⟨s.output[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        rw [hc] at h8
        obtain ⟨w, h9, h10⟩ := Each.get (mapM_some.1 hv) h8
        have h11 := congrArg (·[j]?) h2
        simp only [List.getElem?_map, hc, Option.map_some, List.getElem?_range hj, Option.some.injEq] at h11
        rw [h9, ← ha.2 _ _ h11, h10]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [ha.1]; omega)]
    clear h7 h6 a6 a3
    induction u generalizing K with
    | nil => cases K with
      | nil => rfl
      | cons => exact this.elim
    | cons r u ih => cases K with
      | nil => exact this.elim
      | cons v K => rw [this.1, ih (fun r hr => a4 r (List.mem_cons_of_mem _ hr)) K this.2]

end Flowtract.GoogleSql.Tree
