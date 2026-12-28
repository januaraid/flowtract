import Flowtract.GoogleSql.Tree.WithRead

/-!
# Flowtract.GoogleSql.Tree.WithColumns — the columns of a `WITH` expression that was converted

The conversion checks the numbers of the variables where the expression stands (`withPlaced`). That the columns the result reads are there needs no check of its own: every column of
an expression is looked up when it is converted (`Expr.conv_sees`), and the expression that is converted for the `WITH` reads every column its result reads, but for the variables.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 列の並び `cur` を持つ行に置いた式から、列 `p` が、番号だけでなく記述まで同じ列として見えること。印が付いていれば、外側の問い合わせ `O` の列として見える。 -/
def StandsAt (O : Outer) (cur : Slots) (p : Col × Bool) : Prop := if p.2 then ∃ i, (p.1, i) ∈ O.cols else some p.1 ∈ cur

theorem place_stands {O : Outer} {cur : Slots} {c : Col} {i : Nat} (h : place cur c = .ok i) : StandsAt O cur (c, false) := by
  unfold place at h
  split at h
  · split at h
    · next h1 => simpa [StandsAt] using List.mem_of_getElem? h1
    · cases h
  · cases h

theorem colExpr_stands {O : Outer} {cur : Slots} {c : Col} {k : Bool} {y} (h : colExpr O cur c k = .ok y) : StandsAt O cur (c, k) := by
  cases k with
  | false =>
    simp only [colExpr, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    obtain ⟨_, h, -⟩ := h
    exact place_stands h
  | true =>
    simp only [colExpr, ↓reduceIte] at h
    split at h
    · next h1 =>
      split at h
      · next h2 => subst h2; simpa [StandsAt] using ⟨_, List.mem_of_find?_eq_some h1⟩
      · cases h
    · cases h

theorem handedFrom_stands {O : Outer} {cur : Slots} : ∀ {ps : List (Col × Bool)} {n : Nat} {y}, handedFrom O cur n ps = .ok y → ∀ p ∈ ps, StandsAt O cur p
  | [], _, _, _ => nofun
  | (c, false) :: ps, n, _, h => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨_, h1, _, h2, -⟩ := h
    exact List.forall_mem_cons.2 ⟨place_stands h1, handedFrom_stands h2⟩
  | (c, true) :: ps, n, _, h => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨_, h1, _, h2, -⟩ := h
    exact List.forall_mem_cons.2 ⟨colExpr_stands h1, handedFrom_stands h2⟩

theorem handed_stands {O : Outer} {cur : Slots} {ps : List (Col × Bool)} {n : Nat} {y} (h : handed O cur n ps = .ok y) : ∀ p ∈ ps, StandsAt O cur p := by
  simp only [handed, bad_else] at h
  exact handedFrom_stands h.2

/-- Columns without a number, put behind a row, show nothing. -/
theorem StandsAt.back {O : Outer} {cur : Slots} {α : Type} {hs : List α} {p : Col × Bool} (h : StandsAt O (cur ++ hs.map fun _ => none) p) : StandsAt O cur p := by
  unfold StandsAt at h ⊢
  split
  · next hp => simpa [hp] using h
  · next hp => simpa [hp] using h

theorem partOf_free {b : List ColId} : ∀ {a : Expr}, (partOf a).isSome = true → a.free b = []
  | .lit .., _ => by simp only [Expr.free]
  | .col .., h | .call .., h | .cast .., h | .getField .., h | .makeStruct .., h | .subquery .., h | .withExpr .., h => by simp [partOf] at h

mutual
/-- Every column that a converted expression reads is there. -/
theorem Expr.conv_sees (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (a : Expr) {x}, a.conv D W o cur = .ok x → ∀ p ∈ a.free [], StandsAt o cur p
  | .lit .., _, _ => by simp [Expr.free]
  | .col c k, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, -⟩ := h
    simpa [Expr.free] using colExpr_stands h1
  | .call _ _ as, _, h | .makeStruct _ as, _, h => by
    simp only [Expr.conv] at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    simp only [Expr.free]
    exact Exprs.conv_sees D W o cur as h1
  | .cast _ a _, _, h | .getField _ a _, _, h => by
    simp only [Expr.conv] at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    simp only [Expr.free]
    exact Expr.conv_sees D W o cur a h1
  | .withExpr _ _ _ b, _, h => by
    simp only [Expr.conv] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [Expr.free]
    exact Expr.conv_sees D W o cur b h
  | .subquery _ _ ps (some a) s, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨-, _, h1, _, h2, -⟩ := h
    simp only [Expr.free, List.forall_mem_append]
    exact ⟨fun p hp => handed_stands h2 p (List.mem_filter.1 hp).1, Expr.conv_sees D W o cur a h1⟩
  | .subquery _ _ ps none s, _, h => by
    have key : ∃ n y, handed o cur n ps = .ok y := by
      rcases subquery_ok h with ⟨-, -, _, h1, -⟩ | ⟨-, _, h1, -⟩ | ⟨_, -, _, h1, -⟩ <;> exact ⟨_, _, h1⟩
    obtain ⟨_, _, h1⟩ := key
    simp only [Expr.free]
    exact fun p hp => handed_stands h1 p (List.mem_filter.1 hp).1
theorem Exprs.conv_sees (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (as : List Expr) {x}, Exprs.conv D W o cur as = .ok x → ∀ p ∈ Expr.freeAll [] as, StandsAt o cur p
  | [], _, _ => by simp [Expr.freeAll]
  | a :: as, _, h => by
    unfold Exprs.conv at h
    simp only [Expr.freeAll, List.forall_mem_append]
    split at h
    · rename_i hp
      exact ⟨by rw [partOf_free hp]; exact nofun, Exprs.conv_sees D W o cur as h⟩
    · obtain ⟨_, h1, h⟩ := bind_ok.1 h
      obtain ⟨_, h2, -⟩ := bind_ok.1 h
      exact ⟨Expr.conv_sees D W o cur a h1, fun p hp => (Exprs.conv_sees D W o _ as h2 p hp).back⟩
end

mutual
theorem Expr.free_plain (E : List Extern) (b : List ColId) : ∀ a : Expr, (a.plain E).free b = a.free b
  | .lit .. | .col .. => by simp only [Expr.plain]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.plain, Expr.free, Expr.freeAll_plain E b as]
  | .cast _ a _ | .getField _ a _ | .withExpr _ _ _ a => by simp only [Expr.plain, Expr.free, Expr.free_plain E b a]
  | .subquery _ _ _ none _ => by simp only [Expr.plain, Expr.free]
  | .subquery _ _ _ (some a) _ => by simp only [Expr.plain, Expr.free, Expr.free_plain E b a]
theorem Expr.freeAll_plain (E : List Extern) (b : List ColId) : ∀ as : List Expr, Expr.freeAll b (Exprs.plain E as) = Expr.freeAll b as
  | [] => by simp only [Exprs.plain]
  | a :: as => by simp only [Exprs.plain, Expr.freeAll, Expr.free_plain E b a, Expr.freeAll_plain E b as]
end

mutual
/-- What is no variable is read as before. -/
theorem Expr.free_bound {b : List ColId} : ∀ (a : Expr) {p}, p ∈ a.free b ↔ p ∈ a.free [] ∧ p.1.id ∉ b
  | .lit .., _ => by simp [Expr.free]
  | .col c k, p => by
    by_cases h : c.id ∈ b
    · simp only [Expr.free, List.contains_iff_mem, h, ↓reduceIte, List.not_mem_nil, List.mem_singleton, false_iff, not_and, Decidable.not_not]
      rintro rfl; exact h
    · simp only [Expr.free, List.contains_iff_mem, h, ↓reduceIte, List.not_mem_nil, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨rfl, h⟩, (·.1)⟩
  | .call _ _ as, _ | .makeStruct _ as, _ => by simp only [Expr.free]; exact Expr.freeAll_bound as
  | .cast _ a _, _ | .getField _ a _, _ | .withExpr _ _ _ a, _ => by simp only [Expr.free]; exact a.free_bound
  | .subquery _ _ ps none _, _ => by simp [Expr.free]
  | .subquery _ _ ps (some a) _, p => by
    have := a.free_bound (b := b) (p := p)
    simp only [Expr.free, List.mem_append, this]
    simp [or_and_right]
theorem Expr.freeAll_bound {b : List ColId} : ∀ (as : List Expr) {p}, p ∈ Expr.freeAll b as ↔ p ∈ Expr.freeAll [] as ∧ p.1.id ∉ b
  | [], _ => by simp [Expr.freeAll]
  | a :: as, p => by
    have h1 := a.free_bound (b := b) (p := p)
    have h2 := Expr.freeAll_bound (b := b) as (p := p)
    simp only [Expr.freeAll, List.mem_append, h1, h2, or_and_right]
end

mutual
/-- Putting an expression at the place of a variable leaves the other columns. -/
theorem Expr.put_free (w : Col × Expr) : ∀ (a : Expr) {p}, p ∈ a.free [] → p.1 ≠ w.1 → p ∈ (a.put w).free []
  | .lit .., _, h, _ => by simp [Expr.free] at h
  | .col d k, p, h, hn => by
    have : p = (d, k) := by simpa [Expr.free] using h
    subst this
    rw [Expr.put, ite_eq_right fun e => hn e.1]
    exact h
  | .call _ _ as, _, h, hn | .makeStruct _ as, _, h, hn => by simp only [Expr.put, Expr.free] at h ⊢; exact Expr.puts_free w as h hn
  | .cast _ a _, _, h, hn | .getField _ a _, _, h, hn | .withExpr _ _ _ a, _, h, hn => by simp only [Expr.put, Expr.free] at h ⊢; exact a.put_free w h hn
  | .subquery _ _ ps none _, _, h, _ => by simpa only [Expr.put] using h
  | .subquery _ _ ps (some a) _, _, h, hn => by
    simp only [Expr.put, Expr.free, List.mem_append] at h ⊢
    exact h.imp_right fun h => a.put_free w h hn
theorem Expr.puts_free (w : Col × Expr) : ∀ (as : List Expr) {p}, p ∈ Expr.freeAll [] as → p.1 ≠ w.1 → p ∈ Expr.freeAll [] (Expr.puts w as)
  | [], _, h, _ => by simp [Expr.freeAll] at h
  | a :: as, _, h, hn => by
    simp only [Expr.puts, Expr.freeAll, List.mem_append] at h ⊢
    exact h.imp (fun h => a.put_free w h hn) fun h => Expr.puts_free w as h hn
end

theorem direct_free : ∀ {vs : List (Col × Expr)} {e b : Expr}, Expr.direct vs e = some b → ∀ {p}, p ∈ e.free (vs.map (·.1.id)) → p ∈ b.free []
  | [], _, _, h, _, hp => by cases h; exact hp
  | w :: vs, e, b, h, p, hp => by
    simp only [Expr.direct, Option.bind_eq_some_iff] at h
    obtain ⟨b1, h1, h2⟩ := h
    split at h2
    · cases h2
      obtain ⟨h3, h4⟩ := (e.free_bound).1 hp
      simp only [List.map_cons, List.mem_cons, not_or] at h4
      exact b1.put_free w (direct_free h1 ((e.free_bound).2 ⟨h3, h4.2⟩)) fun e => h4.1 (by rw [e])
    · cases h2

/-- **The columns of a converted `WITH`.**

題名: 変換が受け付けた式の `WITH` では、変数の番号がどれも違い、式の行のどの列の番号でもなく、本体が変数のほかに読む列は、どれも、式を置いた所から見える

変数の番号は、変換が確かめる（`withPlaced`）。本体の読む列が見えることは、変換が、式の読む列のどれをも、記述まで同じ列として探すことから従う。

変数:
* `D`、`W`、`O`、`cur` — 変換が使う宣言、名前の付いた問い合わせ、外側の問い合わせの列、式の置かれた行の列
* `E` — 契約のある外部の処理
* `t` — 型
* `vs` — 変数と、その式
* `e` — 本体（結果の式） -/
theorem withExpr_columns {D : Decls} {W : Withs} {O : Outer} {cur : Slots} {E : List Extern} {t : Ty} {vs : List (Col × Expr)} {e : Expr} {y}
    (h : ((Expr.withExpr t vs e (withBody t vs e)).plain E).conv D W O cur = .ok y) :
    (vs.map (·.1.id)).Nodup ∧ (∀ c, some c ∈ cur → c.id ∉ vs.map (·.1.id)) ∧ ∀ p ∈ e.free (vs.map (·.1.id)), StandsAt O cur p := by
  simp only [Expr.plain, Expr.conv, bind_ok] at h
  obtain ⟨_, h1, h⟩ := h
  obtain ⟨h2, h3, h4⟩ := withPlaced_ok h1
  refine ⟨h2, h3, fun p hp => Expr.conv_sees D W O cur _ h p ?_⟩
  rw [Expr.free_plain]
  rcases withCheck_ok h4 with ⟨b, h5, h6⟩ | ⟨h5, -⟩
  · rw [show withBody t vs e = b by simp only [withBody, ite_eq_left h5, h6]]
    exact direct_free h6 hp
  · rw [h5]
    simp only [withQuery, Expr.free]
    exact List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_right _ hp), by simp⟩

/-- What is shown has a value in a row that has the columns. -/
theorem StandsAt.valued {O : Outer} {cur : Slots} {p : Col × Bool} {o r : Asn} (h : StandsAt O cur p) (hr : Filled cur r) (hO : FilledOuter O o) : (readFrom o r p).isSome := by
  unfold StandsAt at h
  obtain ⟨c, k⟩ := p
  cases k with
  | false => obtain ⟨v, hv⟩ := hr c h; simp [readFrom, hv]
  | true => obtain ⟨i, hi⟩ := h; obtain ⟨ρ, hs⟩ := hO; obtain ⟨v, hv, -⟩ := hs c i hi; simp [readFrom, hv]

end Flowtract.GoogleSql.Tree
