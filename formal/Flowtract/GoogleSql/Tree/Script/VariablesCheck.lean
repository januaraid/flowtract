import Flowtract.GoogleSql.Tree.Script.VariablesDml
import Flowtract.GoogleSql.Tree.Script.VariablesWith
import Flowtract.GoogleSql.Tree.Equal

/-!
# Flowtract.GoogleSql.Tree.Script.VariablesCheck — the check that a statement was rewritten as the theorems say

`Scan.readsB` and its companions compare a query that reads variables with the query over the tables of the variables. Where the
answer is yes, the two are related by `Scan.Reads`, so `Scan.Ev.reads` applies (`Scan.readsB_sound`). A pair that is refused may still
have the same meaning. `n` bounds the depth; with too small a bound the answer is no.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {τ : VarTypes} {V : Values}

/-! ## Constants -/

/-- 意味: 2 つの式が、同じ定数であることの検査。 -/
def Expr.sameLit (n : Nat) : Expr → Expr → Bool
  | .lit t l e i, .lit t' l' e' i' => t = t' && Lit.same n l l' && e = e' && i = i'
  | _, _ => false

theorem Expr.sameLit_eq {n : Nat} {a b : Expr} (h : Expr.sameLit n a b = true) : a = b := by
  unfold Expr.sameLit at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, rfl⟩, rfl⟩ := h
    rw [Lit.same_eq _ _ _ h2]
  · cases h

/-- 意味: 書かれていてもいなくてもよい式についての、同じ検査。 -/
def Expr.sameLit? (n : Nat) : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => Expr.sameLit n a b
  | _, _ => false

theorem Expr.sameLit?_eq {n : Nat} {a b : Option Expr} (h : Expr.sameLit? n a b = true) : a = b := by
  unfold Expr.sameLit? at h
  split at h
  · rfl
  · rw [Expr.sameLit_eq h]
  · cases h

/-- 意味: 並びの全部についての、同じ検査。 -/
def Expr.sameLits (n : Nat) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => Expr.sameLit n a b && Expr.sameLits n as bs
  | _, _ => false

theorem Expr.sameLits_eq {n : Nat} : ∀ {a b : List Expr}, Expr.sameLits n a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Expr.sameLits, Bool.and_eq_true] at h
    rw [Expr.sameLit_eq h.1, Expr.sameLits_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameLits] at h

/-- 意味: 窓の範囲が同じであることの検査。 -/
def sameFrame (n : Nat) : Option (String × Bound × Bound) → Option (String × Bound × Bound) → Bool
  | none, none => true
  | some (u, .mk k a, .mk l b), some (u', .mk k' a', .mk l' b') =>
    u = u' && k = k' && l = l' && Expr.sameLit? n a a' && Expr.sameLit? n b b'
  | _, _ => false

theorem sameFrame_eq {n : Nat} {a b : Option (String × Bound × Bound)} (h : sameFrame n a b = true) : a = b := by
  unfold sameFrame at h
  split at h
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    rw [Expr.sameLit?_eq h1, Expr.sameLit?_eq h2]
  · cases h

/-! ## The tables of the variables -/

/-- 意味: 走査が、変数のテーブル 1 つの走査なら、その列と、変数と、変数の型。 -/
def heldTable? (τ : VarTypes) : Scan → Option (Col × String × Ty)
  | .table ⟨[c], o, ns⟩ n a is =>
    match τ n with
    | some t => if o = false ∧ ns = [] ∧ a = "" ∧ is = [0] ∧ holdsB c t = true then some (c, n, t) else none
    | none => none
  | _ => none

theorem heldTable?_ok {s : Scan} {c n t} (h : heldTable? τ s = some (c, n, t)) : s = heldScan c n ∧ τ n = some t ∧ Holds c t := by
  unfold heldTable? at h
  split at h
  · split at h
    · split at h
      · rename_i ht hc
        obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := hc
        cases h
        exact ⟨rfl, ht, holdsB_ok h5⟩
      · cases h
    · cases h
  · cases h

/-- 意味: 式が、型 `t` の変数 `n` の値を、変数のテーブルか、結合した列から読むことの検査。 -/
def heldRead (τ : VarTypes) (N : HeldCols) (t : Ty) (n : String) (b : Expr) : Bool :=
  let inner : Option Expr := match t with
    | .array _ => match b with
      | .getField t' e i => if t' = t ∧ i = 0 then some e else none
      | _ => none
    | _ => some b
  match inner with
  | some (.subquery t' k ps none s) => t' = heldIn t && k = "SCALAR" && ps.isEmpty && match heldTable? τ s with
    | some (_, m, u) => m = n && u = t
    | none => false
  | some (.col c false) => N.lookup c.id = some n && holdsB c t
  | _ => false

theorem heldRead_ok (hV : Typed τ V) {N J f t n b} (hf : f.variable? = some n) (ht : τ n = some t) (h : heldRead τ N t n b = true) :
    Expr.Reads V N J (.call f t []) b := by
  obtain ⟨v, hv⟩ := hV.some ht
  have key : ∀ e, (match (some e : Option Expr) with
      | some (.subquery t' k ps none s) => t' = heldIn t && k = "SCALAR" && ps.isEmpty && match heldTable? τ s with
        | some (_, m, u) => decide (m = n) && decide (u = t)
        | none => false
      | some (.col c false) => N.lookup c.id = some n && holdsB c t
      | _ => false) = true → Expr.Reads V N J (.call f t []) (takenFrom t e) := by
    intro e h
    split at h
    · rename_i heq
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      split at h
      · rename_i hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, _, hh⟩ := heldTable?_ok hs
        exact .sub hf hv hh
      · cases h
    · rename_i heq
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .ref hf hv (holdsB_ok h.2) h.1
    · cases h
  unfold heldRead at h
  cases t with
  | array u =>
    dsimp only at h
    split at h
    · rename_i heq
      split at heq
      · split at heq
        · rename_i hc; cases heq; obtain ⟨rfl, rfl⟩ := hc; exact key _ (by simpa using h)
        · cases heq
      · cases heq
    · rename_i heq
      split at heq
      · split at heq
        · rename_i hc; cases heq; obtain ⟨rfl, rfl⟩ := hc; exact key _ (by simpa using h)
        · cases heq
      · cases heq
    · cases h
  | simple _ => exact key b h
  | range _ => exact key b h
  | struct _ => exact key b h
  | enum _ _ => exact key b h

/-- 意味: 走査から、結合した変数のテーブルと、射影で足した変数の値をすべて外したもの。外した変数の列も返す。射影で足した列は、名前に
変数のテーブルを持つ（`c.table = n`）。元の文が、変数の値をそのまま出力する射影と取り違えないためのもの。 -/
def Scan.peeled (τ : VarTypes) : Scan → HeldCols × Scan
  | .join h k j r on u =>
    match heldTable? τ r, on with
    | some (c, n, _), none =>
      if k = "INNER" ∧ h.ordered = false ∧ h.ids.contains c.id = true ∧ (j.outIds.all fun i => h.ids.contains i) = true then
        ((c.id, n) :: (Scan.peeled τ j).1, (Scan.peeled τ j).2)
      else ([], .join h k j r on u)
    | _, _ => ([], .join h k j r on u)
  | .project h [(c, .subquery t "SCALAR" [] none r)] j =>
    match heldTable? τ r with
    | some (_, n, u) =>
      if t = heldIn u ∧ c.table = n ∧ holdsB c u = true ∧ h.ordered = false ∧ h.ids.contains c.id = true ∧ (j.outIds.all fun i => h.ids.contains i) = true then
        ((c.id, n) :: (Scan.peeled τ j).1, (Scan.peeled τ j).2)
      else ([], .project h [(c, .subquery t "SCALAR" [] none r)] j)
    | none => ([], .project h [(c, .subquery t "SCALAR" [] none r)] j)
  | s => ([], s)

theorem Scan.peeled_ok (hV : Typed τ V) : ∀ s : Scan, Tower V (s.peeled τ).1 (s.peeled τ).2 s := by
  intro s
  unfold Scan.peeled
  split
  · rename_i h k j r on u
    split
    · rename_i c n t hr
      split
      · rename_i hc
        obtain ⟨rfl, h2, h3, h4⟩ := hc
        obtain ⟨rfl, ht, hh⟩ := heldTable?_ok hr
        obtain ⟨v, hv⟩ := hV.some ht
        exact .join (Scan.peeled_ok hV j) hv hh h2 (by simpa using h3) (by simpa using h4)
      · exact .base
    · exact .base
  · rename_i h c t r j
    split
    · rename_i d n u hr
      split
      · rename_i hc
        obtain ⟨rfl, _, h1, h2, h3, h4⟩ := hc
        obtain ⟨rfl, ht, hh⟩ := heldTable?_ok hr
        obtain ⟨v, hv⟩ := hV.some ht
        exact .added (Scan.peeled_ok hV j) hv (holdsB_ok h1) hh h2 (by simpa using h3) (by simpa using h4)
      · exact .base
    · exact .base
  · exact .base
termination_by s => s

/-- 意味: どの番号も、結合した変数の列の番号でないことの検査。 -/
def freeOf (N : HeldCols) (is : List ColId) : Bool := is.all fun i => (N.lookup i).isNone

theorem freeOf_ok {N is} (h : freeOf N is = true) : ∀ i ∈ is, N.lookup i = none := by
  simpa [freeOf] using h

/-- 意味: `Passed` の検査。 -/
def passedB (N : HeldCols) (J : Bool) (ps : List (Col × Bool)) : Bool := ps.all fun c => !J && (c.2 || (N.lookup c.1.id).isNone)

theorem passedB_ok {N J ps} (h : passedB N J ps = true) : Passed N J ps := by
  intro c hc
  have := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at this
  exact ⟨this.1, fun h2 => this.2.resolve_left (by simp [h2])⟩

/-! ## The calls of the functions of the script -/

/-- 意味: 列 `ps` を受け取る副問い合わせの中の列を、その外での形に戻したもの。 -/
def Expr.outward (ps : List (Col × Bool)) : Expr → Expr
  | .col c true => .col c ((ps.find? (·.1 = c)).any (·.2))
  | e => e

mutual
/-- 意味: 関数の本体の、列 `c` を読む最初の所に、書き直した後の式が持つ部分。正しさは `takesB` が後から確かめる。 -/
def Expr.found (c : Col) : Expr → Expr → Option Expr
  | .col d _, b => if d = c then some b else none
  | .call _ _ as, .call _ _ bs => Exprs.found c as bs
  | .cast _ a _, .cast _ b _ => Expr.found c a b
  | .makeStruct _ as, .makeStruct _ bs => Exprs.found c as bs
  | .getField _ a _, .getField _ b _ => Expr.found c a b
  | .withExpr _ _ _ a, .withExpr _ _ _ b => Expr.found c a b
  | .subquery _ _ _ none s, .subquery _ _ qs none q => (Scan.found c s q).map (·.outward qs)
  | _, _ => none
def Exprs.found (c : Col) : List Expr → List Expr → Option Expr
  | a :: as, b :: bs => (Expr.found c a b).orElse fun _ => Exprs.found c as bs
  | _, _ => none
def Columns.found (c : Col) : List (Col × Expr) → List (Col × Expr) → Option Expr
  | (_, a) :: as, (_, b) :: bs => (Expr.found c a b).orElse fun _ => Columns.found c as bs
  | _, _ => none
def Scan.found (c : Col) : Scan → Scan → Option Expr
  | .project _ as s, .project _ bs q => (Columns.found c as bs).orElse fun _ => Scan.found c s q
  | _, _ => none
end

/-- 意味: 本体が読まない引数を書き直したもの。変数なら、そのテーブルを読む式。 -/
def Expr.spare (a : Expr) : Expr := match a with
  | .call f t [] => match f.variable? with
    | some n => takenFrom t (.subquery (heldIn t) "SCALAR" [] none (heldScan ⟨0, "", "", heldIn t⟩ n))
    | none => a
  | _ => a

/-- 意味: 関数 `d` を引数 `as` で呼ぶ所が `b` に代わっているときの、引数を書き直したもの。 -/
def FunDef.placed (d : FunDef) (as : List Expr) (b : Expr) : List Expr :=
  (d.params.zip as).map fun w => (Expr.found w.1 d.body b).getD w.2.spare

/-- 意味: `FunDef.Takes` の検査。 -/
def FunDef.takesB (ds : List (String × FunDef)) (d : FunDef) (as cs : List Expr) : Bool :=
  d.body.type = d.type && (partOf d.body).isNone && decide (d.params.map (·.id)).Nodup && as.length = d.params.length && as.all (fun a => (partOf a).isNone) &&
    (d.params.zip cs).all (fun w => w.2.type = w.1.type && (partOf w.2).isNone) &&
    (d.params.zip as).all fun w => w.2.quiet ds || d.body.needs w.1

theorem FunDef.takesB_ok {ds : List (String × FunDef)} {d : FunDef} {as cs : List Expr} (h : d.takesB ds as cs = true) : d.Takes ds as cs := by
  simp only [FunDef.takesB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## The check -/

mutual

/-- 意味: 式 `b` が、元の式 `a` の変数を読む所だけを書き直したものであることの検査。`n` は深さの上限。 -/
def Expr.readsB (τ : VarTypes) : Nat → HeldCols → Bool → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, N, J, .call f t as, b => match f.variable? with
    | some x => as.isEmpty && τ x = some t && heldRead τ N t x b
    | none => match definition τ.defs f with
      | some d => d.type = t && d.takesB τ.defs as (d.placed as b) && Exprs.readsB τ n N J as (d.placed as b) &&
          Expr.becomes (n + 1) (.of (d.params.zip (d.placed as b))) d.body b
      | none => match b with
        | .call g u bs => f = g && t = u && Exprs.readsB τ n N J as bs
        | _ => false
  | n + 1, _, _, .lit t l e i, b => Expr.sameLit n (.lit t l e i) b
  | _ + 1, N, J, .col c r, .col d q => !J && c = d && r = q && (r || (N.lookup c.id).isNone)
  | n + 1, N, J, .cast t a s, .cast u b q => t = u && s = q && Expr.readsB τ n N J a b
  | n + 1, N, J, .makeStruct t as, .makeStruct u bs => t = u && Exprs.readsB τ n N J as bs
  | n + 1, N, J, .getField t a i, .getField u b k => t = u && i = k && Expr.readsB τ n N J a b
  | n + 1, N, J, .withExpr t _ _ a, .withExpr u _ _ b => t = u && (Expr.readsB τ n N J a b || match a with
    | .subquery _ _ ps none _ => b.joinedB τ N ps && Expr.readsB τ n N J a (b.unjoined N ps)
    | _ => false)
  | n + 1, N, J, .subquery t k ps none s, .subquery u l qs none q => t = u && k = l && ps = qs && passedB N J ps && Scan.readsB τ n s q
  | n + 1, N, J, .subquery t k ps (some a) s, .subquery u l qs (some b) q =>
    t = u && k = l && ps = qs && passedB N J ps && Expr.readsB τ n N J a b && Scan.readsB τ n s q
  | _ + 1, _, _, _, _ => false

def Exprs.readsB (τ : VarTypes) : Nat → HeldCols → Bool → List Expr → List Expr → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, [], [] => true
  | n + 1, N, J, a :: as, b :: bs => Expr.readsB τ n N J a b && Exprs.readsB τ n N J as bs
  | _ + 1, _, _, _, _ => false

def Columns.readsB (τ : VarTypes) : Nat → HeldCols → List (Col × Expr) → List (Col × Expr) → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => true
  | n + 1, N, (c, a) :: as, (d, b) :: bs => c = d && (Expr.readsB τ n N false a b || Expr.ownB τ n a b) && Columns.readsB τ n N as bs
  | _ + 1, _, _, _ => false

/-- 意味: 式 `b` が、列を読まない式 `a` を、変数のテーブルを結合した 1 行の上で計算するサブクエリであることの検査。 -/
def Expr.ownB (τ : VarTypes) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, a, .subquery _ k [] none (.project ⟨[d], o, ns⟩ [(d', b)] j) =>
    k = "SCALAR" && o = false && ns.isEmpty && d = d' && d.type.sql?.isSome && (match (j.peeled τ).2 with | .singleRow _ => true | _ => false) &&
      Expr.readsB τ n (j.peeled τ).1 true a b
  | _ + 1, _, _ => false

def Agg.readsB (τ : VarTypes) : Nat → HeldCols → Agg → Agg → Bool
  | 0, _, _, _ => false
  | n + 1, N, .mk f t as d u hv is l, .mk f' t' bs d' u' hv' is' l' =>
    f = f' && t = t' && d = d' && u = u' && hv = hv' && is = is' && Expr.sameLit? n l l' && Exprs.readsB τ n N false as bs

def Aggs.readsB (τ : VarTypes) : Nat → HeldCols → List (Col × Agg) → List (Col × Agg) → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => true
  | n + 1, N, (c, a) :: as, (d, b) :: bs => c = d && Agg.readsB τ n N a b && Aggs.readsB τ n N as bs
  | _ + 1, _, _, _ => false

def Wins.readsB (τ : VarTypes) : Nat → List (List (Col × Bool) × List OrderItem × Col × Win) → List (List (Col × Bool) × List OrderItem × Col × Win) → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, (p, is, c, .mk f t as d u fr) :: xs, (p', is', c', .mk f' t' bs d' u' fr') :: ys =>
    p = p' && is = is' && c = c' && f = f' && t = t' && d = d' && u = u' && sameFrame n fr fr' && Exprs.readsB τ n [] false as bs && Wins.readsB τ n xs ys
  | _ + 1, _, _ => false

def Sides.readsB (τ : VarTypes) : Nat → List (Scan × List Col) → List (Scan × List Col) → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, (s, cs) :: as, (s', cs') :: bs => cs = cs' && Scan.readsB τ n s s' && Sides.readsB τ n as bs
  | _ + 1, _, _ => false

def Entries.readsB (τ : VarTypes) : Nat → List (String × Scan) → List (String × Scan) → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, (m, s) :: as, (m', s') :: bs => m = m' && Scan.readsB τ n s s' && Entries.readsB τ n as bs
  | _ + 1, _, _ => false

def TvfArgs.readsB (τ : VarTypes) : Nat → List TvfArg → List TvfArg → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, .scalar a :: as, .scalar b :: bs => Expr.readsB τ n [] false a b && TvfArgs.readsB τ n as bs
  | n + 1, .relation s cs :: as, .relation s' cs' :: bs => cs = cs' && Scan.readsB τ n s s' && TvfArgs.readsB τ n as bs
  | n + 1, .model m i :: as, .model m' i' :: bs => m = m' && i = i' && TvfArgs.readsB τ n as bs
  | _ + 1, _, _ => false

def On.readsB (τ : VarTypes) : Nat → HeldCols → Option Expr → Option Expr → Bool
  | 0, _, _, _ => false
  | _ + 1, _, none, none => true
  | n + 1, N, some a, some b => Expr.readsB τ n N false a b
  | _ + 1, _, _, _ => false

def From.readsB (τ : VarTypes) : Nat → Option Scan → Option Scan → Bool
  | 0, _, _ => false
  | _ + 1, none, none => true
  | n + 1, some a, some b => Scan.readsB τ n a b
  | _ + 1, _, _ => false

/-- 意味: 走査 `s'` が、元の走査 `s` の変数を読む所を、変数のテーブルを使って書き直しただけのものであることの検査。 -/
def Scan.readsB (τ : VarTypes) : Nat → Scan → Scan → Bool
  | 0, _, _ => false
  | _ + 1, .singleRow h, .singleRow h' => h = h'
  | _ + 1, .table h m a is, .table h' m' a' is' => h = h' && m = m' && a = a' && is = is' && (τ m).isNone
  | n + 1, .filter h i p, .filter h' j q =>
    h = h' && Scan.readsB τ n i (j.peeled τ).2 && Expr.readsB τ n (j.peeled τ).1 false p q && freeOf (j.peeled τ).1 h.ids
  | n + 1, .project h cs i, .project h' ds j =>
    h = h' && Scan.readsB τ n i (j.peeled τ).2 && Columns.readsB τ n (j.peeled τ).1 cs ds && freeOf (j.peeled τ).1 h.ids &&
      freeOf (j.peeled τ).1 (cs.map (·.1.id))
  | n + 1, .join h k l r on u, .join h' k' j r' on' u' =>
    h = h' && k = k' && u = u' && Scan.readsB τ n l (j.peeled τ).2 && Scan.readsB τ n r r' && On.readsB τ n (j.peeled τ).1 on on' &&
      freeOf (j.peeled τ).1 h.ids && freeOf (j.peeled τ).1 (r'.outIds ++ r.head.ids) &&
      h.ids.all fun i => j.head.ids.contains i == l.head.ids.contains i
  | n + 1, .aggregate h i ks as, .aggregate h' j ks' as' =>
    h = h' && Scan.readsB τ n i (j.peeled τ).2 && Columns.readsB τ n (j.peeled τ).1 ks ks' && Aggs.readsB τ n (j.peeled τ).1 as as'
  | n + 1, .grouping h _ _ _ _ _ b, .grouping h' _ _ _ _ _ b' => h = h' && Scan.readsB τ n b b'
  | n + 1, .keyed h _ b, .keyed h' _ b' => h = h' && Scan.readsB τ n b b'
  | n + 1, .analytic h i gs, .analytic h' i' gs' =>
    h = h' && Scan.readsB τ n i i' && Wins.readsB τ n (gs.flatMap WinGroup.flat) (gs'.flatMap WinGroup.flat)
  | n + 1, .setOp h k is, .setOp h' k' is' => h = h' && k = k' && Sides.readsB τ n is is'
  | n + 1, .array h i as es off on o, .array h' i' bs es' off' on' o' =>
    h = h' && es = es' && off = off' && o = o' && From.readsB τ n i i' && Exprs.readsB τ n [] false as bs && On.readsB τ n [] on on'
  | n + 1, .withs h es q, .withs h' es' q' => h = h' && Entries.readsB τ n es es' && Scan.readsB τ n q q'
  | _ + 1, .withRef h m, .withRef h' m' => h = h' && m = m'
  | n + 1, .recursive h b st, .recursive h' b' st' => h = h' && Sides.readsB τ n b b' && Sides.readsB τ n st st'
  | _ + 1, .recursiveRef h, .recursiveRef h' => h = h'
  | n + 1, .tvf h m a rs out as is sig, .tvf h' m' a' rs' out' bs is' sig' =>
    h = h' && m = m' && a = a' && rs = rs' && out = out' && is = is' && sig = sig' && TvfArgs.readsB τ n as bs
  | n + 1, .orderBy h i is, .orderBy h' i' is' => h = h' && is = is' && Scan.readsB τ n i i'
  | n + 1, .limit h i c d, .limit h' i' c' d' => h = h' && Expr.sameLit? n c c' && Expr.sameLit? n d d' && Scan.readsB τ n i i'
  | n + 1, .pivot h i ks as t vs cs, .pivot h' i' ks' as' t' vs' cs' =>
    h = h' && cs = cs' && match pivotAggs as t vs cs, pivotAggs as' t' vs' cs with
      | some l, some l' => Scan.readsB τ n (.aggregate h i ks l) (.aggregate h i' ks' l')
      | _, _ => false
  | n + 1, .unpivot h i vs c ls as ps u, .unpivot h' i' vs' c' ls' as' ps' u' =>
    h = h' && vs = vs' && c = c' && as = as' && u = u' && Expr.sameLits n ls ls' && Scan.readsB τ n (passedOn i ps) (passedOn i' ps')
  | n + 1, .sample h i m _ u, .sample h' i' m' _ u' => h = h' && m = m' && u = u' && Scan.readsB τ n i i'
  | _ + 1, _, _ => false

end

mutual

theorem Expr.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N J a b}, Expr.readsB τ n N J a b = true → Expr.Reads V N J a b
  | 0, _, _, _, _, h => by simp [Expr.readsB] at h
  | n + 1, N, J, a, b, h => by
    unfold Expr.readsB at h
    split at h
    · contradiction
    · split at h
      · rename_i hf
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, h2⟩, h3⟩ := h
        exact heldRead_ok hV hf h2 h3
      · rename_i hf
        split at h
        · rename_i hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
          exact .fn (hV.2 ▸ hd) h1 (Exprs.readsB_sound hV _ h3) (hV.2 ▸ FunDef.takesB_ok h2) h4
        · rename_i hd
          split at h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
            exact .call hf (hV.2 ▸ hd) (Exprs.readsB_sound hV _ h3)
          · cases h
    · rw [← Expr.sameLit_eq h]; exact .lit
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := h
      rename_i r _
      cases r with
      | true => exact .outer
      | false => exact .col (h4.resolve_left (by simp))
    all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h; exact .cast (Expr.readsB_sound hV _ h3)
    · obtain ⟨rfl, h3⟩ := h; exact .makeStruct (Exprs.readsB_sound hV _ h3)
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h; exact .getField (Expr.readsB_sound hV _ h3)
    · obtain ⟨rfl, h3⟩ := h
      rw [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · exact .withExpr (Expr.readsB_sound hV _ h3) .refl
      · split at h3
        · rw [Bool.and_eq_true] at h3; exact .withExpr (Expr.readsB_sound hV _ h3.2) (unjoined_into hV h3.1)
        · cases h3
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩, h5⟩ := h; exact .subquery (passedB_ok h4) (Scan.readsB_sound hV _ h5)
    · obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩, h5⟩, h6⟩ := h; exact .operand (passedB_ok h4) (Expr.readsB_sound hV _ h5) (Scan.readsB_sound hV _ h6)
    · cases h

theorem Exprs.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N J a b}, Exprs.readsB τ n N J a b = true → Exprs.Reads V N J a b
  | 0, _, _, _, _, h => by simp [Exprs.readsB] at h
  | n + 1, N, J, a, b, h => by
    unfold Exprs.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true] at h; exact .cons (Expr.readsB_sound hV _ h.1) (Exprs.readsB_sound hV _ h.2)
    · cases h

theorem Columns.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N a b}, Columns.readsB τ n N a b = true → Columns.Reads V N a b
  | 0, _, _, _, h => by simp [Columns.readsB] at h
  | n + 1, N, a, b, h => by
    unfold Columns.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      rcases h2 with h2 | h2
      · exact .cons (Expr.readsB_sound hV _ h2) (Columns.readsB_sound hV _ h3)
      · obtain ⟨t, N', j, d, hd, b', rfl, h4, h5, h6⟩ := Expr.ownB_sound hV _ h2
        exact .own h4 h5 h6 (Columns.readsB_sound hV _ h3)
    · cases h

theorem Expr.ownB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, Expr.ownB τ n a b = true →
    ∃ t N' j d hd b', b = .subquery t "SCALAR" [] none (.project ⟨[d], false, []⟩ [(d, b')] j) ∧ Expr.Reads V N' true a b' ∧
      Tower V N' (.singleRow hd) j ∧ d.type.sql?.isSome = true
  | 0, _, _, h => by simp [Expr.ownB] at h
  | n + 1, a, b, h => by
    unfold Expr.ownB at h
    split at h
    · contradiction
    · rename_i t k d o ns d' b' j _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h5⟩, h6⟩, h7⟩ := h
      split at h6
      · rename_i hd hj
        exact ⟨_, _, _, _, hd, _, rfl, Expr.readsB_sound hV _ h7, hj ▸ Scan.peeled_ok hV j, h5⟩
      · cases h6
    · cases h

theorem Agg.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N a b}, Agg.readsB τ n N a b = true → Agg.Reads V N a b
  | 0, _, _, _, h => by simp [Agg.readsB] at h
  | n + 1, N, .mk .., .mk .., h => by
    simp only [Agg.readsB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    rw [Expr.sameLit?_eq h1]; exact .mk (Exprs.readsB_sound hV _ h2)

theorem Aggs.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N a b}, Aggs.readsB τ n N a b = true → Aggs.Reads V N a b
  | 0, _, _, _, h => by simp [Aggs.readsB] at h
  | n + 1, N, a, b, h => by
    unfold Aggs.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact .cons (Agg.readsB_sound hV _ h2) (Aggs.readsB_sound hV _ h3)
    · cases h

theorem Wins.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, Wins.readsB τ n a b = true → Wins.Reads V a b
  | 0, _, _, h => by simp [Wins.readsB] at h
  | n + 1, a, b, h => by
    unfold Wins.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩ := h
      rw [sameFrame_eq h1]; exact .cons (.mk (Exprs.readsB_sound hV _ h2)) (Wins.readsB_sound hV _ h3)
    · cases h

theorem Sides.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, Sides.readsB τ n a b = true → Sides.Reads V a b
  | 0, _, _, h => by simp [Sides.readsB] at h
  | n + 1, a, b, h => by
    unfold Sides.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact .cons (Scan.readsB_sound hV _ h2) (Sides.readsB_sound hV _ h3)
    · cases h

theorem Entries.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, Entries.readsB τ n a b = true → Entries.Reads V a b
  | 0, _, _, h => by simp [Entries.readsB] at h
  | n + 1, a, b, h => by
    unfold Entries.readsB at h
    split at h
    · contradiction
    · exact .nil
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact .cons (Scan.readsB_sound hV _ h2) (Entries.readsB_sound hV _ h3)
    · cases h

theorem TvfArgs.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, TvfArgs.readsB τ n a b = true → TvfArgs.Reads V a b
  | 0, _, _, h => by simp [TvfArgs.readsB] at h
  | n + 1, a, b, h => by
    unfold TvfArgs.readsB at h
    split at h <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · contradiction
    · exact .nil
    · exact .scalar (Expr.readsB_sound hV _ h.1) (TvfArgs.readsB_sound hV _ h.2)
    · obtain ⟨⟨rfl, h2⟩, h3⟩ := h; exact .relation (Scan.readsB_sound hV _ h2) (TvfArgs.readsB_sound hV _ h3)
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h; exact .model (TvfArgs.readsB_sound hV _ h3)
    · cases h

theorem On.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {N a b}, On.readsB τ n N a b = true → On.Reads V N a b
  | 0, _, _, _, h => by simp [On.readsB] at h
  | n + 1, N, a, b, h => by
    unfold On.readsB at h
    split at h
    · contradiction
    · exact .none
    · exact .some (Expr.readsB_sound hV _ h)
    · cases h

theorem From.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {a b}, From.readsB τ n a b = true → From.Reads V a b
  | 0, _, _, h => by simp [From.readsB] at h
  | n + 1, a, b, h => by
    unfold From.readsB at h
    split at h
    · contradiction
    · exact .none
    · exact .some (Scan.readsB_sound hV _ h)
    · cases h

/-- **What the check accepts is related as the theorems ask.**

題名: 検査が受け入れた走査は、元の走査の変数を読む所だけを、変数のテーブルを使って書き直したものである

変数:
* `n` — 深さの上限
* `s` — 元の走査
* `s'` — 書き直した走査 -/
theorem Scan.readsB_sound (hV : Typed τ V) : ∀ (n : Nat) {s s'}, Scan.readsB τ n s s' = true → Scan.Reads V s s'
  | 0, _, _, h => by simp [Scan.readsB] at h
  | n + 1, s, s', h => by
    unfold Scan.readsB at h
    split at h <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · contradiction
    · subst h; exact .singleRow
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h5⟩ := h; exact .table (hV.none (by simpa using h5))
    · obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
      exact .filter (Scan.readsB_sound hV _ h2) (Scan.peeled_ok hV _) (Expr.readsB_sound hV _ h3) (freeOf_ok h4)
    · obtain ⟨⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩, h5⟩ := h
      exact .project (Scan.readsB_sound hV _ h2) (Scan.peeled_ok hV _) (Columns.readsB_sound hV _ h3) (freeOf_ok h4)
        fun c hc => freeOf_ok h5 _ (List.mem_map_of_mem hc)
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
      refine .join (Scan.readsB_sound hV _ h4) (Scan.peeled_ok hV _) (Scan.readsB_sound hV _ h5) (On.readsB_sound hV _ h6) (freeOf_ok h7) (freeOf_ok h8) fun i hi => ?_
      have := List.all_eq_true.1 h9 i hi
      rw [beq_iff_eq, Bool.eq_iff_iff] at this
      simpa using this
    · obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
      exact .aggregate (Scan.readsB_sound hV _ h2) (Scan.peeled_ok hV _) (Columns.readsB_sound hV _ h3) (Aggs.readsB_sound hV _ h4)
    · obtain ⟨rfl, h2⟩ := h; exact .grouping (Scan.readsB_sound hV _ h2)
    · obtain ⟨rfl, h2⟩ := h; exact .keyed (Scan.readsB_sound hV _ h2)
    · obtain ⟨⟨rfl, h2⟩, h3⟩ := h; exact .analytic (Scan.readsB_sound hV _ h2) (Wins.readsB_sound hV _ h3)
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h; exact .setOp (Sides.readsB_sound hV _ h3)
    · obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h5⟩, h6⟩, h7⟩ := h
      exact .array (From.readsB_sound hV _ h5) (Exprs.readsB_sound hV _ h6) (On.readsB_sound hV _ h7)
    · obtain ⟨⟨rfl, h2⟩, h3⟩ := h; exact .withs (Entries.readsB_sound hV _ h2) (Scan.readsB_sound hV _ h3)
    · obtain ⟨rfl, rfl⟩ := h; exact .withRef
    · obtain ⟨⟨rfl, h2⟩, h3⟩ := h; exact .recursive (Sides.readsB_sound hV _ h2) (Sides.readsB_sound hV _ h3)
    · subst h; exact .recursiveRef
    · obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h8⟩ := h; exact .tvf (TvfArgs.readsB_sound hV _ h8)
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h; exact .orderBy (Scan.readsB_sound hV _ h3)
    · obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
      rw [Expr.sameLit?_eq h2, Expr.sameLit?_eq h3]; exact .limit (Scan.readsB_sound hV _ h4)
    · obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      split at h3
      · rename_i h1 h2; exact .pivot h1 h2 (Scan.readsB_sound hV _ h3)
      · cases h3
    · obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h6⟩, h7⟩ := h
      rw [Expr.sameLits_eq h6]; exact .unpivot rfl rfl (Scan.readsB_sound hV _ h7)
    · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := h; exact .sample (Scan.readsB_sound hV _ h4)
    · cases h

end

end Flowtract.GoogleSql.Tree
