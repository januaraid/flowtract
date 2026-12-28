import Flowtract.GoogleSql.Tree.Settled
import Flowtract.GoogleSql.Tree.Script.AimShape
import Flowtract.GoogleSql.Tree.Script.Eval
import Flowtract.GoogleSql.Tree.Script.Undone

/-!
# Flowtract.GoogleSql.Tree.Script.Rounds — the rounds of FOR over an array of constants

`FOR x IN (SELECT … FROM UNNEST([…])) DO` is written out round by round, and the value of `x` in a round is a STRUCT of constants whose texts are taken from the parse
(`constantRows`). Nothing in the text of a round says that it is right. So the query of the FOR is given to the analyzer too, before every round. `Stmt.rounds` reads the rows from its
resolved tree, and `Original.round` the row of the statement that was written for the round. `Script.Item.effect` compares the two.

What passing means: the rows are exactly those of the query (`rounds_ev`), and the statement of the round gives the variable the STRUCT of its row and nothing else (`round_ev`). The documents say
that the order "isn't defined, unless the table expression has a top-level ORDER BY clause or UNNEST array operator" and not which order that of UNNEST is, and the pages on UNNEST say that it destroys the order of the elements. So two
or more rows are accepted only with `WITH OFFSET o ORDER BY o`, by which the query itself gives them in the order of the array; one row, or none, needs no order. For every accepted query the order is fixed (`rounds_order`), and trusted is
only that a FOR takes the rows in the order its query gives them.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: FOR の 1 回分の行。列ごとの、名前（小文字）と、型と、定数。 -/
abbrev RoundRow := List (String × Ty × Lit)

/-- 意味: 行の値。値の意味の無い定数があれば「なし」。 -/
def RoundRow.values (r : RoundRow) : Option (List Value) := r.mapM fun c => c.2.2.value?

/-- 意味: 2 つの行が、名前も型も定数も、順に同じであることの検査。`n` は深さの上限。 -/
def RoundRow.same (n : Nat) (a b : RoundRow) : Bool := sameAll (samePair sameAs (samePair sameAs (Lit.same n))) a b

theorem RoundRow.same_eq {n : Nat} {a b : RoundRow} (h : a.same n b = true) : a = b :=
  sameAll_eq (samePair_eq sameAs_eq (samePair_eq sameAs_eq (Lit.same_eq n))) h

/-- 意味: 列 `c` の値が型 `t` の定数 `l` のとき、式が `c` のフィールドを取り出すだけなら、そのフィールドの型と定数。 -/
def Expr.fieldAt (c : Col) (t : Ty) (l : Lit) : Expr → Option (Ty × Lit)
  | .getField _ (.col d false) i =>
    if d.id = c.id then match t, l with
      | .struct fs, .struct ls => (fs[i]?).bind fun f => (ls[i]?).map fun l => (f.2, l)
      | _, _ => none
    else none
  | _ => none

/-- 意味: 列 `c` に型 `t` の定数 `l` がある行での、出力の列 `o` の型と定数。`cs` は、計算する列。 -/
def cellAt (c : Col) (cs : List (Col × Expr)) (t : Ty) (l : Lit) (o : Col) : Option (Ty × Lit) :=
  match (cs.map fun x => (x.1.id, x.2)).lookup o.id with
  | some e => e.fieldAt c t l
  | none => if o.id = c.id then some (t, l) else none

/-- 意味: STRUCT の定数か、定数を並べた STRUCT の、フィールドごとの型と定数。 -/
def Expr.constants : Expr → Option (List (Ty × Lit))
  | .lit (.struct fs) (.struct ls) _ _ => if fs.length = ls.length then some ((fs.map (·.2)).zip ls) else none
  | .makeStruct _ as => as.mapM fun | .lit t l _ _ => some (t, l) | _ => none
  | _ => none

/-- 意味: 型 `t` の配列の要素 1 つを書いた式が、定数か、定数を並べた STRUCT なら、その定数。 -/
def Expr.element (t : Ty) (e : Expr) : Option Lit :=
  if e.type = t ∧ (partOf e).isNone = true then match e with
    | .lit _ l _ _ => some l
    | e => e.constants.map fun cs => .struct (cs.map (·.2))
  else none

/-- 意味: `GENERATE_ARRAY` の、解析器での名前。 -/
def generateName : String := "GoogleSQL:generate_array"

/-- The analyzer gives an array as one constant only where every element is one; a STRUCT with a NULL or with a constant that has its type written before it is none.

意味: 要素を並べた配列 `[…]` の、解析器での名前。 -/
def makeArrayName : String := "GoogleSQL:$make_array"

/-- 意味: 式が整数の定数なら、その値。 -/
def Expr.whole? : Expr → Option Int
  | .lit _ (.int i) _ _ => some i
  | _ => none

/-- 意味: 式が、定数の配列か、`Expr.element` の読める要素を並べた配列か、整数の定数についての `GENERATE_ARRAY` なら、要素の型と、要素の定数の並び。 -/
def Expr.listed : Expr → Option (Ty × List Lit)
  | .lit (.array t) (.array ls) _ _ => some (t, ls)
  | .call f (.array t) as =>
    if f.name = generateName ∧ f.safe = false then ((as.mapM Expr.whole?).bind generatedBy).map fun ds => (t, ds.map Lit.int)
    else if f.name = makeArrayName ∧ f.safe = false then (as.mapM (Expr.element t)).map fun ls => (t, ls) else none
  | _ => none

/-- 意味: 配列の式 `e` の UNNEST の、要素の列 `c` から、`cs` を計算して、`out` の列を渡す問い合わせの、行の並び。配列の順。`g` は UNNEST の、`hs` はその後の走査の、渡す列。
要素かそのフィールドを選ぶだけのものでなければ「なし」。 -/
def roundsFrom (out : List (String × Col)) (hs : List Head) (cs : List (Col × Expr)) (g : Head) (c : Col) (e : Expr) : Option (List RoundRow) :=
  e.listed.bind fun (t, ls) =>
    if c.id ∈ g.ids ∧ (∀ h ∈ hs, ∀ o ∈ out, o.2.id ∈ h.ids) ∧ (Lit.value?.all ls).isSome = true then
      ls.mapM fun l => (cs.mapM fun (x : Col × Expr) => x.2.fieldAt c t l).bind fun _ =>
        out.mapM fun o => (cellAt c cs t l o.2).map (variableKey o.1, ·)
    else none

/-- 意味: 並べ替えの項目が、列 `f` の昇順であること。 -/
def OrderItem.up (i : OrderItem) (f : Col) : Prop := i.col.id = f.id ∧ i.correlated = false ∧ i.descending = false

instance (i : OrderItem) (f : Col) : Decidable (i.up f) := inferInstanceAs (Decidable (_ ∧ _))

/-- 意味: 問い合わせが、`Expr.listed` の配列の UNNEST から、要素かそのフィールドを選ぶだけのものなら、行の並び。配列の順。`WITH OFFSET` の列は、その昇順の
`ORDER BY` にだけ使える。`ORDER BY` が無ければ、行の順は決まらないので、行が 1 つ以下のときに限る。 -/
def Stmt.rounds (q : Stmt) : Option (List RoundRow) :=
  match q.scan with
  | .project h cs (.array g none [e] [c] none none false) => (roundsFrom q.output [h] cs g c e).filter fun rs => decide (rs.length ≤ 1)
  | .orderBy h (.array g none [e] [c] (some f) none false) [i] =>
    if h.ordered = true ∧ i.up f ∧ f.id ∈ g.ids ∧ f.id ≠ c.id then roundsFrom q.output [h] [] g c e else none
  | .orderBy h (.project k cs (.array g none [e] [c] (some f) none false)) [i] =>
    if h.ordered = true ∧ i.up f ∧ f.id ∈ g.ids ∧ f.id ≠ c.id ∧ f.id ∈ k.ids ∧ f.id ∉ cs.map (·.1.id) then roundsFrom q.output [k, h] cs g c e else none
  | _ => none

/-- 意味: 変数 1 つに、定数の STRUCT を入れるだけの文なら、その行。 -/
def Original.round : Original → Option RoundRow
  | .set ⟨[_], [b], [.col d false], .project h [(c, e)] (.singleRow _)⟩ =>
    if c.id = d.id ∧ c.id ∈ h.ids ∧ b.type.sql?.isSome = true then match b.type with
      | .struct fs => (e.constants).bind fun cs => if fs.map (·.2) = cs.map (·.1) then some ((fs.map fun f => variableKey f.1).zip cs) else none
      | _ => none
    else none
  | _ => none

variable {M : Meaning} {x : Ctx} {o : Asn}

/-! ## The rows of the query -/

/-- **GENERATE_ARRAY means what it means in GoogleSQL**, for whole numbers, and so does an array that lists its elements.

意味: 関数の意味 `M` で、`GENERATE_ARRAY` を整数で呼び出すと、`generatedBy` の要素を順に並べた配列だけが返り、要素を並べた配列 `[…]` では、その要素を順に並べた配列だけが返ること。 -/
structure Generates (M : Meaning) : Prop where
  value : ∀ f t ds l res, f.name = generateName → f.safe = false → generatedBy ds = some l →
    (M.scalar f [] t (ds.map fun i => some (.int i)) res ↔ res = .ok (some (.arr (l.map fun i => some (.int i)))))
  makes : ∀ f t vs res, f.name = makeArrayName → f.safe = false → (M.scalar f [] t vs res ↔ res = .ok (some (.arr vs)))
  form : ∀ f ps rs res, f.name = generateName ∨ f.name = makeArrayName → ¬ M.form f ps rs res

theorem all_value {ls : List Lit} {vs : List Value} : Lit.value?.all ls = some vs ↔ Each (fun l v => l.value? = some v) ls vs := by
  induction ls generalizing vs with
  | nil => cases vs <;> simp [Lit.value?.all, Each]
  | cons l ls ih =>
    cases vs with
    | nil => simp [Lit.value?.all, Each, Option.bind_eq_some_iff]
    | cons v vs =>
      simp only [Lit.value?.all, Option.bind_eq_bind, Option.bind_eq_some_iff, Each, ← ih]
      constructor
      · rintro ⟨a, h1, b, h2, h3⟩; cases h3; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨v, h1, vs, h2, rfl⟩

/-- 意味: 値 `v` の列から、式が取り出すフィールドの値。 -/
def Expr.fieldIn (v : Value) : Expr → Value
  | .getField _ _ i => match v with
    | some (.struct xs) => (xs[i]?).getD none
    | _ => none
  | _ => none

theorem fieldAt_ok {c : Col} {t t' : Ty} {l l' : Lit} {e : Expr} {v : Value} (h : e.fieldAt c t l = some (t', l')) (hv : l.value? = some v) :
    l'.value? = some (e.fieldIn v) ∧ ∀ r : Asn, r c.id = some v → Settled M x o r e (e.fieldIn v) := by
  unfold Expr.fieldAt at h
  split at h
  · rename_i t0 d i
    split at h
    · rename_i hd
      split at h
      · rename_i fs ls
        obtain ⟨f, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨l1, h3, h4⟩ := Option.map_eq_some_iff.1 h2
        cases h4
        obtain ⟨xs, h5, rfl⟩ := Option.map_eq_some_iff.1 (by simpa only [Lit.value?] using hv : (Lit.value?.all ls).map (fun vs => some (.struct vs)) = some v)
        obtain ⟨u, h6, h7⟩ := (all_value.1 h5).get h3
        have e1 : (Expr.getField t0 (.col d false) i).fieldIn (some (.struct xs)) = u := by simp [Expr.fieldIn, h6]
        rw [e1]
        refine ⟨h7, fun r hr res => ?_⟩
        have hs := col_settled (M := M) (x := x) (o := o) (hd ▸ hr : r d.id = some (some (.struct xs)))
        constructor
        · intro h
          cases h with
          | getField h8 h9 => cases (hs _).1 h8; rw [h6] at h9; cases h9; rfl
          | getNull h8 => cases (hs _).1 h8
          | getBad h8 h9 => cases (hs _).1 h8; rw [h9 _ rfl] at h6; cases h6
          | getErr h8 => cases (hs _).1 h8
        · rintro rfl; exact .getField ((hs _).2 rfl) h6
      · cases h
    · cases h
  · cases h

private theorem of_none {i : ColId} : ∀ {cs : List ColId} {vs : List Value}, i ∉ cs → Asn.of cs vs i = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, v :: vs, h => by
    simp only [Asn.of, List.ne_of_not_mem_cons h, ite_false]
    exact of_none (List.not_mem_of_not_mem_cons h)

theorem lookup_of {f : Expr → Value} {i : ColId} : ∀ {cs : List (Col × Expr)}, Asn.of (cs.map (·.1.id)) (cs.map fun y => f y.2) i = ((cs.map fun y => (y.1.id, y.2)).lookup i).map f
  | [] => rfl
  | y :: cs => by
    simp only [List.map_cons, Asn.of, List.lookup_cons]
    by_cases h : i = y.1.id
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.2 h, lookup_of (cs := cs)]

/-- 意味: 要素の値が `v` の行の、出力の値。 -/
def outOf (cs : List (Col × Expr)) (out : List (String × Col)) (v : Value) : List Value :=
  out.map fun o => (((cs.map fun y => (y.1.id, y.2)).lookup o.2.id).map (Expr.fieldIn v)).getD v

theorem cell_value (M : Meaning) (x : Ctx) {c : Col} {cs : List (Col × Expr)} {t : Ty} {l : Lit} {v : Value} {o : Col} {w : Ty × Lit} (h : cellAt c cs t l o = some w) (hv : l.value? = some v) :
    w.2.value? = some ((((cs.map fun y => (y.1.id, y.2)).lookup o.id).map (Expr.fieldIn v)).getD v) := by
  unfold cellAt at h
  split at h
  · rename_i e he
    rw [he]; exact (fieldAt_ok (M := M) (x := x) (o := .empty) (t' := w.1) (l' := w.2) h hv).1
  · rename_i he
    split at h
    · cases h; rw [he]; exact hv
    · cases h

theorem out_values (M : Meaning) (x : Ctx) {c : Col} {cs : List (Col × Expr)} {t : Ty} {l : Lit} {v : Value} (hv : l.value? = some v) : ∀ {out : List (String × Col)} {r : RoundRow},
    Each (fun p z => (cellAt c cs t l p.2).map (variableKey p.1, ·) = some z) out r → r.values = some (outOf cs out v)
  | [], [], _ => rfl
  | p :: out, z :: r, h => by
    obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 h.1
    have h2 := out_values M x hv h.2
    unfold RoundRow.values at h2 ⊢
    rw [List.mapM_cons, h2]
    dsimp only
    rw [cell_value M x h1 hv]; rfl

theorem picked_settled {c : Col} {t : Ty} {l : Lit} {v : Value} (hv : l.value? = some v) {a : Asn} (ha : a c.id = some v) : ∀ {cs : List (Col × Expr)} {tls : List (Ty × Lit)},
    Each (fun y z => y.2.fieldAt c t l = some z) cs tls → Each (Settled M x o a) (cs.map (·.2)) (cs.map fun y => y.2.fieldIn v)
  | [], [], _ => trivial
  | _ :: _, z :: _, h => ⟨(fieldAt_ok (t' := z.1) (l' := z.2) h.1 hv).2 a ha, picked_settled hv ha h.2⟩

theorem out_vals {c : Col} {cs : List (Col × Expr)} {t : Ty} {l : Lit} {v : Value} {a r : Asn} (ha : a c.id = some v) : ∀ {out : List (String × Col)} {z : RoundRow},
    (∀ o ∈ out, r o.2.id = (a.with (.of (cs.map (·.1.id)) (cs.map fun y => y.2.fieldIn v))) o.2.id) →
    Each (fun p z => (cellAt c cs t l p.2).map (variableKey p.1, ·) = some z) out z → Each (fun i w => r i = some w) (out.map (·.2.id)) (outOf cs out v)
  | [], [], _, _ => trivial
  | p :: out, z :: zs, hh, h => by
    refine ⟨?_, out_vals ha (fun o ho => hh o (List.mem_cons_of_mem _ ho)) h.2⟩
    obtain ⟨w, h1, _⟩ := Option.map_eq_some_iff.1 h.1
    rw [hh p List.mem_cons_self]
    simp only [Asn.with, lookup_of (f := Expr.fieldIn v)]
    unfold cellAt at h1
    split at h1
    · rename_i e he; rw [he]; rfl
    · rename_i he
      split at h1
      · rename_i e; rw [he, e]; exact ha
      · cases h1

/-- Two lists that both belong to a third belong to each other through it. -/
theorem each_via {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {l : List α} : ∀ {m : List β} {k : List γ}, Each R l m → Each S l k →
    Each (fun b c => ∃ a, R a b ∧ S a c) m k := by
  induction l with
  | nil => intro m k h h'; cases m <;> cases k <;> first | trivial | cases h | cases h'
  | cons a l ih =>
    intro m k h h'
    cases m with
    | nil => cases h
    | cons b m => cases k with
      | nil => cases h'
      | cons c k => exact ⟨⟨a, h.1, h'.1⟩, ih h.2 h'.2⟩

theorem each_member {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
  | [], [], _, _, hb => nomatch hb
  | _ :: _, _ :: _, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h.1⟩
    · obtain ⟨a, h1, h2⟩ := each_member h.2 b hb; exact ⟨a, List.mem_cons_of_mem _ h1, h2⟩

theorem each_map2 {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} : ∀ {l : List α} {m : List β}, Each R l m →
    (∀ a ∈ l, ∀ b, R a b → S (f a) (g b)) → Each S (l.map f) (m.map g)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, i => ⟨i _ List.mem_cons_self _ h.1, each_map2 h.2 fun a ha => i a (List.mem_cons_of_mem _ ha)⟩

/-- 意味: 要素の並び `us` の UNNEST の行の並び。`c` は要素の、`off` は `WITH OFFSET` の列。 -/
def unnested (g : Head) (c : Col) (off : Option Col) (us : List Value) (k : Nat) : List Asn :=
  ((us.zipIdx k).map fun e => Asn.empty.with (.of (c.id :: (off.map (·.id)).toList) [e.1, Value.int e.2])).map (Asn.only g.ids)

theorem elements_at {g : Head} {c : Col} {off : Option Col} (hc : c.id ∈ g.ids) : ∀ (us : List Value) (k : Nat),
    Each (fun (v : Value) (a : Asn) => a c.id = some v) us (unnested g c off us k)
  | [], _ => trivial
  | _ :: us, k => ⟨by simp [Asn.only, hc, Asn.with, Asn.of], elements_at hc us (k + 1)⟩

/-- 意味: 並びの `j` 番目の行の列 `f` の値が `j` であること。 -/
def Numbered (f : Col) (A : List Asn) : Prop := ∀ (j : Nat) (a : Asn), A[j]? = some a → a f.id = some (Value.int j)

theorem unnested_numbered {g : Head} {c f : Col} (hf : f.id ∈ g.ids) (hn : f.id ≠ c.id) (us : List Value) : Numbered f (unnested g c (some f) us 0) := by
  intro j a h
  simp only [unnested, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨v, _, rfl⟩ := h
  simp [Asn.only, hf, Asn.with, Asn.of, hn]

theorem Numbered.map {f : Col} {A : List Asn} (h : Numbered f A) {G : Asn → Asn} (hG : ∀ a, G a f.id = a f.id) : Numbered f (A.map G) := by
  intro j a ha
  rw [List.getElem?_map] at ha
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
  rw [hG]; exact h j b hb

theorem int_le {a b : Nat} : Core.Value.le (Value.int a) (Value.int b) = true ↔ a ≤ b := by
  change (decide (2 < 2) || (decide (2 = 2) && (decide ((a : Int) < b) || (decide ((a : Int) = b) && decide ("" ≤ ""))))) = true ↔ _
  simp only [Nat.lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have : ("" : String) ≤ "" := Std.le_refl _
  simp only [this, and_true]
  omega

theorem before_numbered {i : OrderItem} {f : Col} (hi : i.up f) {a b : Asn} {m n : Nat} (ha : a f.id = some (Value.int m)) (hb : b f.id = some (Value.int n)) :
    Before o [i] a b ↔ m < n := by
  obtain ⟨h1, h2, h3⟩ := hi
  have e : ∀ m n : Nat, i.before (Value.int m) (Value.int n) = decide (m < n) := fun m n => by
    have h := int_le (a := n) (b := m)
    have : i.before (Value.int m) (Value.int n) = !Core.Value.le (Value.int n) (Value.int m) := by simp [OrderItem.before, Value.int, h3]
    rw [this]
    by_cases hc : n ≤ m
    · rw [h.2 hc]; simp [hc]
    · rw [Bool.eq_false_iff.2 fun hx => hc (h.1 hx)]; simp; omega
  simp only [Before, Before.get, h2, h1, Bool.false_eq_true, ite_false, ha, hb, Option.some.injEq, and_false, or_false]
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩; rw [e] at h; exact of_decide_eq_true h
  · intro h; exact ⟨_, _, rfl, rfl, by rw [e]; exact decide_eq_true h⟩

/-- 番号の付いた行を番号の昇順に並べたものは、元の並びだけであること。 -/
theorem numbered_arranged {i : OrderItem} {f : Col} (hi : i.up f) {A l k : List Asn} (hA : Numbered f A) (hl : l.Perm A) : Arranged o [i] l k ↔ k = A := by
  have num : ∀ a ∈ A, ∃ m : Nat, a f.id = some (Value.int m) := fun a ha => by
    obtain ⟨j, h⟩ := List.mem_iff_getElem?.1 ha; exact ⟨j, hA j a h⟩
  have sorted : A.Pairwise (Before o [i]) := by
    rw [List.pairwise_iff_getElem]
    intro m n hm hn hmn
    exact (before_numbered hi (hA m _ (List.getElem?_eq_getElem hm)) (hA n _ (List.getElem?_eq_getElem hn))).2 hmn
  constructor
  · rintro ⟨h1, h2⟩
    have hp := h1.trans hl
    have h3 : A.Pairwise fun a b => ¬ Before o [i] b a := by
      rw [List.pairwise_iff_getElem] at sorted ⊢
      intro m n hm hn hmn h
      have := (before_numbered hi (hA n _ (List.getElem?_eq_getElem hn)) (hA m _ (List.getElem?_eq_getElem hm))).1 h
      omega
    refine hp.eq_of_pairwise (le := fun a b => ¬ Before o [i] b a) ?_ h2 h3
    intro a b ha hb hab hba
    have hb' := hb
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (hp.subset ha)
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb'
    rw [before_numbered hi (hA n _ hn) (hA m _ hm)] at hab
    rw [before_numbered hi (hA m _ hm) (hA n _ hn)] at hba
    have : m = n := by omega
    subst this
    exact Option.some.inj (hm.symm.trans hn)
  · rintro rfl
    refine ⟨hl.symm, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro m n hm hn hmn h
    have := (before_numbered hi (hA n _ (List.getElem?_eq_getElem hn)) (hA m _ (List.getElem?_eq_getElem hm))).1 h
    omega

theorem wholes_value : ∀ {as : List Expr} {ds : List Int}, as.mapM Expr.whole? = some ds →
    (∀ a ∈ as, partOf a = none) ∧ ∀ r : Asn, Each (Settled M x o r) as (ds.map fun i => some (.int i))
  | [], ds, h => by cases h; exact ⟨fun _ h => (nomatch h), fun _ => trivial⟩
  | a :: as, ds, h => by
    rw [List.mapM_cons] at h
    obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨es, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := wholes_value h2
    unfold Expr.whole? at h1
    split at h1 <;> cases h1
    exact ⟨List.forall_mem_cons.2 ⟨rfl, h3⟩, fun r => ⟨lit_settled rfl, h4 r⟩⟩

theorem ints_value : ∀ (ds : List Int), Lit.value?.all (ds.map Lit.int) = some (ds.map fun i => some (.int i))
  | [] => rfl
  | d :: ds => by simp [Lit.value?.all, Lit.value?, ints_value ds]

theorem fields_constant {r : Asn} {e : Expr} {cs : List (Ty × Lit)} {vs : List Value} (h : e.constants = some cs) (hv : cs.mapM (·.2.value?) = some vs) :
    Settled M x o r e (some (.struct vs)) := by
  unfold Expr.constants at h
  split at h
  · rename_i fs ls _ _
    split at h
    · rename_i hl
      cases h
      refine lit_settled ?_
      have : ls.mapM Lit.value? = some vs := by
        rw [← hv]
        clear hv
        induction fs generalizing ls with
        | nil => cases ls with
          | nil => rfl
          | cons => cases hl
        | cons f fs ih => cases ls with
          | nil => cases hl
          | cons l ls => simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih ls (by simpa using hl)]
      simp [Lit.value?, all_value.2 (each_mapM.1 this)]
    · cases h
  · rename_i as
    have h1 : Each (Settled M x o r) as vs := by
      have h2 := each_mapM.1 h
      have h3 := each_mapM.1 hv
      clear h hv
      induction as generalizing cs vs with
      | nil => cases cs with
        | nil => cases vs with
          | nil => trivial
          | cons => cases h3
        | cons => cases h2
      | cons a as ih => cases cs with
        | nil => cases h2
        | cons c cs => cases vs with
          | nil => cases h3
          | cons v vs =>
            refine ⟨?_, ih h2.2 h3.2⟩
            have h4 := h2.1
            dsimp only at h4
            split at h4
            · cases h4; exact lit_settled h3.1
            · cases h4
    intro res
    constructor
    · intro h
      cases h with
      | makeStruct h => cases (exprs_settled h1 _).1 h; rfl
      | makeErr h => cases (exprs_settled h1 _).1 h
    · rintro rfl; exact .makeStruct ((exprs_settled h1 _).2 rfl)
  · cases h

theorem elements_value {t : Ty} : ∀ {as : List Expr} {ls : List Lit} {us : List Value}, as.mapM (Expr.element t) = some ls → Lit.value?.all ls = some us →
    (∀ a ∈ as, partOf a = none) ∧ ∀ r : Asn, Each (Settled M x o r) as us := by
  intro as ls us h hv
  have h1 := each_mapM.1 h
  have h2 := all_value.1 hv
  clear h hv
  induction as generalizing ls us with
  | nil => cases ls with
    | nil => cases us with
      | nil => exact ⟨by simp, fun _ => trivial⟩
      | cons => cases h2
    | cons => cases h1
  | cons a as ih => cases ls with
    | nil => cases h1
    | cons l ls => cases us with
      | nil => cases h2
      | cons u us =>
        obtain ⟨h3, h4⟩ := ih h1.2 h2.2
        have h5 : a.element t = some l := h1.1
        have h6 : l.value? = some u := h2.1
        unfold Expr.element at h5
        split at h5
        · rename_i hp
          refine ⟨List.forall_mem_cons.2 ⟨Option.isNone_iff_eq_none.1 hp.2, h3⟩, fun r => ⟨?_, h4 r⟩⟩
          split at h5
          · cases h5; exact lit_settled h6
          · obtain ⟨cs, h7, rfl⟩ := Option.map_eq_some_iff.1 h5
            unfold Lit.value? at h6
            obtain ⟨vs, h8, rfl⟩ := Option.map_eq_some_iff.1 h6
            refine fields_constant h7 ?_
            have h9 := each_mapM.2 (all_value.1 h8)
            simpa only [List.mapM_map, Function.comp_def] using h9
        · cases h5

/-- A call of one of the two functions over arguments with one value each has the value the function gives. -/
theorem listing_settled (hM : Generates M) {f : Fn} {t : Ty} {as : List Expr} {vs : List Value} {v : Value} {r : Asn} (hf : f.name = generateName ∨ f.name = makeArrayName)
    (h5 : ∀ a ∈ as, partOf a = none) (h6 : Each (Settled M x o r) as vs) (h4 : ∀ res, M.scalar f [] (.array t) vs res ↔ res = .ok v) : Settled M x o r (.call f (.array t) as) v := by
  have hs := exprs_settled h6
  have hn : f.name ∉ lazyNames := by rcases hf with h | h <;> rw [h] <;> decide
  have hn' : ∀ m ∈ lazyNames, f.name ≠ m := fun m hm e => hn (e ▸ hm)
  simp only [lazyNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
  have h7 : valueArgs as = as := List.filter_eq_self.2 fun a h => by simp [h5 a h]
  have h8 : as.filterMap partOf = [] := List.filterMap_eq_nil_iff.2 h5
  intro res
  constructor
  · intro h
    cases h with
    | call _ h9 h10 => rw [h7] at h9; cases (hs _).1 h9; rw [h8] at h10; exact (h4 _).1 h10
    | callErr _ h9 => rw [h7] at h9; cases (hs _).1 h9
    | callForm _ _ h9 => exact absurd h9 (hM.form _ _ _ _ hf)
    | conn h9 => simp [isAnd, isOr, hn'] at h9
    | connBad h9 => simp [isAnd, isOr, hn'] at h9
    | first h9 => simp [hn'] at h9
    | caseNo h9 | caseWith h9 | caseErr h9 | ifTrue h9 | ifElse h9 | ifErr h9 | ifBad h9 => simp [hn'] at h9
    | early h9 => exact absurd h9 hn
  · rintro rfl
    exact .call hn (by rw [h7]; exact (hs _).2 rfl) (by rw [h8]; exact (h4 _).2 rfl)

theorem listed_settled (hM : Generates M) {e : Expr} {t : Ty} {ls : List Lit} {us : List Value} (h : e.listed = some (t, ls)) (hv : Lit.value?.all ls = some us)
    (r : Asn) : Settled M x o r e (some (.arr us)) := by
  unfold Expr.listed at h
  split at h
  · cases h; exact lit_settled (by simp [Lit.value?, hv])
  · split at h
    · rename_i hf
      obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      obtain ⟨ds, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
      rw [ints_value] at hv
      cases hv
      obtain ⟨h5, h6⟩ := wholes_value (M := M) (x := x) (o := o) h3
      exact listing_settled hM (.inl hf.1) h5 (h6 r) fun _ => hM.value _ _ _ _ _ hf.1 hf.2 h4
    · split at h
      · rename_i hf
        obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        obtain ⟨h5, h6⟩ := elements_value (M := M) (x := x) (o := o) h1 hv
        exact listing_settled hM (.inr hf.1) h5 (h6 r) fun _ => hM.makes _ _ _ _ hf.1 hf.2
      · cases h
  · cases h

/-- 意味: 走査が、失敗せず、行の並び `A` を並べ替えたものだけを返し、`A` そのものも返しうること。 -/
def GivesAll (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (A : List Asn) : Prop :=
  (∀ res, Scan.Ev M x o s res → ∃ l, res = .ok l ∧ l.Perm A) ∧ Scan.Ev M x o s (.ok A)

private theorem delivered_perm {h : Head} {l l' : List Asn} (hd : Delivered h l l') : l'.Perm (l.map (Asn.only h.ids)) := by
  unfold Delivered at hd
  split at hd
  · rw [hd]
  · exact hd

private theorem delivered_self (h : Head) (l : List Asn) : Delivered h l (l.map (Asn.only h.ids)) := by
  unfold Delivered
  split
  · rfl
  · exact .refl _

theorem array_gives (hM : Generates M) {g : Head} {e : Expr} {c : Col} {off : Option Col} {t : Ty} {ls : List Lit} {us : List Value} (h0 : e.listed = some (t, ls))
    (h4 : Lit.value?.all ls = some us) : GivesAll M x o (.array g none [e] [c] off none false) (unnested g c off us 0) := by
  constructor
  · intro res hs
    have hv : ∀ {r res}, Expr.Ev M x o r e res → res = .ok (some (.arr us)) := fun h => (listed_settled hM h0 h4 _ _).1 h
    cases hs with
    | array h7 h8 h9 =>
      cases h7
      cases h8 with
      | cons h10 h11 h12 =>
        cases hv h10; cases h11; cases h12
        refine ⟨_, rfl, ?_⟩
        have h9 := delivered_perm h9
        simp only [Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil] at h9
        exact h9
    | arrayErr h7 h8 =>
      cases h7
      cases h8 with
      | err _ h10 => cases hv h10
      | onErr _ _ h11 => cases h11
    | input h7 _ => simp [Scan.inputs] at h7
  · refine .array .none (.cons (v := some (.arr us)) ((listed_settled hM h0 h4 _ _).2 rfl) .all .nil) ?_
    simp only [Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil]
    exact delivered_self _ _

theorem project_gives {i : Scan} {A : List Asn} {h : Head} {cs : List (Col × Expr)} {F : Asn → List Value} (hi : GivesAll M x o i A)
    (hF : ∀ a ∈ A, Each (Settled M x o a) (cs.map (·.2)) (F a)) :
    GivesAll M x o (.project h cs i) (A.map fun a => (a.with (.of (cs.map (·.1.id)) (F a))).only h.ids) := by
  have hc : ∀ l : List Asn, l.Perm A → ∀ res, Computed.Ev M x o cs l res ↔ res = .ok (l.map fun a => a.with (.of (cs.map (·.1.id)) (F a))) := fun l hl =>
    computed_settled fun a ha => exprs_settled (hF a (hl.subset ha))
  constructor
  · intro res hs
    cases hs with
    | project h1 h2 h3 =>
      obtain ⟨l, e, h4⟩ := hi.1 _ h1
      cases e
      cases (hc _ h4 _).1 h2
      refine ⟨_, rfl, (delivered_perm h3).trans ?_⟩
      rw [List.map_map]
      exact h4.map _
    | projectErr h1 h2 =>
      obtain ⟨l, e, h4⟩ := hi.1 _ h1
      cases e
      cases (hc _ h4 _).1 h2
    | input h1 h2 =>
      simp only [Scan.inputs, List.mem_singleton] at h1
      subst h1
      obtain ⟨_, e, _⟩ := hi.1 _ h2
      cases e
  · refine .project hi.2 ((hc A (.refl _) _).2 rfl) ?_
    have := delivered_self h (A.map fun a => a.with (.of (cs.map (·.1.id)) (F a)))
    rwa [List.map_map] at this

/-- `WITH OFFSET` の列の昇順の `ORDER BY` が返すのは、配列の順の並びだけであること。 -/
theorem order_gives {i : Scan} {A : List Asn} {h : Head} {it : OrderItem} {f : Col} (ho : h.ordered = true) (hi : GivesAll M x o i A) (hu : it.up f) (hA : Numbered f A)
    (res : Except Err (List Asn)) : Scan.Ev M x o (.orderBy h i [it]) res ↔ res = .ok (A.map (Asn.only h.ids)) := by
  constructor
  · intro hs
    cases hs with
    | orderBy h1 h2 h3 =>
      obtain ⟨l, e, h4⟩ := hi.1 _ h1
      cases e
      cases (numbered_arranged hu hA h4).1 h2
      unfold Delivered at h3
      rw [ho] at h3
      exact congrArg _ h3
    | input h1 h2 =>
      simp only [Scan.inputs, List.mem_singleton] at h1
      subst h1
      obtain ⟨_, e, _⟩ := hi.1 _ h2
      cases e
  · rintro rfl
    exact .orderBy hi.2 ((numbered_arranged hu hA (.refl _)).2 rfl) (delivered_self _ _)

theorem stmt_gives {T : Tables} {q : Stmt} {A : List Asn} {vs : List (List Value)} (hi : GivesAll M (.mk T []) .empty q.scan A)
    (hv : A.mapM (Asn.vals · (q.output.map (·.2.id))) = some vs) (res : Except Err (List (List Value))) :
    Stmt.Ev M T q res ↔ ∃ K, res = .ok K ∧ K.Perm vs := by
  constructor
  · intro hs
    cases hs with
    | rows h1 h2 h3 =>
      obtain ⟨l, e, h4⟩ := hi.1 _ h1
      cases e
      obtain ⟨W, h5, h6⟩ := Each.perm h4.symm (each_mapM.1 hv)
      cases Option.some.inj (h2.symm.trans (each_mapM.2 h6))
      exact ⟨_, rfl, h3.trans h5.symm⟩
    | err h1 => obtain ⟨_, e, _⟩ := hi.1 _ h1; cases e
  · rintro ⟨K, rfl, hK⟩
    exact .rows hi.2 hv hK

/-- 意味: 行から、`cs` が計算する値。 -/
def fieldsOf (c : Col) (cs : List (Col × Expr)) (a : Asn) : List Value := cs.map fun y => y.2.fieldIn ((a c.id).getD none)

theorem roundsFrom_values (M : Meaning) (x : Ctx) (o : Asn) {out : List (String × Col)} {hs : List Head} {cs : List (Col × Expr)} {g : Head} {c : Col} {e : Expr} {rs : List RoundRow}
    (h : roundsFrom out hs cs g c e = some rs) : ∃ t ls us vs, e.listed = some (t, ls) ∧ Lit.value?.all ls = some us ∧ rs.mapM RoundRow.values = some vs ∧ c.id ∈ g.ids ∧
      (∀ h ∈ hs, ∀ o ∈ out, o.2.id ∈ h.ids) ∧ ∀ l : List Asn, Each (fun (v : Value) (a : Asn) => a c.id = some v) us l →
        (∀ a ∈ l, Each (Settled M x o a) (cs.map (·.2)) (fieldsOf c cs a)) ∧
        ∀ G : Asn → Asn, (∀ a, ∀ o ∈ out, G a o.2.id = (a.with (.of (cs.map (·.1.id)) (fieldsOf c cs a))) o.2.id) →
          (l.map G).mapM (Asn.vals · (out.map (·.2.id))) = some vs := by
  unfold roundsFrom at h
  obtain ⟨⟨t, ls⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i hg
    obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨us, h4⟩ := Option.isSome_iff_exists.1 h3
    have h5 := all_value.1 h4
    have h6 := each_mapM.1 h
    have rowOf : ∀ v ∈ us, ∃ (l : Lit) (tls : List (Ty × Lit)) (r : RoundRow), l.value? = some v ∧ Each (fun y z => y.2.fieldAt c t l = some z) cs tls ∧
        Each (fun p z => (cellAt c cs t l p.2).map (variableKey p.1, ·) = some z) out r := by
      intro v hv
      obtain ⟨r, _, l, h7, h8⟩ := each_member (each_flip (each_via h5 h6)) v hv
      obtain ⟨tls, h9, h10⟩ := Option.bind_eq_some_iff.1 h8
      exact ⟨l, tls, r, h7, each_mapM.1 h9, each_mapM.1 h10⟩
    refine ⟨t, ls, us, us.map (outOf cs out), h0, h4, ?_, h1, h2, fun l hl => ⟨fun a ha => ?_, fun G hG => ?_⟩⟩
    · rw [each_mapM, ← List.map_id rs]
      refine each_map2 (each_flip (each_via h5 h6)) ?_
      rintro r _ v ⟨l, h7, h8⟩
      obtain ⟨tls, _, h10⟩ := Option.bind_eq_some_iff.1 h8
      exact out_values M x h7 (each_mapM.1 h10)
    · obtain ⟨v, hv, hav⟩ := each_member hl a ha
      obtain ⟨l', tls, r, h7, h8, _⟩ := rowOf v hv
      simp only [fieldsOf, hav, Option.getD_some]
      exact picked_settled h7 hav h8
    · rw [each_mapM]
      refine each_flip (each_map2 hl ?_)
      intro v hv a hav
      obtain ⟨l', tls, r, h7, _, h9⟩ := rowOf v hv
      unfold Asn.vals
      rw [each_mapM]
      refine out_vals hav (fun o ho => ?_) h9
      simpa only [fieldsOf, hav, Option.getD_some] using hG a o ho
  · cases h

theorem perm_short {β : Type} {l k : List β} (h : l.Perm k) (hk : k.length ≤ 1) : l = k := by
  match k, hk with
  | [], _ => exact h.eq_nil
  | [_], _ => exact List.perm_singleton.1 h

/-- 意味: `vs` が、走査 `s` の返す行の並びで、その順も含めて 1 つに決まること。 -/
def ReadsAs (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (out : List (String × Col)) (vs : List (List Value)) : Prop :=
  ∃ A, GivesAll M x o s A ∧ A.mapM (Asn.vals · (out.map (·.2.id))) = some vs ∧ ∀ res, Scan.Ev M x o s res → res = .ok A

theorem rounds_read (hM : Generates M) {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) :
    ∃ vs, rs.mapM RoundRow.values = some vs ∧ ReadsAs M x o q.scan q.output vs := by
  obtain ⟨out, scan, ar⟩ := q
  unfold Stmt.rounds at h
  dsimp only at h ⊢
  split at h
  · rename_i hd cs g e c
    obtain ⟨h, hn⟩ := Option.filter_eq_some_iff.1 h
    obtain ⟨t, ls, us, vs, h0, h1, h2, h3, h4, h5⟩ := roundsFrom_values M x o h
    obtain ⟨h6, h7⟩ := h5 _ (elements_at (off := none) h3 us 0)
    have h8 := project_gives (h := hd) (array_gives (M := M) (x := x) (o := o) hM h0 h1) h6
    have h9 := h7 (fun a => (a.with (.of (cs.map (·.1.id)) (fieldsOf c cs a))).only hd.ids) fun a o ho => by simp only [Asn.only, h4 hd (List.mem_singleton.2 rfl) o ho, ite_true]
    refine ⟨vs, h2, _, h8, h9, fun res hr => ?_⟩
    obtain ⟨A, rfl, hA⟩ := h8.1 res hr
    rw [perm_short hA (by rw [Core.Each.length (each_mapM.1 h9), ← Core.Each.length (each_mapM.1 h2)]; exact of_decide_eq_true hn)]
  · rename_i hd g e c f i
    split at h
    · rename_i hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      obtain ⟨t, ls, us, vs, h0, h1, h2, h3, h4, h5⟩ := roundsFrom_values M x o h
      obtain ⟨_, h7⟩ := h5 _ (elements_at (off := some f) h3 us 0)
      have h8 := order_gives (M := M) (x := x) (o := o) c1 (array_gives hM h0 h1) c2 (unnested_numbered c3 c4 us)
      refine ⟨vs, h2, _, ⟨fun res hr => ⟨_, (h8 res).1 hr, .refl _⟩, (h8 _).2 rfl⟩, h7 _ fun a o ho => ?_, fun res hr => (h8 res).1 hr⟩
      simp [Asn.only, h4 hd (List.mem_singleton.2 rfl) o ho, Asn.with, Asn.of, Asn.empty]
    · cases h
  · rename_i hd k cs g e c f i
    split at h
    · rename_i hc
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      obtain ⟨t, ls, us, vs, h0, h1, h2, h3, h4, h5⟩ := roundsFrom_values M x o h
      obtain ⟨h6, h7⟩ := h5 _ (elements_at (off := some f) h3 us 0)
      have h8 := order_gives (M := M) (x := x) (o := o) (h := hd) c1 (project_gives (h := k) (array_gives hM h0 h1) h6) c2
        ((unnested_numbered c3 c4 us).map fun a => by simp only [Asn.only, c5, ite_true, Asn.with, of_none c6, Option.none_or])
      rw [List.map_map] at h8
      refine ⟨vs, h2, _, ⟨fun res hr => ⟨_, (h8 res).1 hr, .refl _⟩, (h8 _).2 rfl⟩, h7 _ fun a o ho => ?_, fun res hr => (h8 res).1 hr⟩
      simp only [Function.comp, Asn.only, h4 hd (by simp) o ho, h4 k (by simp) o ho, ite_true]
    · cases h
  · cases h

/-- 題名: FOR の問い合わせが返す行は、解析の結果から読んだ定数の行の並びと、行の順序を除いて同じで、失敗することは無い

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `q` — FOR の問い合わせ
* `rs` — 読んだ行の並び -/
theorem rounds_ev (hM : Generates M) {T : Tables} {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) :
    ∃ vs, rs.mapM RoundRow.values = some vs ∧ ∀ res, Stmt.Ev M T q res ↔ ∃ K, res = .ok K ∧ K.Perm vs := by
  obtain ⟨vs, h1, A, h2, h3, _⟩ := rounds_read (x := .mk T []) (o := .empty) hM h
  exact ⟨vs, h1, stmt_gives h2 h3⟩

/-- 題名: 受け付けた FOR の問い合わせは、読んだ定数の行の並びを、いつも、その順のとおりに返す

行が 2 つ以上なら、問い合わせは `WITH OFFSET` の列の順に並べたものである。

変数:
* `M` — 関数の意味
* `x` — 読むテーブル
* `q` — FOR の問い合わせ
* `rs` — 読んだ行の並び
* `l` — 問い合わせの走査が渡す行の並び -/
theorem rounds_order (hM : Generates M) {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs)
    {l : List Asn} (hl : Scan.Ev M x .empty q.scan (.ok l)) : ∃ vs, rs.mapM RoundRow.values = some vs ∧ l.mapM (Asn.vals · (q.output.map (·.2.id))) = some vs := by
  obtain ⟨vs, h1, A, _, h3, h4⟩ := rounds_read (x := x) (o := .empty) hM h
  cases h4 _ hl
  exact ⟨vs, h1, h3⟩

/-! ## The statement of a round -/

theorem project_single {h : Head} {ps : List (Col × Expr)} {i : Scan} {r : Asn} {vs : List Value} (hi : ∀ res, Scan.Ev M x o i res ↔ res = .ok [r])
    (hs : ∀ res, Exprs.Ev M x o r (ps.map (·.2)) res ↔ res = .ok vs) (res : Except Err (List Asn)) :
    Scan.Ev M x o (.project h ps i) res ↔ res = .ok [(r.with (.of (ps.map (·.1.id)) vs)).only h.ids] := by
  have hc := computed_settled (M := M) (x := x) (o := o) (cs := ps) (f := fun _ => vs) (l := [r]) (by simpa using hs)
  constructor
  · intro hv
    cases hv with
    | project h1 h2 h3 =>
      cases (hi _).1 h1
      cases (hc _).1 h2
      unfold Delivered at h3
      split at h3
      · rw [h3]; rfl
      · rw [List.perm_singleton.1 h3]
    | projectErr h1 h2 => cases (hi _).1 h1; cases (hc _).1 h2
    | input h1 h2 => rw [Scan.inputs, List.mem_singleton] at h1; subst h1; cases (hi _).1 h2
  · rintro rfl
    refine .project ((hi _).2 rfl) ((hc _).2 rfl) ?_
    unfold Delivered; split
    · rfl
    · exact .refl _

/-- 題名: FOR の 1 回分のために書いた文は、変数に、読んだ行の定数を並べた STRUCT を入れ、ほかの結果は無い

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `a` — 変数に値を入れる文
* `r` — 読んだ行
* `vs` — 行の値 -/
theorem round_ev {T : Tables} {a : Assign} {r : RoundRow} {vs : List Value} (h : (Original.set a).round = some r) (hv : r.values = some vs) :
    ∀ res, Stmt.Ev M T a.query res ↔ res = .ok [[some (.struct vs)]] := by
  unfold Original.round at h
  split at h
  · rename_i t b d hd c e k ha
    cases ha
    split at h
    · rename_i hg
      obtain ⟨h1, h2, h3⟩ := hg
      split at h
      · rename_i fs hb
        obtain ⟨cs, h4, h5⟩ := Option.bind_eq_some_iff.1 h
        split at h5
        · rename_i hl
          cases h5
          have hv : cs.mapM (·.2.value?) = some vs := by
            rw [← hv]
            unfold RoundRow.values
            have : fs.length = cs.length := by simpa using congrArg List.length hl
            clear hl h h4 hv hb
            induction fs generalizing cs with
            | nil => cases cs with
              | nil => rfl
              | cons => cases this
            | cons f fs ih => cases cs with
              | nil => cases this
              | cons c cs => simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih cs (by simpa using this)]
          have hs := fields_constant (M := M) (x := .mk T []) (o := .empty) (r := .empty) h4 hv
          have h6 := project_single (M := M) (x := .mk T []) (o := .empty) (h := hd) (ps := [(c, e)]) (i := .singleRow k) (r := .empty) (fun _ => single_ok)
            (vs := [some (.struct vs)]) (exprs_settled ⟨hs, trivial⟩)
          have hb' : ((⟨[b], false, []⟩ : Head)).ids = [b.id] :=
            AllKept.ids (cs := [b]) fun c hc => by rw [List.mem_singleton.1 hc]; exact h3
          have h7 := project_single (h := ⟨[b], false, []⟩) (ps := [(b, .col d false)]) h6 (vs := [some (.struct vs)])
            (exprs_settled ⟨col_settled (by simp [Asn.only, Asn.with, Asn.of, ← h1, h2]), trivial⟩)
          have h8 : ∀ r : Asn, [(r.with (.of [b.id] [some (.struct vs)])).only [b.id]].mapM (Asn.vals · [b.id]) = some [[some (.struct vs)]] := fun r => by
            simp [Asn.vals, Asn.only, Asn.with, Asn.of]
          intro res
          constructor
          · intro h
            cases h with
            | rows h9 h10 h11 =>
              cases (h7 _).1 h9
              rw [hb'] at h10
              cases (h8 _).symm.trans h10
              rw [List.perm_singleton.1 h11]
            | err h9 => cases (h7 _).1 h9
          · rintro rfl
            exact .rows ((h7 _).2 rfl) (by rw [hb']; exact h8 _) (.refl _)
        · cases h5
      · cases h
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree
