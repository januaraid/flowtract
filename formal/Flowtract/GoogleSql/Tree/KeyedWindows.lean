import Flowtract.GoogleSql.Tree.KeyedOnce

/-!
# PARTITION BY with keys whose equal values differ

`Windows.Ev` says the scan of window functions with the equality of the documentation for the columns of PARTITION BY (`PartitionedAlike`): two INTERVALs of the same length are in one partition. It does not
mention the text the reader partitions by. `keyedWindows_all`: the scan the reader writes loses no result of it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Datum Each World)

/-- 意味: 列 `c` の 2 つの行の値が、同じ区画に入ること。FLOAT64 や INTERVAL のように、等しい値が違う値でありうる型では、公式の文書の値の等しさで比べる。NULL どうしは同じ。 -/
def samePart (c : Col) : Option Value → Option Value → Bool
  | some a, some b => if c.inexact then Datum.sameGroupOpt a b else decide (a = b)
  | none, none => true
  | _, _ => false

/-- 意味: 区画の列 `c` の、行 `r` での値。外側の問い合わせの列なら、外側の行 `o` での値。 -/
def partValue (o : Asn) (c : Col × Bool) (r : Asn) : Option Value := if c.2 then o c.1.id else r c.1.id

/-- 意味: 行 `a` と `b` の、区画のどの列の値も、同じ区画に入ること。 -/
def inOnePart (o : Asn) (by_ : List (Col × Bool)) (a b : Asn) : Bool := by_.all fun c => samePart c.1 (partValue o c a) (partValue o c b)

/-- 意味: 行を、区画の列の値が等しいとされるものどうしにまとめ、それぞれを並べたもの。NULL どうしは同じ区画。区画の指定が無ければ、すべての行が 1 つの区画。 -/
def PartitionedAlike (o : Asn) (by_ : List (Col × Bool)) (is : List OrderItem) (l : List Asn) (parts : List (List Asn)) : Prop :=
  parts.flatten.Perm l ∧ (∀ p ∈ parts, p ≠ [] ∧ (∀ a ∈ p, ∀ b ∈ p, inOnePart o by_ a b = true) ∧ Arranged o is p p) ∧ parts.Pairwise fun p q => ∀ a ∈ p, ∀ b ∈ q, inOnePart o by_ a b = false

/-- 意味: 窓関数の列を、組の並びの順に足していく。区画は、値の等しさで分ける（`PartitionedAlike`）。 -/
inductive WindowsOf.Ev (M : Meaning) (x : Ctx) (o : Asn) : List (List (Col × Bool) × List OrderItem × Col × Win) → List Asn → Except Err (List Asn) → Prop
  | nil {l} : WindowsOf.Ev M x o [] l (.ok l)
  | cons {p is w ws l parts l' res} : PartitionedAlike o p is l parts → Parts.Ev M x o is w parts (.ok l') → WindowsOf.Ev M x o ws l' res →
      WindowsOf.Ev M x o ((p, is, w) :: ws) l res
  | err {p is w ws l parts e} : PartitionedAlike o p is l parts → Parts.Ev M x o is w parts (.error e) → WindowsOf.Ev M x o ((p, is, w) :: ws) l (.error e)

/-- 意味: 区画の列で、文字列に置き換えるものに、どの行も値を持つこと。値の無い列は、どの式からも読めない。 -/
def PartsValued (gs : List WinGroup) (l : List Asn) : Prop := ∀ r ∈ l, ∀ c ∈ gs.flatMap WinGroup.inexact, ∃ v, r c.id = some v

/-- 意味: 入力 `i` の行の上の窓関数 `gs` の走査で、列 `h` を渡すものに許される結果。入力か、どれかの窓関数が失敗すれば、全体が失敗しうる。 -/
inductive Windows.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (i : Scan) (gs : List WinGroup) : Except Err (List Asn) → Prop
  | rows {l k l'} : Scan.Ev M x o i (.ok l) → PartsValued gs l → WindowsOf.Ev M x o (gs.flatMap WinGroup.flat) l (.ok k) → Delivered h k l' → Windows.Ev M x o h i gs (.ok l')
  | winErr {l e} : Scan.Ev M x o i (.ok l) → PartsValued gs l → WindowsOf.Ev M x o (gs.flatMap WinGroup.flat) l (.error e) → Windows.Ev M x o h i gs (.error e)
  | inputErr {e} : Scan.Ev M x o i (.error e) → Windows.Ev M x o h i gs (.error e)

/-! ## A window function reads its columns only -/

section
variable {M : Meaning} {x : Ctx} {o : Asn} {g : Asn → Asn} {is : List OrderItem}

/-- The columns an order reads are the same in the other row. -/
def KeepsOrder (g : Asn → Asn) (is : List OrderItem) : Prop := ∀ i ∈ is, i.correlated = false → ∀ r : Asn, g r i.col.id = r i.col.id

theorem get_keeps {i : OrderItem} (h : i.correlated = false → ∀ r : Asn, g r i.col.id = r i.col.id) (r : Asn) : Before.get o i (g r) = Before.get o i r := by
  unfold Before.get
  cases hc : i.correlated with
  | true => rfl
  | false => exact h hc r

theorem before_keeps {o : Asn} : ∀ {is : List OrderItem}, KeepsOrder g is → ∀ a b : Asn, Before o is (g a) (g b) ↔ Before o is a b
  | [], _, _, _ => .rfl
  | i :: is, h, a, b => by
    have ih := before_keeps (o := o) (is := is) (fun j hj => h j (.tail _ hj)) a b
    simp only [Before, get_keeps (o := o) (h i (.head _)), ih]

theorem precedes_keeps (h : KeepsOrder g is) (part : List Asn) (i j : Nat) : Precedes o is (part.map g) i j ↔ Precedes o is part i j := by
  unfold Precedes
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨a, h1, rfl⟩ := h1; obtain ⟨b, h2, rfl⟩ := h2
    exact ⟨a, b, h1, h2, (before_keeps h a b).1 h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨g a, g b, by rw [List.getElem?_map, h1]; rfl, by rw [List.getElem?_map, h2]; rfl, (before_keeps h a b).2 h3⟩

theorem beyond_keeps (h : KeepsOrder g is) (part : List Asn) (s : Bool) (k : Int) (i j : Nat) : Beyond o is (part.map g) s k i j ↔ Beyond o is part s k i j := by
  unfold Beyond
  constructor
  · rintro ⟨it, a, b, u, v, rfl, h1, h2, h3, h4, h5⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨a, h1, rfl⟩ := h1; obtain ⟨b, h2, rfl⟩ := h2
    rw [get_keeps (h it (.head _))] at h3 h4
    exact ⟨it, a, b, u, v, rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨it, a, b, u, v, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨it, g a, g b, u, v, rfl, by rw [List.getElem?_map, h1]; rfl, by rw [List.getElem?_map, h2]; rfl, by rw [get_keeps (h it (.head _)), h3], by rw [get_keeps (h it (.head _)), h4], h5⟩

theorem inFrame_keeps (h : KeepsOrder g is) (part : List Asn) (f : Core.Frame) (i j : Nat) : InFrame o is (part.map g) f i j ↔ InFrame o is part f i j := by
  unfold InFrame InFrame.starts InFrame.ends
  simp only [precedes_keeps h, beyond_keeps h, List.length_map]

theorem lists_same {l : List Nat} {p q : Nat → Prop} (h : ∀ j, p j ↔ q j) : Lists l p ↔ Lists l q := by
  rw [show p = q from funext fun j => propext (h j)]

theorem spotAt_keeps (h : KeepsOrder g is) (part : List Asn) (vals : List (List Value)) (fr : Option Core.Frame) (i : Nat) (s : Core.Spot) :
    SpotAt o is (part.map g) vals fr i s ↔ SpotAt o is part vals fr i s := by
  unfold SpotAt
  cases fr with
  | none => simp only [precedes_keeps h, List.length_map]
  | some f => simp only [precedes_keeps h, List.length_map, show InFrame o is (part.map g) f i = InFrame o is part f i from funext fun j => propext (inFrame_keeps h part f i j)]

theorem win_keeps {f : Win} {part : List Asn} {res : Except Err (List Value)} (h : KeepsOrder g is) (ha : ∀ k ∈ Exprs.around f.args, k.2 = false → ∀ r : Asn, g r k.1.id = r k.1.id)
    (hv : Win.Ev M x o is f part res) : Win.Ev M x o is f (part.map g) res := by
  have args : ∀ {res}, ArgRows.Ev M x o f.args part res → ArgRows.Ev M x o f.args (part.map g) res := fun h1 =>
    argRows_agree (f := id) (g := g) (fun r _ k hk hb => (ha k hk hb r).symm) (by rwa [List.map_id])
  cases hv with
  | whole h1 h2 => exact .whole (args h1) h2
  | place h1 h2 h3 h4 =>
    exact .place (args h1) h2 (by rw [List.length_map]; exact h3) fun i v e => by
      obtain ⟨s, h5, h6⟩ := h4 i v e; exact ⟨s, (spotAt_keeps h ..).2 h5, h6⟩
  | placeErr h1 h2 h3 h4 h5 => exact .placeErr (args h1) h2 (by rw [List.length_map]; exact h3) ((spotAt_keeps h ..).2 h4) h5
  | frame h1 h2 h3 h4 =>
    exact .frame (args h1) h2 (by rw [List.length_map]; exact h3) fun i v e => by
      obtain ⟨idx, used, h5, h6⟩ := h4 i v e; exact ⟨idx, used, (lists_same fun j => inFrame_keeps h ..).2 h5, h6⟩
  | frameErr h1 h2 h3 h4 h5 h6 => exact .frameErr (args h1) h2 (by rw [List.length_map]; exact h3) ((lists_same fun j => inFrame_keeps h ..).2 h4) h5 h6
  | err h1 => exact .err (args h1)

/-- The same with the column of the function added: `g'` is the other row after it. -/
theorem parts_keeps {c : Col} {f : Win} {g' : Asn → Asn} (h : KeepsOrder g is) (ha : ∀ k ∈ Exprs.around f.args, k.2 = false → ∀ r : Asn, g r k.1.id = r k.1.id)
    (hg : ∀ (r : Asn) v, g' (r.with (.of [c.id] [v])) = (g r).with (.of [c.id] [v])) : ∀ {ps : List (List Asn)} {res}, Parts.Ev M x o is (c, f) ps res →
    Parts.Ev M x o is (c, f) (ps.map (List.map g)) (res.map (List.map g'))
  | _, _, .nil => .nil
  | _, _, .cons (p := p) (vs := vs) h1 h2 => by
    have := Parts.Ev.cons (win_keeps h ha h1) (parts_keeps h ha hg h2)
    have e : List.zipWith (fun r v => r.with (.of [c.id] [v])) (p.map g) vs = (List.zipWith (fun r v => r.with (.of [c.id] [v])) p vs).map g' := by
      rw [List.zipWith_map_left, List.map_zipWith]; simp only [hg]
    rw [e, ← List.map_append] at this; exact this
  | _, _, .err h1 h2 => .err (List.mem_map_of_mem h1) (win_keeps h ha h2)

end

/-! ## The rows with the text of the group -/

/-- The row the reader's scan has in place of `r`: the columns of the input and those of the functions computed so far, and the new columns with the texts. -/
def withText (ids : List ColId) (new : List (Col × Col)) (S : List ColId) (r : Asn) : Asn := fun d =>
  if d ∈ S ∨ d ∈ ids then r d else (new.find? fun p => decide (p.2.id = d)).bind fun p => (r p.1.id).map Value.groupText

/-- The partition with the new columns. -/
def retag (new : List (Col × Col)) (w : List (Col × Bool) × List OrderItem × Col × Win) : List (Col × Bool) × List OrderItem × Col × Win :=
  (w.1.map fun c => if c.2 then c else ((new.lookup c.1).getD c.1, false), w.2)

/-- What the check of the reader and the numbers of the new columns give. -/
structure NewCols (ids : List ColId) (new : List (Col × Col)) (made : List ColId) : Prop where
  apart : ∀ p ∈ new, p.2.id ∉ ids ∧ p.2.id ∉ made
  read : ∀ p ∈ new, p.1.id ∈ ids
  exact_ : ∀ c : Col, c.inexact = false → new.lookup c = none

/-- What is known of one window function. -/
structure WinFits (ids : List ColId) (new : List (Col × Col)) (w : List (Col × Bool) × List OrderItem × Col × Win) : Prop where
  parts : ∀ c ∈ w.1, c.2 = false → c.1.id ∈ ids
  order : ∀ i ∈ w.2.1, i.correlated = false → i.col.id ∈ ids
  args : ∀ k ∈ Exprs.around w.2.2.2.args, k.2 = false → k.1.id ∈ ids
  made : w.2.2.1.id ∉ ids
  found : ∀ c ∈ w.1, c.2 = false → c.1.inexact = true → ∃ c', new.lookup c.1 = some c' ∧ new.find? (fun p => decide (p.2.id = c'.id)) = some (c.1, c')

theorem samePart_text {c : Col} (hc : c.inexact = true) (a b : Option Value) : a.map Value.groupText = b.map Value.groupText ↔ samePart c a b = true := by
  cases a <;> cases b <;> simp [samePart, hc, Core.groupText_sameGroup]

theorem samePart_exact {c : Col} (hc : c.inexact = false) (a b : Option Value) : a = b ↔ samePart c a b = true := by
  cases a <;> cases b <;> simp [samePart, hc]

theorem samePart_refl (c : Col) (a : Option Value) : samePart c a a = true := by
  cases hc : c.inexact with
  | true => exact (samePart_text hc a a).1 rfl
  | false => exact (samePart_exact hc a a).1 rfl

section
variable {M : Meaning} {x : Ctx} {o : Asn} {ids : List ColId} {new : List (Col × Col)} {made : List ColId}

theorem withText_in {S : List ColId} {d : ColId} (h : d ∈ ids) (r : Asn) : withText ids new S r d = r d := ite_eq_left (.inr h)

/-- The keys of the partition agree exactly where the values are in one partition. -/
theorem key_alike (hn : NewCols ids new made) {S : List ColId} (hS : ∀ d ∈ S, d ∈ made) (a b : Asn) : ∀ {by_ : List (Col × Bool)}, (∀ c ∈ by_, c.2 = false → c.1.id ∈ ids) →
    (∀ c ∈ by_, c.2 = false → c.1.inexact = true → ∃ c', new.lookup c.1 = some c' ∧ new.find? (fun p => decide (p.2.id = c'.id)) = some (c.1, c')) →
    (((by_.map fun c => if c.2 then c else ((new.lookup c.1).getD c.1, false)).map fun c => if c.2 then o c.1.id else withText ids new S a c.1.id) =
      ((by_.map fun c => if c.2 then c else ((new.lookup c.1).getD c.1, false)).map fun c => if c.2 then o c.1.id else withText ids new S b c.1.id) ↔ inOnePart o by_ a b = true)
  | [], _, _ => by simp [inOnePart]
  | (c, true) :: cs, h1, h2 => by
    have ih := key_alike hn hS a b (by_ := cs) (fun c m => h1 c (.tail _ m)) fun c m => h2 c (.tail _ m)
    simp only [inOnePart, List.map_cons, List.cons.injEq, List.all_cons, Bool.and_eq_true, ite_true, true_and, partValue, samePart_refl] at ih ⊢
    exact ih
  | (c, false) :: cs, h1, h2 => by
    have ih := key_alike hn hS a b (by_ := cs) (fun c m => h1 c (.tail _ m)) fun c m => h2 c (.tail _ m)
    simp only [inOnePart, List.map_cons, List.cons.injEq, List.all_cons, Bool.and_eq_true, ite_false, Bool.false_eq_true, partValue] at ih ⊢
    refine and_congr ?_ ih
    cases hc : c.inexact with
    | true =>
      obtain ⟨c', h3, h4⟩ := h2 _ (.head _) rfl hc
      have hm := List.mem_of_find?_eq_some h4
      have hv : ∀ r : Asn, withText ids new S r c'.id = (r c.id).map Value.groupText := fun r => by
        unfold withText
        rw [ite_eq_right (fun h => h.elim (fun h => (hn.apart _ hm).2 (hS _ h)) (hn.apart _ hm).1), h4]; rfl
      rw [h3]; simp only [Option.getD_some, hv]
      exact samePart_text hc _ _
    | false =>
      rw [hn.exact_ c hc]; simp only [Option.getD_none, withText_in (h1 _ (.head _) rfl)]
      exact samePart_exact hc _ _

theorem parted (hn : NewCols ids new made) {S : List ColId} (hS : ∀ d ∈ S, d ∈ made) {w : List (Col × Bool) × List OrderItem × Col × Win} (hw : WinFits ids new w) {l : List Asn}
    {ps : List (List Asn)} (h : PartitionedAlike o w.1 w.2.1 l ps) : Partitioned o (retag new w).1 w.2.1 (l.map (withText ids new S)) (ps.map (List.map (withText ids new S))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hk := fun a b => key_alike (o := o) hn hS a b hw.parts hw.found
  have hb : KeepsOrder (withText ids new S) w.2.1 := fun i hi hc r => withText_in (hw.order i hi hc) r
  refine ⟨by rw [← List.map_flatten]; exact h1.map _, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h4, h5, -, h6⟩   := h2 q hq
    refine ⟨by simpa using h4, fun a ha b hb => ?_, .refl _, ?_⟩
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact (hk a' b').2 (h5 a' ha' b' hb')
    · rw [List.pairwise_map]; exact h6.imp fun h7 h8 => h7 ((before_keeps hb _ _).1 h8)
  · rw [List.pairwise_map]
    refine h3.imp fun h4 a ha b hb e => ?_
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    have := (hk a' b').1 e
    rw [h4 a' ha' b' hb'] at this; cases this

/-- The windows on the rows with the texts have the results of the windows by the equality of values. -/
theorem windows_text (hn : NewCols ids new made) : ∀ {ws : List (List (Col × Bool) × List OrderItem × Col × Win)} {S : List ColId} {l : List Asn} {res}, (∀ d ∈ S, d ∈ made) →
    (∀ w ∈ ws, WinFits ids new w ∧ w.2.2.1.id ∈ made) → WindowsOf.Ev M x o ws l res →
    Wins.Ev M x o (ws.map (retag new)) (l.map (withText ids new S)) (res.map (List.map (withText ids new ((ws.map (·.2.2.1.id)).reverse ++ S))))
  | _, _, _, _, _, _, .nil => .nil
  | (p, is, c, f) :: ws, S, l, _, hS, hw, .cons (l' := l') (res := res) h1 h2 h3 => by
    obtain ⟨hf, hm⟩ := hw _ (.head _)
    have := windows_text hn (S := c.id :: S) (List.forall_mem_cons.2 ⟨hm, hS⟩) (fun w h => hw w (.tail _ h)) h3
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.append_assoc]
    exact .cons (parted hn hS hf h1) (step hf hm hS h2) this
  | (p, is, c, f) :: ws, S, l, _, hS, hw, .err h1 h2 => by
    obtain ⟨hf, hm⟩ := hw _ (.head _)
    exact .err (parted hn hS hf h1) (step hf hm hS h2)
where
  step {p : List (Col × Bool)} {is : List OrderItem} {c : Col} {f : Win} {S : List ColId} {ps : List (List Asn)} {res} (hf : WinFits ids new (p, is, c, f)) (hm : c.id ∈ made)
      (hS : ∀ d ∈ S, d ∈ made) (h : Parts.Ev M x o is (c, f) ps res) :
      Parts.Ev M x o is (c, f) (ps.map (List.map (withText ids new S))) (res.map (List.map (withText ids new (c.id :: S)))) := by
    refine parts_keeps (fun i hi hc r => withText_in (hf.order i hi hc) r) (fun k hk hb r => withText_in (hf.args k hk hb) r) (fun r v => funext fun d => ?_) h
    have hr : ∀ d, (r.with (.of [c.id] [v])) d = if d = c.id then some v else r d := fun d => by
      simp only [Asn.with, Asn.of, Asn.empty]; split <;> rfl
    have hr' : ∀ (r : Asn) d, (r.with (.of [c.id] [v])) d = if d = c.id then some v else r d := fun r d => by
      simp only [Asn.with, Asn.of, Asn.empty]; split <;> rfl
    rw [hr']
    by_cases hd : d = c.id
    · subst hd; rw [ite_eq_left rfl]; unfold withText; rw [ite_eq_left (.inl (.head _)), hr, ite_eq_left rfl]
    · rw [ite_eq_right hd]; unfold withText
      by_cases h1 : d ∈ S ∨ d ∈ ids
      · rw [ite_eq_left h1, ite_eq_left (h1.imp_left (.tail _)), hr, ite_eq_right hd]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h2.imp_left fun h3 => by cases h3 with | head => exact absurd rfl hd | tail _ h => exact h))]
        cases h2 : new.find? fun p => decide (p.2.id = d) with
        | none => rfl
        | some q =>
          have : q.1.id ≠ c.id := fun e => hf.made (e ▸ hn.read _ (List.mem_of_find?_eq_some h2))
          simp only [Option.bind_some, hr, ite_eq_right this]

end

/-! ## The new columns of the reader -/

theorem maxId_le {cs : List Col} {c : Col} (h : c ∈ cs) : c.id ≤ maxId cs := by
  have hm : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ n ∈ l, n ≤ l.foldl max a := fun l => by
    induction l with
    | nil => exact fun a => ⟨Nat.le_refl _, nofun⟩
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      refine ⟨by simp only [List.foldl_cons]; omega, fun n hn => ?_⟩
      rcases List.mem_cons.1 hn with rfl | hn
      · simp only [List.foldl_cons]; omega
      · exact h2 n hn
  exact (hm _ 0).2 _ (List.mem_map_of_mem h)

/-- The new columns, from the number `n` on. -/
def newCols (first n : Nat) (cs : List Col) : List (Col × Col) := (cs.zipIdx n).map fun c => (c.1, keyCol (first + c.2) c.1)

theorem newCols_mem {first : Nat} {cs : List Col} {n : Nat} {p : Col × Col} (h : p ∈ newCols first n cs) : p.1 ∈ cs ∧ first + n ≤ p.2.id ∧ p.2.type = .simple "STRING" := by
  obtain ⟨⟨c, j⟩, h1, rfl⟩ := List.mem_map.1 h
  have := List.mem_zipIdx h1
  exact ⟨this.2.2 ▸ List.getElem_mem _, Nat.add_le_add_left this.1 _, rfl⟩

theorem newCols_found {first : Nat} {c : Col} : ∀ {cs : List Col} {n : Nat}, c ∈ cs →
    ∃ c', (newCols first n cs).lookup c = some c' ∧ (newCols first n cs).find? (fun p => decide (p.2.id = c'.id)) = some (c, c')
  | a :: cs, n, h => by
    have e : newCols first n (a :: cs) = (a, keyCol (first + n) a) :: newCols first (n + 1) cs := by simp [newCols, List.zipIdx_cons]
    rw [e]
    by_cases hc : c = a
    · subst hc; exact ⟨keyCol (first + n) c, by simp, by simp⟩
    · obtain ⟨c', h1, h2⟩ := newCols_found (first := first) (cs := cs) (n := n + 1) ((List.mem_cons.1 h).resolve_left hc)
      have h3 := (newCols_mem (List.mem_of_find?_eq_some h2)).2.1
      refine ⟨c', by rw [List.lookup_cons, show (c == a) = false from beq_eq_false_iff_ne.2 hc]; exact h1, ?_⟩
      rw [List.find?_cons, show decide ((a, keyCol (first + n) a).2.id = c'.id) = false from decide_eq_false (fun e => by have h4 : first + n = c'.id := e; have h5 : first + (n + 1) ≤ c'.id := h3; omega)]
      exact h2

theorem newCols_none {first n : Nat} {c : Col} {cs : List Col} (h : c ∉ cs) : (newCols first n cs).lookup c = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  exact bne_iff_ne.2 fun (e : c = p.1) => h (e.symm ▸ (newCols_mem hp).1)

theorem of_map {f : Col × Col → Value} {d : ColId} : ∀ {new : List (Col × Col)}, Asn.of (new.map (·.2.id)) (new.map f) d = (new.find? fun p => decide (p.2.id = d)).map f
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, Asn.of, List.find?_cons]
    by_cases h : p.2.id = d
    · rw [ite_eq_left h.symm, decide_eq_true h]; rfl
    · rw [ite_eq_right (Ne.symm h), decide_eq_false h]; exact of_map

theorem keyed_flat (new : List (Col × Col)) (gs : List WinGroup) : (gs.map (·.keyed new)).flatMap WinGroup.flat = (gs.flatMap WinGroup.flat).map (retag new) := by
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext g
  obtain ⟨p, is, fs⟩ := g
  cases p <;> simp [WinGroup.keyed, WinGroup.flat, retag]

theorem mem_flat {gs : List WinGroup} {w : List (Col × Bool) × List OrderItem × Col × Win} (h : w ∈ gs.flatMap WinGroup.flat) :
    ∃ p is fs, .mk p is fs ∈ gs ∧ w.1 = p.getD [] ∧ w.2.1 = is.getD [] ∧ w.2.2 ∈ fs := by
  obtain ⟨⟨p, is, fs⟩, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨f, h3, rfl⟩ := List.mem_map.1 h2
  exact ⟨p, is, fs, h1, rfl, rfl, h3⟩

theorem delivered_only {h : Head} {k k' l : List Asn} (e : k.map (Asn.only h.ids) = k'.map (Asn.only h.ids)) (hd : Delivered h k l) : Delivered h k' l := by
  unfold Delivered at hd ⊢; rwa [← e]

section
variable {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn}

theorem texts_ok (hD : D.KeysOwn) {r : Asn} : ∀ {new : List (Col × Col)}, (∀ p ∈ new, ∃ v, r p.1.id = some v) →
    Exprs.Ev (meaning D w node) x o r (new.map fun p => groupKey (.col p.1 false)) (.ok (new.map fun p => ((r p.1.id).getD none).groupText))
  | [], _ => .nil
  | p :: ps, h => by
    obtain ⟨v, hv⟩ := h p (.head _)
    refine .cons ?_ (texts_ok hD fun q hq => h q (.tail _ hq))
    show Expr.Ev _ x o r (groupKey (.col p.1 false)) (.ok ((r p.1.id).getD none).groupText)
    rw [hv]; exact groupKey_ev hD (.col hv) rfl

/-- 題名: 値の等しい区画の列が違う値を持ちうるときの窓関数は、許される結果を 1 つも失わない

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えている名前とテーブル
* `o` — 外側の行
* `h` — 渡す列
* `i` — 入力
* `gs` — 窓関数の組
* `res` — 値の等しさで区画に分ける窓関数に許される結果 -/
theorem keyedWindows_all (hD : D.KeysOwn) {h : Head} {i : Scan} {gs : List WinGroup} (hx : gs.any (!·.inexact.isEmpty) = true) (ha : windowsApart h i.head gs = true)
    {res : Except Err (List Asn)} (hr : Windows.Ev (meaning D w node) x o h i gs res) : Scan.Ev (meaning D w node) x o (readAnalytic h i gs) res := by
  have body : ∀ {a b : Scan}, Scan.Ev (meaning D w node) x o b res → Scan.Ev (meaning D w node) x o (.keyed h a b) res := fun hb => by
    cases res with
    | ok l => refine .keyed hb ?_; split <;> first | rfl | exact .refl _
    | error e => exact .keyedErr hb
  have hs : (gs.flatMap WinGroup.reads).all i.head.ids.contains = true ∧ (gs.flatMap WinGroup.made).all (fun c => !i.head.ids.contains c.id) = true ∧
      (h.ids.all fun c => i.head.ids.contains c || ((gs.flatMap WinGroup.made).map (·.id)).contains c) = true := by
    have hq : gs.all (·.inexact.isEmpty) = false := by
      cases hq : gs.all (·.inexact.isEmpty) with
      | false => rfl
      | true => obtain ⟨g, h1, h2⟩ := List.any_eq_true.1 hx; rw [List.all_eq_true.1 hq g h1] at h2; cases h2
    unfold windowsApart at ha; rw [hq, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ha; exact ⟨ha.1.1, ha.1.2, ha.2⟩
  obtain ⟨hreads, hmade, hids⟩ := hs
  let cs := (gs.flatMap WinGroup.inexact).eraseDups
  have hcs : ∀ c, c ∈ cs ↔ c ∈ gs.flatMap WinGroup.inexact := fun c => List.mem_eraseDups
  have hne : cs.isEmpty = false := by
    obtain ⟨g, h1, h2⟩ := List.any_eq_true.1 hx
    cases hg : g.inexact with
    | nil => rw [hg] at h2; cases h2
    | cons c l =>
      have : c ∈ cs := (hcs c).2 (List.mem_flatMap.2 ⟨g, h1, by rw [hg]; exact .head _⟩)
      cases hc : cs with
      | nil => rw [hc] at this; cases this
      | cons => rfl
  let first := maxId (h.all ++ i.head.all ++ gs.flatMap fun | .mk _ _ fs => fs.map (·.1)) + 1
  let new := newCols first 0 cs
  let made := (gs.flatMap WinGroup.made).map (·.id)
  have hfirst : ∀ c ∈ h.all ++ i.head.all ++ gs.flatMap WinGroup.made, c.id < first := fun c hc => by
    have : (h.all ++ i.head.all ++ gs.flatMap fun | .mk _ _ fs => fs.map (·.1)) = h.all ++ i.head.all ++ gs.flatMap WinGroup.made := by
      congr 1
    show c.id < maxId _ + 1
    rw [this]; exact Nat.lt_succ_of_le (maxId_le hc)
  have hin : ∀ d ∈ i.head.ids, d < first := fun d hd => by
    obtain ⟨c, h1, rfl⟩ := List.mem_map.1 hd
    exact hfirst c (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.1 h1).1))
  have hread : ∀ c ∈ cs, c.inexact = true ∧ c.id ∈ i.head.ids := fun c hc => by
    obtain ⟨⟨p, is, fs⟩, h1, h2⟩ := List.mem_flatMap.1 ((hcs c).1 hc)
    obtain ⟨⟨c', b⟩, h3, h4⟩ := List.mem_filterMap.1 h2
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h4
    obtain ⟨⟨h5, h6⟩, rfl⟩ := h4
    subst h6
    exact ⟨h5, List.contains_iff_mem.1 (List.all_eq_true.1 hreads _ (List.mem_flatMap.2 ⟨_, h1, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h3, rfl⟩, rfl⟩))⟩))⟩
  have hn : NewCols i.head.ids new made := by
    refine ⟨fun p hp => ?_, fun p hp => (hread _ (newCols_mem hp).1).2, fun c hc => newCols_none fun h1 => by rw [(hread c h1).1] at hc; cases hc⟩
    have h1 : first + 0 ≤ p.2.id := (newCols_mem hp).2.1
    refine ⟨fun h2 => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hin _ h2) h1), fun h2 => ?_⟩
    obtain ⟨c, h3, h4⟩ := List.mem_map.1 h2
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfirst c (List.mem_append_right _ h3)) (h4 ▸ h1))
  have hw : ∀ v ∈ gs.flatMap WinGroup.flat, WinFits i.head.ids new v ∧ v.2.2.1.id ∈ made := fun v hv => by
    obtain ⟨p, is, fs, h1, h2, h3, h4⟩ := mem_flat hv
    have hr : ∀ d ∈ WinGroup.reads (.mk p is fs), d ∈ i.head.ids := fun d hd => List.contains_iff_mem.1 (List.all_eq_true.1 hreads _ (List.mem_flatMap.2 ⟨_, h1, hd⟩))
    have hm : v.2.2.1 ∈ gs.flatMap WinGroup.made := List.mem_flatMap.2 ⟨_, h1, List.mem_map_of_mem h4⟩
    refine ⟨⟨fun c hc hb => hr _ ?_, fun it hi hb => hr _ ?_, fun k hk hb => hr _ ?_, fun h5 => ?_, fun c hc hb hx => newCols_found ((hcs _).2 (List.mem_flatMap.2 ⟨_, h1, ?_⟩))⟩, List.mem_map_of_mem hm⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨h2 ▸ hc, by rw [hb]; rfl⟩, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨it, List.mem_filter.2 ⟨h3 ▸ hi, by rw [hb]; rfl⟩, rfl⟩))
    · obtain ⟨a, h6, h7⟩ := around_of hk
      exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨around_mem (List.mem_flatMap.2 ⟨_, h4, h6⟩) h7, by rw [hb]; rfl⟩, rfl⟩)
    · have := List.all_eq_true.1 hmade _ hm
      rw [List.contains_iff_mem.2 h5] at this; cases this
    · exact List.mem_filterMap.2 ⟨c, h2 ▸ hc, ite_eq_left ⟨hx, hb⟩⟩
  have hb : keyedAnalytic h i gs = .analytic h (.project ⟨i.head.all ++ new.map (·.2), false, []⟩ (new.map fun c => (c.2, groupKey (.col c.1 false))) i) (gs.map (·.keyed new)) := by
    unfold keyedAnalytic; exact ite_eq_right (by show ¬ cs.isEmpty = true; rw [hne]; exact nofun)
  have rows : ∀ {l : List Asn}, Scan.Ev (meaning D w node) x o i (.ok l) → PartsValued gs l →
      Scan.Ev (meaning D w node) x o (.project ⟨i.head.all ++ new.map (·.2), false, []⟩ (new.map fun c => (c.2, groupKey (.col c.1 false))) i) (.ok (l.map (withText i.head.ids new []))) := fun {l} h1 h2 => by
    let row (r : Asn) : Asn := r.with (.of (new.map (·.2.id)) (new.map fun p => ((r p.1.id).getD none).groupText))
    have h3 : ∀ {l : List Asn}, PartsValued gs l → Computed.Ev (meaning D w node) x o (new.map fun c => (c.2, groupKey (.col c.1 false))) l (.ok (l.map row)) := fun {l} hl => by
      induction l with
      | nil => exact .nil
      | cons r l ih =>
        have := Computed.Ev.cons (cs := new.map fun c => (c.2, groupKey (.col c.1 false))) (r := r) (vs := new.map fun p => ((r p.1.id).getD none).groupText)
          (by rw [List.map_map]; exact texts_ok hD fun p hp => hl r (.head _) _ ((hcs _).1 (newCols_mem hp).1)) (ih fun q hq => hl q (.tail _ hq))
        rw [List.map_map] at this; exact this
    refine .project h1 (h3 h2) ?_
    show List.Perm _ _
    have : (l.map row).map (Asn.only (Head.ids ⟨i.head.all ++ new.map (·.2), false, []⟩)) = l.map (withText i.head.ids new []) := by
      rw [List.map_map]
      refine List.map_congr_left fun r hr => funext fun d => ?_
      have hh : d ∈ Head.ids ⟨i.head.all ++ new.map (·.2), false, []⟩ ↔ d ∈ i.head.ids ∨ d ∈ new.map (·.2.id) := by
        show d ∈ (List.filter _ (i.head.all ++ _)).map _ ↔ _
        rw [List.filter_append, List.map_append, List.mem_append]
        refine or_congr .rfl ?_
        rw [List.filter_eq_self.2 (fun c hc => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc; rw [(newCols_mem hp).2.2]; decide), List.map_map]; rfl
      show (if d ∈ _ then row r d else none) = withText _ _ _ _ _
      unfold withText
      have hrow : row r d = ((new.find? fun p => decide (p.2.id = d)).map fun p => ((r p.1.id).getD none).groupText).or (r d) := by
        show (Asn.of _ _ d).or _ = _; rw [of_map]
      by_cases hd : d ∈ i.head.ids
      · rw [ite_eq_left (hh.2 (.inl hd)), ite_eq_left (.inr hd), hrow, List.find?_eq_none.2 fun p hp e => (hn.apart p hp).1 ((show p.2.id = d from of_decide_eq_true e) ▸ hd)]; rfl
      · rw [ite_eq_right (c := d ∈ [] ∨ d ∈ i.head.ids) (by simpa using hd)]
        cases hf : new.find? fun p => decide (p.2.id = d) with
        | none =>
          show _ = none
          refine ite_eq_right fun h4 => ?_
          obtain ⟨p, h5, h6⟩ := List.mem_map.1 ((hh.1 h4).resolve_left hd)
          exact absurd (decide_eq_true h6) (by simpa using List.find?_eq_none.1 hf p h5)
        | some p =>
          have h5 := List.mem_of_find?_eq_some hf
          have h6 : p.2.id = d := by simpa using List.find?_some hf
          obtain ⟨v, hv⟩ := h2 r hr _ ((hcs _).1 (newCols_mem h5).1)
          rw [ite_eq_left (hh.2 (.inr (List.mem_map.2 ⟨p, h5, h6⟩))), hrow, hf]
          simp only [Option.map_some, Option.bind_some, hv, Option.getD_some, Option.some_or]
    rw [this]
  have wins : ∀ {l : List Asn} {res}, WindowsOf.Ev (meaning D w node) x o (gs.flatMap WinGroup.flat) l res → _ := fun h1 => windows_text (S := []) hn nofun hw h1
  unfold readAnalytic
  rw [ite_eq_left hx, hb]
  refine body ?_
  cases hr with
  | rows h1 h2 h3 h4 =>
    refine .analytic (rows h1 h2) (by rw [keyed_flat]; exact wins h3) (delivered_only ?_ h4)
    rw [List.map_map]
    refine List.map_congr_left fun r _ => funext fun d => ?_
    show (if d ∈ h.ids then r d else none) = if d ∈ h.ids then withText _ _ _ r d else none
    by_cases hd : d ∈ h.ids
    · rw [ite_eq_left hd, ite_eq_left hd]
      refine (ite_eq_left ?_).symm
      rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hids d hd) with h5 | h5
      · exact .inr (List.contains_iff_mem.1 h5)
      · refine .inl (List.mem_append_left _ (List.mem_reverse.2 ?_))
        obtain ⟨c, h6, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 h5)
        obtain ⟨⟨p, is, fs⟩, h7, h8⟩ := List.mem_flatMap.1 h6
        obtain ⟨f, h9, rfl⟩ := List.mem_map.1 h8
        exact List.mem_map.2 ⟨(p.getD [], is.getD [], f), List.mem_flatMap.2 ⟨_, h7, List.mem_map_of_mem h9⟩, rfl⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
  | winErr h1 h2 h3 => exact .analyticErr (rows h1 h2) (by rw [keyed_flat]; exact wins h3)
  | inputErr h1 => exact .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl) h1)

end

end Flowtract.GoogleSql.Tree
