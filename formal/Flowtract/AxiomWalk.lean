import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Lean.Data.Name

/-!
# Flowtract.AxiomWalk — the axioms a declaration rests on, without a gap

`axiomsFrom` follows what one declaration refers to until nothing new is found; the verifier runs it. `axiomTable` gives the same for every declaration of a list at once;
the catalog runs it, which shows the axioms of every theorem of a project. Both are handed what the environment holds of a constant, and nothing else.

A name the environment does not know gives no list at all. It is never passed over: what it refers to would be missing.
-/

namespace Flowtract.Verify

/-- 意味: 定数 1 つについて、環境から読み取ったもの。公理であるかどうかと、その型と中身が挙げる定数。例: 中身が `propext` を使う定理では、偽と、`propext` を含む一覧。 -/
abbrev Constant := Bool × List Lean.Name

/-- 意味: 既に読み取った定数の表。同じ定数の中身を、2 度読まないためのもの。 -/
abbrev Known := Std.HashMap Lean.Name Constant

/-- 意味: 読み取った表 `known` の答え。 -/
abbrev answers (known : Known) : Lean.Name → Option Constant := fun n => known[n]?

/-- 意味: 定数 `n` についての、既に読み取ったものか、環境の答え。 -/
def lookup (look : Lean.Name → Option Constant) (known : Known) (n : Lean.Name) : Option Constant :=
  match known[n]? with
  | some c => some c
  | none => look n

/-- 意味: `work` から参照をたどって届く公理を、`found` に加える。`seen` は、もうたどった定数。環境の知らない名前に届いたときと、`steps` 歩で終わらないときは「なし」。 -/
def walk (look : Lean.Name → Option Constant) : (steps : Nat) → (work : List Lean.Name) → (seen : Std.HashSet Lean.Name) → (known : Known) → (found : List Lean.Name) →
    Option (List Lean.Name × Known)
  | _, [], _, known, found => some (found, known)
  | 0, _ :: _, _, _, _ => none
  | steps + 1, n :: work, seen, known, found =>
    if seen.contains n then walk look steps work seen known found
    else match lookup look known n with
      | none => none
      | some c => walk look steps (c.2 ++ work) (seen.insert n) (known.insertIfNew n c) (if c.1 then n :: found else found)

/-- 意味: 定理 `root` が依存する公理の、名前の順の一覧と、読み取った定数の表。決められないときは「なし」で、公理が無いこととは別である。 -/
def axiomsFrom (look : Lean.Name → Option Constant) (steps : Nat) (root : Lean.Name) (known : Known := {}) : Option (List Lean.Name × Known) :=
  (walk look steps [root] {} known []).map fun r => (r.1.mergeSort fun a b => !b.lt a, r.2)

/-- 意味: 環境 `g` で、定数 `root` から参照をたどって、定数に届くこと。`root` 自身にも届く。 -/
inductive Reaches (g : Lean.Name → Option Constant) (root : Lean.Name) : Lean.Name → Prop
  | self : Reaches g root root
  | next {a b : Lean.Name} {c : Constant} : Reaches g root a → g a = some c → b ∈ c.2 → Reaches g root b

/-- 意味: `f` の答えるものは、どれも `g` の答えと同じであること。 -/
def Within (f g : Lean.Name → Option Constant) : Prop := ∀ n c, f n = some c → g n = some c

theorem lookup_within {look g : Lean.Name → Option Constant} {known : Known} (hl : Within look g) (hk : Within (answers known) g) : Within (lookup look known) g := by
  intro n c h
  unfold lookup at h
  split at h
  · rename_i v hn; exact hk n c (hn.trans h)
  · exact hl n c h

/-- What the walk leaves: every constant it went through is known, its axioms are found, and what it refers to was gone through as well. -/
theorem walk_spec {look g : Lean.Name → Option Constant} (hl : Within look g) {root : Lean.Name} : ∀ {steps : Nat} {work : List Lean.Name} {seen : Std.HashSet Lean.Name} {known : Known}
    {found : List Lean.Name} {r : List Lean.Name × Known}, walk look steps work seen known found = some r → Within (answers known) g →
    (∀ x ∈ seen, ∃ c, g x = some c ∧ (c.1 = true → x ∈ found) ∧ ∀ y ∈ c.2, y ∈ seen ∨ y ∈ work) → (∀ x ∈ work, Reaches g root x) →
    (∀ x ∈ found, Reaches g root x ∧ ∃ c, g x = some c ∧ c.1 = true) →
    Within (answers r.2) g ∧ (∀ x ∈ r.1, Reaches g root x ∧ ∃ c, g x = some c ∧ c.1 = true) ∧
      ∃ all : Std.HashSet Lean.Name, (∀ x, x ∈ seen ∨ x ∈ work → x ∈ all) ∧ ∀ x ∈ all, ∃ c, g x = some c ∧ (c.1 = true → x ∈ r.1) ∧ ∀ y ∈ c.2, y ∈ all := by
  intro steps
  induction steps with
  | zero =>
    intro work seen known found r h hk hs hw hf
    cases work with
    | nil =>
      cases h
      exact ⟨hk, hf, seen, fun x hx => hx.elim id (nomatch ·), fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim id (nomatch ·)⟩⟩
    | cons => cases h
  | succ steps ih =>
    intro work seen known found r h hk hs hw hf
    cases work with
    | nil =>
      cases h
      exact ⟨hk, hf, seen, fun x hx => hx.elim id (nomatch ·), fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim id (nomatch ·)⟩⟩
    | cons n work =>
      rw [walk] at h
      split at h
      · rename_i hn
        have hn : n ∈ seen := hn
        obtain ⟨h1, h2, all, h3, h4⟩ := ih h hk (fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim .inl fun e =>
          (List.mem_cons.1 e).elim (fun e => .inl (e ▸ hn)) .inr⟩) (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hf
        exact ⟨h1, h2, all, fun x hx => h3 x (hx.elim .inl fun e => (List.mem_cons.1 e).elim (fun e => .inl (e ▸ hn)) .inr), h4⟩
      · split at h
        · cases h
        · rename_i c hc
          have hg := lookup_within hl hk n c hc
          have hr := hw n List.mem_cons_self
          have mem {x : Lean.Name} : x ∈ seen.insert n ↔ x = n ∨ x ∈ seen := by
            rw [Std.HashSet.mem_insert, beq_iff_eq, eq_comm]
          obtain ⟨h1, h2, all, h3, h4⟩ := ih h
            (fun x v hx => by
              unfold answers at hx
              rw [Std.HashMap.getElem?_insertIfNew] at hx
              split at hx
              · rename_i e; cases hx; rw [← eq_of_beq e.1]; exact hg
              · exact hk x v hx)
            (fun x hx => by
              rcases mem.1 hx with rfl | hx
              · exact ⟨c, hg, fun ha => by rw [ite_eq_left ha]; exact List.mem_cons_self, fun y hy => .inr (List.mem_append_left _ hy)⟩
              · obtain ⟨v, a1, a2, a3⟩ := hs x hx
                refine ⟨v, a1, fun ha => ?_, fun y hy => ?_⟩
                · split
                  · exact List.mem_cons_of_mem _ (a2 ha)
                  · exact a2 ha
                · rcases a3 y hy with e | e
                  · exact .inl (mem.2 (.inr e))
                  · rcases List.mem_cons.1 e with e | e
                    · exact .inl (mem.2 (.inl e))
                    · exact .inr (List.mem_append_right _ e))
            (fun x hx => (List.mem_append.1 hx).elim (fun e => .next hr hg e) fun e => hw x (List.mem_cons_of_mem _ e))
            (fun x hx => by
              split at hx
              · rename_i ha
                rcases List.mem_cons.1 hx with rfl | e
                · exact ⟨hr, c, hg, ha⟩
                · exact hf x e
              · exact hf x hx)
          refine ⟨h1, h2, all, fun x hx => ?_, h4⟩
          rcases hx with hx | hx
          · exact h3 x (.inl (mem.2 (.inr hx)))
          · rcases List.mem_cons.1 hx with e | e
            · exact h3 x (.inl (mem.2 (.inl e)))
            · exact h3 x (.inr (List.mem_append_right _ e))

/-- **The recorded axioms are exactly the axioms the theorem reaches.**

題名: 検証器が公理の一覧を作れたとき、その一覧は、定理から参照をたどって届く公理の全部であり、ほかのものを含まない。参照をたどって届く定数は、どれも環境にある

検証器は、一覧を作るこの定義を、そのまま実行する。環境の知らない名前に届いたときと、決めた歩数で終わらないときは、一覧を作らず、検査の失敗とする。

述べていないこと: 環境の答え `look` が、カーネルの受理した宣言のとおりであること。

変数:
* `look` — 検証器が環境から読み取る答え
* `g` — カーネルが確かめた環境の、定数の全部
* `steps` — 歩数の上限
* `root` — 定理の名前。例: `Shop.Proofs.amountsPositive`
* `known` — 前の定理について、既に読み取った定数の表
* `r` — できた一覧と、読み取った定数の表
* `a`、`c` — 定数と、環境にあるその内容 -/
theorem axiomsFrom_exact {look g : Lean.Name → Option Constant} {steps : Nat} {root : Lean.Name} {known : Known} {r : List Lean.Name × Known}
    (h : axiomsFrom look steps root known = some r) (hl : Within look g) (hk : Within (answers known) g) :
    (∀ a, a ∈ r.1 ↔ Reaches g root a ∧ ∃ c, g a = some c ∧ c.1 = true) ∧ (∀ a, Reaches g root a → ∃ c, g a = some c) ∧ Within (answers r.2) g := by
  unfold axiomsFrom at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, all, h3, h4⟩ := walk_spec hl (root := root) hw hk (fun x hx => absurd hx Std.HashSet.not_mem_empty)
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact .self) (fun x hx => nomatch hx)
  have hall : ∀ a, Reaches g root a → a ∈ all := by
    intro a ha
    induction ha with
    | self => exact h3 _ (.inr List.mem_cons_self)
    | next _ hg hb ih =>
      obtain ⟨c, hc, -, hn⟩ := h4 _ ih
      cases hc.symm.trans hg
      exact hn _ hb
  refine ⟨fun a => ?_, fun a ha => (h4 a (hall a ha)).imp fun _ h => h.1, h1⟩
  rw [List.mem_mergeSort]
  refine ⟨h2 a, fun ⟨ha, c, hc, hx⟩ => ?_⟩
  obtain ⟨v, hv, hf, -⟩ := h4 a (hall a ha)
  cases hv.symm.trans hc
  exact hf hx

/-! ## All declarations at once -/

/-- 意味: 定数ごとの、依存する公理の一覧。 -/
abbrev AxiomTable := Std.HashMap Lean.Name (List Lean.Name)

/-- 意味: 定数 `n` 自身が公理ならそれと、`n` の参照する定数について、表 `t` に今ある公理。 -/
def gathered (t : AxiomTable) (n : Lean.Name) (c : Constant) : List Lean.Name :=
  (if c.1 then [n] else []) ++ c.2.flatMap fun m => t.getD m []

/-- 意味: 定数 1 つの行に、参照する定数の行の公理を加える。2 つ目は、表が変わったかどうか。表に無い定数を参照していれば「なし」。 -/
def settleOne (r : AxiomTable × Bool) (x : Lean.Name × Constant) : Option (AxiomTable × Bool) :=
  match r.1[x.1]? with
  | none => none
  | some old =>
    if x.2.2.all r.1.contains then
      match ((gathered r.1 x.1 x.2).filter (!old.contains ·)).eraseDups with
      | [] => some r
      | new => some (r.1.insert x.1 (new ++ old), true)
    else none

/-- 意味: 定数の並び `cs` を順に 1 度ずつ見ることを、表が変わらなくなるまで、`rounds` 回まで繰り返す。 -/
def settle (cs : List (Lean.Name × Constant)) : (rounds : Nat) → AxiomTable → Option AxiomTable
  | 0, _ => none
  | k + 1, t => match cs.foldlM settleOne (t, false) with
    | none => none
    | some (t', false) => some t'
    | some (t', true) => settle cs k t'

/-- 意味: 定数の並び `cs` のどれについても、依存する公理を求めた表。並びに無い定数を参照しているときと、`rounds` 回で終わらないときは「なし」。参照される定数が先に並んでいるほど、早く終わる。 -/
def axiomTable (cs : List (Lean.Name × Constant)) (rounds : Nat) : Option AxiomTable :=
  settle cs rounds (cs.foldl (fun t x => t.insert x.1 []) {})

/-- What stays true while the table grows: a row belongs to a declaration of the list, and holds axioms that it reaches. -/
private def Held (g : Lean.Name → Option Constant) (cs : List (Lean.Name × Constant)) (t : AxiomTable) : Prop :=
  ∀ n l, t[n]? = some l → (∃ c, (n, c) ∈ cs) ∧ ∀ a ∈ l, Reaches g n a ∧ ∃ c, g a = some c ∧ c.1 = true

theorem Reaches.after {g : Lean.Name → Option Constant} {n m a : Lean.Name} {c : Constant} (hg : g n = some c) (hm : m ∈ c.2) (h : Reaches g m a) : Reaches g n a := by
  induction h with
  | self => exact .next .self hg hm
  | next _ h1 h2 ih => exact .next ih h1 h2

theorem mem_getD {t : AxiomTable} {m a : Lean.Name} (h : a ∈ t.getD m []) : ∃ l, t[m]? = some l ∧ a ∈ l := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases e : t[m]? with
  | none => rw [e] at h; cases h
  | some l => rw [e] at h; exact ⟨l, rfl, h⟩

private theorem settleOne_held {g : Lean.Name → Option Constant} {cs : List (Lean.Name × Constant)} {r r' : AxiomTable × Bool} {x : Lean.Name × Constant} (hx : g x.1 = some x.2)
    (h : settleOne r x = some r') (hr : Held g cs r.1) : Held g cs r'.1 := by
  unfold settleOne at h
  split at h
  · cases h
  rename_i old ho
  split at h
  · split at h
    · cases h; exact hr
    · rename_i new _
      cases h
      intro n l hl
      rw [Std.HashMap.getElem?_insert] at hl
      split at hl
      · rename_i e
        cases eq_of_beq e
        cases hl
        obtain ⟨h1, h2⟩ := hr _ _ ho
        refine ⟨h1, fun a ha => ?_⟩
        rcases List.mem_append.1 ha with ha | ha
        · have ha := (List.mem_filter.1 (List.mem_eraseDups.1 ha)).1
          unfold gathered at ha
          rcases List.mem_append.1 ha with ha | ha
          · split at ha
            · rename_i hc; cases List.mem_singleton.1 ha; exact ⟨.self, _, hx, hc⟩
            · cases ha
          · obtain ⟨m, hm, ha⟩ := List.mem_flatMap.1 ha
            obtain ⟨l', hl', ha⟩ := mem_getD ha
            obtain ⟨h3, h4⟩ := (hr _ _ hl').2 a ha
            exact ⟨h3.after hx hm, h4⟩
        · exact h2 a ha
      · exact hr n l hl
  · cases h

/-- A row that did not change holds everything it should. -/
private def Full (t : AxiomTable) (x : Lean.Name × Constant) : Prop :=
  ∃ l, t[x.1]? = some l ∧ (∀ m ∈ x.2.2, t.contains m = true) ∧ ∀ a ∈ gathered t x.1 x.2, a ∈ l

private theorem settleOne_still {r r' : AxiomTable × Bool} {x : Lean.Name × Constant} (h : settleOne r x = some r') (hf : r'.2 = false) : r' = r ∧ Full r.1 x := by
  unfold settleOne at h
  split at h
  · cases h
  rename_i old ho
  split at h
  · rename_i hc
    split at h
    · rename_i hn
      cases h
      refine ⟨rfl, old, ho, List.all_eq_true.1 hc, fun a ha => Classical.byContradiction fun hna => ?_⟩
      have : a ∈ ((gathered r.1 x.1 x.2).filter (!old.contains ·)).eraseDups := List.mem_eraseDups.2 (List.mem_filter.2 ⟨ha, by simpa using hna⟩)
      rw [hn] at this; cases this
    · cases h; cases hf
  · cases h

private theorem pass_still : ∀ {cs : List (Lean.Name × Constant)} {r r' : AxiomTable × Bool}, cs.foldlM settleOne r = some r' → r'.2 = false → r' = r ∧ ∀ x ∈ cs, Full r.1 x
  | [], _, _, h, _ => by cases h; exact ⟨rfl, nofun⟩
  | x :: cs, r, r', h, hf => by
    rw [List.foldlM_cons] at h
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, h3⟩ := pass_still h2 hf
    obtain ⟨rfl, h4⟩ := settleOne_still h1 hf
    exact ⟨rfl, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h4) (h3 y)⟩

private theorem pass_held {g : Lean.Name → Option Constant} {all : List (Lean.Name × Constant)} : ∀ {cs : List (Lean.Name × Constant)} {r r' : AxiomTable × Bool}, (∀ x ∈ cs, g x.1 = some x.2) →
    cs.foldlM settleOne r = some r' → Held g all r.1 → Held g all r'.1
  | [], _, _, _, h, hr => by cases h; exact hr
  | x :: cs, r, r', hg, h, hr => by
    rw [List.foldlM_cons] at h
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact pass_held (fun y hy => hg y (List.mem_cons_of_mem _ hy)) h2 (settleOne_held (hg x List.mem_cons_self) h1 hr)

private theorem settle_spec {g : Lean.Name → Option Constant} {cs : List (Lean.Name × Constant)} (hg : ∀ x ∈ cs, g x.1 = some x.2) : ∀ {k : Nat} {t r : AxiomTable},
    settle cs k t = some r → Held g cs t → Held g cs r ∧ ∀ x ∈ cs, Full r x
  | 0, _, _, h, _ => by cases h
  | k + 1, t, r, h, ht => by
    unfold settle at h
    split at h
    · cases h
    · rename_i t' e
      cases h
      obtain ⟨e', h1⟩ := pass_still e rfl
      cases e'
      exact ⟨ht, h1⟩
    · rename_i t' e
      exact settle_spec hg h (pass_held hg e ht)

private theorem start_held {g : Lean.Name → Option Constant} {all : List (Lean.Name × Constant)} : ∀ {cs : List (Lean.Name × Constant)} {t : AxiomTable}, (∀ x ∈ cs, x ∈ all) → Held g all t →
    Held g all (cs.foldl (fun t x => t.insert x.1 []) t)
  | [], _, _, h => h
  | x :: cs, t, hs, h => start_held (cs := cs) (t := t.insert x.1 []) (fun y hy => hs y (List.mem_cons_of_mem _ hy)) fun n l hl => by
    rw [Std.HashMap.getElem?_insert] at hl
    split at hl
    · rename_i e; cases eq_of_beq e; cases hl; exact ⟨⟨x.2, hs x List.mem_cons_self⟩, nofun⟩
    · exact h n l hl

/-- **The table of all declarations has the same lists as the walk from each.**

題名: 定数の並びについて公理の表を作れたとき、並びのどの定数にも行があり、その行は、定数から参照をたどって届く公理の全部であり、ほかのものを含まない

カタログは、プロジェクトの定理の公理を、この定義で一度に求める。

述べていないこと: 並びの内容 `cs` が、環境の宣言のとおりであること（仮定 `hg`）。

変数:
* `g` — 環境の、定数の全部
* `cs` — 定数と、環境にあるその内容の並び
* `rounds` — 並びを見る回数の上限
* `t` — できた表
* `x` — 並びの 1 つ。例: `Shop.amountsPositive` と、その型と中身が挙げる定数
* `a`、`c` — 定数と、環境にあるその内容 -/
theorem axiomTable_exact {g : Lean.Name → Option Constant} {cs : List (Lean.Name × Constant)} {rounds : Nat} {t : AxiomTable} (h : axiomTable cs rounds = some t)
    (hg : ∀ x ∈ cs, g x.1 = some x.2) : ∀ x ∈ cs, ∃ l, t[x.1]? = some l ∧ ∀ a, a ∈ l ↔ Reaches g x.1 a ∧ ∃ c, g a = some c ∧ c.1 = true := by
  obtain ⟨h1, h2⟩ := settle_spec hg h (start_held (fun _ h => h) fun n l hl => by simp at hl)
  intro x hx
  obtain ⟨l, hl, -⟩ := h2 x hx
  refine ⟨l, hl, fun a => ⟨(h1 _ _ hl).2 a, fun ⟨hr, c, hc, ha⟩ => ?_⟩⟩
  have key : ∀ b, Reaches g x.1 b → ∃ m, t[b]? = some m ∧ ∀ a ∈ m, a ∈ l := by
    intro b hb
    induction hb with
    | self => exact ⟨l, hl, fun _ h => h⟩
    | @next b d c' _ hc' hd ih =>
      obtain ⟨m, hm, hs⟩ := ih
      obtain ⟨⟨c2, hb⟩, -⟩ := h1 _ _ hm
      have e := hg _ hb
      dsimp only at e
      cases e.symm.trans hc'
      obtain ⟨m', hm', hin, hall⟩ := h2 _ hb
      cases hm'.symm.trans hm
      obtain ⟨m2, hm2⟩ := Option.isSome_iff_exists.1 ((Std.HashMap.isSome_getElem?_eq_contains (m := t) (a := d)).trans (hin d hd))
      refine ⟨m2, hm2, fun a ha => hs a (hall a (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, ?_⟩)))⟩
      rw [Std.HashMap.getD_eq_getD_getElem?, hm2]; exact ha
  obtain ⟨m, hm, hs⟩ := key a hr
  obtain ⟨⟨c2, hb⟩, -⟩ := h1 _ _ hm
  have e := hg _ hb
  dsimp only at e
  cases e.symm.trans hc
  obtain ⟨m', hm', -, hall⟩ := h2 _ hb
  cases hm'.symm.trans hm
  exact hs a (hall a (List.mem_append_left _ (by dsimp only; rw [ite_eq_left ha]; exact List.mem_singleton.2 rfl)))

end Flowtract.Verify
