import Flowtract.GoogleSql.Tree.Script.NodeWorlds
import Flowtract.GoogleSql.Tree.Script.ReferenceSim
import Flowtract.Translate.Losses
import Flowtract.Translate.StepBranches

/-!
# Flowtract.Translate.ReferenceGone — rows that are gone in the written run, and what a goal lets go

The written script may lose rows at any time (`Reference.World.gone`). A goal lets rows go where the list that is verified has a place for it, and only rows that are old enough at the moment of that place (`Lapsing`). `Overdue` says
what is asked of `gone`: only rows of a table with an expiration, and only past their age. `lapsing_gone` leads from there to `Lapsing`, for the times that a written run gives the statements: a place that Flowtract adds has the time of the next
statement that was read, and behind the last one the time of the end of the run.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Perish Meaning Command Target Fading Decls goneBefore gapsOf)
open GoogleSql.Core (RunWorld)

/-- 意味: ノードごとの時刻 `τ` が、検証の対象にした文の順に後戻りしないこと。`names` は、そのすべての文のノードの名前で、Flowtract の加えた文のものも含む。 -/
def Rising (names : List String) (τ : String → Nat) : Prop := (names.map τ).Pairwise (· ≤ ·)

/-- **A time for every statement of the list, from those of the statements that were read.** A statement that Flowtract made or added has the time of the next one that was read, and behind the last one the time of that.

意味: 番号と時刻の組の並び `l` から決めた、番号 `j` の文の時刻。`j` 以後の最初の組の時刻で、無ければ、最後の組の時刻。組が 1 つも無ければ `d`。 -/
def timeAt : List (Nat × Nat) → (d j : Nat) → Nat
  | [], d, _ => d
  | x :: l, _, j => if j ≤ x.1 then x.2 else timeAt l x.2 j

theorem timeAt_le : ∀ {l : List (Nat × Nat)} {d j : Nat}, (d :: l.map (·.2)).Pairwise (· ≤ ·) → d ≤ timeAt l d j
  | [], _, _, _ => Nat.le_refl _
  | x :: l, d, j, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have h1 := h1 x.2 List.mem_cons_self
    unfold timeAt
    split
    · exact h1
    · exact Nat.le_trans h1 (timeAt_le h2)

theorem timeAt_mono : ∀ {l : List (Nat × Nat)} {d i j : Nat}, (d :: l.map (·.2)).Pairwise (· ≤ ·) → i ≤ j → timeAt l d i ≤ timeAt l d j
  | [], _, _, _, _, _ => Nat.le_refl _
  | x :: l, d, i, j, h, hij => by
    have h2 := (List.pairwise_cons.1 h).2
    unfold timeAt
    split <;> split
    · exact Nat.le_refl _
    · exact timeAt_le h2
    · omega
    · exact timeAt_mono h2 hij

theorem timeAt_at : ∀ {l : List (Nat × Nat)} {d : Nat}, (l.map (·.1)).Pairwise (· < ·) → ∀ x ∈ l, timeAt l d x.1 = x.2
  | y :: l, d, h, x, hx => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold timeAt
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ite_eq_left (Nat.le_refl _)
    · rw [ite_eq_right (Nat.not_le.2 (h1 _ (List.mem_map_of_mem hx)))]
      exact timeAt_at h2 x hx

/-- Between two statements of which none was read there is one time. -/
theorem timeAt_same : ∀ {l : List (Nat × Nat)} {d i j : Nat}, i ≤ j → (∀ x ∈ l, i ≤ x.1 → j ≤ x.1) → timeAt l d i = timeAt l d j
  | [], _, _, _, _, _ => rfl
  | x :: l, d, i, j, hij, h => by
    unfold timeAt
    by_cases hi : i ≤ x.1
    · rw [ite_eq_left hi, ite_eq_left (h x List.mem_cons_self hi)]
    · rw [ite_eq_right hi, ite_eq_right fun hj => hi (Nat.le_trans hij hj)]
      exact timeAt_same hij fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem timeAt_last {N e : Nat} : ∀ {l : List (Nat × Nat)} {d j : Nat}, j ≤ N → (∀ x ∈ l, x.1 < j) → timeAt (l ++ [(N, e)]) d j = e
  | [], _, _, hj, _ => ite_eq_left hj
  | x :: l, _, _, hj, h => by
    rw [List.cons_append]; unfold timeAt
    rw [ite_eq_right (Nat.not_le.2 (h x List.mem_cons_self))]
    exact timeAt_last hj fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **What is asked of the rows that expire**: they belong to a table with an expiration, and are past their age. The answer prints it as `Adapter.expirationPremise`.

意味: 書かれたスクリプトの周りで、時刻までに期限によって消えていてよい行 `gone` について、次が成り立つこと。
* 変数の値ではなく、行が期限で消えうるテーブル `L` のものである
* その時刻の世界で、検証の対象にした並び `all` が、そのテーブルの行を消すときの期限を過ぎていると言える（`GoogleSql.Tree.Fading.May`）
* 1 つの時刻の世界では、どのノードの現在の時刻も同じである -/
def Overdue (L : String → Prop) (all : List Command) (world : Nat → Nat → String → GoogleSql.Core.World) (gone : Nat → String → List GoogleSql.Core.Value → Prop) : Prop :=
  ∀ j n r, gone j n r → GoogleSql.Tree.ofVariable n = false ∧ L n ∧ (∀ i k m k' m', (world i k m).env.now = (world i k' m').env.now) ∧
    ∀ (t : Target) (f : Fading), t.loseRows f ∈ all → t.name = n → ∀ k m, f.May (world j k m).env.now (GoogleSql.Tree.store r)

/-- The meaning of the functions tells the current time. -/
theorem now_told {D : Decls} (hD : GoogleSql.Tree.Aging.Free D) {w w' : GoogleSql.Core.World} {n n' : String} {u u' : Nat} (h : (GoogleSql.Tree.meaning D w n).on u = (GoogleSql.Tree.meaning D w' n').on u') :
    w.env.now = w'.env.now := by
  have key : ∀ (w : GoogleSql.Core.World) (n : String) (v : Except GoogleSql.Core.Err GoogleSql.Core.Value),
      (GoogleSql.Tree.meaning D w n).scalar (GoogleSql.Tree.builtin "current_timestamp") [] (.simple "TIMESTAMP") [] v ↔ v = .ok (some (.timestamp w.env.now)) := fun w n v => by
    have e1 : GoogleSql.Tree.scalarCallee D (GoogleSql.Tree.builtin "current_timestamp") = none := hD.of _ (by decide)
    have e2 : GoogleSql.Tree.freshOf (GoogleSql.Tree.builtin "current_timestamp").name = none := by decide +kernel
    have e3 : GoogleSql.Tree.calledFor (GoogleSql.Tree.builtin "current_timestamp") [] (GoogleSql.Tree.Ty.simple "TIMESTAMP").sql? 0 = some (.fn .now) := by decide +kernel
    simp only [GoogleSql.Tree.meaning, e1, e2, List.length_nil, e3, Option.some.injEq, exists_eq_left']
    rfl
  have c : (GoogleSql.Tree.meaning D w' n').scalar = (GoogleSql.Tree.meaning D w n).scalar := (congrArg Meaning.scalar h).symm
  have := (key w n _).2 rfl
  rw [← c] at this
  have := (key w' n' _).1 this
  simpa using this

/-- Rows gone before the next statement of a list belong to one of the statements that follow, behind parts of it only, or to the end. -/
theorem goneBefore_cases {G : Meaning → Perish} {last : Perish} {n : String} {r : List GoogleSql.Core.Value} : ∀ {cs : List (Meaning × Command)}, goneBefore G last cs n r →
    (∃ (a : Nat) (x : Meaning × Command), cs[a]? = some x ∧ G x.1 n r ∧ ∀ b < a, ∃ y : Meaning × Command, cs[b]? = some y ∧ y.2.isBeside = true) ∨ (last n r ∧ ∀ y ∈ cs, y.2.isBeside = true)
  | [], h => .inr ⟨h, nofun⟩
  | (M, c) :: cs, .inl h => .inl ⟨0, _, rfl, h, nofun⟩
  | (M, c) :: cs, .inr ⟨hc, h⟩ => by
    rcases goneBefore_cases h with ⟨a, x, h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine .inl ⟨a + 1, x, h1, h2, fun b hb => ?_⟩
      match b with
      | 0 => exact ⟨_, rfl, hc⟩
      | b + 1 => exact h3 b (Nat.lt_of_succ_lt_succ hb)
    · exact .inr ⟨h1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hc) (h2 y)⟩

theorem Overdue.mono {L L' : String → Prop} {all : List Command} {world : Nat → Nat → String → GoogleSql.Core.World} {gone gone' : Nat → String → List GoogleSql.Core.Value → Prop} (h : Overdue L all world gone)
    (hL : ∀ n, L n → L' n) (hg : ∀ j n r, gone' j n r → gone j n r) : Overdue L' all world gone' :=
  fun j n r hr => have a := h j n r (hg j n r hr); ⟨a.1, hL n a.2.1, a.2.2⟩

/-- **The third part of `Overdue` is a choice, and no premise about a run.** Whoever takes the worlds from a run takes the clock of a world from its time alone; then the third part holds, and what is asked of the rows is all that is left.

題名: 時刻ごとに 1 つの時計から作った世界では、期限について求めることは、消える行についてのことだけである

変数:
* `clock` — 時刻ごとの時計。`h`: 世界の時計が、その時刻の時計であること
* `L`、`all`、`world`、`gone` — `Overdue` のとおり -/
theorem overdue_clock {L : String → Prop} {all : List Command} {world : Nat → Nat → String → GoogleSql.Core.World} {gone : Nat → String → List GoogleSql.Core.Value → Prop} {clock : Nat → GoogleSql.Core.Clock}
    (h : ∀ j k n, (world j k n).env.toClock = clock j) (hr : ∀ j n r, gone j n r → GoogleSql.Tree.ofVariable n = false ∧ L n ∧ ∀ (t : Target) (f : Fading), t.loseRows f ∈ all → t.name = n → f.May (clock j).now (GoogleSql.Tree.store r)) :
    Overdue L all world gone := fun j n r hg =>
  have now : ∀ i k m, (world i k m).env.now = (clock i).now := fun i k m => congrArg GoogleSql.Core.Clock.now (h i k m)
  have a := hr j n r hg
  ⟨a.1, a.2.1, fun i k m k' m' => (now i k m).trans (now i k' m').symm, fun t f ht hn k m => now j k m ▸ a.2.2 t f ht hn⟩

theorem gapsOf_at {G : Meaning → Perish} {last g : Perish} : ∀ {cs : List (Meaning × Command)} {i : Nat}, (gapsOf G last cs)[i]? = some g → g = goneBefore G last (cs.drop (i + 1))
  | _ :: _, 0, h => (Option.some.inj h).symm
  | _ :: cs, _ + 1, h => gapsOf_at (cs := cs) h

/-- 意味: 時刻 `world j` のどれかの世界の意味に、その時刻までに消えていてよい行を付けたもの。 -/
def goneAt (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (gone : Nat → String → List GoogleSql.Core.Value → Prop) (M : Meaning) (n : String) (r : List GoogleSql.Core.Value) : Prop :=
  ∃ j k m u, M = (GoogleSql.Tree.meaning D (world j k m) m).on u ∧ gone j n r

/-- **What is gone in the written run, a goal lets go.**

題名: 期限を過ぎた行だけが消えるなら、書かれた実行の時刻を文のノードに付けた世界で、読んだ文のそれぞれの前と、最後の文の後に消えていてよい行は、検証の対象にした並びが、その場所で消えてよいとする行である

変数:
* `D` — 宣言されたもの
* `world` — 時刻と、文の始まる時刻と、ノードごとの世界
* `L` — 行が期限で消えうるテーブル
* `gone` — 時刻までに消えていてよい行
* `ks` — 読んだ文から作った文の、並び `all` の中の番号。`is` は、そのうち、読んだ文そのもののもの
* `cmds` — 読んだ文から作った文。`all` は、それに Flowtract の加えた文を合わせた並び
* `names` — `all` の文のそれぞれのノードの名前
* `ts` — 読んだ文のそれぞれの時刻。`e` は、書かれた実行の終わりの時刻
* `σ`、`ρ` — ノードごとの、文の始まる時刻と、テーブルを見つける時点の番号 -/
theorem lapsing_gone {D : Decls} (hD : GoogleSql.Tree.Aging.Free D) {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns) {L : String → Prop} {all cmds : List Command}
    {gone : Nat → String → List GoogleSql.Core.Value → Prop} (hg : Overdue L all world gone) {ks is ts : List Nat} {names : List String} (rises : ks.Pairwise (· < ·)) (inside : ∀ k ∈ ks, k < all.length)
    (hn : names.Nodup) (len : names.length = all.length) (own : ∀ k ∈ is, ∃ (a : Nat) (c : Command), ks[a]? = some k ∧ cmds[a]? = some c ∧ c.isBeside = false) {e d : Nat} {σ ρ : String → Nat} :
    let τ := fun n => timeAt (is.zip ts ++ [(names.length, e)]) d (names.idxOf n)
    let W := fun m => (E.with names fun n => world (τ n) (σ n) n).at m
    Lapsing L ks names all cmds W (fun m => (GoogleSql.Tree.meaning D (W m) m).on (ρ m)) (goneAt D world gone) (gone e) := by
  intro τ W
  have now : ∀ {k}, k < names.length → (W (names.getD k "")).env.now = (world (timeAt (is.zip ts ++ [(names.length, e)]) d k) (σ (names.getD k "")) (names.getD k "")).env.now := fun {k} hk => by
    have e1 : names.getD k "" = names[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
    have hm : names.getD k "" ∈ names := e1 ▸ List.getElem_mem hk
    have : (W (names.getD k "")).env = _ := GoogleSql.Core.RunWorld.with_env (w := fun n => world (τ n) (σ n) n) hm (hl _ _ _)
    rw [this]
    show (world (timeAt _ d (names.idxOf (names.getD k ""))) _ _).env.now = _
    rw [show names.idxOf (names.getD k "") = k by rw [e1]; exact hn.idxOf_getElem _ hk]
  -- the statements behind the place, and the times there
  have ups : ∀ {a b x y : Nat}, ks[a]? = some x → ks[b]? = some y → x < y → a < b := fun {a b x y} ha hb hxy => by
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hxy (Nat.lt_irrefl _)
    · exact absurd hxy (Nat.lt_asymm (List.pairwise_iff_getElem.1 rises b a _ _ h))
  have made : ∀ a, (((GoogleSql.Tree.picksOf names ks).map fun m => (GoogleSql.Tree.meaning D (W m) m).on (ρ m)).zip cmds)[a]? =
      (ks[a]?.bind fun k => cmds[a]?.map fun c => ((GoogleSql.Tree.meaning D (W (names.getD k "")) (names.getD k "")).on (ρ (names.getD k "")), c)) := fun a => by
    unfold GoogleSql.Tree.picksOf List.zip
    rw [List.getElem?_zipWith, List.getElem?_map, List.getElem?_map]
    cases ks[a]? <;> simp only [Option.bind_some, Option.bind_none, Option.map_some, Option.map_none] <;> cases cmds[a]? <;> rfl
  -- what is gone behind the first `s` statements that were read, at a place behind them and before the next one
  have key : ∀ (s : Nat) n r, goneBefore (goneAt D world gone) (gone e) ((((GoogleSql.Tree.picksOf names ks).map fun m => (GoogleSql.Tree.meaning D (W m) m).on (ρ m)).zip cmds).drop s) n r → L n ∧
      ∀ p, (∀ b y, ks[b]? = some y → b < s → y < p) → (∀ b y, ks[b]? = some y → s ≤ b → p < y) → ∀ (t : Target) (f : Fading), all[p]? = some (t.loseRows f) → t.name = n → f.May (W (names.getD p "")).env.now (GoogleSql.Tree.store r) := by
   intro s n r hr
   rcases goneBefore_cases hr with ⟨a, x, h1, ⟨j, k, m, u, h2, h3⟩, h4⟩ | ⟨h1, h2⟩
   · obtain ⟨-, h6, h7, h8⟩ := hg j n r h3
     refine ⟨h6, fun p hp far t f ht hf => ?_⟩
     rw [List.getElem?_drop, made] at h1
     obtain ⟨y, hy, h1⟩ := Option.bind_eq_some_iff.1 h1
     obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h1
     have hyk := List.mem_of_getElem? hy
     have hy' := inside y hyk
     have hpy : p < y := far _ y hy (Nat.le_add_right ..)
     have same : timeAt (is.zip ts ++ [(names.length, e)]) d p = timeAt (is.zip ts ++ [(names.length, e)]) d y := timeAt_same (Nat.le_of_lt hpy) fun z hz hpz => by
       rcases List.mem_append.1 hz with hz | hz
       · obtain ⟨b, c', b1, b2, b3⟩ := own z.1 (List.of_mem_zip hz).1
         refine Nat.le_of_not_lt fun hlt => ?_
         have s1 : s ≤ b := Nat.le_of_not_lt fun h => absurd (hp b _ b1 h) (Nat.not_lt.2 hpz)
         have s2 := ups b1 hy hlt
         obtain ⟨w, w1, w2⟩ := h4 (b - s) (by omega)
         rw [List.getElem?_drop, show s + (b - s) = b by omega, made, b1, b2] at w1
         cases w1
         rw [b3] at w2; cases w2
       · cases List.mem_singleton.1 hz; exact Nat.le_of_lt (len ▸ hy')
     have e1 := now_told hD h2
     rw [now (len ▸ hy')] at e1
     rw [now (Nat.lt_trans hpy (len ▸ hy')), same, h7 _ _ _ (σ (names.getD y "")) (names.getD y ""), e1]
     exact h8 t f (List.mem_of_getElem? ht) hf k m
   · obtain ⟨-, h6, h7, h8⟩ := hg e n r h1
     refine ⟨h6, fun p hp far t f ht hf => ?_⟩
     have hp' := (List.getElem?_eq_some_iff.1 ht).1
     rw [now (len ▸ hp'), timeAt_last (Nat.le_of_lt (len ▸ hp')) fun z hz => ?_]
     · exact h8 t f (List.mem_of_getElem? ht) hf _ _
     · obtain ⟨b, c', b1, b2, b3⟩ := own z.1 (List.of_mem_zip hz).1
       refine Nat.lt_of_not_le fun hle => ?_
       have s1 : s ≤ b := Nat.le_of_not_lt fun h => absurd (hp b _ b1 h) (Nat.not_lt.2 hle)
       have w1 := made b
       rw [b1, b2] at w1
       have := h2 _ (List.mem_of_getElem? (i := b - s) (by rw [List.getElem?_drop, show s + (b - s) = b by omega]; exact w1))
       rw [b3] at this; cases this
  refine ⟨fun M n r ⟨j, k, m, u, _, h⟩ => (hg j n r h).1, fun i g hi n r hr => ?_, fun n r hr j hj t f ht hf => ?_⟩
  · have hr := gapsOf_at hi ▸ hr
    refine ⟨(key _ n r hr).1, fun q hq p hp far => (key _ n r hr).2 p (fun b y hb hlt => ?_) fun b y hb hle => ?_⟩
    · obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
      obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
      · exact Nat.lt_trans (List.pairwise_iff_getElem.1 rises _ _ _ _ h) hp
      · exact hp
    · refine far y (List.mem_of_getElem? hb) ?_
      obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
      obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      exact List.pairwise_iff_getElem.1 rises _ _ _ _ hle
  · exact (key 0 n r hr).2 j (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) (fun b y hb _ => hj y (List.mem_of_getElem? hb)) t f ht hf

end Flowtract.Translate
