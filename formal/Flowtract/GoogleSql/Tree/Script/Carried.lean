import Flowtract.GoogleSql.Tree.Script.Delivers
import Flowtract.GoogleSql.Tree.Script.Asserted
import Flowtract.GoogleSql.Tree.Script.Starts
import Flowtract.GoogleSql.Tree.Script.Touched

/-!
# Flowtract.GoogleSql.Tree.Script.Carried — the list that is verified carries every run of the statements that were read

Beside the statements that were read, the list that is verified has checks of keys before the first and behind the last one, and statements for the rows that an expiration can take away. `Conveys` is what a comparison of
a script with that list needs of it, whichever of these were added: `Asserted.conveys` where there are only checks, `WearPlan.conveys` with the expiring rows. Copies of tables that others write too are not covered.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World)

/-! ## Statements that change no table -/

section
variable {E : String → Option Bool} {st : State}

theorem Script.Skips.before {a l : List (Tables × Meaning × Command)} {as gs : List Perish} {res} (ha : ∀ x ∈ a, x.2.2.Quiet) (he : as.length = a.length) (h : Script.Skips E st l gs res) : Script.Skips E st (a ++ l) (as ++ gs) res := by
  induction a generalizing as with
  | nil => cases as with
    | nil => exact h
    | cons => cases he
  | cons x a ih => cases as with
    | nil => cases he
    | cons g as => exact .pass (ha x (.head _)) .refl (ih (fun y hy => ha y (.tail _ hy)) (Nat.succ.inj he))

theorem Script.Skips.behind {b l : List (Tables × Meaning × Command)} {gs bs : List Perish} {res} (hb : ∀ x ∈ b, x.2.2.Quiet) (he : bs.length = b.length) (hl : gs.length = l.length) (h : Script.Skips E st l gs res) :
    Script.Skips E st (l ++ b) (gs ++ bs) res := by
  induction h with
  | done =>
    cases List.length_eq_zero_iff.1 hl
    have := Script.Skips.before (E := E) (gs := []) hb he (.done (st := ‹State›))
    rwa [List.append_nil, List.append_nil] at this
  | next h1 h2 _ ih => exact .next h1 h2 (ih (Nat.succ.inj hl))
  | stop h1 => exact .stop h1
  | pass h1 h2 _ ih => exact .pass h1 h2 (ih (Nat.succ.inj hl))

/-- Where every statement has an outcome, none can fail and no row can go, passing over a statement that changes no table makes no difference. -/
theorem Script.Skips.ev {l : List (Tables × Meaning × Command)} {gs : List Perish} {res} (hg : ∀ g ∈ gs, ∀ n r, ¬ g n r) (h : Script.Skips E st l gs res) : ∀ {s : State}, SameState st s → Script.LivesAt E s l → (∀ s' e, ¬ Script.EvAt E s l (s', some e)) →
    ∃ s', Script.EvAt E s l (s', res.2) ∧ SameState res.1 s' := by
  induction h with
  | done => exact fun hs _ _ => ⟨_, .done, hs⟩
  | next h1 h2 _ ih =>
    intro s hs hl safe
    obtain ⟨s1, h1, hs1⟩ := hs.step h1
    obtain ⟨s', a, b⟩ := ih (fun g h => hg g (.tail _ h)) (fun n => (hs1 n).trans (h2.none (hg _ (.head _)) n).symm) (Script.LivesAt.after (l := [_]) hl (.next h1 .done)) fun s' e h => safe s' e (.next h1 h)
    exact ⟨s', .next h1 a, b⟩
  | stop h1 => exact fun hs _ _ => ⟨_, .stop (hs.step h1), hs⟩
  | pass hc h2 _ ih =>
    intro s hs hl safe
    obtain ⟨r, h1⟩ := hl [] _ _ _ rfl .done
    cases r with
    | error e => exact absurd (.stop h1) (safe _ e)
    | ok s1 =>
      obtain rfl := hc.stays h1
      obtain ⟨s', a, b⟩ := ih (fun g h => hg g (.tail _ h)) (fun n => (hs n).trans (h2.none (hg _ (.head _)) n).symm) (Script.LivesAt.after (l := [_]) hl (.next h1 .done)) fun s' e h => safe s' e (.next h1 h)
      exact ⟨s', .next h1 a, b⟩
end

theorem assert_quiet {c : Command} (h : ∃ q, c = .assert q) : c.Quiet := by obtain ⟨q, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-! ## What a comparison needs of the list -/

/-- With fewer statements that were read more is asked. -/
theorem MayGo.within {L : String → Prop} {W : String → World} {names : List String} {all : List Command} {is : List Nat} {gs : List Perish} (a n : Nat) (he : gs.length = n)
    (h : MayGo L W names all ((is.drop a).take n) gs) : MayGo L W names all is (List.replicate a (fun _ _ => False) ++ (gs ++ List.replicate (is.length - a - n) fun _ _ => False)) := by
  intro i g hi m r hr
  have no : ∀ {k : Nat}, g ∉ List.replicate k (fun _ _ => False : Perish) := fun hg => by rw [List.eq_of_mem_replicate hg] at hr; exact hr
  have h1 : a ≤ i := Classical.byContradiction fun h1 => no (List.mem_of_getElem? (by rwa [List.getElem?_append_left (by simp; omega)] at hi))
  rw [List.getElem?_append_right (by simpa using h1), List.length_replicate] at hi
  have h2 : i - a < gs.length := Classical.byContradiction fun h2 => no (List.mem_of_getElem? (by rwa [List.getElem?_append_right (by omega)] at hi))
  rw [List.getElem?_append_left h2] at hi
  obtain ⟨a1, a2⟩ := h (i - a) g hi m r hr
  refine ⟨a1, fun p hp j hj hm => a2 p ?_ j hj fun m hm' => hm m (List.mem_of_mem_drop (List.mem_of_mem_take hm'))⟩
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]; exact hp

/-- **The list that is verified carries the statements that were read.**

意味: 検証の対象にした並び `all` が、読んだ文の並び `cs` のどの実行をも含むこと。`names` は、`all` の文のそれぞれの名前、`is` は、`cs` の文のそれぞれの、`all` の中の番号、`start` は、最初の文の前に分かっていること、`L` は、期限で行が消えうるテーブル、`Q` は、時点 `W` ごとの、テーブルの内容 `S` と、始まりの状態 `st` と、読んだ文のそれぞれが外に見つける内容 `Ts` についての仮定。`st` は、前からあるテーブルのいくつかを持っていてよい。
* `rises`、`inside`、`each` — 番号は、`cs` の文ごとに 1 つあり、順に増える
* `keeps` — `cs` のうち、テーブル `n` を最初に書くか消す文が `CREATE TABLE IF NOT EXISTS` なら、`n` が在るかどうかは、初めから分かっている
* `runs` — `all` のどの文にも結果かエラーがあり、`all` が失敗しえないなら、`cs` のどの実行も、`all` の実行であり、書いたテーブルに同じ内容を残す。`cs` の実行では、何も変えない文を飛ばしてよく、文のそれぞれは、外に `Ts` の内容を見つけ、文のそれぞれの後に、`all` がそこで消してよいとする行（`MayGo`）が、スクリプトの持つテーブルから消えてよい -/
structure Conveys (start : Names) (cs all : List Command) (names : List String) (L : String → Prop) (Q : (String → World) → (String → Tables) → State → List Tables → Prop) (is : List Nat) : Prop where
  rises : is.Pairwise (· < ·)
  inside : ∀ i ∈ is, i < all.length
  each : is.length = cs.length
  keeps : ∀ {n : String} {pre post : List Command} {c : Command}, cs = pre ++ c :: post → (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → c.creates = some (n, .keep, false) → start.has.lookup n ≠ none
  runs : ∀ (D : Decls) (W : String → World) (S : String → Tables), Aging.Free D →
    Script.LivesAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) → (∀ s e, ¬ Script.EvAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) (s, some e)) →
      ∀ {st Ts gs res}, gs.length = cs.length → MayGo L W names all is gs → Q W S st Ts → Script.Skips (start.has.lookup ·) st (withTables Ts (fun m => meaning D (W m) m) (picksOf names is) cs) gs res →
        ∃ s, Script.EvAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) (s, res.2) ∧ ∀ n c, res.1.lookup n = some c → s.lookup n = some c
  alone : (∀ c ∈ cs, c.isBeside = false) → ∀ c ∈ all, c.isBeside = false

theorem Command.lossyAll_beside {ess : List (List Fading)} : ∀ {c : Command}, (c.lossyAll ess).isBeside = c.isBeside := by
  have one : ∀ {es : List Fading} {c : Command}, (c.lossy es).isBeside = c.isBeside := fun {es c} => by
    induction c with
    | gated f c ih => simpa [Command.lossy, Command.isBeside] using ih
    | _ => rfl
  induction ess with
  | nil => intro c; rfl
  | cons es ess ih => intro c; exact (ih (c := c.lossy es)).trans one

/-- What is written for the rows that can go is no part of another statement. -/
theorem planned_alone {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {k : Known} {cs : List Command} (h : ∀ c ∈ cs, c.isBeside = false) :
    ∀ c ∈ plannedOf [] names age outs k cs, c.isBeside = false := by
  rw [plannedOf, onCopies_none, List.nil_append]
  have plan : ∀ {cs : List Command} {k : Known}, (∀ c ∈ cs, c.isBeside = false) → ∀ c ∈ (planOf (aside []) names age outs k cs).flatMap Frame.written, c.isBeside = false := by
    intro cs
    induction cs with
    | nil => intro _ _ _ hc; cases hc
    | cons c cs ih =>
      intro k h x hx
      rw [planOf, List.flatMap_cons] at hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Command.lossyAll_beside.trans (h c List.mem_cons_self)
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl
      · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) x hx
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc; rfl
  · exact plan h c hc

theorem checks_alone {a cs b : List Command} (hq : ∀ c ∈ a ++ b, ∃ q, c = .assert q) (h : ∀ c ∈ cs, c.isBeside = false) : ∀ c ∈ a ++ (cs ++ b), c.isBeside = false := fun c hc => by
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨q, rfl⟩ := hq c (List.mem_append_left _ hc); rfl
  · rcases List.mem_append.1 hc with hc | hc
    · exact h c hc
    · obtain ⟨q, rfl⟩ := hq c (List.mem_append_right _ hc); rfl

/-- Names picked out of a list in its order have numbers that rise. -/
theorem names_numbers {nodes names : List String} (h : nodes.Sublist names) : ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < names.length) ∧ nodes = picksOf names is := by
  obtain ⟨is, rfl, h2⟩ := List.sublist_eq_map_getElem h
  refine ⟨is.map (·.val), List.pairwise_map.2 h2, fun i hi => (by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact j.2), ?_⟩
  unfold picksOf
  rw [List.map_map]
  exact List.map_congr_left fun i _ => by simp [List.getD]

theorem names_range {names : List String} {k n : Nat} (h : k + n ≤ names.length) : picksOf names ((List.range n).map (k + ·)) = (names.drop k).take n := by
  refine List.ext_getElem (by simp [picksOf]; omega) fun i h1 h2 => ?_
  simp only [picksOf, List.length_map, List.length_range] at h1
  simp [picksOf, List.getD, List.getElem?_eq_getElem (show k + i < names.length by omega)]

/-- With checks around them the statements are still carried. -/
theorem Conveys.within {start : Names} {cs all : List Command} {names : List String} {L : String → Prop} {Q Q' : (String → World) → (String → Tables) → State → List Tables → Prop} {is : List Nat} {a b : List Command}
    (h : Conveys start (a ++ (cs ++ b)) all names L Q is) (hq : ∀ c ∈ a ++ b, ∃ q, c = .assert q)
    (hQ : ∀ {W S st Ts}, Q' W S st Ts → ∃ Ta Tb : List Tables, Ts.length = cs.length ∧ Ta.length = a.length ∧ Tb.length = b.length ∧ Q W S st (Ta ++ (Ts ++ Tb))) :
    Conveys start cs all names L Q' ((is.drop a.length).take cs.length) := by
  have hl := h.each
  simp only [List.length_append] at hl
  have parts : is = is.take a.length ++ ((is.drop a.length).take cs.length ++ (is.drop a.length).drop cs.length) := by rw [List.take_append_drop, List.take_append_drop]
  refine ⟨(h.rises.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _), fun i hi => h.inside i (List.mem_of_mem_drop (List.mem_of_mem_take hi)), by simp; omega, fun {n pre post c} e hp hc => ?_,
    fun D W S hD hl' safe st Ts gs res he hg hT hr => ?_, fun hc => h.alone (checks_alone hq hc)⟩
  · refine h.keeps (n := n) (pre := a ++ pre) (post := post ++ b) (c := c) (by rw [e]; simp) (fun d hd => ?_) hc
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨q, rfl⟩ := hq d (List.mem_append_left _ hd); exact nofun
    · exact hp d hd
  · obtain ⟨Ta, Tb, t1, t2, t3, hT⟩ := hQ hT
    have tail : is.length - a.length - cs.length = b.length := by omega
    have hg := hg.within a.length cs.length he
    rw [tail] at hg
    refine h.runs D W S hD hl' safe (by simp [he]) hg hT ?_
    have e : withTables (Ta ++ (Ts ++ Tb)) (fun m => meaning D (W m) m) (picksOf names is) (a ++ (cs ++ b)) =
        withTables Ta (fun m => meaning D (W m) m) (picksOf names (is.take a.length)) a ++ (withTables Ts (fun m => meaning D (W m) m) (picksOf names ((is.drop a.length).take cs.length)) cs ++
          withTables Tb (fun m => meaning D (W m) m) (picksOf names ((is.drop a.length).drop cs.length)) b) := by
      conv => lhs; rw [parts]
      simp only [picksOf, List.map_append, withTables]
      rw [List.zip_append (by simp; omega), List.zip_append (by simp; omega), List.zip_append (by simp; omega), List.zip_append (by simp; omega), List.map_append, List.map_append]
    have quiet : ∀ {Ts ms l}, (∀ c ∈ l, c ∈ a ++ b) → ∀ x ∈ withTables Ts (fun m => meaning D (W m) m) ms l, x.2.2.Quiet := fun hin x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact assert_quiet (hq _ (hin _ (List.of_mem_zip (List.of_mem_zip hy).2).2))
    rw [e]
    exact .before (quiet fun c hc => List.mem_append_left _ hc) (by simp [withTables, picksOf]; omega) (.behind (quiet fun c hc => List.mem_append_right _ hc) (by simp [withTables, picksOf]; omega) (by simp [withTables, picksOf]; omega) hr)

theorem withTables_moment {S : String → Tables} {M : String → Meaning} : ∀ {ms : List String} {cs : List Command}, withTables (ms.map S) M ms cs = withMoment S M ms cs
  | [], cs => by simp [withTables, withMoment]
  | _ :: _, [] => by simp [withTables, withMoment]
  | m :: ms, c :: cs => by
    have := withTables_moment (S := S) (M := M) (ms := ms) (cs := cs)
    simp only [withTables, withMoment, List.map_cons, List.zip_cons_cons] at this ⊢
    rw [this]

/-- The list that is carried by itself. -/
theorem Conveys.same {start : Names} {all : List Command} {names : List String} (hn : names.length = all.length) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns ms}
    (hs : Script.steps may others target final 0 start all = .ok (ns, ms, s')) : Conveys start all all names (fun _ => False) (fun _ S st Ts => st = [] ∧ Ts = (picksOf names (List.range all.length)).map S) (List.range all.length) := by
  refine ⟨List.pairwise_lt_range, fun i hi => List.mem_range.1 hi, List.length_range, fun e hp hc => ?_, fun D W S _ hl safe st Ts gs res _ hg hT hr => ?_, id⟩
  · subst e; exact steps_keep hs hp hc
  · have e : picksOf names (List.range all.length) = names := by
      have := names_range (names := names) (k := 0) (n := all.length) (by omega)
      simpa [← hn] using this
    obtain ⟨rfl, rfl⟩ := hT
    rw [withTables_moment, e] at hr
    obtain ⟨s, a, b⟩ := hr.ev (fun g h n r hn => (by obtain ⟨i, hi⟩ := List.getElem?_of_mem h; exact (hg i g hi n r hn).1)) (fun _ => rfl) hl safe
    exact ⟨s, a, fun n c hc => (b n).trans hc⟩

/-- **A list to which only checks of keys were added carries what was read.** -/
theorem Asserted.conveys {k : Nat} {start : Names} {cs all : List Command} {names : List String} (h : Asserted k cs all) (hn : names.length = all.length) {may : List String} {others : List (String × String)}
    {target final : String} {s' : Names} {ns ms} (hs : Script.steps may others target final 0 start all = .ok (ns, ms, s')) : ∃ is, Conveys start cs all names (fun _ => False) (fun _ S st Ts => st = [] ∧ Ts = (picksOf names is).map S) is := by
  obtain ⟨a, b, rfl, -, hq⟩ := h
  refine ⟨_, (Conveys.same hn hs).within hq fun {W S st Ts} ⟨h0, hT⟩ => ?_⟩
  let is := List.range (a ++ (cs ++ b)).length
  have hl : is.length = a.length + (cs.length + b.length) := by simp [is]
  refine ⟨(picksOf names (is.take a.length)).map S, (picksOf names ((is.drop a.length).drop cs.length)).map S, by rw [hT]; simp [picksOf]; try omega, by simp [picksOf]; omega, by simp [picksOf]; omega, h0, ?_⟩
  rw [hT, ← List.map_append, ← List.map_append]
  simp only [picksOf, ← List.map_append]
  rw [List.take_append_drop, List.take_append_drop]

/-! ## A list with the rows that can go -/

/-- **The list is what Flowtract writes for a script that works on no copy**, and it was checked that this is enough.

意味: 並び `all` が、読んだ文 `cs` の前と後にキーの確認 `a`、`b` を加えた並びに、期限で消えうる行のことを書き加えたもの（`plannedOf`）であり、書き加えが足りると確かめてあること。`start` は、最初の文の前に分かっていること。
* `names`、`age`、`there` — スクリプトの作るか変えるテーブルと、その期限と、最初の文の前に在るもの
* `outs` — 読むだけのテーブルの消えうる行 -/
structure WearPlan (start : Names) (names : List String) (age : String → Schema.Expiry) (outs : List Fading) (there : String → Option Target) (a cs b all : List Command) : Prop where
  is : all = plannedOf [] names age outs (.first there (start.has.lookup ·)) (a ++ (cs ++ b))
  checks : ∀ c ∈ a ++ b, ∃ q, c = .assert q
  fits : planFits [] names age outs (start.has.lookup ·) (.first there (start.has.lookup ·)) (a ++ (cs ++ b)) = true
  sound : (addedFirst names age there).all (·.1.sound) = true
  nodup : names.Nodup
  calls : ∀ n, Calls n (there n)
  listed : ∀ n, there n ≠ none → n ∈ names
  has : ∀ n t, there n = some t → start.has.lookup n = some true
  gone : ∀ n ∈ names, there n = none → age n ≠ .never → start.has.lookup n ≠ some true
  one : ∀ f ∈ outs, outs.find? (·.table == f.table) = some f
  aged : ∀ f ∈ outs, there f.table ≠ none → age f.table ≠ .never
  apart : ∀ n ∈ names, n ≠ Core.workName
  work : ∀ f ∈ outs, f.table ≠ Core.workName

/-- **What is asked of the contents**: the rows of the tables that expire have the form of their declaration.

意味: 時点ごとの内容 `S` について、期限で行が消えうる読むだけのテーブルのどの行も、値を持つ列のすべてに、そしてそれだけに値を持つこと（`Fading.Full`）。 -/
def Fullness (outs : List Fading) (S : String → Tables) : Prop := ∀ j, ∀ f ∈ outs, ∀ t, S j f.table (.ok t) → f.Full t

/-- 意味: 検証の対象にした並び `all` に、読んだ文 `cs` を比べるときの、テーブルの内容についての仮定。期限で行が消えうるテーブルの行が宣言の形をしていること（`Fullness`）と、始まりの状態と、読んだ文のそれぞれが外に見つける内容が、期限を過ぎた行を除けば、`S` のとおりであること（`Passes`）。 -/
def Presented (outs : List Fading) (there : String → Option Target) (L : String → Prop) (names : List String) (all cs : List Command) (is : List Nat) (W : String → World) (S : String → Tables) (st : State) (Ts : List Tables) : Prop :=
  Fullness outs S ∧ Passes (fun m => outs.find? (·.table == m)) there L names all cs is W S st Ts

theorem at_middle {α : Type} {a cs b : List α} {i : Nat} {x : α} (h : (a ++ (cs ++ b))[i]? = some x) :
    (i < a.length ∧ a[i]? = some x) ∨ (a.length ≤ i ∧ i - a.length < cs.length ∧ cs[i - a.length]? = some x) ∨ (a.length + cs.length ≤ i ∧ b[i - a.length - cs.length]? = some x) := by
  by_cases h1 : i < a.length
  · rw [List.getElem?_append_left h1] at h; exact .inl ⟨h1, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    by_cases h2 : i - a.length < cs.length
    · rw [List.getElem?_append_left h2] at h; exact .inr (.inl ⟨by omega, h2, h⟩)
    · rw [List.getElem?_append_right (by omega)] at h; exact .inr (.inr ⟨by omega, h⟩)

/-- With checks around the statements, which can find every row outside. -/
theorem Passes.within {out : String → Option Fading} {there : String → Option Target} {L : String → Prop} {names : List String} {all a cs b : List Command} {is : List Nat} {W : String → World} {S : String → Tables} {st : State} {Ts : List Tables}
    (hl : is.length = (a ++ (cs ++ b)).length) (h : Passes out there L names all cs ((is.drop a.length).take cs.length) W S st Ts) :
    ∃ Ta Tb : List Tables, Ta.length = a.length ∧ Tb.length = b.length ∧ Passes out there L names all (a ++ (cs ++ b)) is W S st (Ta ++ (Ts ++ Tb)) := by
  simp only [List.length_append] at hl
  have parts : is = is.take a.length ++ ((is.drop a.length).take cs.length ++ (is.drop a.length).drop cs.length) := by rw [List.take_append_drop, List.take_append_drop]
  have len1 : ((picksOf names (is.take a.length)).map S).length = a.length := by simp [picksOf]; omega
  have len2 : ((picksOf names ((is.drop a.length).drop cs.length)).map S).length = b.length := by simp [picksOf]; omega
  refine ⟨_, _, len1, len2, ⟨by simp only [List.length_append, len1, len2, h.length], fun i T m c h1 h2 h3 n => ?_, h.starts, fun n u hu hL => ?_⟩⟩
  · rw [parts] at h2
    simp only [picksOf, List.map_append] at h2
    have e1 : (is.take a.length).length = a.length := by simp; omega
    have e2 : ((is.drop a.length).take cs.length).length = cs.length := by simp; omega
    have side : T = S m → (there n ≠ none ∧ L n) ∨ Thins out (W m).env.now c (S m) T n := fun e => .inr (.inl fun r => by rw [e])
    rcases at_middle h1 with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2⟩ <;> rcases at_middle h2 with ⟨f1, f2⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2⟩ <;> simp only [List.length_map, len1, e1, e2, h.length] at g1 g2 f1 f2 <;> try omega
    · rw [List.getElem?_map, Option.map_eq_some_iff] at g2
      obtain ⟨m', g2, rfl⟩ := g2
      cases (show (picksOf names (is.take a.length))[i]? = some m from f2).symm.trans g2
      exact side rfl
    · rcases at_middle h3 with ⟨k1, _⟩ | ⟨_, _, k3⟩ | ⟨k1, _⟩
      · omega
      · simp only [List.length_map, len1, e1] at g3 f3
        exact h.away _ T m c g3 f3 k3 n
      · omega
    · rw [List.getElem?_map, Option.map_eq_some_iff] at g2
      obtain ⟨m', g2, rfl⟩ := g2
      cases (show (picksOf names ((is.drop a.length).drop cs.length))[i - a.length - cs.length]? = some m from f2).symm.trans g2
      exact side rfl
  · obtain ⟨K, k1, k2⟩ := h.own n u hu hL
    refine ⟨K, k1, k2.imp (fun ⟨rows, a1, a2⟩ => ⟨rows, a1, a2.mono fun r _ hr j hj => hr j fun p hp => hj p (List.mem_of_mem_drop (List.mem_of_mem_take hp))⟩) fun ⟨a1, a2⟩ => ⟨a1, fun T hT => ?_⟩⟩
    have base : ∀ {ms : List String}, T ∈ ms.map S → ∀ r, T n r ↔ r = .ok (K.map store) := fun hT => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hT; exact (k1 m).only
    rcases List.mem_append.1 hT with hT | hT
    · exact base hT
    · exact (List.mem_append.1 hT).elim (a2 T) base

section
variable {names : List String} {age : String → Schema.Expiry} {outs : List Fading}

/-- Statements before the first one that touches a table leave what is known of it, and what is added to them does not write it either, unless it is one of those with an expiration. -/
theorem plan_keep {s s' : Names} {n : String} (hn : n ∉ names) {may : List String} {others : List (String × String)} {target final : String} {c : Command} {post : List Command} (hc : c.creates = some (n, .keep, false)) :
    ∀ {pre : List Command} {i : Nat} {k : Known} {ns ms}, (∀ n, Calls n (k.table n)) → (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) →
    Script.steps may others target final i s ((planOf [] names age outs k (pre ++ c :: post)).flatMap Frame.written) = .ok (ns, ms, s') → s.has.lookup n ≠ none := by
  -- the whole list, cut before the statement
  have cut : ∀ {pre : List Command} {k : Known}, (∀ n, Calls n (k.table n)) → (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → ∃ pre' c' post', (planOf [] names age outs k (pre ++ c :: post)).flatMap Frame.written = pre' ++ c' :: post' ∧
      (∀ d ∈ pre', n ∉ d.writes ++ d.dropped) ∧ c'.creates = c.creates := by
    intro pre
    induction pre with
    | nil => intro k _ _; exact ⟨[], _, _, rfl, nofun, (Command.lossyAll_same _ _).2.2⟩
    | cons d pre ih =>
      intro k hk hp
      obtain ⟨pre', c', post', e, h1, h2⟩ := ih (k := k.after [] d) (fun m => (hk m).leaves d) fun x hx => hp x (.tail _ hx)
      refine ⟨Frame.written ⟨d, [addedIn names age outs k], addedAfter names age k d⟩ ++ pre', c', post', by rw [List.cons_append, planOf, List.flatMap_cons, e, List.append_assoc], fun x hx => ?_, h2⟩
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [(Command.lossyAll_same _ d).1, (Command.lossyAll_same _ d).2.1]; exact hp d (.head _)
        · obtain ⟨⟨t, f⟩, ht, rfl⟩ := List.mem_map.1 hx
          have ht : (t, f) ∈ addedAfter names age k d := ht
          unfold addedAfter at ht
          split at ht
          · cases ht
          · obtain ⟨m, hm, h3⟩ := List.mem_flatMap.1 ht
            obtain rfl := ((hk m).leaves d) t (goes_mem.1 h3).1
            simp only [Target.loseRows, Command.writes, Command.dropped, List.append_nil, List.mem_singleton]
            exact fun e => hn (e ▸ hm)
      · exact h1 x hx
  intro pre i k ns ms hk hp hs
  obtain ⟨pre', c', post', e, h1, h2⟩ := cut hk hp
  rw [e] at hs
  exact steps_keep hs h1 (h2.trans hc)

/-- For a table with an expiration it was checked. -/
theorem fits_keep {E : String → Option Bool} {n : String} (hn : n ∈ names) {c : Command} {post : List Command} (hc : c.creates = some (n, .keep, false)) :
    ∀ {pre : List Command} {k : Known}, (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → planFits [] names age outs E k (pre ++ c :: post) = true → k.has n ≠ none
  | [], k, _, h => by
    simp only [List.nil_append, planFits, Bool.and_eq_true, Command.placeable] at h
    have := h.1.1.1.1.2
    rw [hc] at this
    simp only [Option.all_some, List.contains_iff_mem.2 hn, Bool.and_eq_true, Bool.or_eq_true] at this
    intro e
    simp [e] at this
  | d :: pre, k, hp, h => by
    simp only [List.cons_append, planFits, Bool.and_eq_true] at h
    have := fits_keep hn hc (fun x hx => hp x (.tail _ hx)) h.2
    have h1 := hp d (.head _)
    simp only [List.mem_append, not_or] at h1
    simpa [Known.after, Command.stands, h1.1, h1.2] using this
end

variable {start : Names} {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {there : String → Option Target} {a cs b all : List Command}

/-- **A list with the statements for expiring rows carries what was read.** What would have to be false: that a run of the read statements leaves rows that the delivered list can not leave although none of its deletions has to delete.

題名: 期限で消えうる行のために書き加えた並びは、読んだ文のどの実行をも、同じ状態を残す実行として含む

変数:
* `names`、`age`、`there` — スクリプトの作るか変えるテーブルと、その期限と、最初の文の前に在るもの
* `outs` — 読むだけのテーブルの消えうる行
* `a`、`b` — 前と後のキーの確認。`cs`: 読んだ文。`all`: 書き加えた並び
* `ms` — `all` の文のそれぞれの名前 -/
theorem WearPlan.conveys (h : WearPlan start names age outs there a cs b all) {ms : List String} (hm : ms.length = all.length) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns ms'}
    (hs : Script.steps may others target final 0 start all = .ok (ns, ms', s')) : ∃ is, Conveys start cs all ms (fun n => n ∈ names ∧ age n ≠ .never) (Presented outs there (fun n => n ∈ names ∧ age n ≠ .never) ms all cs is) is := by
  obtain ⟨is, i1, i2, h2, h3⟩ := script_read (fun _ => (⟨⟨⟨0, by decide⟩, .plain⟩, fun _ _ _ => .error .argument⟩ : World)) (hm.trans (congrArg _ h.is)) h.calls h.fits h.sound h.nodup h.listed h.has h.gone
  have hall := h.is
  refine ⟨_, Conveys.within ⟨i1, fun i hi => hm ▸ i2 i hi, h2, fun {n pre post c} e hp hc => ?_, fun D W S hD hl safe st Ts gs res _ hg hQ hr => ?_, fun hc => hall ▸ planned_alone hc⟩ h.checks
    (Q := Presented outs there (fun n => n ∈ names ∧ age n ≠ .never) ms all (a ++ (cs ++ b)) is) fun hT => by
      obtain ⟨Ta, Tb, t1, t2, t3⟩ := hT.2.within h2; exact ⟨Ta, Tb, hT.2.length, t1, t2, hT.1, t3⟩⟩
  · by_cases hn : n ∈ names
    · exact fits_keep (k := .first there (start.has.lookup ·)) hn hc hp (e ▸ h.fits)
    · rw [hall, plannedOf, onCopies_none, List.nil_append, e] at hs
      have cut : ∀ {l l' : List Command} {i : Nat} {s : Names} {ns ms}, (∀ d ∈ l, n ∉ d.writes ++ d.dropped) → Script.steps may others target final i s (l ++ l') = .ok (ns, ms, s') →
          ∃ j s1 ns1 ms1, Script.steps may others target final j s1 l' = .ok (ns1, ms1, s') ∧ s1.has.lookup n = s.has.lookup n := by
        intro l l'
        induction l with
        | nil => intro i s ns ms _ h; exact ⟨i, s, ns, ms, h, rfl⟩
        | cons d l ih =>
          intro i s ns ms hd h
          rw [List.cons_append] at h
          unfold Script.steps at h
          obtain ⟨⟨_, _, s1⟩, a1, h⟩ := bind_ok.1 h
          obtain ⟨⟨_, _, _⟩, a2, h⟩ := bind_ok.1 h
          cases h
          obtain ⟨j, s2, x, y, a3, a4⟩ := ih (fun x hx => hd x (.tail _ hx)) a2
          exact ⟨j, s2, x, y, a3, a4.trans (step_has a1 (hd d (.head _)))⟩
      obtain ⟨j, s1, x, y, a1, a2⟩ := cut (fun d hd => by
        obtain ⟨⟨t, f⟩, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨m, hm, h3⟩ := List.mem_flatMap.1 ht
        obtain rfl := h.calls m t (goes_mem.1 h3).1
        simp only [Target.loseRows, Command.writes, Command.dropped, List.append_nil, List.mem_singleton]
        exact fun e => hn (e ▸ hm)) hs
      rw [← a2]
      exact plan_keep hn hc h.calls hp a1
  · subst hall
    let A : Wear := ⟨fun n => if n ∈ names then age n else .never, fun m => outs.find? (·.table == m), [], fun _ => True⟩
    have found : ∀ {n f}, A.out n = some f → f.table = n ∧ f ∈ outs := fun hf => ⟨by simpa using List.find?_some hf, List.mem_of_find?_eq_some hf⟩
    have aged : ∀ n, A.age n ≠ .never ↔ n ∈ names ∧ age n ≠ .never := fun n => by
      show (if n ∈ names then age n else .never) ≠ _ ↔ _
      split <;> simp [*]
    have := h3 D W S A hD
      { lists := { age := fun n h => Classical.byContradiction fun e => h (ite_eq_right e), out := fun n f => found, only := fun f hf _ => h.one f hf }
        shared := rfl
        ages := fun n h => ite_eq_left h
        apart := fun n hn => ⟨rfl, nofun, h.apart n hn⟩
        away := fun _ _ => rfl
        work := h.work }
      (fun n h1 h2 => by
        obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h1
        obtain ⟨rfl, hm⟩ := found hf
        exact h.aged f hm h2)
      { named := fun n f hf => (found hf).1, shared := nofun, given := fun m n f t _ hf ht => (by obtain ⟨rfl, hm⟩ := found hf; exact hQ.1 m f hm t ht) }
      (fun j n f t hg => absurd trivial hg) hl (fun i g hi n r hn => (hg i g hi n r hn).imp_left (aged n).2) (by
        have e : (fun n => A.age n ≠ .never) = fun n => n ∈ names ∧ age n ≠ .never := funext fun n => propext (aged n)
        rw [e]; exact hQ.2) hr
    exact this.resolve_right fun ⟨s, e, h⟩ => safe s e h

/-! ## What the statements read by themselves -/

/-- A statement that is translated reads by itself only what it writes, and variables that the script has written. -/
theorem fits_itself {s : Names} : ∀ {c : Command}, c.fits s = true → ∀ m ∈ c.itself, m ∈ s.made ∨ m ∈ c.writes
  | .dml .., _, m, hm => .inr hm
  | .gated f c, h, m, hm => by
    simp only [Command.fits, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl (List.contains_iff_mem.1 h.1.1.1)
    · rcases List.mem_append.1 hm with hm | hm
      · exact fits_itself h.1.2 m hm
      · refine .inr ?_
        cases c with
        | dml t => simpa [Command.kept, Command.writes] using hm
        | set ns q =>
          simp only [Command.kept, Option.getD_some, List.map_map, List.mem_map, Function.comp_def] at hm
          obtain ⟨p, hp, rfl⟩ := hm
          exact (List.of_mem_zip hp).1
        | _ => cases hm
  | .create .., _, _, hm | .empty .., _, _, hm | .drop .., _, _, hm | .set .., _, _, hm | .assert _, _, _, hm | .query .., _, _, hm => nomatch hm

theorem write_itself {may : List String} {s s1 : Names} {version : String → String} {h : String} {c : Command} {ns m} (hw : c.write may s version h = .ok (ns, m, s1)) :
    c.fits s = true ∧ s1.made = c.writes ++ s.made := by
  unfold Command.write at hw
  simp only [bind, Except.bind, noScript, refuse] at hw
  repeat' split at hw
  all_goals first | (cases hw; done) | (cases hw; exact ⟨by simp_all, rfl⟩)

theorem steps_itself {may : List String} {others : List (String × String)} {target final : String} {s' : Names} : ∀ {cs : List Command} {i : Nat} {s : Names} {ns ms},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → ∀ c ∈ cs, ∀ m ∈ c.itself, m ∈ s.made ∨ ∃ d ∈ cs, m ∈ d.writes
  | [], _, _, _, _, _, _, hc, _, _ => nomatch hc
  | c :: cs, i, s, ns, ms, h, d, hd, m, hm => by
    unfold Script.steps at h
    obtain ⟨⟨_, _, s1⟩, a1, h⟩ := bind_ok.1 h
    obtain ⟨⟨_, _, _⟩, a2, h⟩ := bind_ok.1 h
    have one : (∀ m ∈ c.itself, m ∈ s.made ∨ m ∈ c.writes) ∧ ∀ m ∈ s1.made, m ∈ s.made ∨ m ∈ c.writes := by
      have written : ∀ {v h ns k}, c.write may s v h = .ok (ns, k, s1) → (∀ m ∈ c.itself, m ∈ s.made ∨ m ∈ c.writes) ∧ ∀ m ∈ s1.made, m ∈ s.made ∨ m ∈ c.writes := fun hw => by
        obtain ⟨b1, b2⟩ := write_itself hw
        exact ⟨fits_itself b1, fun m hm => (List.mem_append.1 (b2 ▸ hm)).symm⟩
      cases c <;> dsimp only [Command.step, Command.creates] at a1 <;> repeat' split at a1
      all_goals first | exact written a1 | (cases a1; exact ⟨nofun, fun m hm => .inl hm⟩) | cases a1
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (one.1 m hm).imp id fun h => ⟨_, .head _, h⟩
    · rcases steps_itself a2 d hd m hm with h | ⟨e, he, h⟩
      · exact (one.2 m h).imp id fun h => ⟨_, .head _, h⟩
      · exact .inr ⟨e, .tail _ he, h⟩

theorem Command.lossyAll_itself {ess : List (List Fading)} (c : Command) : (c.lossyAll ess).itself = c.itself := c.lossyAll_ind fun es c => by
  induction c with
  | gated f c ih =>
    show f :: ((c.lossy es).itself ++ ((c.lossy es).kept.getD []).map (·.name)) = f :: (c.itself ++ (c.kept.getD []).map (·.name))
    rw [ih]; cases c <;> first | rfl | (simp only [Command.lossy, Command.kept, Stmt.lossy]; split <;> rfl)
  | _ => rfl

/-- What the statements that were read read by themselves is a table of the script or a table that one of them writes. -/
theorem WearPlan.itself (h : WearPlan start names age outs there a cs b all) (hm : start.made = []) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns ms}
    (hs : Script.steps may others target final 0 start all = .ok (ns, ms, s')) {c : Command} (hc : c ∈ cs) {m : String} (hi : m ∈ c.itself) : there m ≠ none ∨ ∃ d ∈ cs, m ∈ d.writes := by
  have named : ∀ {l : List Command} {k : Known}, (∀ n, Calls n (k.table n)) → ∀ e ∈ (planOf (aside []) names age outs k l).flatMap Frame.written, ∀ m ∈ e.writes, k.table m ≠ none ∨ ∃ d ∈ l, m ∈ d.writes := by
    have kept : ∀ {c : Command} {n : String} {now : Option Target}, c.leaves n now ≠ none → now ≠ none ∨ n ∈ c.writes := by
      intro c n now h
      refine (Classical.em (n ∈ c.writes)).elim .inr fun hw => .inl ?_
      induction c with
      | gated f c ih => exact ih h hw
      | dml t d => rw [Command.leaves, ite_eq_right fun e => hw (List.mem_singleton.2 e.symm)] at h; exact h
      | create m mode p q | empty m mode p cs => rw [Command.leaves, ite_eq_right fun e => hw (List.mem_singleton.2 e.symm)] at h; exact h
      | drop m q => unfold Command.leaves at h; split at h <;> first | exact absurd rfl h | exact h
      | _ => exact h
    intro l
    induction l with
    | nil => intro k _ e he; cases he
    | cons c l ih =>
      intro k hk e he m hm
      rw [planOf, List.flatMap_cons, List.mem_append] at he
      rcases he with he | he
      · rcases List.mem_cons.1 he with rfl | he
        · rw [Command.lossyAll_writes] at hm; exact .inr ⟨c, .head _, hm⟩
        · obtain ⟨⟨t, f⟩, ht, rfl⟩ := List.mem_map.1 he
          unfold addedAfter at ht
          split at ht
          · cases ht
          obtain ⟨n, hn, h3⟩ := List.mem_flatMap.1 ht
          obtain rfl := Calls.leaves (c := c) (hk n) t (goes_mem.1 h3).1
          cases List.mem_singleton.1 hm; exact (kept (by rw [(goes_mem.1 h3).1]; nofun)).imp id fun h => ⟨c, .head _, h⟩
      · rcases ih (fun n => (hk n).leaves c) e he m hm with h | ⟨d, hd, h⟩
        · exact (kept h).imp id fun h => ⟨c, .head _, h⟩
        · exact .inr ⟨d, .tail _ hd, h⟩
  have reads : ∀ {l : List Command} {k : Known}, ∀ c ∈ l, ∃ e ∈ (planOf (aside []) names age outs k l).flatMap Frame.written, e.itself = c.itself := by
    intro l
    induction l with
    | nil => intro _ c hc; cases hc
    | cons d l ih =>
      intro k c hc
      rw [planOf, List.flatMap_cons]
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨_, List.mem_append_left _ (.head _), Command.lossyAll_itself _⟩
      · obtain ⟨e, he, h⟩ := ih c hc; exact ⟨e, List.mem_append_right _ he, h⟩
  have hall := h.is
  rw [plannedOf, onCopies_none, List.nil_append] at hall
  obtain ⟨e, he, h1⟩ := reads (k := .first there (start.has.lookup ·)) c (List.mem_append_right a (List.mem_append_left b hc))
  rcases steps_itself hs e (hall ▸ List.mem_append_right _ he) m (h1 ▸ hi) with h2 | ⟨d, hd, h2⟩
  · rw [hm] at h2; cases h2
  · rw [hall] at hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨⟨t, f⟩, ht, rfl⟩ := List.mem_map.1 hd
      obtain ⟨n, hn, h3⟩ := List.mem_flatMap.1 ht
      obtain rfl := h.calls n t (goes_mem.1 h3).1
      cases List.mem_singleton.1 h2; exact .inl fun h0 => nomatch h0.symm.trans (goes_mem.1 h3).1
    · refine (named h.calls d hd m h2).imp id fun ⟨d, hd, h3⟩ => ?_
      have none : d ∈ a ++ b → False := fun hd => by obtain ⟨q, rfl⟩ := h.checks d hd; cases h3
      rcases List.mem_append.1 hd with hd | hd
      · exact (none (List.mem_append_left _ hd)).elim
      · rcases List.mem_append.1 hd with hd | hd
        · exact ⟨d, hd, h3⟩
        · exact (none (List.mem_append_right _ hd)).elim

theorem nodes_made {helpers : List String} {target final : String} {cs : List Command} {ns ms} (h : Script.nodes helpers start target final cs = .ok (ns, ms)) : start.made = [] := by
  unfold Script.nodes at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals simp_all

theorem tables_made {others : List (String × String)} {target : String} {cs : List Command} {x} (h : Script.tables others start target cs = .ok x) : start.made = [] := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals simp_all

end Flowtract.GoogleSql.Tree
