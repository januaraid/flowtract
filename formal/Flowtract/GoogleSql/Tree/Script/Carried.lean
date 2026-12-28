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

theorem Script.Skips.before {a l : List (Tables × Meaning × Command)} {res} (ha : ∀ x ∈ a, x.2.2.Quiet) (h : Script.Skips E st l res) : Script.Skips E st (a ++ l) res := by
  induction a with
  | nil => exact h
  | cons x a ih => exact .pass (ha x (.head _)) (ih fun y hy => ha y (.tail _ hy))

theorem Script.Skips.behind {b l : List (Tables × Meaning × Command)} {res} (hb : ∀ x ∈ b, x.2.2.Quiet) (h : Script.Skips E st l res) : Script.Skips E st (l ++ b) res := by
  induction h with
  | done =>
    have := Script.Skips.before (E := E) hb (.done (st := ‹State›))
    rwa [List.append_nil] at this
  | next h1 _ ih => exact .next h1 ih
  | stop h1 => exact .stop h1
  | pass h1 _ ih => exact .pass h1 ih

/-- Where every statement has an outcome and none can fail, passing over a statement that changes no table makes no difference. -/
theorem Script.Skips.ev {l : List (Tables × Meaning × Command)} {res} (h : Script.Skips E st l res) (hl : Script.LivesAt E st l) (safe : ∀ s e, ¬ Script.EvAt E st l (s, some e)) :
    Script.EvAt E st l res := by
  induction h with
  | done => exact .done
  | next h1 _ ih => exact .next h1 (ih (Script.LivesAt.after (l := [_]) hl (.next h1 .done)) fun s e h => safe s e (.next h1 h))
  | stop h1 => exact .stop h1
  | pass hc _ ih =>
    obtain ⟨r, h1⟩ := hl [] _ _ _ rfl .done
    cases r with
    | error e => exact absurd (.stop h1) (safe _ e)
    | ok s =>
      obtain rfl := hc.stays h1
      exact .next h1 (ih (Script.LivesAt.after (l := [_]) hl (.next h1 .done)) fun s e h => safe s e (.next h1 h))
end

theorem State.Like.refl {E : String → Option Bool} {S : String → Tables} (st : State) : State.Like E S st st := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem assert_quiet {c : Command} (h : ∃ q, c = .assert q) : c.Quiet := by obtain ⟨q, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-! ## What a comparison needs of the list -/

/-- 意味: 番号 `is` の指す、`names` の中の名前。 -/
def picksOf (names : List String) (is : List Nat) : List String := is.map (names.getD · "")

/-- **The list that is verified carries the statements that were read.**

意味: 検証の対象にした並び `all` が、読んだ文の並び `cs` のどの実行をも含むこと。`names` は、`all` の文のそれぞれの名前、`is` は、`cs` の文のそれぞれの、`all` の中の番号、`start` は、最初の文の前に分かっていること、`Q` は、テーブルの内容についての仮定。
* `rises`、`inside`、`each` — 番号は、`cs` の文ごとに 1 つあり、順に増える
* `keeps` — `cs` のうち、テーブル `n` を最初に書くか消す文が `CREATE TABLE IF NOT EXISTS` なら、`n` が在るかどうかは、初めから分かっている
* `runs` — `all` のどの文にも結果かエラーがあり、`all` が失敗しえないなら、`cs` のどの実行も、`all` の実行であり、同じ状態を残す。`cs` の実行では、何も変えない文を飛ばしてよい -/
structure Conveys (start : Names) (cs all : List Command) (names : List String) (Q : (String → Tables) → Prop) (is : List Nat) : Prop where
  rises : is.Pairwise (· < ·)
  inside : ∀ i ∈ is, i < all.length
  each : is.length = cs.length
  keeps : ∀ {n : String} {pre post : List Command} {c : Command}, cs = pre ++ c :: post → (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → c.creates = some (n, .keep, false) → start.has.lookup n ≠ none
  runs : ∀ (D : Decls) (W : String → World) (S : String → Tables), Aging.Free D → Q S →
    Script.LivesAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) → (∀ s e, ¬ Script.EvAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) (s, some e)) →
      ∀ {res}, Script.Skips (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) (picksOf names is) cs) res →
        ∃ s, Script.EvAt (start.has.lookup ·) [] (withMoment S (fun m => meaning D (W m) m) names all) (s, res.2) ∧ State.Like (start.has.lookup ·) S res.1 s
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
theorem Conveys.within {start : Names} {cs all : List Command} {names : List String} {Q : (String → Tables) → Prop} {is : List Nat} {a b : List Command} (h : Conveys start (a ++ (cs ++ b)) all names Q is)
    (hq : ∀ c ∈ a ++ b, ∃ q, c = .assert q) : Conveys start cs all names Q ((is.drop a.length).take cs.length) := by
  have hl := h.each
  simp only [List.length_append] at hl
  have parts : is = is.take a.length ++ ((is.drop a.length).take cs.length ++ (is.drop a.length).drop cs.length) := by rw [List.take_append_drop, List.take_append_drop]
  refine ⟨(h.rises.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _), fun i hi => h.inside i (List.mem_of_mem_drop (List.mem_of_mem_take hi)), by simp; omega, fun {n pre post c} e hp hc => ?_,
    fun D W S hD hQ hl' safe res hr => h.runs D W S hD hQ hl' safe ?_, fun hc => h.alone (checks_alone hq hc)⟩
  · refine h.keeps (n := n) (pre := a ++ pre) (post := post ++ b) (c := c) (by rw [e]; simp) (fun d hd => ?_) hc
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨q, rfl⟩ := hq d (List.mem_append_left _ hd); exact nofun
    · exact hp d hd
  · have e : withMoment S (fun m => meaning D (W m) m) (picksOf names is) (a ++ (cs ++ b)) =
        withMoment S (fun m => meaning D (W m) m) (picksOf names (is.take a.length)) a ++ (withMoment S (fun m => meaning D (W m) m) (picksOf names ((is.drop a.length).take cs.length)) cs ++
          withMoment S (fun m => meaning D (W m) m) (picksOf names ((is.drop a.length).drop cs.length)) b) := by
      conv => lhs; rw [parts]
      simp only [picksOf, List.map_append, withMoment]
      rw [List.zip_append (by simp; omega), List.zip_append (by simp; omega), List.map_append, List.map_append]
    have quiet : ∀ {ms l}, (∀ c ∈ l, c ∈ a ++ b) → ∀ x ∈ withMoment S (fun m => meaning D (W m) m) ms l, x.2.2.Quiet := fun hin x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact assert_quiet (hq _ (hin _ (List.of_mem_zip hy).2))
    rw [e]
    exact .before (quiet fun c hc => List.mem_append_left _ hc) (.behind (quiet fun c hc => List.mem_append_right _ hc) hr)

/-- The list that is carried by itself. -/
theorem Conveys.same {start : Names} {all : List Command} {names : List String} (hn : names.length = all.length) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns ms}
    (hs : Script.steps may others target final 0 start all = .ok (ns, ms, s')) : Conveys start all all names (fun _ => True) (List.range all.length) := by
  refine ⟨List.pairwise_lt_range, fun i hi => List.mem_range.1 hi, List.length_range, fun e hp hc => ?_, fun D W S _ _ hl safe res hr => ⟨_, ?_, .refl _⟩, id⟩
  · subst e; exact steps_keep hs hp hc
  · have e : picksOf names (List.range all.length) = names := by
      have := names_range (names := names) (k := 0) (n := all.length) (by omega)
      simpa [← hn] using this
    rw [e] at hr
    exact hr.ev hl safe

/-- **A list to which only checks of keys were added carries what was read.** -/
theorem Asserted.conveys {k : Nat} {start : Names} {cs all : List Command} {names : List String} (h : Asserted k cs all) (hn : names.length = all.length) {may : List String} {others : List (String × String)}
    {target final : String} {s' : Names} {ns ms} (hs : Script.steps may others target final 0 start all = .ok (ns, ms, s')) : ∃ is, Conveys start cs all names (fun _ => True) is := by
  obtain ⟨a, b, rfl, -, hq⟩ := h
  exact ⟨_, (Conveys.same hn hs).within hq⟩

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

/-- **What is asked of the contents**: the rows of the tables that expire have the form of their declaration, and the tables the script starts from are the same at every moment.

意味: 時点ごとの内容 `S` について、期限で行が消えうる読むだけのテーブルのどの行も、値を持つ列のすべてに、そしてそれだけに値を持ち（`Fading.Full`）、最初の文の前に在るテーブルは、どの時点にも同じ、宣言した列の行を持つこと（`HeldBy`）。 -/
def Fullness (outs : List Fading) (there : String → Option Target) (S : String → Tables) : Prop :=
  (∀ j, ∀ f ∈ outs, ∀ t, S j f.table (.ok t) → f.Full t) ∧ ∀ n u, there n = some u → ∃ rows, ∀ j, HeldBy u.types (S j n) rows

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
    (hs : Script.steps may others target final 0 start all = .ok (ns, ms', s')) : ∃ is, Conveys start cs all ms (Fullness outs there) is := by
  obtain ⟨nodes, h1, h2, h3⟩ := script_read (fun _ => (⟨⟨⟨0, by decide⟩, .plain⟩, fun _ _ _ => .error .argument⟩ : World)) (hm.trans (congrArg _ h.is)) h.calls h.fits h.sound h.nodup h.listed h.has h.gone
  obtain ⟨is, i1, i2, rfl⟩ := names_numbers h1
  have hall := h.is
  refine ⟨_, Conveys.within ⟨i1, fun i hi => hm ▸ i2 i hi, by simpa [picksOf] using h2, fun {n pre post c} e hp hc => ?_, fun D W S hD hQ hl safe res hr => ?_, fun hc => hall ▸ planned_alone hc⟩ h.checks⟩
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
      (fun j n f t hg => absurd trivial hg) hQ.2 hl hr
    exact this.resolve_right fun ⟨s, e, h⟩ => safe s e h

end Flowtract.GoogleSql.Tree
