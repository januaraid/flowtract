import Flowtract.GoogleSql.Tree.Script.ReferenceOnward
import Flowtract.GoogleSql.Tree.Script.Said.Followed
import Flowtract.Translate.Said.Forms
import Flowtract.Translate.Said.Shape

/-!
# Flowtract.Translate.Said.Shaped — jobs that pass the test have the shape `Told`

`shapesOf_ok`: where `shapesOf` accepts the jobs of a node, and what it leaves to be shown is shown, `JobsTold` holds, which is what `step_told_run` asks for.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Tables Decls ReadJob Stmt)
open Flowtract.GoogleSql.Tree.Reference (Code Told Scene Seen Owed FunTest mark marks AtPlace Between need_ok orElse_ok isDone_ok)
open Flowtract.GoogleSql.Tree.Control (Flow Prog)

/-- What is visible before a job, and what the names say that it must not use. -/
structure Before (lasts P : String → Bool) (s : Seen) (Γ : Scene) : Prop where
  vars : Γ.vars = s.vars
  funs : Γ.funs = s.funs
  zone : Γ.zone = none
  saved : Γ.saved = none
  holds : ∀ n x, Γ.holds n (some x) → lasts n = false → P n = true

/-- 意味: ジョブ `c` の後に持っているテーブルは、残るものか、`c` が書いたものであること。 -/
def leftBy (lasts : String → Bool) (c : Code) : AtPlace := ⟨fun n x => x ≠ none → lasts n = false → n ∈ c.marks, fun _ h _ => h nofun⟩

theorem append_done {β : Type} : ∀ {p : Flow β}, p.append .done = p
  | .done => rfl
  | .stmt a _ => congrArg (Flow.stmt a) append_done
  | .raise a _ => congrArg (Flow.raise a) append_done
  | .ifs a b c y n _ => congrArg (Flow.ifs a b c y n) append_done
  | .guarded a b c _ => congrArg (Flow.guarded a b c) append_done

variable {D : Decls} {world : Nat → Nat → String → GoogleSql.Core.World} {W : GoogleSql.Tree.Reference.World} {S : GoogleSql.Tree.Meaning → Tables} {rd wr : String → Prop} {lasts P : String → Bool} {Q : Flow (GoogleSql.Tree.Reading Part) → Prop}

/-- One job. -/
theorem shapeOf_ok {j : Nat} {s s' : Seen} {p : Prog Part} {x : ReadJob Part} {qs : List (Part × Stmt)} {c : Code} {os : List Owed} (h : shapeOf j P s p x qs = .ok (c, s', os)) (hc : c.plain = true) (hr : c.returns = false)
    {Γ : Scene} (hb : Before lasts P s Γ) (ho : ∀ o ∈ os, o.Met W S P wr (AnyAt D world)) (hu : ∀ r, p.unroll.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks x.2.flatten.length) x.2) r → ∀ a ∈ r.every, a.Uses rd wr) :
    ∃ r Γ', p.unroll.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks x.2.flatten.length) x.2) r ∧ Told S P rd wr (AnyAt D world) partRole (partKind j) W Γ c.trail p.unroll r Γ' ∧
      Γ'.saved = none ∧ Γ'.funs = s'.funs ∧ Γ'.procs = Γ.procs ∧ Γ'.holds = leftBy lasts c := by
  simp only [shapeOf, GoogleSql.Tree.Reference.bind_ok, need_ok, orElse_ok, Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true, isDone_ok, Prod.exists, List.isEmpty_iff] at h
  obtain ⟨r, rest, h1, rfl, c', h2, s1, p1, r1, os1, h3, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  obtain ⟨g, h4, h5⟩ := GoogleSql.Tree.readFlow_reads h1
  rw [List.append_nil] at h4
  subst h4
  have hi : s.Is false { Γ with holds := .any } := ⟨hb.vars, hb.funs, hb.zone, rfl, by simp [hb.saved]⟩
  obtain ⟨q, u, h6, h7, h8⟩ := GoogleSql.Tree.Reference.follow_ok (W := W) (S := S) (rd := rd) (wr := wr) (Any := AnyAt D world) (role := partRole) 4096 h3 hi ho (hu r h5)
  rw [append_done] at h6 h7
  subst h6 h7
  refine ⟨_, { s1.on { Γ with holds := .any } with holds := leftBy lasts c' }, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show c'.trail = c' from GoogleSql.Tree.Reference.then_none hr]
    refine .holds (J := leftBy lasts c') (.weaker (I := .any) (fun _ _ _ => trivial) h8) fun {n m t st u} hm hrun _ k hk hl => ?_
    refine (GoogleSql.Tree.Reference.run_marks hc (hm.saved.trans hb.saved) hrun hk).resolve_left fun hne => ?_
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    have := hm.holds k
    rw [hy] at this
    exact hne (hm.clean k (hb.holds k y this hl))
  · exact hb.saved
  all_goals rfl

/-- **Jobs that pass the test have the shape `Told`.**

題名: 検査を通ったジョブの並びは、別に示すことが成り立てば、`Told` の形のスクリプトの並びである

変数:
* `D` — 変換の宣言
* `world` — 時刻と、文の始まる時刻と、文ごとの世界
* `W` — 書かれたスクリプトの周り
* `S` — スクリプトの前からあるものの内容
* `rd`、`wr` — 読む名前と、書く名前
* `P` — Flowtract がスクリプトの中に作るテーブルの名前であること
* `lasts` — 名前が、ジョブの後にも残ること
* `Q` — 読んだスクリプトのそれぞれに求めること
* `used`、`j`、`s`、`Γ` — 前のジョブとともに終わった名前と、最初のジョブの番号と、その前に見えるもの
* `ps`、`js`、`qs` — 構文木のスクリプトと、読んだジョブと、FOR の問い合わせ
* `ys` — 検査の答え -/
theorem shapesOf_ok (hS : ∀ M n r, P n = true ∨ lasts n = false → ¬ S M n r) (hQ : ∀ r, Q r → ∀ a ∈ r.every, a.Uses rd wr) :
    ∀ {ps : List (Prog Part)} {js : List (ReadJob Part)} {used : List String} {j : Nat} {s : Seen} {qs : List (List (Part × Stmt))} {ys : List ShapedJob}, shapesOf P lasts used j s ps js qs = .ok ys →
      (∀ n ∈ used, lasts n = false) → ∀ {Γ : Scene}, Before lasts (jobNames P used) s Γ → (∀ y ∈ ys, ∀ o ∈ y.owed, o.Met W S (jobNames P y.used) wr (AnyAt D world)) →
      (∀ x ∈ js, ∀ (p : Flow Part) (n : Nat) r, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks n) x.2) r → Q r) → JobsTold D world W S rd wr lasts Q j (jobNames P used) Γ (ys.map (·.code)) (ps.map (·.unroll)) js
  | [], [], _, _, _, _, _, h, _, _, _, _, _ => by cases h; exact .nil
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | p :: ps, x :: js, used, j, s, qs, ys, h, hused, Γ, hb, ho, hq => by
    simp only [shapesOf, GoogleSql.Tree.Reference.bind_ok, need_ok, Except.ok.injEq, Bool.and_eq_true, Bool.not_eq_true', Prod.exists] at h
    obtain ⟨c, s', os, h1, ⟨h2, h3⟩, rest, h4, rfl⟩ := h
    have hP : ∀ M n r, jobNames P used n = true → ¬ S M n r := fun M n r hn => hS M n r (by
      simp only [jobNames, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn.imp_right (hused n))
    obtain ⟨r, Γ1, h5, h6, h7, h8, h9, h10⟩ := shapeOf_ok (W := W) (S := S) (D := D) (world := world) (rd := rd) h1 h2 h3 hb (ho _ List.mem_cons_self) fun r hr => hQ r (hq x List.mem_cons_self _ _ r hr)
    let used' := used ++ c.marks.filter (!lasts ·)
    have names : ∀ n, jobNames P used' n = true ↔ jobNames P used n = true ∨ (n ∈ c.marks ∧ lasts n = false) := fun n => by simp [jobNames, used', or_assoc]
    let Γ2 : Scene := { Γ1 with vars := [], funs := Γ1.funs.filter (lasts ·.1), procs := Γ1.procs.filter (lasts ·.1), zone := none, depth := 0, callers := [], saved := none, holds := ⟨fun n y => ∃ x, Γ1.holds n x ∧ y = if lasts n = true then x else none, fun {n _ _ _} hg ⟨x, hx, e⟩ => by
      by_cases hl : lasts n = true
      · rw [ite_eq_left hl] at e; subst e; exact ⟨_, Γ1.holds.fewer hg hx, by rw [ite_eq_left hl]⟩
      · rw [ite_eq_right hl] at e; cases e⟩ }
    have hbet : Between lasts (jobNames P used) Γ1 (jobNames P used') Γ2 :=
      { closed := h7, vars := rfl, funs := rfl, procs := rfl, zone := rfl, depth := rfl, callers := rfl, saved := rfl
        more := fun n hn => (names n).2 (.inl hn)
        same := fun n hl hn => ((names n).1 hn).resolve_right fun h => by rw [hl] at h; exact Bool.noConfusion h.2
        left := fun n x hl hx => (names n).2 (.inr ⟨by rw [h10] at hx; exact hx nofun hl, hl⟩)
        holds := fun _ x hx => ⟨x, hx, rfl⟩ }
    refine .cons hP h5 (hq x List.mem_cons_self _ _ r h5) h6 hbet (shapesOf_ok hS hQ h4 ?_ ⟨rfl, congrArg (List.filter _) h8, rfl, rfl, ?_⟩ (fun y hy => ho y (List.mem_cons_of_mem _ hy)) fun x hx => hq x (List.mem_cons_of_mem _ hx))
    · intro n hn
      rcases List.mem_append.1 hn with hn | hn
      · exact hused n hn
      · simpa using (List.mem_filter.1 hn).2
    · rintro n y ⟨z, _, e⟩ hl
      rw [ite_eq_right (by rw [hl]; exact Bool.false_ne_true)] at e
      cases e

end Flowtract.Translate
