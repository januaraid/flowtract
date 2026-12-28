import Flowtract.GoogleSql.Tree.Script.Fades

/-!
# Flowtract.GoogleSql.Tree.Script.Frames — where the statements of a script are told that rows go

`Script.worn_ev` is about statements to which losses were added at given places. Here it is shown which places these are.

* `withLoss_frames`, `withLoss_again`: what `withLoss` writes, once or for one table after another, is a list of such additions (`Frame`).
* `Frame.timed`: whatever moments the written statements have, they are the moments of a run in which rows go (`Script.Worn`).
* `Command.leaves_tracks`: `withLoss` knows the table whenever the script has made it or changed it, with the columns it has. So nothing is left out while the table is there.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: `Block` から、時点を除いたもの。 -/
def Block.frame (b : Block) : Frame := ⟨b.read, b.within, b.after.map fun x => (x.table, x.fading)⟩

/-! ## What `withLoss` writes -/

theorem goes_written (e : Schema.Expiry) (now : Option Target) : (goes e now).map (fun x => x.1.loseRows x.2) = lossNow e now := by
  cases now with
  | none => rfl
  | some t => simp only [goes, lossNow, Option.bind_some]; cases t.fading e <;> rfl

/-- 意味: 読んだ文 `cs` に、`withLoss` が書き加えるもの。 -/
def framesOf (es : List Fading) (e : Schema.Expiry) (n : String) : Option Target → List Command → List Frame
  | _, [] => []
  | now, c :: cs => ⟨c, [(now.bind (Target.fading e)).toList ++ es], if c.isBeside then [] else goes e (c.leaves n now)⟩ :: framesOf es e n (c.leaves n now) cs

theorem framesOf_read {es : List Fading} {e : Schema.Expiry} {n : String} : ∀ (cs : List Command) (now : Option Target), (framesOf es e n now cs).map (·.read) = cs
  | [], _ => rfl
  | c :: cs, now => by rw [framesOf, List.map_cons, framesOf_read cs]

theorem withLoss_frames {es : List Fading} {e : Schema.Expiry} {n : String} : ∀ (cs : List Command) (now : Option Target),
    (framesOf es e n now cs).flatMap Frame.written = withLoss es e n now cs
  | [], _ => rfl
  | c :: cs, now => by
    rw [framesOf, List.flatMap_cons, withLoss_frames cs, withLoss, Frame.written]
    simp only [List.cons_append]
    congr 2
    split
    · rfl
    · exact goes_written ..

/-- 意味: 行が消える前のテーブル `n` が `now` のとき、`x` の行が消えた後の `n`。 -/
def goesOn (n : String) (now : Option Target) (x : Target × Fading) : Option Target := if x.1.name = n then some x.1 else now

/-- 意味: すでに書き加えた DELETE のそれぞれの後に、テーブル `n` の消えうる行のことを、さらに書き加えたもの。 -/
def between (e : Schema.Expiry) (n : String) : Option Target → List (Target × Fading) → List (Target × Fading)
  | _, [] => []
  | now, x :: xs => x :: (goes e (goesOn n now x) ++ between e n (goesOn n now x) xs)

/-- 意味: すでに書き加えたものに、テーブル `n` の消えうる行のことを、さらに書き加えたもの。 -/
def again (e : Schema.Expiry) (n : String) : Option Target → List Frame → List Frame
  | _, [] => []
  | now, f :: fs =>
    ⟨f.read, f.within ++ [(now.bind (Target.fading e)).toList], (if f.read.isBeside then [] else goes e (f.read.leaves n now)) ++ between e n (f.read.leaves n now) f.after⟩ ::
      again e n (f.after.foldl (goesOn n) (f.read.leaves n now)) fs

theorem again_read {e : Schema.Expiry} {n : String} : ∀ (fs : List Frame) (now : Option Target), (again e n now fs).map (·.read) = fs.map (·.read)
  | [], _ => rfl
  | f :: fs, now => by rw [again, List.map_cons, List.map_cons, again_read fs]

theorem Command.lossyAll_beside (ess : List (List Fading)) (c : Command) : (c.lossyAll ess).isBeside = c.isBeside := c.lossyAll_ind fun es c => by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

theorem Command.lossyAll_leaves (ess : List (List Fading)) (c : Command) (n : String) (now : Option Target) : (c.lossyAll ess).leaves n now = c.leaves n now :=
  c.lossyAll_ind (f := fun c => c.leaves n now) fun es c => by
    have out : ∀ q : Stmt, (q.lossy es).output = q.output := fun q => by unfold Stmt.lossy; split <;> rfl
    induction c with
    | gated f c ih => exact ih
    | create n m p q => simp only [Command.lossy, Command.leaves, out]
    | _ => rfl

theorem Target.loseRows_lossy (t : Target) (f : Fading) (es : List Fading) : (t.loseRows f).lossy es = t.loseRows f := by
  have : (f.test t.cols false).rename (losses es) = f.test t.cols false := by
    unfold Fading.test
    split
    · exact (Aging.cond_plain ..).1 _
    · with_unfolding_all rfl
  simp only [Target.loseRows, Command.lossy, Dml.lossy_eq, Dml.rename, this]

theorem withLoss_append {es : List Fading} {e : Schema.Expiry} {n : String} : ∀ (a b : List Command) (now : Option Target),
    withLoss es e n now (a ++ b) = withLoss es e n now a ++ withLoss es e n (a.foldl (fun now c => c.leaves n now) now) b
  | [], _, _ => rfl
  | c :: a, b, now => by simp only [List.cons_append, withLoss, withLoss_append a b, List.append_assoc, List.foldl_cons]

theorem between_written {e : Schema.Expiry} {n : String} : ∀ (xs : List (Target × Fading)) (now : Option Target),
    (between e n now xs).map (fun x => x.1.loseRows x.2) = withLoss [] e n now (xs.map fun x => x.1.loseRows x.2) ∧
      (xs.map fun x => x.1.loseRows x.2).foldl (fun now c => c.leaves n now) now = xs.foldl (goesOn n) now
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, now => by
    obtain ⟨h1, h2⟩ := between_written xs (goesOn n now x)
    refine ⟨?_, h2⟩
    rw [between, List.map_cons, List.map_append, goes_written, h1, List.map_cons, withLoss, Target.loseRows_lossy]
    rfl

/-- 題名: 書き加えた後の並びに、別のテーブルの消えうる行のことをさらに書き加えた並びも、読んだ文のそれぞれに書き加えたものである

変数:
* `e` — 期限
* `n` — さらに書き加えるテーブルの名前
* `fs` — 読んだ文と、すでに書き加えたもの
* `now` — 最初の文の前のテーブル -/
theorem withLoss_again {e : Schema.Expiry} {n : String} : ∀ (fs : List Frame) (now : Option Target),
    (again e n now fs).flatMap Frame.written = withLoss [] e n now (fs.flatMap Frame.written)
  | [], _ => rfl
  | f :: fs, now => by
    obtain ⟨h1, h2⟩ := between_written (e := e) (n := n) f.after (f.read.leaves n now)
    rw [again, List.flatMap_cons, List.flatMap_cons, withLoss_append, withLoss_again fs]
    congr 1
    · simp only [Frame.written, withLoss, Command.lossyAll_beside, Command.lossyAll_leaves, List.map_append, h1, List.append_nil]
      congr 1
      · simp only [Command.lossyAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · congr 1
        split
        · rfl
        · exact goes_written ..
    · simp only [Frame.written, List.foldl_cons, Command.lossyAll_leaves, h2]

/-! ## The moments -/

section
variable {D : Decls} {W : String → World} {S : String → Tables}

/-- 意味: 名前 `ms` に、時点 `W` の消えることを割り当てたもの。 -/
def timedLosses (W : String → World) (ms : List String) (xs : List (Target × Fading)) : List Loss := (ms.zip xs).map fun p => ⟨W p.1, p.1, p.2.1, p.2.2⟩

theorem timedLosses_written : ∀ {ms : List String} {xs : List (Target × Fading)}, ms.length = xs.length →
    (timedLosses W ms xs).map (·.written D S) = withMoment S (fun n => meaning D (W n) n) ms (xs.map fun x => x.1.loseRows x.2) ∧
      (timedLosses W ms xs).map (fun x => (x.table, x.fading)) = xs
  | [], [], _ => ⟨rfl, rfl⟩
  | m :: ms, x :: xs, h => by
    obtain ⟨h1, h2⟩ := timedLosses_written (ms := ms) (xs := xs) (Nat.succ.inj h)
    simp only [timedLosses, withMoment, List.zip_cons_cons, List.map_cons] at h1 h2 ⊢
    exact ⟨by rw [h1]; rfl, by rw [h2]⟩

theorem withMoment_append {M : String → Meaning} {a b : List Command} : ∀ {ms : List String}, ms.length = (a ++ b).length →
    withMoment S M ms (a ++ b) = withMoment S M (ms.take a.length) a ++ withMoment S M (ms.drop a.length) b := by
  intro ms h
  unfold withMoment
  rw [← List.map_append, ← List.zip_append (by simp at h ⊢; omega), List.take_append_drop]

/-- 意味: 行が消えることを、時点が `W` のとおりであるとしたもの。 -/
def Loss.at (W : String → World) (x : Loss) : Loss := { x with world := W x.node }

/-- 意味: 文と、その後に行が消えることを、時点が `W` のとおりであるとしたもの。名前は変わらない。 -/
def Block.at (W : String → World) (b : Block) : Block := { b with world := W b.node, after := b.after.map (·.at W) }

/-- 意味: 文と、その後に行が消えることの、時点の名前。 -/
def Block.names (b : Block) : List String := b.node :: b.after.map (·.node)

theorem timedLosses_at {W W' : String → World} (ms : List String) (xs : List (Target × Fading)) : (timedLosses W ms xs).map (·.at W') = timedLosses W' ms xs := by
  simp [timedLosses, Loss.at]

theorem timedLosses_names {W : String → World} : ∀ {ms : List String} {xs : List (Target × Fading)}, ms.length = xs.length → (timedLosses W ms xs).map (·.node) = ms
  | [], [], _ => rfl
  | m :: ms, x :: xs, h => by
    have := timedLosses_names (W := W) (ms := ms) (xs := xs) (Nat.succ.inj h)
    simp only [timedLosses, List.zip_cons_cons, List.map_cons] at this ⊢
    rw [this]

/-- **The moments of the written statements are moments of a run in which rows go.** The names are given out once, whatever the moments and the world are.

題名: 書き加えた後の文のそれぞれが、どの時点を持つとしても、その並びは、読んだ文を行い、その間に行が消える実行の、時点の付いた並びである

文と消えることのそれぞれに付く名前は、時点にも、宣言にも、外の内容にもよらず決まり、並べれば `ms` である。

変数:
* `W0` — 初めに置く時点。どれでもよい
* `fs` — 読んだ文と、書き加えるもの
* `ms` — 書き加えた後の文のそれぞれの名前 -/
theorem Frame.timed (W0 : String → World) : ∀ {fs : List Frame} {ms : List String}, ms.length = (fs.flatMap Frame.written).length →
    ∃ bs : List Block, bs.map Block.frame = fs ∧ bs.flatMap Block.names = ms ∧ ∀ (D : Decls) (W : String → World) (S : String → Tables),
      (bs.map (·.at W)).flatMap (·.written D S) = withMoment S (fun n => meaning D (W n) n) ms (fs.flatMap Frame.written)
  | [], ms, h => ⟨[], rfl, by simpa [eq_comm] using h, fun _ _ _ => by unfold withMoment; simp⟩
  | f :: fs, ms, h => by
    rw [List.flatMap_cons] at h ⊢
    obtain ⟨bs, h1, h0, h2⟩ := Frame.timed W0 (fs := fs) (ms := ms.drop f.written.length) (by simp at h ⊢; omega)
    have h3 : (ms.take f.written.length).length = f.written.length := by simp at h ⊢; omega
    cases h4 : ms.take f.written.length with
    | nil => rw [h4] at h3; cases h3
    | cons m ms1 =>
      rw [h4] at h3
      have hl : ms1.length = f.after.length := by simpa [Frame.written] using h3
      refine ⟨⟨W0 m, m, f.read, f.within, timedLosses W0 ms1 f.after⟩ :: bs, ?_, ?_, fun D W S => ?_⟩
      · rw [List.map_cons, h1]; simp only [Block.frame, (timedLosses_written (D := ⟨fun _ => none, [], [], [], false⟩) (S := fun _ _ _ => True) hl).2]
      · rw [List.flatMap_cons, h0, Block.names, timedLosses_names hl, ← h4, List.take_append_drop]
      · rw [withMoment_append h, ← h2 D W S, h4, List.map_cons, List.flatMap_cons, Block.written]
        simp only [Block.at, timedLosses_at, (timedLosses_written (D := D) (S := S) hl).1]
        rfl
end

/-! ## Nothing is left out -/

/-- **What makes an addition complete**, for the table `n` with the expiration `e`, whatever else was added.

意味: 読んだ文のどれについても、(1) その前にテーブル `n` が在るなら（`now`）、その消えうる行が、走査で欠けていてもよいとされ、(2) その文が次の文の一部でなく、その後に `n` が在るなら、その消えうる行が消えることが、
書き加えてあること。 -/
def Trails (e : Schema.Expiry) (n : String) : Option Target → List Frame → Prop
  | _, [] => True
  | now, f :: fs => (∀ g, now.bind (Target.fading e) = some g → g ∈ f.within.flatten) ∧
      (f.read.isBeside = false → ∀ x ∈ goes e (f.read.leaves n now), x ∈ f.after) ∧ Trails e n (f.after.foldl (goesOn n) (f.read.leaves n now)) fs

/-- 意味: `withLoss` が知っているテーブルの名前が、`n` であること。 -/
def Calls (n : String) (now : Option Target) : Prop := ∀ t, now = some t → t.name = n

theorem Calls.leaves {n : String} {now : Option Target} (h : Calls n now) (c : Command) : Calls n (c.leaves n now) := by
  induction c with
  | gated f c ih => exact ih
  | dml t d => simp only [Command.leaves]; split; (intro u hu; cases hu; assumption); exact h
  | create m mode p q | empty m mode p cs =>
    simp only [Command.leaves]
    split
    · split
      · exact h
      · intro u hu; cases hu; rfl
    · exact h
  | drop m q => simp only [Command.leaves]; split; (intro u hu; cases hu); exact h
  | _ => exact h

theorem Calls.goes {n : String} {now : Option Target} (h : Calls n now) {e : Schema.Expiry} {x : Target × Fading} (hx : x ∈ goes e now) : now = some x.1 ∧ x.1.name = n ∧ x.1.fading e = some x.2 := by
  cases now with
  | none => cases hx
  | some t =>
    simp only [Tree.goes, Option.bind_some, Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨g, h1, rfl⟩ := hx
    exact ⟨rfl, h t rfl, h1⟩

theorem Calls.goesOn {n : String} {now : Option Target} (h : Calls n now) (x : Target × Fading) : Calls n (goesOn n now x) := by
  unfold Tree.goesOn; split
  · intro u hu; cases hu; assumption
  · exact h

theorem Calls.foldl {n : String} : ∀ (xs : List (Target × Fading)) {now : Option Target}, Calls n now → Calls n (xs.foldl (Tree.goesOn n) now)
  | [], _, h => h
  | x :: xs, _, h => Calls.foldl xs (h.goesOn x)

/-- Rows that go change neither the columns nor whether the table is there. -/
theorem goesOn_goes {n : String} {e : Schema.Expiry} {now : Option Target} (h : Calls n now) : (goes e now).foldl (goesOn n) now = now := by
  cases now with
  | none => rfl
  | some t =>
    simp only [goes, Option.bind_some]
    cases t.fading e with
    | none => rfl
    | some g => simp only [Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil, goesOn, h t rfl, ite_true]

theorem goesOn_other {n m : String} {e : Schema.Expiry} {now now' : Option Target} (h : Calls n now) (hm : n ≠ m) : (goes e now).foldl (goesOn m) now' = now' := by
  cases h1 : goes e now with
  | nil => rfl
  | cons x xs =>
    have h2 : (goes e now).length ≤ 1 := by unfold goes; cases now.bind _ <;> simp
    rw [h1] at h2
    have : xs = [] := List.length_eq_zero_iff.1 (by simp at h2; exact List.length_eq_zero_iff.2 h2)
    subst this
    have h3 := (h.goes (e := e) (x := x) (h1 ▸ .head _)).2.1
    simp only [List.foldl_cons, List.foldl_nil, goesOn, h3, ite_eq_right hm]

theorem between_goesOn {n : String} {e : Schema.Expiry} : ∀ (xs : List (Target × Fading)) {now : Option Target}, Calls n now →
    (between e n now xs).foldl (goesOn n) now = xs.foldl (goesOn n) now
  | [], _, _ => rfl
  | x :: xs, now, h => by
    rw [between, List.foldl_cons, List.foldl_append, goesOn_goes (h.goesOn x), between_goesOn xs (h.goesOn x)]; rfl

theorem between_other {n m : String} {e : Schema.Expiry} (hm : n ≠ m) : ∀ (xs : List (Target × Fading)) {now now' : Option Target}, Calls n now →
    (between e n now xs).foldl (goesOn m) now' = xs.foldl (goesOn m) now'
  | [], _, _, _ => rfl
  | x :: xs, now, now', h => by
    rw [between, List.foldl_cons, List.foldl_append, goesOn_other (h.goesOn x) hm, between_other hm xs (h.goesOn x)]; rfl

theorem between_mem {n : String} {e : Schema.Expiry} {y : Target × Fading} : ∀ (xs : List (Target × Fading)) {now : Option Target}, y ∈ xs → y ∈ between e n now xs
  | x :: xs, now, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (List.mem_append_right _ (between_mem xs h))

/-- 題名: `withLoss` は、テーブルが在ると知っているどの文の間にも、消えうる行のことを書き加える

変数:
* `es` — 読む走査で行が欠けていてもよいテーブル
* `e` — 期限
* `n` — テーブルの名前
* `cs` — 読んだ文
* `now` — 最初の文の前のテーブル -/
theorem framesOf_follows {es : List Fading} {e : Schema.Expiry} {n : String} : ∀ (cs : List Command) {now : Option Target}, Calls n now → Trails e n now (framesOf es e n now cs)
  | [], _, _ => trivial
  | c :: cs, now, h => by
    refine ⟨fun g hg => by simp [hg], fun hb x hx => by simpa [hb] using hx, ?_⟩
    have : ∀ b : Bool, (if b then [] else goes e (c.leaves n now)).foldl (goesOn n) (c.leaves n now) = c.leaves n now := by
      intro b; cases b
      · exact goesOn_goes (h.leaves c)
      · rfl
    simp only [this]
    exact framesOf_follows cs (h.leaves c)

theorem again_follows {e : Schema.Expiry} {n : String} : ∀ (fs : List Frame) {now : Option Target}, Calls n now → Trails e n now (again e n now fs)
  | [], _, _ => trivial
  | f :: fs, now, h => by
    refine ⟨fun g hg => by simp [hg], fun hb x hx => by simp only [hb]; exact List.mem_append_left _ hx, ?_⟩
    have : ∀ b : Bool, (if b then [] else goes e (f.read.leaves n now)).foldl (goesOn n) (f.read.leaves n now) = f.read.leaves n now := by
      intro b; cases b
      · exact goesOn_goes (h.leaves _)
      · rfl
    simp only [List.foldl_append, this, between_goesOn f.after (h.leaves _)]
    exact again_follows fs ((h.leaves _).foldl _)

/-- 題名: 別のテーブルのことをさらに書き加えても、すでに書き加えたものは、欠けない

変数:
* `e`、`n` — さらに書き加える期限と、テーブルの名前
* `e'`、`m` — すでに書き加えた期限と、テーブルの名前
* `fs` — 読んだ文と、すでに書き加えたもの -/
theorem again_keeps {e e' : Schema.Expiry} {n m : String} (hm : n ≠ m) : ∀ (fs : List Frame) {now now' : Option Target}, Calls n now → Trails e' m now' fs →
    Trails e' m now' (again e n now fs)
  | [], _, _, _, _ => trivial
  | f :: fs, now, now', h, ⟨h1, h2, h3⟩ => by
    refine ⟨fun g hg => ?_, fun hb x hx => List.mem_append_right _ (between_mem _ (h2 hb x hx)), ?_⟩
    · rw [List.flatten_append]; exact List.mem_append_left _ (h1 g hg)
    · have : ∀ b : Bool, (if b then [] else goes e (f.read.leaves n now)).foldl (goesOn m) (f.read.leaves m now') = f.read.leaves m now' := by
        intro b; cases b
        · exact goesOn_other (h.leaves _) hm
        · rfl
      simp only [List.foldl_append, this, between_other hm f.after (h.leaves _)]
      exact again_keeps hm fs ((h.leaves _).foldl _) h3

/-- **What `withLoss` knows of a table is what the script did to it.**

意味: スクリプトの文がテーブル `n` に行を残していれば（状態 `st`）、`now` は、そのテーブルを、残した行の列の型で知っている。文が `n` を消していれば、`now` は「なし」。`now` がテーブルを知っているなら、`n` は確かに在る。 -/
structure Tracks (E : String → Option Bool) (n : String) (now : Option Target) (st : State) : Prop where
  made : ∀ rows, st.lookup n = some (some rows) → ∃ t, now = some t ∧ ∀ r ∈ rows, Core.Row.write r t.types = some r
  gone : st.lookup n = some none → now = none
  there : ∀ t, now = some t → ∀ p, st.has E n p = some true

theorem tracks_start {E : String → Option Bool} {n : String} {now : Option Target} (h : ∀ t, now = some t → E n = some true) : Tracks E n now [] :=
  ⟨nofun, nofun, fun t ht p => by simp only [State.has, List.lookup]; rw [h t ht]; rfl⟩

section
variable {M : Meaning} {E : String → Option Bool} {T : Tables} {st st' : State} {n : String} {now : Option Target}

theorem Command.leaves_types {c : Command} (hc : c.sound = true) (ha : c.assigns n = false) (hr : ∀ m p, c.creates = some (m, .keep, p) → m = n → now = none) :
    ∀ k ∈ c.writes.zip c.types, k.1 = n → ∃ t, c.leaves n now = some t ∧ t.types = k.2 := by
  induction c with
  | gated f c ih =>
    simp only [Command.sound, Bool.and_eq_true] at hc
    refine ih hc.1 ha fun m p h => ?_
    cases c <;> first | (cases h; done) | exact absurd hc.2 (by simp [Command.kept])
  | dml t d => intro k hk h; cases List.mem_singleton.1 hk; exact ⟨t, by simp only [Command.leaves]; exact ite_eq_left h, rfl⟩
  | create m mode p q =>
    intro k hk h
    cases List.mem_singleton.1 hk
    have h2 : (decide (mode = .keep) && now.isSome) = false := by
      by_cases hm : mode = .keep
      · subst hm; rw [hr m p rfl h]; rfl
      · simp [hm]
    refine ⟨_, by simp only [Command.leaves, ite_eq_left h, h2]; rfl, ?_⟩
    simp only [Target.types, fresh_types, Stmt.types, List.filterMap_map]
    rfl
  | empty m mode p cs =>
    intro k hk h
    cases List.mem_singleton.1 hk
    have h2 : (decide (mode = .keep) && now.isSome) = false := by
      by_cases hm : mode = .keep
      · subst hm; rw [hr m p rfl h]; rfl
      · simp [hm]
    refine ⟨_, by simp only [Command.leaves, ite_eq_left h, h2]; rfl, ?_⟩
    simp only [Target.types, fresh_types]
  | drop | assert | query => intro k hk; cases hk
  | set ns q =>
    intro k hk h
    have := (List.of_mem_zip hk).1
    simp only [Command.assigns, List.contains_eq_mem, decide_eq_false_iff_not] at ha
    exact absurd (h ▸ this) ha

theorem Command.leaves_apart {c : Command} (hw : n ∉ c.writes) (hd : n ∉ c.dropped) : c.leaves n now = now := by
  induction c with
  | gated f c ih => exact ih hw hd
  | dml t d => simp only [Command.leaves]; exact ite_eq_right fun h => hw (by simp [Command.writes, h])
  | create m mode p q | empty m mode p cs => simp only [Command.leaves]; exact ite_eq_right fun h => hw (by simp [Command.writes, h])
  | drop m q => simp only [Command.leaves]; exact ite_eq_right fun h => hd (by simp [Command.dropped, h])
  | _ => rfl

/-- 題名: 文 1 つの後も、`withLoss` は、スクリプトが残したテーブルを、その列の型で知っている

変数の名前と、テーブル `n` の名前は違うとする（`ha`）。`IF NOT EXISTS` の付いた CREATE TABLE では、テーブルが在るかどうかが分かっているとする（`hk`）。変換は、分からないものを断る。

変数:
* `c` — 文。`hc`: 翻訳できる形である
* `now` — 文の前に知っているテーブル
* `st`、`st'` — 文の前と後の状態 -/
theorem Command.leaves_tracks {c : Command} (hc : c.sound = true) (ha : c.assigns n = false) (hk : ∀ p, c.creates = some (n, .keep, p) → st.has E n p ≠ none)
    (h : Step.Ev M E T st c (.ok st')) (ht : Tracks E n now st) : Tracks E n (c.leaves n now) st' := by
  cases h with
  | run h1 h2 =>
    rename_i rs
    obtain ⟨ks, k1, k2, k3, k4⟩ := command_typed hc h2 (names := c.writes) rfl
    have e1 : c.writes.zip (rs.map some) = ks.map fun k => (k.1, some k.2.2) := by rw [← k1, ← k3, List.map_map, List.zip_map']; rfl
    have e2 : c.writes.zip c.types = ks.map fun k => (k.1, k.2.1) := by rw [← k1, ← k2, List.zip_map']
    have l1 := lookup_map_append (f := fun k : String × List SqlType × List (List Value) => some k.2.2) (g := (·.1)) (n := n) (l := st) (ks := ks)
    rw [← e1] at l1
    cases h3 : ks.find? (fun k => k.1 = n) with
    | some k =>
      have h4 := List.mem_of_find?_eq_some h3
      have h5 : k.1 = n := by simpa using List.find?_some h3
      obtain ⟨t, h6, h7⟩ := Command.leaves_types (n := n) (now := now) hc ha (fun m p h hm => by
        cases h8 : now with
        | none => rfl
        | some t =>
          have h9 := (runs_iff (c := c) (E := E) (st := st) (fun n q he => by subst he; exact h1)).1 h1 _ _ _ h
          rcases h9 with h9 | h9
          · cases h9
          · exact absurd (hm ▸ ht.there t h8 p) h9) (k.1, k.2.1) (e2 ▸ List.mem_map_of_mem h4) h5
      rw [h3] at l1
      exact ⟨fun rows hr => by rw [l1] at hr; cases hr; exact ⟨t, h6, by rw [h7]; exact k4 k h4⟩, fun hr => (by rw [l1] at hr; cases hr),
        fun _ _ p => by simp only [State.has, l1, Option.isSome_some]⟩
    | none =>
      have h4 : n ∉ c.writes := fun h => by
        rw [← k1] at h
        obtain ⟨k, h5, h6⟩ := List.mem_map.1 h
        simpa [h6] using List.find?_eq_none.1 h3 k h5
      have h5 : n ∉ c.dropped := fun h => by
        cases c with
        | drop => exact h1
        | gated f c =>
          simp only [Command.sound, Bool.and_eq_true] at hc
          cases c <;> first | (cases h; done) | exact absurd hc.2 (by simp [Command.kept])
        | _ => cases h
      rw [h3] at l1
      replace l1 : (c.writes.zip (rs.map some) ++ st).lookup n = st.lookup n := l1
      rw [Command.leaves_apart h4 h5]
      exact ⟨fun rows hr => ht.made rows (l1 ▸ hr), fun hr => ht.gone (l1 ▸ hr), fun t h p => by have := ht.there t h p; simp only [State.has, l1] at this ⊢; exact this⟩
  | keep h1 h2 =>
    rename_i m p
    by_cases hm : m = n
    · subst hm
      have go : Tracks E m (if now.isSome then now else c.leaves m now) st := by
        cases h3 : now with
        | some t => rw [h3] at ht; exact ht
        | none =>
          rw [h3] at ht
          have h5 : st.has E m p = some true := by
            cases h6 : st.has E m p with
            | none => exact absurd h6 (hk p h1)
            | some b => cases b with | true => rfl | false => exact absurd h6 h2
          refine ⟨fun rows h => (by obtain ⟨t, h4, _⟩ := ht.made rows h; cases h4), fun h => ?_, fun _ _ p' => ?_⟩
          · simp only [State.has, h, Option.isSome_none] at h2
            exact absurd rfl h2
          · unfold State.has at h5 ⊢
            split at h5 <;> rename_i h7
            · exact h5
            · cases h8 : E m with
              | none => rw [h8] at h5; cases p <;> cases h5
              | some b => rw [h8] at h5; exact h5
      cases c <;> cases h1
      all_goals
        cases h3 : now with
        | some t => rw [h3] at go; simpa [Command.leaves] using go
        | none => rw [h3] at go; exact go
    · rw [Command.leaves_apart]
      · exact ht
      · cases c <;> cases h1 <;> simpa [Command.writes] using fun h => hm h.symm
      · cases c <;> cases h1 <;> exact nofun
  | drop h1 =>
    rename_i m q
    simp only [Command.leaves]
    by_cases hm : m = n
    · subst hm
      rw [ite_eq_left rfl]
      exact ⟨fun rows h => by simp [List.lookup] at h, fun _ => rfl, nofun⟩
    · rw [ite_eq_right hm]
      have : ((m, none) :: st).lookup n = st.lookup n := by rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hm)]
      exact ⟨fun rows hr => ht.made rows (this ▸ hr), fun hr => ht.gone (this ▸ hr), fun t h p => by have := ht.there t h p; simp only [State.has, ‹List.lookup n _ = _›] at this ⊢; exact this⟩
end

section
variable {D : Decls} {E : String → Option Bool} {S : String → Tables} {st st1 : State} {n : String} {e : Schema.Expiry}

theorem Losses.tracks {xs : List Loss} (h : Losses D S st xs st1) : ∀ {now : Option Target}, Tracks E n now st →
    Tracks E n ((xs.map fun x => (x.table, x.fading)).foldl (goesOn n) now) st1 := by
  induction h with
  | nil => intro now h; exact h
  | @cons st x xs rows st' h1 _ ih =>
    intro now ht
    rw [List.map_cons, List.foldl_cons]
    refine ih ?_
    unfold goesOn
    split
    · rename_i hn
      have hn : x.table.name = n := hn
      subst hn
      have : ((x.table.name, some rows) :: st).lookup x.table.name = some (some rows) := by simp [List.lookup]
      refine ⟨fun r hr => ?_, fun hr => (by rw [this] at hr; cases hr), fun _ _ p => by simp only [State.has, this, Option.isSome_some]⟩
      rw [this] at hr; cases hr
      obtain ⟨_, _, _, _, _, _, h5⟩ := h1
      exact ⟨_, rfl, h5⟩
    · rename_i hn
      have : ((x.table.name, some rows) :: st).lookup n = st.lookup n := by rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hn)]
      exact ⟨fun rows hr => ht.made rows (this ▸ hr), fun hr => ht.gone (this ▸ hr), fun t h p => by
        have h2 := ht.there t h p; simp only [State.has, this] at h2 ⊢; exact h2⟩

/-- **Nothing is left out**: wherever the script has made or changed the table, every scan of the next statement is told that rows can be missing, and after every statement they can go.

題名: 行が期限で消えるテーブルをスクリプトが作るか変えた後では、そのテーブルを読む走査のどれでも、また、文のどの間と最後の文の後でも、消えうる行が消えることが、書き加えてある

`b` は、実行のどこかで行う文、`st1` はその前の状態、`st2` はその文の直後の状態。結論の 1 つ目は、`b` の前に行があるときの、`b` の走査について、2 つ目は、`b` の後に行があるときの、`b` の直後についてである。
次の文の一部である計算（`Command.isBeside`）の直後には書き加えない。1 つの文だからである。

述べていないこと: スクリプトがまだ作っても変えてもいないテーブルについて。最初の文の前から在ると分かっているテーブル（`now`）には、`Trails` が、最初の文から書き加えることを言う。

変数:
* `D` — 解析木の宣言。`hD`: 比較や時刻の計算の名前で、外部の処理を宣言していない
* `E` — スクリプトの前にテーブルが在るかどうかについて、分かっていること
* `S` — 文ごとの、スクリプトの前のテーブルの内容
* `n` — テーブルの名前。例: `p.mart.events`
* `e` — その期限
* `now` — 最初の文の前のテーブル
* `bs`、`b`、`rest` — 読んだ文と、書き加えたもの。`hf`: 書き加えるものは `withLoss` のとおりである
* `hc` — 書き加えた文は、翻訳できる形である
* `ha` — `n` は変数の名前でない
* `hk` — `IF NOT EXISTS` の付いた CREATE TABLE では、テーブルが在るかどうかが分かっている -/
theorem placed_complete (hD : Aging.Free D) {b : Block} {rest : List Block} {st2 : State} : ∀ {bs : List Block} {st : State} {now : Option Target},
    Calls n now → Trails e n now ((bs ++ b :: rest).map Block.frame) → Tracks E n now st →
    (hc : ∀ x ∈ bs ++ [b], (x.read.lossyAll x.within).sound = true) → (ha : ∀ x ∈ bs ++ [b], x.read.assigns n = false) →
    (hk : ∀ pre x post s, bs ++ [b] = pre ++ x :: post → Script.Worn D E S st pre (s, none) → ∀ p, x.read.creates = some (n, .keep, p) → s.has E n p ≠ none) →
    Script.Worn D E S st bs (st1, none) → Step.Worn D E S st1 b (.ok st2) →
    (∀ rows, st1.lookup n = some (some rows) → ∃ t : Target, t.name = n ∧ (∀ r ∈ rows, Core.Row.write r t.types = some r) ∧ ∀ g, t.fading e = some g → g ∈ b.within.flatten) ∧
      (b.read.isBeside = false → ∀ rows, st2.lookup n = some (some rows) →
        ∃ t : Target, t.name = n ∧ (∀ r ∈ rows, Core.Row.write r t.types = some r) ∧ ∀ g, t.fading e = some g → ∃ x ∈ b.after, x.table = t ∧ x.fading = g) := by
  have one : ∀ {x : Block} {s s' : State} {now}, (x.read.lossyAll x.within).sound = true → x.read.assigns n = false → (∀ p, x.read.creates = some (n, .keep, p) → s.has E n p ≠ none) →
      Step.Worn D E S s x (.ok s') → Tracks E n now s → Tracks E n (x.read.leaves n now) s' := by
    intro x s s' now h1 h2 h3 h4 h5
    have h2' : (x.read.lossyAll x.within).assigns n = false := by
      rw [Command.lossyAll_ind (f := fun c => c.assigns n) fun es c => ?_]
      · exact h2
      · induction c with
        | gated f c ih => exact ih
        | _ => rfl
    have := Command.leaves_tracks h1 h2' (fun p h => h3 p ((Command.lossyAll_creates _).symm.trans h)) (Step.worn_ev hD h4) h5
    rwa [Command.lossyAll_leaves] at this
  intro bs
  induction bs with
  | nil =>
    intro st now hn hf ht hc ha hk h1 h2
    cases h1
    obtain ⟨f1, f2, -⟩ := hf
    have ht2 := one (hc b (.head _)) (ha b (.head _)) (hk [] b [] _ rfl .done) h2 ht
    refine ⟨fun rows hr => ?_, fun hb rows hr => ?_⟩
    · obtain ⟨t, h3, h4⟩ := ht.made rows hr
      exact ⟨t, hn t h3, h4, fun g hg => f1 g (by rw [h3]; exact hg)⟩
    · obtain ⟨t, h3, h4⟩ := ht2.made rows hr
      refine ⟨t, hn.leaves _ t h3, h4, fun g hg => ?_⟩
      have h5 := f2 hb (t, g) (by show _ ∈ goes e (b.read.leaves n now); rw [h3]; simp [goes, hg])
      obtain ⟨x, h6, h7⟩ := List.mem_map.1 h5
      cases h7
      exact ⟨x, h6, rfl, rfl⟩
  | cons x bs ih =>
    intro st now hn hf ht hc ha hk h1 h2
    cases h1 with
    | next h3 h4 h5 =>
      obtain ⟨-, -, f3⟩ := hf
      have h6 := one (hc x (.head _)) (ha x (.head _)) (hk [] x _ _ rfl .done) h3 ht
      exact ih ((hn.leaves _).foldl _) f3 (h4.tracks h6) (fun y h => hc y (.tail _ h)) (fun y h => ha y (.tail _ h))
        (fun pre y post s h7 h8 => hk (x :: pre) y post s (by rw [List.cons_append, h7]; rfl) (.next h3 h4 h8)) h5 h2
end

end Flowtract.GoogleSql.Tree
