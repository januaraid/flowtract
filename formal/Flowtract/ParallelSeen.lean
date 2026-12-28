import Flowtract.ParallelDrawn

/-!
# Flowtract.ParallelSeen — a drawn contents as a table of its own

`drawn_serial` lets every reference without a declared order draw one of the contents its table has had. The formal model of a pipeline has no such references: it has tables. Here a drawn contents becomes a
table (`Item.draw`): one statement makes it before its reader, and it holds the contents from before the run or those the table has at that moment, one of the two as a whole. This is the same where the table is
written by one statement, which stands before the reading (`Laid`), and where the drawn table is read by one statement.
-/

namespace Flowtract.Parallel

variable {V : Type}

/-- 意味: 書かれた文 `u` を、参照の名前をそのままテーブルの名前とみて、実行する文。順序の無い参照は、選んだ内容のテーブルを読む。 -/
def Text.named (u : Text V) : Stmt V := ⟨u.refs, u.writes, u.run, u.fails, u.run_refs, u.fails_refs, u.ends⟩

/-- 意味: モデルの文。プロジェクトの文か、選んだ内容のテーブル `seen` を作るもの。後者は、`before` の内容か、いまの `table` の内容の、どちらか 1 つの全体である。 -/
inductive Item (V : Type) where
  | text (u : Text V)
  | draw (seen before table : String)

/-- 意味: テーブル `seen` の内容を、`before` か `table` の、どちらかの内容の全体にする文。どちらになるかは決まっていない。失敗しない。 -/
def drawStmt (seen before table : String) : Stmt V where
  reads := [before, table]
  writes := [seen]
  run r o := o seen = r before ∨ o seen = r table
  fails _ := False
  run_reads h := by rw [h before (by simp), h table (by simp)]; exact id
  fails_reads _ := id
  ends r := .inr ⟨fun _ => r before, .inl rfl⟩

def Item.stmt : Item V → Stmt V
  | .text u => u.named
  | .draw s b t => drawStmt s b t

/-- 意味: モデルの文のうち、プロジェクトの文。 -/
def Item.text? : Item V → Option (Text V)
  | .text u => some u
  | .draw .. => none

/-- 意味: 文 `u` が、順序の無い参照 `n` を持つこと。 -/
def Text.Loose (u : Text V) (n : String) : Prop := n ∈ u.refs ∧ u.loose n = true

/-- **The condition on the list of the model.** `Z` says which names are drawn contents, and `plain` gives the table behind such a name.

意味: 選んだ内容のテーブルを、それを読む文より前に、もとのテーブルを書く文より後に置いた並び。`made` は、もう作ったもの。プロジェクトの文は、それを書かず、順序の無い参照でだけ読む。`before` に書く文は無い。 -/
def Laid (Z : String → Bool) (plain : String → String) : List String → List (Item V) → Prop
  | _, [] => True
  | made, .text u :: is => (∀ n ∈ u.refs, u.loose n = Z n ∧ u.table n = (if Z n then plain n else n) ∧ (Z n = true → n ∈ made)) ∧ (∀ t ∈ u.writes, Z t = false) ∧ Laid Z plain made is
  | made, .draw s b t :: is => Z s = true ∧ Z b = false ∧ Z t = false ∧ t = plain s ∧ (∀ u ∈ is.filterMap Item.text?, t ∉ u.writes) ∧ Laid Z plain (s :: made) is

/-! ## One choice for the whole run -/

/-- 意味: `Runs` のうち、順序の無い参照 `n` の内容が、どの文でも `D n` であるもの。 -/
inductive RunsBy (D : Contents V) : List (Text V) → Past V → Past V → Prop
  | nil {h} : RunsBy D [] h h
  | cons {u us h r o h'} : u.Draws h r → (∀ n, u.Loose n → r n = D n) → u.run r o → RunsBy D us (h.write u o) h' → RunsBy D (u :: us) h h'

theorem RunsBy.congr {D E : Contents V} {us : List (Text V)} {a b : Past V} (h : RunsBy D us a b) (he : ∀ u ∈ us, ∀ n, u.Loose n → E n = D n) : RunsBy E us a b := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih =>
    exact .cons h1 (fun n hn => (h2 n hn).trans (he _ List.mem_cons_self n hn).symm) h3 (ih fun u hu => he u (List.mem_cons_of_mem _ hu))

theorem Runs.chosen {us : List (Text V)} {a b : Past V} (h : Runs us a b) (hp : us.Pairwise fun u v => ∀ n, u.Loose n → ¬v.Loose n) : ∃ D, RunsBy D us a b := by
  classical
  induction h with
  | @nil h => exact ⟨h.now, .nil⟩
  | @cons u us _ r _ _ h1 h2 _ ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨D, hD⟩ := ih hp.2
    refine ⟨fun n => if u.Loose n then r n else D n, .cons h1 (fun n hn => by simp [hn]) h2 (hD.congr fun v hv n hn => ?_)⟩
    have : ¬u.Loose n := fun h => hp.1 v hv n h hn
    simp [this]

theorem RunsBy.runs {D : Contents V} {us : List (Text V)} {a b : Past V} (h : RunsBy D us a b) : Runs us a b := by
  induction h with
  | nil => exact .nil
  | cons h1 _ h3 _ ih => exact .cons h1 h3 ih

theorem RunsBy.drew {D : Contents V} {us : List (Text V)} {a b : Past V} (h : RunsBy D us a b) {u : Text V} (hu : u ∈ us) {n : String} (hn : u.Loose n) : b.had (u.table n) (D n) := by
  induction h with
  | nil => cases hu
  | cons h1 h2 _ h4 ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h4.runs.had (.inl (h2 n hn ▸ (h1 n hn.1).2 hn.2))
    · exact ih hu

theorem Runs.unwritten {us : List (Text V)} {a b : Past V} (h : Runs us a b) {t : String} (ht : ∀ u ∈ us, t ∉ u.writes) : b.now t = a.now t ∧ ∀ v, b.had t v → a.had t v := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => h⟩
  | cons _ _ _ ih =>
    obtain ⟨h1, h2⟩ := ih fun u hu => ht u (List.mem_cons_of_mem _ hu)
    exact ⟨h1.trans (Past.write_now (ht _ List.mem_cons_self)), fun v hv => (h2 v hv).resolve_right fun h => ht _ List.mem_cons_self h.1⟩

/-- 題名: 1 つの文だけが書くテーブルが、実行の終わりまでに持ったことのある内容は、始まりの内容か、終わりの内容である

変数:
* `us` — 実行した文
* `a`、`b` — 実行の前と後
* `t` — テーブル
* `v` — 持ったことのある内容 -/
theorem Runs.two {us : List (Text V)} {a b : Past V} (h : Runs us a b) {t : String} (ht : us.Pairwise fun u v => t ∈ u.writes → t ∉ v.writes) (h0 : ∀ v, a.had t v → v = a.now t) {v : V}
    (hv : b.had t v) : v = a.now t ∨ v = b.now t := by
  induction h with
  | nil => exact .inl (h0 v hv)
  | @cons u us a r o b _ _ h3 ih =>
    rw [List.pairwise_cons] at ht
    by_cases hu : t ∈ u.writes
    · obtain ⟨k1, k2⟩ := h3.unwritten fun w hw => ht.1 w hw hu
      rcases k2 v hv with h | h
      · exact .inl (h0 v h)
      · refine .inr (h.2.trans ?_)
        rw [k1]; simp [Past.write, Stmt.write, Text.stmt, hu]
    · have e : (a.write u o).now t = a.now t := Past.write_now hu
      rw [← e]
      exact ih ht.2 (fun w hw => (h0 w (hw.resolve_right fun h => hu h.1)).trans e.symm) hv

/-! ## The list of the model -/

theorem named_write (u : Text V) (s o : Contents V) (t : String) : u.named.write s o t = u.stmt.write s o t := rfl

/-- 意味: モデルの内容 `S` が、プロジェクトのテーブルについては `N` と同じで、選んだ内容のテーブルのうち `made` のものは、`D` の選んだ内容であること。 -/
structure Mirrors (Z : String → Bool) (D N S : Contents V) (made : List String) : Prop where
  same : ∀ x, Z x = false → S x = N x
  drawn : ∀ n ∈ made, S n = D n

theorem Laid.serial {Z : String → Bool} {plain : String → String} {D : Contents V} {p : Past V} : ∀ {is : List (Item V)} {made : List String} {h : Past V} {S : Contents V},
    Laid Z plain made is → RunsBy D (is.filterMap Item.text?) h p → Mirrors Z D h.now S made → (∀ n ∈ made, Z n = true) →
    (∀ s b t, Item.draw s b t ∈ is → (∀ u ∈ is.filterMap Item.text?, b ∉ u.writes) ∧ (D s = h.now b ∨ D s = p.now t)) →
    ∃ E made', Serial (is.map Item.stmt) S E ∧ Mirrors Z D p.now E made' ∧ (∀ n ∈ made, n ∈ made') ∧ ∀ s b t, Item.draw s b t ∈ is → s ∈ made' := by
  intro is
  induction is with
  | nil => intro made h S _ hr ha _ _; cases hr; exact ⟨S, made, .nil, ha, fun _ h => h, fun _ _ _ h => by cases h⟩
  | cons i is ih =>
    intro made h S hl hr ha hz hd
    cases i with
    | text u =>
      obtain ⟨h1, h2, h3⟩ := hl
      cases hr with
      | @cons _ _ _ r o _ k1 k2 k3 k4 =>
        have hS : ∀ n ∈ u.refs, r n = S n := by
          intro n hn
          obtain ⟨e1, e2, e3⟩ := h1 n hn
          cases hZ : Z n with
          | true => rw [k2 n ⟨hn, e1.trans hZ⟩, ha.drawn n (e3 hZ)]
          | false =>
            rw [(k1 n hn).1 (e1.trans hZ), e2, hZ, ha.same n hZ]; rfl
        have ha' : Mirrors Z D (h.write u o).now (u.named.write S o) made := by
          refine ⟨fun x hx => ?_, fun n hn => ?_⟩
          · by_cases hw : x ∈ u.writes
            · simp [Past.write, Stmt.write, Text.stmt, Text.named, hw]
            · rw [Past.write_now hw, show u.named.write S o x = S x from write_other (u := u.named) hw]; exact ha.same x hx
          · rw [show u.named.write S o n = S n from write_other (u := u.named) fun hw => by have := hz n hn; rw [h2 n (show n ∈ u.writes from hw)] at this; cases this]
            exact ha.drawn n hn
        obtain ⟨E, made', i1, i2, i3, i4⟩ := ih h3 k4 ha' hz fun s b t hm => by
          obtain ⟨j1, j2⟩ := hd s b t (List.mem_cons_of_mem _ hm)
          refine ⟨fun w hw => j1 w (by simp only [List.filterMap_cons, Item.text?]; exact List.mem_cons_of_mem _ hw), ?_⟩
          rw [Past.write_now (j1 u (by simp only [List.filterMap_cons, Item.text?]; exact List.mem_cons_self))]; exact j2
        exact ⟨E, made', .cons (u.run_refs hS k3) i1, i2, i3, fun s b t hm => i4 s b t ((List.mem_cons.1 hm).resolve_left (by simp))⟩
    | draw s b t =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
      obtain ⟨j1, j2⟩ := hd s b t List.mem_cons_self
      have hr : RunsBy D (is.filterMap Item.text?) h p := hr
      have e : p.now t = h.now t := (hr.runs.unwritten h5).1
      have hw : ∀ x, x ≠ s → (drawStmt s b t).write S (fun _ => D s) x = S x := fun x hx => write_other (u := drawStmt s b t) (by simpa [drawStmt] using hx)
      have hws : (drawStmt s b t).write S (fun _ => D s) s = D s := by simp [Stmt.write, drawStmt]
      have ha' : Mirrors Z D h.now ((drawStmt s b t).write S fun _ => D s) (s :: made) := by
        refine ⟨fun x hx => ?_, fun n hn => ?_⟩
        · rw [hw x fun e => by rw [e, h1] at hx; cases hx]; exact ha.same x hx
        · by_cases hn' : n = s
          · rw [hn', hws]
          · rw [hw n hn']; exact ha.drawn n ((List.mem_cons.1 hn).resolve_left hn')
      obtain ⟨E, made', i1, i2, i3, i4⟩ := ih h6 hr ha' (fun n hn => (List.mem_cons.1 hn).elim (fun e => e ▸ h1) (hz n)) fun s' b' t' hm => hd s' b' t' (List.mem_cons_of_mem _ hm)
      refine ⟨E, made', .cons (o := fun _ => D s) ?_ i1, i2, fun n hn => i3 n (List.mem_cons_of_mem _ hn), fun s' b' t' hm => ?_⟩
      · show D s = S b ∨ D s = S t
        rw [ha.same b h2, ha.same t h3, ← e]; exact j2
      · rcases List.mem_cons.1 hm with e | hm
        · cases e; exact i3 _ List.mem_cons_self
        · exact i4 _ _ _ hm

theorem Laid.split {Z : String → Bool} {plain : String → String} : ∀ {I K : List (Item V)} {made : List String}, Laid Z plain made (I ++ K) →
    Laid Z plain made I ∧ ∃ made', Laid Z plain made' K ∧ ∀ n ∈ made', n ∈ made ∨ ∃ b t, Item.draw n b t ∈ I := by
  intro I
  induction I with
  | nil => exact fun {_ made} h => ⟨trivial, made, h, fun _ h => .inl h⟩
  | cons i I ih =>
    intro K made h
    cases i with
    | text u =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨k1, made', k2, k3⟩ := ih h3
      exact ⟨⟨h1, h2, k1⟩, made', k2, fun n hn => (k3 n hn).imp id fun ⟨b, t, h⟩ => ⟨b, t, List.mem_cons_of_mem _ h⟩⟩
    | draw s b t =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨k1, made', k2, k3⟩ := ih h6
      refine ⟨⟨h1, h2, h3, h4, fun u hu => h5 u (show u ∈ (I ++ K).filterMap Item.text? by rw [List.filterMap_append]; exact List.mem_append_left _ hu), k1⟩, made', k2, fun n hn => ?_⟩
      rcases k3 n hn with h | ⟨b, t, h⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨b, t, List.mem_cons_self⟩
        · exact .inl h
      · exact .inr ⟨b, t, List.mem_cons_of_mem _ h⟩

theorem Laid.plain {Z : String → Bool} {plain : String → String} : ∀ {is : List (Item V)} {made : List String}, Laid Z plain made is →
    (∀ s b t, Item.draw s b t ∈ is → t = plain s ∧ Z s = true) ∧ ∀ u ∈ is.filterMap Item.text?, ∀ n, u.Loose n → u.table n = plain n := by
  intro is
  induction is with
  | nil => exact fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons i is ih =>
    intro made h
    cases i with
    | text u =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨k1, k2⟩ := ih h3
      refine ⟨fun s b t hm => k1 s b t ((List.mem_cons.1 hm).resolve_left (by simp)), fun v hv n hn => ?_⟩
      rcases List.mem_cons.1 (show v ∈ u :: is.filterMap Item.text? from hv) with rfl | hv
      · obtain ⟨e1, e2, -⟩ := h1 n hn.1
        rw [e2, ← e1, hn.2]; rfl
      · exact k2 v hv n hn
    | draw s b t =>
      obtain ⟨h1, -, -, h4, -, h6⟩ := h
      obtain ⟨k1, k2⟩ := ih h6
      refine ⟨fun s' b' t' hm => ?_, k2⟩
      rcases List.mem_cons.1 hm with e | hm
      · cases e; exact ⟨h4, h1⟩
      · exact k1 _ _ _ hm

/-- **What the nodes of a pipeline have to be like**, so that a drawn contents can be a table.

意味: モデルの文の並び `is` が、内容 `s` から始まるとき、次のとおりであること。選んだ内容のテーブルは、読む文より前、もとのテーブルを書く文より後に作られる（`Laid`）。1 つのテーブルを読む文は 1 つ、もとのテーブルを書く文も
1 つまで。`before` には、もとのテーブルの始まりの内容があり、書く文は無い。 -/
structure Seen (Z : String → Bool) (plain : String → String) (s : Contents V) (is : List (Item V)) : Prop where
  laid : Laid Z plain [] is
  readers : (is.filterMap Item.text?).Pairwise fun u v => ∀ n, u.Loose n → ¬v.Loose n
  writers : ∀ n b t, Item.draw n b t ∈ is → (is.filterMap Item.text?).Pairwise fun u v => t ∈ u.writes → t ∉ v.writes
  before : ∀ n b t, Item.draw n b t ∈ is → s b = s t ∧ ∀ u ∈ is.filterMap Item.text?, b ∉ u.writes

/-- The first statements of the list, with the choice they make and one for the tables nobody has read yet. -/
theorem Seen.part {Z : String → Bool} {plain : String → String} {s : Contents V} {is I K : List (Item V)} (hs : Seen Z plain s is) (hi : is = I ++ K) {q : Past V}
    (hr : Runs (I.filterMap Item.text?) (.start s) q) {us : List (Text V)} (hus : ∀ u ∈ us, u ∈ K.filterMap Item.text?) {r : Contents V} (hd : ∀ u ∈ us, u.Draws q r)
    (hap : ∀ u ∈ I.filterMap Item.text?, ∀ v ∈ us, ∀ n, u.Loose n → ¬v.Loose n) :
    ∃ D E made, Serial (I.map Item.stmt) s E ∧ Mirrors Z D q.now E made ∧ (∀ a b t, Item.draw a b t ∈ I → a ∈ made) ∧ ∀ u ∈ us, ∀ n, u.Loose n → r n = D n := by
  classical
  have ht : is.filterMap Item.text? = I.filterMap Item.text? ++ K.filterMap Item.text? := by rw [hi, List.filterMap_append]
  have hl := hs.laid
  rw [hi] at hl
  obtain ⟨l1, -⟩ := hl.split
  obtain ⟨p1, p2⟩ := hs.laid.plain
  have hrd := hs.readers
  rw [ht, List.pairwise_append] at hrd
  obtain ⟨D, hD⟩ := hr.chosen hrd.1
  let R (n : String) : Prop := ∃ u ∈ I.filterMap Item.text?, u.Loose n
  let F (n : String) : Prop := ∃ u ∈ us, u.Loose n
  let D' : Contents V := fun n => if R n then D n else if F n then r n else s (plain n)
  have hD' : RunsBy D' (I.filterMap Item.text?) (.start s) q := hD.congr fun u hu n hn => by
    have : R n := ⟨u, hu, hn⟩
    simp [D', this]
  have two : ∀ a b t, Item.draw a b t ∈ I → ∀ v, q.had t v → v = s t ∨ v = q.now t := fun a b t hm v hv => by
    have hw := hs.writers a b t (hi ▸ List.mem_append_left _ hm)
    rw [ht, List.pairwise_append] at hw
    exact hr.two hw.1 (fun _ h => h) hv
  obtain ⟨E, made, e1, e2, -, e4⟩ := l1.serial (S := s) hD' ⟨fun _ _ => rfl, fun _ h => by cases h⟩ (fun _ h => by cases h) fun a b t hm => by
    have hm' : Item.draw a b t ∈ is := hi ▸ List.mem_append_left _ hm
    obtain ⟨b1, b2⟩ := hs.before a b t hm'
    refine ⟨fun u hu => b2 u (ht ▸ List.mem_append_left _ hu), ?_⟩
    show D' a = s b ∨ D' a = q.now t
    rw [b1]
    by_cases h1 : R a
    · obtain ⟨u, hu, hn⟩ := h1
      have := hD'.drew hu hn
      rw [p2 u (ht ▸ List.mem_append_left _ hu) a hn, ← (p1 a b t hm').1] at this
      exact two a b t hm _ this
    · by_cases h2 : F a
      · have e : D' a = r a := by simp [D', h1, h2]
        obtain ⟨u, hu, hn⟩ := h2
        have := (hd u hu a hn.1).2 hn.2
        rw [p2 u (ht ▸ List.mem_append_right _ (hus u hu)) a hn, ← (p1 a b t hm').1] at this
        rw [e]; exact two a b t hm _ this
      · left; simp [D', h1, h2, (p1 a b t hm').1]
  refine ⟨D', E, made, e1, e2, e4, fun u hu n hn => ?_⟩
  have h1 : ¬R n := fun ⟨w, hw, hn'⟩ => hap w hw u hu n hn' hn
  have h2 : F n := ⟨u, hu, hn⟩
  simp [D', h1, h2]

/-- **A parallel run ends as one run after another ends, in which each drawn contents is a table.**

題名: 順序の無い読み取りがあっても、並行に動く実行がすべて終わったときの、プロジェクトのどのテーブルの内容も、モデルの文を 1 つずつ実行して得られる。モデルでは、その読み取りの 1 つずつが、実行の前の内容か作り終えた内容の、どちらかの全体を持つ、別のテーブルを読む

変数:
* `js` — プロジェクトのノードの並び
* `is` — モデルの文の並び
* `Z` — 選んだ内容のテーブルの名前かどうか
* `plain` — 選んだ内容のテーブルの、もとのテーブルの名前
* `s` — 実行の前の内容
* `c` — 並行な実行の終わりの状態 -/
theorem seen_serial {js : List (Script V)} (hp : Placed js) {Z : String → Bool} {plain : String → String} {s : Contents V} {is : List (Item V)} (hs : Seen Z plain s is)
    (hi : is.filterMap Item.text? = textsOf js) {c : State V} (hr : Reaches (js.map Script.job) s c) (hc : c.complete (js.map Script.job)) :
    ∃ E, Serial (is.map Item.stmt) s E ∧ ∀ x, Z x = false → E x = c.now x := by
  obtain ⟨p, h1, h2⟩ := drawn_serial hp hr hc
  obtain ⟨D, E, made, e1, e2, -, -⟩ := hs.part (I := is) (K := []) (by simp) (q := p) (by rw [hi]; exact h1) (us := []) (fun _ h => by cases h) (r := s) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  exact ⟨E, e1, fun x hx => (e2.same x hx).trans (congrFun h2 x)⟩

theorem Fails.at {us : List (Text V)} {a : Past V} (h : Fails us a) : ∃ xs u ys q r, us = xs ++ u :: ys ∧ Runs xs a q ∧ u.Draws q r ∧ u.fails r := by
  induction h with
  | @here u us h r h1 h2 => exact ⟨[], u, us, h, r, rfl, .nil, h1, h2⟩
  | @later u us h r o h1 h2 _ ih =>
    obtain ⟨xs, v, ys, q, r', e, k1, k2, k3⟩ := ih
    exact ⟨u :: xs, v, ys, q, r', by rw [e]; rfl, .cons h1 h2 k1, k2, k3⟩

theorem Serial.fails {us vs : List (Stmt V)} {s E : Contents V} (h : Serial us s E) (hv : SerialFails vs E) : SerialFails (us ++ vs) s := by
  induction h with
  | nil => exact hv
  | cons h1 _ ih => exact .later h1 (ih hv)

/-- **Where a parallel run can fail, a run of the model can fail.**

題名: 順序の無い読み取りがあっても、並行に動く実行のどこかで文が失敗しうるなら、モデルの文を 1 つずつ実行しても、失敗しうる

変数:
* `js` — プロジェクトのノードの並び
* `is` — モデルの文の並び
* `Z` — 選んだ内容のテーブルの名前かどうか
* `plain` — 選んだ内容のテーブルの、もとのテーブルの名前
* `s` — 実行の前の内容
* `c` — 失敗しうる状態 -/
theorem seen_fails {js : List (Script V)} (hp : Placed js) {Z : String → Bool} {plain : String → String} {s : Contents V} {is : List (Item V)} (hs : Seen Z plain s is)
    (hi : is.filterMap Item.text? = textsOf js) {c : State V} (hr : Reaches (js.map Script.job) s c) (hf : c.breaks (js.map Script.job)) : SerialFails (is.map Item.stmt) s := by
  obtain ⟨xs, u, ys, q, r, e, k1, k2, k3⟩ := (drawn_fails hp hr hf).at
  rw [← hi] at e
  obtain ⟨I, K, rfl, hI, hK⟩ := List.filterMap_eq_append_iff.1 e
  obtain ⟨K1, i, K2, rfl, hn, hu, -⟩ := List.filterMap_eq_cons_iff.1 hK
  obtain rfl : i = .text u := by cases i <;> simp_all [Item.text?]
  have hI' : (I ++ K1).filterMap Item.text? = xs := by rw [List.filterMap_append, hI, List.filterMap_eq_nil_iff.2 hn, List.append_nil]
  have hrd := hs.readers
  rw [e, List.pairwise_append] at hrd
  obtain ⟨D, E, made, e1, e2, e3, e4⟩ := hs.part (I := I ++ K1) (K := .text u :: K2) (by simp) (q := q) (by rw [hI']; exact k1) (us := [u])
    (fun v hv => by cases List.mem_singleton.1 hv; exact List.mem_cons_self) (r := r) (fun v hv => by cases List.mem_singleton.1 hv; exact k2)
    (fun w hw v hv => by cases List.mem_singleton.1 hv; exact hrd.2.2 w (hI' ▸ hw) u List.mem_cons_self)
  have hl := hs.laid
  rw [show I ++ (K1 ++ .text u :: K2) = (I ++ K1) ++ .text u :: K2 by simp] at hl ⊢
  obtain ⟨-, made', ⟨m1, -, -⟩, m2⟩ := hl.split
  rw [List.map_append]
  refine e1.fails (.here (u.fails_refs (fun n hn => ?_) k3))
  obtain ⟨j1, j2, j3⟩ := m1 n hn
  cases hZ : Z n with
  | true =>
    rw [e4 u List.mem_cons_self n ⟨hn, j1.trans hZ⟩]
    rcases m2 n (j3 hZ) with h | ⟨b, t, h⟩
    · cases h
    · exact (e2.drawn n (e3 _ _ _ h)).symm
  | false => rw [(k2 n hn).1 (j1.trans hZ), j2, hZ]; exact (e2.same n hZ).symm

end Flowtract.Parallel
