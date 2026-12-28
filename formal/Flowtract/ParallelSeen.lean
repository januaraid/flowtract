import Flowtract.ParallelDrawn

/-!
# Flowtract.ParallelSeen — a drawn contents as a table of its own

`drawn_serial` lets every reference without a declared order draw one of the contents its table has had. The formal model of a pipeline has no such references: it has tables. Here a drawn contents becomes a
table (`Item.draw`): one statement makes it before its reader, and it holds the contents from before the run or those the table has at that moment, one of the two as a whole. This is the same where the table is
written by one statement, which stands before the reading (`Laid`), and where the drawn table is read by one statement. Where another node read the table before by the declared order, what that node found takes the place
of the contents from before the run: once the new contents were read, nobody after that reads the old ones.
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

/-- **The condition on the list of the model.** `Z` says which names are drawn contents, and `plain` gives the table behind such a name.

意味: 選んだ内容のテーブルを、それを読む文より前に、もとのテーブルを書く文より後に置いた並び。`made` は、もう作ったもの。プロジェクトの文は、それを書かず、順序の無い参照でだけ読む。`before` は、選んだ内容のテーブルなら、もう作ったもので、もとのテーブルが同じである。 -/
def Laid (Z : String → Bool) (plain : String → String) : List String → List (Item V) → Prop
  | _, [] => True
  | made, .text u :: is => (∀ n ∈ u.refs, u.loose n = Z n ∧ u.table n = (if Z n then plain n else n) ∧ (Z n = true → n ∈ made)) ∧ (∀ t ∈ u.writes, Z t = false) ∧ Laid Z plain made is
  | made, .draw s b t :: is => Z s = true ∧ (Z b = true → b ∈ made ∧ plain b = t) ∧ Z t = false ∧ t = plain s ∧ (∀ u ∈ is.filterMap Item.text?, t ∉ u.writes) ∧ Laid Z plain (s :: made) is

/-! ## What a table has had -/

variable {D : Contents V}

theorem Runs.unwritten {us : List (Text V)} {a b : Past V} (h : Runs D us a b) {t : String} (ht : ∀ u ∈ us, t ∉ u.writes) : b.now t = a.now t ∧ ∀ v, b.had t v → a.had t v := by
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
theorem Runs.two {us : List (Text V)} {a b : Past V} (h : Runs D us a b) {t : String} (ht : us.Pairwise fun u v => t ∈ u.writes → t ∉ v.writes) (h0 : ∀ v, a.had t v → v = a.now t) {v : V}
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
    Laid Z plain made is → Runs D (is.filterMap Item.text?) h p → Mirrors Z D h.now S made → (∀ n ∈ made, Z n = true) →
    (∀ s b t, Item.draw s b t ∈ is → D s = p.now t ∨ if Z b then D s = D b else D s = h.now b ∧ ∀ u ∈ is.filterMap Item.text?, b ∉ u.writes) →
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
      | @cons _ _ _ r o _ k1 k3 k4 =>
        have hS : ∀ n ∈ u.refs, r n = S n := by
          intro n hn
          obtain ⟨e1, e2, e3⟩ := h1 n hn
          cases hZ : Z n with
          | true => rw [((k1 n hn).2 (e1.trans hZ)).1, ha.drawn n (e3 hZ)]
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
          refine (hd s b t (List.mem_cons_of_mem _ hm)).imp id fun k => ?_
          split
          · rename_i hb; rwa [ite_eq_left hb] at k
          · rename_i hb
            rw [ite_eq_right hb] at k
            exact ⟨by rw [Past.write_now (k.2 u List.mem_cons_self)]; exact k.1, fun w hw => k.2 w (List.mem_cons_of_mem _ hw)⟩
        exact ⟨E, made', .cons (u.run_refs hS k3) i1, i2, i3, fun s b t hm => i4 s b t ((List.mem_cons.1 hm).resolve_left (by simp))⟩
    | draw s b t =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
      have j2 := hd s b t List.mem_cons_self
      have hr : Runs D (is.filterMap Item.text?) h p := hr
      have e : p.now t = h.now t := (hr.unwritten h5).1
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
        rw [ha.same t h3, ← e]
        rcases j2 with j2 | j2
        · exact .inr j2
        · cases hb : Z b with
          | true => rw [ite_eq_left hb] at j2; exact .inl (j2.trans (ha.drawn b (h2 hb).1).symm)
          | false => rw [ite_eq_right (by simp [hb])] at j2; exact .inl (j2.1.trans (ha.same b hb).symm)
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

意味: モデルの文の並び `is` が、内容 `s` から始まるとき、次のとおりであること。選んだ内容のテーブルは、読む文より前、もとのテーブルを書く文より後に作られる（`Laid`）。もとのテーブルを書く文は 1 つまで。`before` には、もとのテーブルの
始まりの内容があり、書く文は無いか、同じテーブルの、先の（`Q`）読み取りの選んだ内容である。`Q n m` は、`n` を読むノードが、宣言された順序で `m` を読むノードより先であること。 -/
structure Seen (Z : String → Bool) (plain : String → String) (Q : String → String → Prop) (js : List (Script V)) (s : Contents V) (is : List (Item V)) : Prop where
  laid : Laid Z plain [] is
  writers : ∀ n b t, Item.draw n b t ∈ is → Single js t
  before : ∀ n b t, Item.draw n b t ∈ is → if Z b then Q b n else s b = s t ∧ ∀ u ∈ is.filterMap Item.text?, b ∉ u.writes
  trans : ∀ {a b c}, Q a b → Q b c → Q a c
  ordered : ∀ {n m}, Q n m → plain n = plain m ∧ ∀ a ∈ js, ∀ b ∈ js, ∀ u ∈ a.texts, ∀ v ∈ b.texts, u.Loose n → v.Loose m → Flowtract.Adapter.Earlier (waits (js.map Script.job)) a.name b.name

/-- The first statements of the list, with the choice they make and one for the tables nobody has read yet. -/
theorem Seen.part {Z : String → Bool} {plain : String → String} {Q : String → String → Prop} {js : List (Script V)} {s : Contents V} {is I K : List (Item V)} (hs : Seen Z plain Q js s is) (hi : is = I ++ K)
    (hj : is.filterMap Item.text? = textsOf js) {q : Past V} (hr : Runs D (I.filterMap Item.text?) (.start s) q) {S : Text V → Prop} (hS : ∀ u, S u → u ∈ is.filterMap Item.text?)
    (hI : ∀ u ∈ I.filterMap Item.text?, S u) (hd : ∀ u, S u → ∀ n, u.Loose n → q.had (u.table n) (D n)) (hf : Fits js s D S) :
    ∃ D' E made, Serial (I.map Item.stmt) s E ∧ Mirrors Z D' q.now E made ∧ (∀ a b t, Item.draw a b t ∈ I → a ∈ made) ∧ ∀ u, S u → ∀ n, u.Loose n → D n = D' n := by
  classical
  have ht : is.filterMap Item.text? = I.filterMap Item.text? ++ K.filterMap Item.text? := by rw [hi, List.filterMap_append]
  have hl := hs.laid
  rw [hi] at hl
  obtain ⟨l1, -⟩ := hl.split
  obtain ⟨p1, p2⟩ := hs.laid.plain
  let R (n : String) : Prop := ∃ u, S u ∧ u.Loose n
  -- what nobody read is the earlier contents only where a later reading needs that
  let D' : Contents V := fun n => if R n then D n else if ∃ m, R m ∧ Q n m ∧ D m = s (plain m) then s (plain n) else q.now (plain n)
  have hD : ∀ n, R n → D' n = D n := fun n hn => by simp [D', hn]
  have hr' : Runs D' (I.filterMap Item.text?) (.start s) q := hr.congr fun u hu n hn => hD n ⟨u, hI u hu, hn⟩
  -- a later reading found the earlier contents, so the reading before it found them, too
  have old : ∀ {n m}, Single js (plain m) → R n → R m → Q n m → D m = s (plain m) → D n = s (plain n) := by
    rintro n m single ⟨u, hu, hn⟩ ⟨v, hv, hm⟩ hq e
    obtain ⟨e1, h1⟩ := hs.ordered hq
    obtain ⟨x, hx, hux⟩ := List.mem_flatMap.1 (show u ∈ textsOf js from hj ▸ hS u hu)
    obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.1 (show v ∈ textsOf js from hj ▸ hS v hv)
    have tn := p2 u (hS u hu) n hn
    have tm := p2 v (hS v hv) m hm
    rcases hf x hx y hy (h1 x hx y hy u hux v hvy hn hm) u hux v hvy hu hv n m hn hm (by rw [tn, tm, e1]) (by rw [tn, e1]; exact single) with h | h
    · rwa [tn] at h
    · rw [← h, e, e1]
  have two : ∀ a b t, Item.draw a b t ∈ I → ∀ v, q.had t v → v = s t ∨ v = q.now t := fun a b t hm v hv => by
    have hw : Single js t := hs.writers a b t (hi ▸ List.mem_append_left _ hm)
    rw [Single, ← hj, ht, List.pairwise_append] at hw
    exact hr.two hw.1 (fun _ h => h) hv
  obtain ⟨E, made, e1, e2, -, e4⟩ := l1.serial (S := s) hr' ⟨fun _ _ => rfl, fun _ h => by cases h⟩ (fun _ h => by cases h) fun a b t hm => by
    have hm' : Item.draw a b t ∈ is := hi ▸ List.mem_append_left _ hm
    have hb := hs.before a b t hm'
    have e := (p1 a b t hm').1
    have now : D' a = q.now t ∨ D' a = s t ∧ ∀ {c}, Q c a → ∃ m, R m ∧ Q c m ∧ D m = s (plain m) := by
      by_cases h1 : R a
      · have h0 := h1
        obtain ⟨u, hu, hn⟩ := h1
        rw [hD a h0]
        have := hd u hu a hn
        rw [p2 u (hS u hu) a hn, ← e] at this
        exact (two a b t hm _ this).symm.imp id fun h => ⟨h, fun hc => ⟨a, h0, hc, e ▸ h⟩⟩
      · by_cases h2 : ∃ m, R m ∧ Q a m ∧ D m = s (plain m)
        · refine .inr ⟨by simp only [D', ite_eq_right h1, ite_eq_left h2, e], fun hc => ?_⟩
          obtain ⟨m, k1, k2, k3⟩ := h2
          exact ⟨m, k1, hs.trans hc k2, k3⟩
        · left; simp only [D', ite_eq_right h1, ite_eq_right h2, e]
    refine now.imp id fun ⟨h, late⟩ => ?_
    split
    · rename_i hz
      rw [ite_eq_left hz] at hb
      have eb := (hs.ordered hb).1
      obtain ⟨m, k1, k2, k3⟩ := late hb
      rw [h, e, ← eb]
      by_cases h1 : R b
      · rw [hD b h1]
        exact (old (by rw [← (hs.ordered k2).1, eb, ← e]; exact hs.writers a b t hm') h1 k1 k2 k3).symm
      · simp only [D', ite_eq_right h1]
        rw [ite_eq_left ⟨m, k1, k2, k3⟩]
    · rename_i hz
      rw [ite_eq_right hz] at hb
      exact ⟨h.trans hb.1.symm, fun u hu => hb.2 u (ht ▸ List.mem_append_left _ hu)⟩
  exact ⟨D', E, made, e1, e2, e4, fun u hu n hn => (hD n ⟨u, hu, hn⟩).symm⟩

/-- **A parallel run ends as one run after another ends, in which each drawn contents is a table.**

題名: 順序の無い読み取りがあっても、並行に動く実行がすべて終わったときの、プロジェクトのどのテーブルの内容も、モデルの文を 1 つずつ実行して得られる。モデルでは、その読み取りの 1 つずつが、実行の前の内容か作り終えた内容の、どちらかの全体を持つ、別のテーブルを読む

変数:
* `js` — プロジェクトのノードの並び
* `is` — モデルの文の並び
* `Z` — 選んだ内容のテーブルの名前かどうか
* `plain` — 選んだ内容のテーブルの、もとのテーブルの名前
* `Q` — 選んだ内容の 2 つについて、一方を読むノードが、宣言された順序で他方を読むノードより先であること
* `s` — 実行の前の内容
* `c` — 並行な実行の終わりの状態 -/
theorem seen_serial {js : List (Script V)} (hp : Placed js) {Z : String → Bool} {plain : String → String} {Q : String → String → Prop} {s : Contents V} {is : List (Item V)} (hs : Seen Z plain Q js s is)
    (hi : is.filterMap Item.text? = textsOf js) {c : State V} (hr : Reaches (js.map Script.job) s c) (hc : c.complete (js.map Script.job)) :
    ∃ E, Serial (is.map Item.stmt) s E ∧ ∀ x, Z x = false → E x = c.now x := by
  obtain ⟨D, p, h1, h2, h3⟩ := drawn_serial hp hr hc
  rw [← hi] at h1
  obtain ⟨_, E, made, e1, e2, -, -⟩ := hs.part (I := is) (K := []) (by simp) hi h1 (S := fun u => u ∈ is.filterMap Item.text?) (fun _ h => h) (fun _ h => h) (fun u hu n hn => h1.drew hu hn)
    fun a ha b hb hab v hv w hw _ _ => h3 a ha b hb hab v hv w hw trivial trivial
  exact ⟨E, e1, fun x hx => (e2.same x hx).trans (congrFun h2 x)⟩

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
* `Q` — 選んだ内容の 2 つについて、一方を読むノードが、宣言された順序で他方を読むノードより先であること
* `s` — 実行の前の内容
* `c` — 失敗しうる状態 -/
theorem seen_fails {js : List (Script V)} (hp : Placed js) {Z : String → Bool} {plain : String → String} {Q : String → String → Prop} {s : Contents V} {is : List (Item V)} (hs : Seen Z plain Q js s is)
    (hi : is.filterMap Item.text? = textsOf js) {c : State V} (hr : Reaches (js.map Script.job) s c) (hf : c.breaks (js.map Script.job)) : SerialFails (is.map Item.stmt) s := by
  obtain ⟨D, xs, u, q, r, ⟨⟨ys, e⟩, k1, k2, k3⟩, k4⟩ := drawn_fails hp hr hf
  rw [← hi] at e
  obtain ⟨I, K, rfl, hI, hK⟩ := List.filterMap_eq_append_iff.1 e
  obtain ⟨K1, i, K2, rfl, hn, hu, -⟩ := List.filterMap_eq_cons_iff.1 hK
  obtain rfl : i = .text u := by cases i <;> simp_all [Item.text?]
  have hI' : (I ++ K1).filterMap Item.text? = xs := by rw [List.filterMap_append, hI, List.filterMap_eq_nil_iff.2 hn, List.append_nil]
  obtain ⟨D', E, made, e1, e2, e3, e4⟩ := hs.part (I := I ++ K1) (K := .text u :: K2) (by simp) hi (q := q) (by rw [hI']; exact k1) (S := fun v => v ∈ xs ∨ v = u)
    (fun v hv => by rw [e]; rcases hv with hv | rfl <;> simp [*]) (fun v hv => .inl (hI' ▸ hv)) (fun v hv n hn => by
      rcases hv with hv | rfl
      · exact k1.drew hv hn
      · exact ((k2 n hn.1).2 hn.2).2) k4
  have hl := hs.laid
  rw [show I ++ (K1 ++ .text u :: K2) = (I ++ K1) ++ .text u :: K2 by simp] at hl ⊢
  obtain ⟨-, made', ⟨m1, -, -⟩, m2⟩ := hl.split
  rw [List.map_append]
  refine e1.fails (.here (u.fails_refs (fun n hn => ?_) k3))
  obtain ⟨j1, j2, j3⟩ := m1 n hn
  cases hZ : Z n with
  | true =>
    rw [((k2 n hn).2 (j1.trans hZ)).1, e4 u (.inr rfl) n ⟨hn, j1.trans hZ⟩]
    rcases m2 n (j3 hZ) with h | ⟨b, t, h⟩
    · cases h
    · exact (e2.drawn n (e3 _ _ _ h)).symm
  | false => rw [(k2 n hn).1 (j1.trans hZ), j2, hZ]; exact (e2.same n hZ).symm

end Flowtract.Parallel
