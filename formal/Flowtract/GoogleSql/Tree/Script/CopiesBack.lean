import Flowtract.GoogleSql.Tree.Script.Copied
import Flowtract.GoogleSql.Tree.Script.Touched

/-!
# Flowtract.GoogleSql.Tree.Script.CopiesBack — a table that others write as well, the other direction

`Script.among_worn` says that a run of the statements as they were read, in which others change a shared table between them, is permitted by the list that `onCopies` writes.
Here is the converse: whatever that list permits, such a run permits. So the copies add no outcome, and a failure found on the copies is one of the statements.

The run (`Script.Beside`) names no copy, and nothing of what `onCopies` writes.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType)

/-- 意味: 文が、`ws` のテーブルの行を変えること。 -/
def Command.changes (ws : List String) (c : Command) : Prop := ∃ u, c.target? = some u ∧ u.name ∈ ws

/-- **A run of statements while others write some of the tables.**

意味: 文を順に行うとき、許される、後の状態と、エラーで終わったときはそのエラー。文ごとに、スクリプトの外のテーブルの内容と、関数の意味を持つ。ほかの者も書くテーブル `ws` の行を変えた文の結果は、状態に残さない。次の文は、そのときに外に在る内容を見つける。
エラーになった文は何も変えず、その前の文がしたことは残る。 -/
inductive Script.Beside (E : String → Option Bool) (ws : List String) : State → List (Tables × Meaning × Command) → State × Option Err → Prop
  | done {st} : Script.Beside E ws st [] (st, none)
  | next {st T M c st1 cs res} : Step.Ev M E T st c (.ok st1) → ¬ c.changes ws → Script.Beside E ws st1 cs res → Script.Beside E ws st ((T, M, c) :: cs) res
  | aside {st T M c st1 cs res} : Step.Ev M E T st c (.ok st1) → c.changes ws → Script.Beside E ws st cs res → Script.Beside E ws st ((T, M, c) :: cs) res
  | stop {st T M c cs e} : Step.Ev M E T st c (.error e) → Script.Beside E ws st ((T, M, c) :: cs) (st, some e)

/-- **A statement and the computations that belong to it find one content of the table it changes.**

意味: 並びで、次の文の一部である計算（`Command.isBeside`）と、その文とが、1 つの SQL の文である。その文が `ws` のテーブルの行を変えるなら、その計算のどれも、そのテーブルの、1 つの同じ内容を見つける。 -/
inductive OneContent (ws : List String) : List (Tables × Meaning × Command) → Prop
  | rest {xs} : (∀ x ∈ xs, x.2.2.isBeside = true) → OneContent ws xs
  | statement {ps m xs} : (∀ x ∈ ps, x.2.2.isBeside = true) → (∀ u, m.2.2.target? = some u → u.name ∈ ws → ∃ rows, ∀ x ∈ ps ++ [m], HeldBy u.types (x.1 u.name) rows) →
      OneContent ws xs → OneContent ws (ps ++ m :: xs)

/-- 意味: 2 つの内容 `C` と `C'` が、どちらも 1 つに決まっていて、行の順だけが違ってよいこと。 -/
def Reordered (C C' : Except Err (List Stored) → Prop) : Prop := ∃ rows rows' : List (List Value), rows.Perm rows' ∧ (∀ r, C r ↔ r = .ok (rows.map store)) ∧ ∀ r, C' r ↔ r = .ok (rows'.map store)

/-- 意味: 読んだ文 `x` が見つける内容が、書いた文 `y` のものであること。関数の意味は同じで、`ws` のほかのテーブルの内容も同じ。`ws` のテーブルでは、`l` のどれかの文が見つける内容で、行の順だけが違ってよい。 -/
structure FoundIn (ws : List String) (l : List (Tables × Meaning × Command)) (x y : Tables × Meaning × Command) : Prop where
  meaning : x.2.1 = y.2.1
  same : ∀ n, n ∉ ws → x.1 n = y.1 n
  shared : ∀ n ∈ ws, x.1 n = y.1 n ∨ ∃ z ∈ l, Reordered (z.1 n) (x.1 n)

/-- 意味: 読んだ文が、`ws` のテーブルについて守ること。写しの名前を使わず（`plain`）、`ws` のテーブルを書くのは、その行を変える文か、すでに在るテーブルを作り直さない CREATE の文だけで（`keeps`）、`ws` のテーブルを消さない（`stays`）。`E` は、スクリプトの前にテーブルが在るかどうか。 -/
structure Command.OnShared (E : String → Option Bool) (ws : List String) (c : Command) : Prop where
  plain : c.Plain ws
  keeps : ∀ w ∈ ws, w ∈ c.writes → c.changes ws ∨ ∃ m p, c.creates = some (w, m, p) ∧ m ≠ .replace ∧ E w = some true
  stays : ∀ w ∈ ws, w ∉ c.dropped

/-! ## The copy -/

theorem Target.all_back {M : Meaning} {T : Tables} {t : Target} {rows : List (List Value)} (ht : t.Sound) (h : HeldBy t.types (T t.name) rows) {r}
    (h1 : Put t.all.types (Stmt.Ev M T t.all) r) : ∃ rows', r = .ok rows' ∧ rows.Perm rows' ∧ ∀ u ∈ rows', u.length = t.types.length ∧ Core.Row.write u t.types = some u := by
  have e1 : t.all.types = t.types := by simp only [Target.all, Stmt.types, Target.types, List.filterMap_map]; rfl
  have hlen : ∀ u ∈ rows, u.length = t.cols.length := fun u hu => (h.typed u hu).1.trans (allKept_types ht.types)
  have hids : Head.ids ⟨t.cols, false, []⟩ = t.ids := ht.types.ids
  have e2 : t.all.output.map (·.2.id) = t.ids := by simp [Target.all, Target.ids, Function.comp_def]
  rw [e1] at h1
  obtain ⟨res, h2, rfl⟩ := h1
  cases h2 with
  | err h2 =>
    cases h2 with
    | tableErr h2 => cases (h.only _).1 h2
    | input h2 => cases h2
  | @rows l vs t' h2 h3 h4 =>
    cases h2 with
    | @table _ _ _ _ _ _ t0 _ rows0 a1 a2 a3 =>
      cases (h.only _).1 a1
      have a4 : (rows.map store).mapM (fun r => (Head.at ⟨t.cols, false, []⟩ (List.range t.cols.length)).mapM r) = some rows := mapM_back fun u hu => by
        rw [table_at ht.types, ← hlen u hu]; exact store_range
      cases a4.symm.trans a2
      rw [hids] at a3
      rw [e2] at h3
      obtain ⟨vs', b1, b2⟩ := mapM_perm_left a3 h3
      have b3 : (rows.map (Asn.of t.ids)).mapM (Asn.vals · t.ids) = some rows := mapM_back fun u hu => vals_of ht.nodup (by simp [Target.ids, hlen u hu])
      cases b3.symm.trans b2
      have b4 : rows.mapM (Core.Row.write · t.types) = some rows := by
        have := mapM_back (g := id) (f := (Core.Row.write · t.types)) fun u hu => (h.typed u hu).2
        rwa [List.map_id] at this
      obtain ⟨v, c1, c2⟩ := mapM_perm_left (h4.trans b1).symm b4
      refine ⟨v, ?_, c1, fun u hu => h.typed u (c1.mem_iff.2 hu)⟩
      show stored t.types t' = .ok v
      unfold stored writeAll
      rw [c2]

/-! ## One statement -/

section
variable {E : String → Option Bool} {ws : List String} {T T0 : Tables} {M : Meaning} {st st' : State} {c : Command}

theorem Command.ev_same (hk : noCopy ws Core.workName = true) (h : c.only (noCopy ws) = true) (ha : ∀ n, noCopy ws n = true → ∀ r, T0 n r ↔ T n r) {r} : Command.Ev M T0 c r ↔ Command.Ev M T c r := by
  have := Command.ev_rename (M := M) (σ := id) (τ := id) (T := T0) (T' := T) ⟨ha, hk, rfl⟩ (fun _ _ => rfl) h (res := r)
  rwa [Command.rename_id] at this

/-- A statement that works on no copy does the same on states that differ in the copies alone. -/
theorem Step.back_same (hk : noCopy ws Core.workName = true) (hp : c.Plain ws) (hs : SameBut ws st st') {r} (h : Step.Ev M E T st' c r) :
    match (generalizing := false) r with
    | .error e => Step.Ev M E T st c (.error e)
    | .ok s => ∃ l, s = l ++ st' ∧ Step.Ev M E T st c (.ok (l ++ st)) := by
  have ev : ∀ {r}, Command.Ev M (st'.tables T) c r → Command.Ev M (st.tables T) c r := (Command.ev_same hk hp.reads fun n hn r => hs.tables hn r).2
  have has : ∀ {n m p}, c.creates = some (n, m, p) → st.has E n p = st'.has E n p := fun h => (hs.has (hp.makes _ _ _ h) _).symm
  have run : c.runs E st' → c.runs E st := by
    cases c with
    | create | empty => exact fun h => h.imp id fun h => by rw [has rfl]; exact h
    | _ => exact id
  have drop : ∀ {n q}, c = .drop n q → st.has E n false = st'.has E n false := fun h => (hs.has (hp.drops _ (by rw [h]; exact .head _)) _).symm
  cases h with
  | run a b => exact ⟨_, rfl, .run (run a) (ev b)⟩
  | fail a b => exact .fail (run a) (ev b)
  | there a b => exact .there a (by rw [has a]; exact b)
  | keep a b => exact ⟨[], rfl, .keep a (by rw [has a]; exact b)⟩
  | drop a => exact ⟨[(_, none)], rfl, .drop (a.imp id fun a => by rw [drop rfl]; exact a)⟩
  | dropErr a => exact .dropErr (by rw [drop rfl]; exact a)

/-- 意味: 内容 `T` で、テーブル `w` だけが、行 `rows` を持つもの。 -/
def Tables.holding (T : Tables) (w : String) (rows : List (List Value)) : Tables := fun n r => if n = w then r = .ok (rows.map store) else T n r

/-- A statement done on the copy is the statement done on the table. -/
theorem Step.back_copied (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName ∧ noCopy ws w = true) {w : String} (hm : w ∈ ws) (hp : c.Plain ws) (hs : SameBut ws st st')
    (hf : st.lookup w = none) {rows : List (List Value)} (hc : st'.lookup (copyName w) = some (some rows)) (hcr : c.creates = none) (hd : ∀ n q, c ≠ .drop n q) {r}
    (h : Step.Ev M E T st' (c.rename (toCopy w)) r) :
    match (generalizing := false) r with
    | .error e => Step.Ev M E (T.holding w rows) st c (.error e)
    | .ok s => ∃ rs : List (List (List Value)), s = (c.rename (toCopy w)).writes.zip (rs.map some) ++ st' ∧ Step.Ev M E (T.holding w rows) st c (.ok (c.writes.zip (rs.map some) ++ st)) := by
  have apart : ∀ {n}, noCopy ws n = true → n ≠ copyName w := fun h => by have := List.all_eq_true.1 h w hm; simpa using this
  have ev : ∀ {r}, Command.Ev M (st'.tables T) (c.rename (toCopy w)) r → Command.Ev M (st.tables (T.holding w rows)) c r := by
    refine (Command.ev_rename (p := noCopy ws) (σ := toCopy w) (τ := fun n => if n = copyName w then w else n) ⟨fun n hn r => ?_, hk, ite_eq_right (hw w hm).1.symm⟩ (fun n hn => ?_) hp.reads).2
    · by_cases e : n = w
      · subst e
        simp only [State.tables, hf, toCopy, ite_true, hc, Tables.holding]
      · simp only [State.tables, toCopy, ite_eq_right e, hs n hn, Tables.holding]
    · unfold toCopy
      by_cases e : n = w
      · rw [ite_eq_left e, ite_eq_left rfl, e]
      · rw [ite_eq_right e, ite_eq_right (apart hn)]
  have hcr' : (c.rename (toCopy w)).creates = none := by revert hcr; cases c <;> simp [Command.rename, Command.creates]
  have run : c.runs E st := Command.runs_plain hcr hd
  have hd' : ∀ n q, c.rename (toCopy w) ≠ .drop n q := fun n q e => by
    cases c <;> first | (cases e; done) | exact absurd rfl (hd _ _)
  revert ev hcr' hd'
  generalize c.rename (toCopy w) = x at h
  intro ev hcr' hd'
  cases h with
  | run a b => exact ⟨_, rfl, .run run (ev b)⟩
  | fail a b => exact .fail run (ev b)
  | there a | keep a => rw [hcr'] at a; cases a
  | drop | dropErr => exact absurd rfl (hd' _ _)

/-- What a statement that does not change the rows of a shared table leaves of it. -/
theorem Step.fresh (hc : c.OnShared E ws) (hn : ¬ c.changes ws) (hf : ∀ w ∈ ws, st.lookup w = none) {s} (h : Step.Ev M E T st c (.ok s)) : ∀ w ∈ ws, s.lookup w = none := by
  intro w hw
  cases h with
  | run a b =>
    rw [lookup_zip_out fun h => ?_]
    · exact hf w hw
    · obtain ⟨m, p, h1, h2, h3⟩ := (hc.keeps w hw h).resolve_left hn
      have : st.has E w p = some true := by simp only [State.has, hf w hw, h3]; rfl
      cases c <;> cases h1 <;> exact a.elim h2 (· this)
  | keep => exact hf w hw
  | drop => rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun e => hc.stays w hw (by rw [e]; exact .head _)]; exact hf w hw
end

/-! ## A list of statements -/

/-- 意味: 書いた文 `y` のとおりに、写しではなく、テーブル `w` に対して行う文 `c`。`w` は、行 `rows` を持つ。 -/
def onTable (w : String) (rows : List (List Value)) (y : Tables × Meaning × Command) (c : Command) : Tables × Meaning × Command := (y.1.holding w rows, y.2.1, c)

section
variable {E : String → Option Bool} {ws : List String}

/-- Computations that belong to the next statement leave nothing: either one of them fails, or the run goes on from the same states. -/
theorem beside_back {st st' : State} : ∀ {ps0 ps : List (Tables × Meaning × Command)} {rest res},
    Core.Each (fun x y => x.2.2.isBeside = true ∧ ∀ r, Step.Ev y.2.1 E y.1 st' y.2.2 r → (∃ e, r = .error e ∧ Step.Ev x.2.1 E x.1 st x.2.2 (.error e)) ∨ (r = .ok st' ∧ Step.Ev x.2.1 E x.1 st x.2.2 (.ok st))) ps0 ps →
    Script.EvAt E st' (ps ++ rest) res → (∃ e, res = (st', some e) ∧ ∀ rest0, Script.Beside E ws st (ps0 ++ rest0) (st, some e)) ∨
      (Script.EvAt E st' rest res ∧ ∀ {rest0 r0}, Script.Beside E ws st rest0 r0 → Script.Beside E ws st (ps0 ++ rest0) r0)
  | [], [], _, _, _, h => .inr ⟨h, fun h => h⟩
  | x :: ps0, y :: ps, rest, res, h, h1 => by
    obtain ⟨⟨hb, h2⟩, h3⟩ := h
    have hn : ¬ x.2.2.changes ws := fun ⟨u, h, _⟩ => by rw [Command.beside_target hb] at h; cases h
    cases h1 with
    | next a b =>
      rcases h2 _ a with ⟨_, e, _⟩ | ⟨e, a'⟩
      · cases e
      · cases e
        rcases beside_back h3 b with ⟨e, e1, e2⟩ | ⟨e1, e2⟩
        · exact .inl ⟨e, e1, fun r => .next a' hn (e2 r)⟩
        · exact .inr ⟨e1, fun h => .next a' hn (e2 h)⟩
    | stop a =>
      rcases h2 _ a with ⟨_, e, a'⟩ | ⟨e, _⟩
      · cases e; exact .inl ⟨_, rfl, fun _ => .stop a'⟩
      · cases e

/-- 意味: 書いた文のうち、写しを作るものでない文。 -/
def writtenFor (ws : List String) (l : List (Tables × Meaning × Command)) : List (Tables × Meaning × Command) := l.filter fun y => y.2.2.creates.all fun x => noCopy ws x.1

/-- 意味: 読んだ文 `l0` が、`cs` の文で、書いた文 `l` のそれぞれと同じ時点に在り、SQL の文ごとに、`ws` のテーブルの 1 つの内容を見つけること。 -/
structure Behind (ws : List String) (cs : List Command) (l l0 : List (Tables × Meaning × Command)) : Prop where
  read : l0.map (·.2.2) = cs
  one : OneContent ws l0
  found : Core.Each (FoundIn ws l) l0 (writtenFor ws l)

theorem FoundIn.mono {l l' : List (Tables × Meaning × Command)} {x y} (h : FoundIn ws l x y) (hl : ∀ z ∈ l, z ∈ l') : FoundIn ws l' x y :=
  ⟨h.meaning, h.same, fun n hn => (h.shared n hn).imp id fun ⟨z, a, b⟩ => ⟨z, hl z a, b⟩⟩

theorem each_weaker {α β : Type} {R S : α → β → Prop} (h : ∀ {a b}, R a b → S a b) : ∀ {l : List α} {m : List β}, Core.Each R l m → Core.Each S l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨h a, each_weaker h b⟩

/-- Statements as read, each with the content and the meaning of the one that was written for it. -/
theorem each_zipWith {R : (Tables × Meaning × Command) → (Tables × Meaning × Command) → Prop} {f : (Tables × Meaning × Command) → Command → Tables × Meaning × Command} {g : Command → Command} :
    ∀ {l : List (Tables × Meaning × Command)} {cs : List Command}, l.map (·.2.2) = cs.map g → (∀ y ∈ l, ∀ c ∈ cs, y.2.2 = g c → R (f y c) y) → (∀ y c, (f y c).2.2 = c) →
      Core.Each R (List.zipWith f l cs) l ∧ (List.zipWith f l cs).map (·.2.2) = cs
  | [], [], _, _, _ => ⟨trivial, rfl⟩
  | y :: l, c :: cs, h, hR, hf => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨a, b⟩ := each_zipWith h.2 (fun y hy c hc => hR y (.tail _ hy) c (.tail _ hc)) hf
    exact ⟨⟨hR y (.head _) c (.head _) h.1, a⟩, by rw [List.zipWith_cons_cons, List.map_cons, hf, b]⟩

theorem Step.beside_ok {M : Meaning} {T : Tables} {st s : State} {c : Command} (hb : c.isBeside = true) (h : Step.Ev M E T st c (.ok s)) : s = st := by
  obtain ⟨h1, h2⟩ := Command.beside_writes hb
  cases h with
  | run => rw [h1]; rfl
  | keep => rfl
  | drop => cases hb

/-- The statements for one statement on a copy: what they find, and what they are. -/
theorem copied_behind {u : Target} (hu : u.name ∈ ws) {k : Tables × Meaning × Command} {rows rows' : List (List Value)} (hh : HeldBy u.types (k.1 u.name) rows)
    (hp : rows.Perm rows') {l b1 : List (Tables × Meaning × Command)} (hk : k ∈ l) {cs : List Command} (h : b1.map (·.2.2) = cs.map (·.rename (toCopy u.name))) :
    Core.Each (FoundIn ws l) (List.zipWith (onTable u.name rows') b1 cs) b1 ∧ (List.zipWith (onTable u.name rows') b1 cs).map (·.2.2) = cs := by
  refine each_zipWith h (fun y _ c _ _ => ⟨rfl, fun n hn => ?_, fun n hn => ?_⟩) fun _ _ => rfl
  · funext r; simp only [onTable, Tables.holding, ite_eq_right fun e : n = u.name => hn (e ▸ hu)]
  · by_cases e : n = u.name
    · subst e
      exact .inr ⟨k, hk, rows, rows', hp, hh.only, fun r => by simp only [onTable, Tables.holding, ite_true]⟩
    · exact .inl (by funext r; simp only [onTable, Tables.holding, ite_eq_right e])

theorem FoundIn.refl {l : List (Tables × Meaning × Command)} (x) : FoundIn ws l x x := ⟨rfl, fun _ _ => rfl, fun _ _ => .inl rfl⟩

theorem each_found {l : List (Tables × Meaning × Command)} : ∀ xs, Core.Each (FoundIn ws l) xs xs
  | [] => trivial
  | x :: xs => ⟨.refl x, each_found xs⟩

theorem writtenFor_all {l : List (Tables × Meaning × Command)} (h : ∀ y ∈ l, ∀ n m p, y.2.2.creates = some (n, m, p) → noCopy ws n = true) : writtenFor ws l = l := by
  refine List.filter_eq_self.2 fun y hy => ?_
  cases e : y.2.2.creates with
  | none => rfl
  | some x => exact h y hy _ _ _ e

theorem Behind.append {cs cs' : List Command} {l1 l2 a b : List (Tables × Meaning × Command)} (h1 : a.map (·.2.2) = cs) (h2 : Core.Each (FoundIn ws (l1 ++ l2)) a (writtenFor ws l1)) (h : Behind ws cs' l2 b)
    (ho : OneContent ws (a ++ b)) : Behind ws (cs ++ cs') (l1 ++ l2) (a ++ b) := by
  refine ⟨by rw [List.map_append, h1, h.read], ho, ?_⟩
  unfold writtenFor at h2 ⊢
  rw [List.filter_append]
  exact each_append h2 (each_weaker (fun h => h.mono fun z hz => List.mem_append_right _ hz) h.found)

theorem each_diag {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Core.Each R l l
  | [], _ => trivial
  | a :: _, h => ⟨h a (.head _), each_diag fun b hb => h b (.tail _ hb)⟩

theorem plain_beside {M : Meaning} {T : Tables} {st st' : State} {c : Command} (hk : noCopy ws Core.workName = true) (hc : c.Plain ws) (hb : c.isBeside = true) (hs : SameBut ws st st') {r} (h : Step.Ev M E T st' c r) :
    (∃ e, r = .error e ∧ Step.Ev M E T st c (.error e)) ∨ (r = .ok st' ∧ Step.Ev M E T st c (.ok st)) := by
  have h1 := Step.back_same hk hc hs h
  cases r with
  | error e => exact .inl ⟨e, rfl, h1⟩
  | ok s =>
    obtain ⟨l, -, h2⟩ := h1
    have e := Step.beside_ok hb h2
    rw [e] at h2
    exact .inr ⟨by rw [Step.beside_ok hb h], h2⟩

/-- The copy holds the rows of the table, in some order. -/
theorem copy_ran {M : Meaning} {T : Tables} {st' : State} {u : Target} {rows : List (List Value)} (hu : u.Sound) (hf : st'.lookup u.name = none) (hh : HeldBy u.types (T u.name) rows) {r}
    (h : Step.Ev M E T st' (.create (copyName u.name) .replace true u.all) r) :
    ∃ rows', r = .ok ((copyName u.name, some rows') :: st') ∧ rows.Perm rows' ∧ ∀ x ∈ rows', x.length = u.types.length ∧ Core.Row.write x u.types = some x := by
  have hh' : HeldBy u.types (st'.tables T u.name) rows := ⟨fun r => by simp only [State.tables, hf]; exact hh.only r, hh.typed⟩
  cases h with
  | run _ b =>
    cases b with
    | create b =>
      obtain ⟨rows', e, h1, h2⟩ := Target.all_back hu hh' b
      cases e
      exact ⟨_, rfl, h1, h2⟩
  | fail _ b =>
    cases b with
    | createErr b => obtain ⟨_, e, -⟩ := Target.all_back hu hh' b; cases e
  | there a | keep a => cases a

/-- `onCopies_back` for a list of which some computations were seen already, and for two states that differ in copies. -/
theorem onCopies_behind (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName ∧ noCopy ws w = true) :
    ∀ {cs part : List Command} {l : List (Tables × Meaning × Command)}, l.map (·.2.2) = onCopies ws part cs → (∀ c ∈ part, c.isBeside = true) → (∀ c ∈ part ++ cs, c.OnShared E ws) →
      (∀ y ∈ l, ∀ c ∈ cs, ∀ u, c.target? = some u → u.name ∈ ws → ∃ rows, HeldBy u.types (y.1 u.name) rows) →
      (∃ l0, Behind ws (part ++ cs) l l0) ∧ ∀ {st st' : State} {res}, SameBut ws st st' → (∀ w ∈ ws, st.lookup w = none) → Script.EvAt E st' l res →
        ∃ l0 s, Behind ws (part ++ cs) l l0 ∧ Script.Beside E ws st l0 (s, res.2) ∧ SameBut ws s res.1
  | [], part, l, h, hp, hc, _ => by
    rw [List.append_nil] at hc ⊢
    have mem : ∀ y ∈ l, y.2.2 ∈ part := fun y hy => by have := List.mem_map_of_mem (f := (·.2.2)) hy; rw [h] at this; exact this
    have b : Behind ws part l l := ⟨h, .rest fun y hy => hp _ (mem y hy), by rw [writtenFor_all fun y hy => (hc _ (mem y hy)).plain.makes]; exact each_found l⟩
    refine ⟨⟨l, b⟩, fun {st st' res} hs hf hr => ?_⟩
    have hr' : Script.EvAt E st' (l ++ []) res := by rw [List.append_nil]; exact hr
    have key := beside_back (ws := ws) (st := st) (ps0 := l) (each_diag fun y hy => ⟨hp _ (mem y hy), fun r hr => plain_beside hk (hc _ (mem y hy)).plain (hp _ (mem y hy)) hs hr⟩) hr'
    rcases key with ⟨e, rfl, h2⟩ | ⟨h1, h2⟩
    · exact ⟨l, st, b, by simpa using h2 [], hs⟩
    · cases h1
      exact ⟨l, st, b, by simpa using h2 .done, hs⟩
  | c :: cs, part, l, h, hp, hc, hh => by
    rw [onCopies] at h
    split at h
    · rename_i hb
      have e : part ++ c :: cs = (part ++ [c]) ++ cs := by simp
      rw [e] at hc ⊢
      exact onCopies_behind hk hw h (fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hb) hc fun y hy c hc => hh y hy c (.tail _ hc)
    · rename_i hb
      have hcc := hc c (List.mem_append_right _ (.head _))
      have hrest : ∀ x ∈ [] ++ cs, x.OnShared E ws := fun x hx => hc x (List.mem_append_right _ (.tail _ hx))
      have e0 : part ++ c :: cs = (part ++ [c]) ++ cs := by simp
      split at h
      · rename_i u hu
        obtain ⟨k, l, rfl, hk1, h⟩ := List.map_eq_cons_iff.1 h
        obtain ⟨b1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
        obtain ⟨t1, t2⟩ := Option.filter_eq_some_iff.1 hu
        have huw : u.name ∈ ws := List.contains_iff_mem.1 t2
        obtain ⟨rows, hrows⟩ := hh k (.head _) c (.head _) u t1 huw
        obtain ⟨i1, i2⟩ := onCopies_behind hk hw h2 nofun hrest fun y hy c hc => hh y (.tail _ (List.mem_append_right _ hy)) c (.tail _ hc)
        have hu2 := hcc.plain.target u t1
        have grp : ∀ {rows' b}, rows.Perm rows' → (∀ u' ∈ rows', u'.length = u.types.length ∧ Core.Row.write u' u.types = some u') → Behind ws ([] ++ cs) l2 b →
            Behind ws (part ++ c :: cs) (k :: (b1 ++ l2)) (List.zipWith (onTable u.name rows') b1 (part ++ [c]) ++ b) := by
          intro rows' b hperm htyped hb2
          obtain ⟨g1, g2⟩ := copied_behind (l := (k :: b1) ++ l2) huw hrows hperm (.head _) h1
          rw [e0]
          refine Behind.append (l1 := k :: b1) g2 ?_ hb2 ?_
          · have : writtenFor ws (k :: b1) = b1 := by
              unfold writtenFor
              rw [List.filter_cons_of_neg]
              · refine writtenFor_all fun y hy n m p hy2 => ?_
                have : y.2.2 ∈ (part ++ [c]).map (·.rename (toCopy u.name)) := h1 ▸ List.mem_map_of_mem (f := (·.2.2)) hy
                obtain ⟨x, hx, e⟩ := List.mem_map.1 this
                refine (hc x (e0 ▸ List.mem_append_left _ hx)).plain.makes n m p ?_
                rw [← e] at hy2
                cases x <;> first | exact hy2 | cases hy2
              · rw [hk1]
                intro h
                have := List.all_eq_true.1 h u.name huw
                simp at this
            rw [this]; exact g1
          · obtain ⟨xs, ys, e1, e2, e3⟩ := List.map_eq_append_iff.1 g2
            obtain ⟨m, zs, rfl, e4, e5⟩ := List.map_eq_cons_iff.1 e3
            cases List.map_eq_nil_iff.1 e5
            rw [e1, List.append_assoc]
            refine .statement (fun x hx => hp _ (e2 ▸ List.mem_map_of_mem hx)) (fun u' hu' _ => ⟨rows', fun x hx => ?_⟩) hb2.one
            rw [e4] at hu'
            cases t1.symm.trans hu'
            rw [← e1] at hx
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            rw [List.getElem_zipWith]
            exact ⟨fun r => by simp only [onTable, Tables.holding, ite_true], htyped⟩
        refine ⟨let ⟨b, hb2⟩ := i1; ⟨_, grp (.refl _) hrows.typed hb2⟩, fun {st st' res} hs hf hr => ?_⟩
        obtain ⟨b1p, bm, rfl, p1, p2⟩ := List.map_eq_append_iff.1 (h1.trans List.map_append)
        obtain ⟨m, zs, rfl, p3, p4⟩ := List.map_eq_cons_iff.1 p2
        cases List.map_eq_nil_iff.1 p4
        have hlen : b1p.length = part.length := by simpa using congrArg List.length p1
        obtain ⟨T, M, x⟩ := k
        cases hk1
        have ran := fun {r} (h : Step.Ev M E T st' _ r) => copy_ran hu2 ((hs u.name (hw _ huw).2).trans (hf _ huw)) hrows h
        cases hr with
        | stop a => obtain ⟨_, e, -⟩ := ran a; cases e
        | next a r1 =>
          obtain ⟨rows', e, q1, q2⟩ := ran a
          cases e
          have hs1 := hs.copy huw (some rows')
          have hcp : ((copyName u.name, some rows') :: st').lookup (copyName u.name) = some (some rows') := by rw [List.lookup_cons, beq_self_eq_true]
          rw [List.append_assoc] at r1
          have key := beside_back (ws := ws) (st := st) (ps0 := List.zipWith (onTable u.name rows') b1p part) (each_zipWith p1 (fun y _ c' hc' ey => ⟨hp _ hc', fun r hr => ?_⟩) fun _ _ => rfl).1 r1
          rotate_left
          · have grp := fun {b} => grp (b := b) q1 q2
            rw [List.zipWith_append hlen] at grp
            rcases key with ⟨e, rfl, h2⟩ | ⟨r2, h2⟩
            · obtain ⟨b, hb2⟩ := i1
              exact ⟨_, st, grp hb2, by rw [List.append_assoc]; exact h2 _, hs1⟩
            · have hdr : ∀ n q, c ≠ .drop n q := fun n q e => by rw [e] at t1; cases t1
              have back := fun {r} (h : Step.Ev m.2.1 E m.1 _ m.2.2 r) => Step.back_copied hk hw huw hcc.plain hs1 (hf _ huw) hcp (Command.target_writes t1).2 hdr (p3 ▸ h)
              obtain ⟨T2, M2, x2⟩ := m
              cases r2 with
              | stop a =>
                obtain ⟨b, hb2⟩ := i1
                exact ⟨_, st, grp hb2, by rw [List.append_assoc]; exact h2 (.stop (back a)), hs1⟩
              | next a r3 =>
                obtain ⟨rs, rfl, a'⟩ := back a
                have hwr : (c.rename (toCopy u.name)).writes = [copyName u.name] := by
                  have : (c.rename (toCopy u.name)).target? = some (u.rename (toCopy u.name)) := by rw [Command.target_rename, t1]; rfl
                  rw [(Command.target_writes this).1]; simp [Target.rename, toCopy]
                have hs2 : SameBut ws st ((c.rename (toCopy u.name)).writes.zip (rs.map some) ++ (copyName u.name, some rows') :: st') := by
                  rw [hwr]
                  cases rs with
                  | nil => exact hs1
                  | cons r rs => simp only [List.map_cons, List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]; exact hs1.copy huw _
                obtain ⟨b, s, hb2, hr2, hs3⟩ := i2 hs2 hf r3
                exact ⟨_, s, grp hb2, by rw [List.append_assoc]; exact h2 (.aside a' ⟨u, t1, huw⟩ hr2), hs3⟩
          · have hpl := (hc c' (List.mem_append_left _ hc')).plain
            have hbs := hp _ hc'
            have back := Step.back_copied hk hw huw hpl hs1 (hf _ huw) hcp (Command.beside_writes hbs).2 (fun n q e => by rw [e] at hbs; cases hbs) (ey ▸ hr)
            cases r with
            | error e => exact .inl ⟨e, rfl, back⟩
            | ok s =>
              obtain ⟨rs, -, a'⟩ := back
              rw [(Command.beside_writes hbs).1] at a'
              exact .inr ⟨by rw [Step.beside_ok (by rw [ey, Command.rename_beside]; exact hbs) hr], a'⟩
      · rename_i hu
        obtain ⟨b1, l1, rfl, h1, h⟩ := List.map_eq_append_iff.1 h
        obtain ⟨m, l2, rfl, h3, h2⟩ := List.map_eq_cons_iff.1 h
        obtain ⟨i1, i2⟩ := onCopies_behind hk hw h2 nofun hrest fun y hy c hc => hh y (List.mem_append_right _ (.tail _ hy)) c (.tail _ hc)
        have hnc : ¬ c.changes ws := fun ⟨u, h1, h2⟩ => by rw [h1, Option.filter_some, List.contains_iff_mem.2 h2] at hu; cases hu
        have mem : ∀ y ∈ b1, y.2.2 ∈ part := fun y hy => by have := List.mem_map_of_mem (f := (·.2.2)) hy; rw [h1] at this; exact this
        have grp : ∀ {b}, Behind ws ([] ++ cs) l2 b → Behind ws (part ++ c :: cs) (b1 ++ m :: l2) (b1 ++ m :: b) := by
          intro b hb2
          have := Behind.append (ws := ws) (cs := part ++ [c]) (l1 := b1 ++ [m]) (a := b1 ++ [m]) (by rw [List.map_append, h1, ← h3]; rfl)
            (by rw [writtenFor_all fun y hy => ?_]
                · exact each_found _
                · rcases List.mem_append.1 hy with hy | hy
                  · exact (hc _ (List.mem_append_left _ (mem y hy))).plain.makes
                  · rw [List.mem_singleton.1 hy, h3]; exact hcc.plain.makes) hb2
            (by rw [List.append_assoc]
                exact .statement (fun x hx => hp _ (mem x hx)) (fun u a b => absurd ⟨u, h3 ▸ a, b⟩ hnc) hb2.one)
          simpa using this
        refine ⟨let ⟨b, hb2⟩ := i1; ⟨_, grp hb2⟩, fun {st st' res} hs hf hr => ?_⟩
        have key := beside_back (ws := ws) (st := st) (ps0 := b1) (each_diag fun y hy => ⟨hp _ (mem y hy), fun r hr => plain_beside hk (hc _ (List.mem_append_left _ (mem y hy))).plain (hp _ (mem y hy)) hs hr⟩) hr
        rcases key with ⟨e, rfl, k2⟩ | ⟨r2, k2⟩
        · obtain ⟨b, hb2⟩ := i1
          exact ⟨_, st, grp hb2, k2 _, hs⟩
        · obtain ⟨T, M, x⟩ := m
          cases h3
          cases r2 with
          | stop a =>
            obtain ⟨b, hb2⟩ := i1
            exact ⟨_, st, grp hb2, k2 (.stop (Step.back_same hk hcc.plain hs a)), hs⟩
          | next a r3 =>
            obtain ⟨l, rfl, a'⟩ := Step.back_same hk hcc.plain hs a
            obtain ⟨b, s, hb2, hr2, hs3⟩ := i2 (hs.append l) (Step.fresh hcc hnc hf a') r3
            exact ⟨_, s, grp hb2, k2 (.next a' hnc hr2), hs3⟩

/-- **What the statements on copies permit is a run of the statements as they were read.** Together with `Script.among_worn`: the copies neither lose nor add an outcome.

題名: ほかの者も書くテーブルを変える文を、写しに替えた並びの許す結果は、どれも、読んだとおりの文の実行の結果である。その実行では、SQL の文のそれぞれが、書いた並びのどれかの文の時点に在る内容を、そのテーブルに見つける

だから、写しに替えたために、起こりえない結果やエラーが加わることは無い。後の状態は、写しのほかでは同じで、エラーも同じである。逆の向きは `Script.among_worn` が述べる。

述べていないこと: 見つける行の順（写しは、テーブルの行を別の順に持ちうる）。期限で行が消えることを書き加えたものについての、この向き。ほかの者も書くテーブルを、`CREATE OR REPLACE TABLE` で作り直すか消すスクリプト。

変数:
* `E` — スクリプトの前にテーブルが在るかどうか
* `ws` — ほかの者も書くテーブル。例: `p.log.runs`
* `cs` — 読んだ文。写しの名前を使わない
* `l0` — それを、読んだとおりに行うもの。`s` は、その後の状態
* `l` — 書いた文と、文ごとの、スクリプトの外の内容と、関数の意味
* `hh` — ほかの者も書くテーブルが、どの時点でも在り、宣言した列の型の行を持つこと
* `st` — 最初の文の前の状態。ほかの者も書くテーブルは、まだ書いていない
* `res` — 後の状態と、エラーで終わったときはそのエラー -/
theorem onCopies_back (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName ∧ noCopy ws w = true) {cs : List Command} {l : List (Tables × Meaning × Command)}
    (h : l.map (·.2.2) = onCopies ws [] cs) (hc : ∀ c ∈ cs, c.OnShared E ws) (hh : ∀ y ∈ l, ∀ c ∈ cs, ∀ u, c.target? = some u → u.name ∈ ws → ∃ rows, HeldBy u.types (y.1 u.name) rows)
    {st : State} (hf : ∀ w ∈ ws, st.lookup w = none) {res : State × Option Err} (hr : Script.EvAt E st l res) :
    ∃ l0 s, Behind ws cs l l0 ∧ Script.Beside E ws st l0 (s, res.2) ∧ SameBut ws s res.1 :=
  (onCopies_behind hk hw h nofun hc hh).2 (fun _ _ => rfl) hf hr

end

end Flowtract.GoogleSql.Tree
