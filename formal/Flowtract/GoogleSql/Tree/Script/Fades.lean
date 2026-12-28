import Flowtract.GoogleSql.Tree.Script.Plan
import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Fades — a script whose tables lose rows by age, as a whole

`Stmt.losses_ev`, `Dml.losses_ev` and `Target.lose_some` speak about one query, one change and one DELETE. Here is the whole script: a run in which rows go
at any moment, against the statements that the conversion writes for it.

* `Command.Worn`: what a statement can give when each of its scans finds another part of the rows (`Command.worn_ev`).
* `Loss`: rows of a table that go between two statements (`Loss.ev`).
* `Script.Worn`: a run of the statements **as they were read**, with losses before, inside and after them. `Script.worn_ev`: it is a run of the statements
  with everything added, with the same outcome.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## A statement whose scans are replaced -/

theorem losses_nil : losses [] = Swap.names id := rfl

theorem Stmt.lossy_eq (es : List Fading) (s : Stmt) : s.lossy es = s.rename (losses es) := by
  unfold Stmt.lossy
  split
  · rename_i he
    cases List.isEmpty_iff.1 he
    simp only [losses_nil, Stmt.rename, Scan.rename_id]
  · rfl

theorem Dml.rename_id (d : Dml) : d.rename (id : String → String) = d := by
  cases d with
  | insert src =>
    simp only [Dml.rename, Scan.rename_id, Expr.renames_id]
    exact congrArg _ (List.map_id' _)
  | update c sets =>
    have : (fun e : Option Expr => e.map (Expr.rename (id : String → String))) = id := by
      funext e; cases e <;> simp [Expr.rename_id]
    simp only [Dml.rename, Expr.rename_id, this, List.map_id]
  | delete c => simp only [Dml.rename, Expr.rename_id]
  | truncate => rfl
  | merge s on cs =>
    have : (fun c : Clause => c.rename (id : String → String)) = id := by
      funext c
      obtain ⟨a, b, e⟩ := c
      cases e <;> simp [Clause.rename, Expr.rename_id, Expr.renames_id]
    simp only [Dml.rename, Scan.rename_id, Expr.rename_id, this, List.map_id]

theorem Command.rename_id : ∀ c : Command, c.rename (id : String → String) = c
  | .dml t d => by simp only [Command.rename, Dml.rename_id]; rfl
  | .create .. | .assert _ | .query .. => by simp only [Command.rename, Stmt.rename, Scan.rename_id]
  | .set .. => by simp only [Command.rename, Stmt.rename, Scan.rename_id, List.map_id]
  | .empty .. | .drop .. => rfl
  | .gated f c => by simp only [Command.rename, Command.rename_id c]; rfl

theorem Dml.lossy_eq (es : List Fading) (d : Dml) : d.lossy es = d.rename (losses es) := by
  unfold Dml.lossy
  split
  · rename_i he
    cases List.isEmpty_iff.1 he
    rw [losses_nil, Dml.rename_id]
  · rfl

/-- 意味: 行を変える文の対象と、条件の変数の名前を `base` で替え、問い合わせの中の走査を `σ` で置き換えたもの。 -/
def Command.placed (base : String → String) (σ : Swap) : Command → Command
  | .dml t d => .dml (t.rename base) (d.rename σ)
  | .create n m p q => .create n m p (q.rename σ)
  | .empty n m p cs => .empty n m p cs
  | .drop n q => .drop n q
  | .set ns q => .set (ns.map base) (q.rename σ)
  | .assert q => .assert (q.rename σ)
  | .query b q => .query b (q.rename σ)
  | .gated f c => .gated (base f) (c.placed base σ)

theorem Command.placed_names (base : String → String) (c : Command) : c.placed base base = c.rename base := by
  induction c with
  | gated f c ih => exact congrArg _ ih
  | _ => rfl

section
variable {p : String → Bool} {σ τ ρ : Swap} (hb : ∀ h n a is, p n = true → (σ.scan h n a is).rename τ = ρ.scan h n a is)
  (ho : ∀ s, σ.over s = s) (hl : σ.lone = none) (ho' : τ.over = ρ.over) (hl' : τ.lone = ρ.lone)
include hb ho hl ho' hl'

theorem Dml.swap_twice {d : Dml} (hs : d.only p = true) : (d.rename σ).rename τ = d.rename ρ := by
  have he : ∀ {e : Expr}, e.only p = true → (e.rename σ).rename τ = e.rename ρ := fun {e} h => Expr.rename_twice hb ho hl ho' hl' e h
  have hes : ∀ {l : List Expr}, Expr.onlys p l = true → Expr.renames τ (Expr.renames σ l) = Expr.renames ρ l := fun {l} h => Expr.renames_twice hb ho hl ho' hl' l h
  have ht : ∀ {s : Scan}, s.only p = true → (s.rename σ).rename τ = s.rename ρ := fun {s} h => Scan.rename_twice hb ho hl ho' hl' s h
  cases d with
  | insert src =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.insert.injEq]
    exact List.map_congr_left fun s h => by simp [ht (hs s h).1, hes (hs s h).2]
  | update c sets =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.update.injEq, he hs.1, true_and]
    refine List.map_congr_left fun s h => ?_
    cases s with
    | none => rfl
    | some e => simp [he (by simpa using hs.2 _ h : e.only p = true)]
  | delete c => simp only [Dml.rename, he hs]
  | truncate => rfl
  | merge s on cs =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.merge.injEq, ht hs.1.1, he hs.1.2, true_and]
    refine List.map_congr_left fun c h => ?_
    obtain ⟨side, cond, act⟩ := c
    have h1 := hs.2 _ h
    cases act with
    | none => simp [Clause.rename, he h1.1]
    | some l => simp [Clause.rename, he h1.1, hes (l := l) (by simpa [Clause.values] using h1.2)]
end

/-- 意味: 走査を、`ess` の 1 つずつについて順に、消えうる行が欠けていてもよいものに替えるもの。場所の名前 `n` は、テーブル `base n` を読む。 -/
def nested (ess : List (List Fading)) (base : String → String) : Swap where
  scan h n a is := ess.foldl (fun s es => s.rename (losses es)) (.table h (base n) a is)
  head h n a is := by
    have key : ∀ (ess : List (List Fading)) (s : Scan), (ess.foldl (fun s es => s.rename (losses es)) s).head = s.head := by
      intro ess
      induction ess with
      | nil => intro s; rfl
      | cons es ess ih => intro s; rw [List.foldl_cons, ih, head_rename]
    exact key _ _

theorem Command.lossyAll_placed {p : String → Bool} {base : String → String} {c : Command} (hs : c.only p = true) :
    ∀ ess : List (List Fading), (c.rename base).lossyAll ess = c.placed base (nested ess base) := by
  have one : ∀ ess es, (c.placed base (nested ess base)).lossy es = c.placed base (nested (ess ++ [es]) base) := by
    intro ess es
    have hb : ∀ h n a is, p n = true → ((nested ess base).scan h n a is).rename (losses es) = (nested (ess ++ [es]) base).scan h n a is := by
      intro h n a is _; simp only [nested, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have q : ∀ {s : Stmt}, s.scan.only p = true → (s.rename (nested ess base)).lossy es = s.rename (nested (ess ++ [es]) base) := fun {s} h => by
      rw [Stmt.lossy_eq]
      exact congrArg (fun x => { s with scan := x }) (Scan.rename_twice hb (fun _ => rfl) rfl rfl rfl s.scan h)
    induction c with
    | dml t d =>
      simp only [Command.only, Bool.and_eq_true] at hs
      simp only [Command.placed, Command.lossy, Dml.lossy_eq, Dml.swap_twice hb (fun _ => rfl) rfl rfl rfl hs.2]
    | create n m p q0 => exact congrArg _ (q hs)
    | set ns q0 => exact congrArg _ (q hs)
    | assert q0 => exact congrArg _ (q hs)
    | query b q0 => exact congrArg _ (q hs)
    | empty | drop => rfl
    | gated f c ih =>
      simp only [Command.only, Bool.and_eq_true] at hs
      exact congrArg _ (ih hs.1.2)
  have key : ∀ (rest ess : List (List Fading)), (c.placed base (nested ess base)).lossyAll rest = c.placed base (nested (ess ++ rest) base) := by
    intro rest
    induction rest with
    | nil => intro ess; rw [List.append_nil]; rfl
    | cons es rest ih => intro ess; show ((c.placed base (nested ess base)).lossy es).lossyAll rest = _; rw [one, ih, List.append_assoc]; rfl
  intro ess
  have := key ess []
  rwa [List.nil_append, show nested [] base = Swap.names base from rfl, Command.placed_names] at this

/-! ## What the scans of a statement find -/

/-- **What the places of a statement find, where rows go at any moment.** `Found` for one list of tables; here each of several lists can name the same table.

意味: 名前 `n` の場所が見つけるもの `T' n` が、テーブル `base n` の内容か、`ess` のどれかに在るテーブルなら、その行から、消えうる行のいくつかを除いたもの、または同じエラーであること。
どの場所も、ほかの場所とは違う行を欠いていてよい。行を失うテーブルの行は、`ess` のそれを挙げるもののどれについても、値を持つ列のすべてに値を持つ（`Fading.Full`）。
消えうる行は、`ess` の中で、そのテーブルを最初に挙げるものによる。 -/
structure Places (p : String → Bool) (base : String → String) (ess : List (List Fading)) (now : Int) (T T' : Tables) : Prop where
  tables : ∀ n, p n = true → ∀ r, T' n r → match ess.flatten.find? (·.table = base n), r with
    | some f, .ok t' => ∃ t, T (base n) (.ok t) ∧ (∀ g ∈ ess.flatten, g.table = base n → g.Full t) ∧ Lost (f.May now) t t'
    | _, r => T (base n) r
  full : ∀ n, p n = true → ∀ g ∈ ess.flatten, g.table = base n → ∀ t, T (base n) (.ok t) → g.Full t
  work : ∀ r, T' Core.workName r → T Core.workName r
  apart : ∀ n, p n = true → (base n = Core.workName ↔ n = Core.workName)
  whole : ∀ g ∈ ess.flatten, g.table ≠ Core.workName

theorem Lost.none {α : Type} {may : α → Prop} (t : List α) : Lost may t t := ⟨[], by rw [List.append_nil], nofun⟩

/-- 意味: テーブル `b` だけを読み、行を選ぶだけの走査。選ぶ条件は、テーブルを読まない。 -/
inductive Thin (b : String) : Scan → Prop
  | table {h a is} : Thin b (.table h b a is)
  | filter {h i e} : Thin b i → (∀ σ : Swap, e.rename σ = e) → (∀ q, e.only q = true) → Thin b (.filter h i e)
  | sample {h i m z u} : Thin b i → (∀ σ : Swap, z.rename σ = z) → (∀ q, z.only q = true) → Thin b (.sample h i m z u)

theorem Thin.only {b : String} {s : Scan} (h : Thin b s) {q : String → Bool} (hq : q b = true) : s.only q = true := by
  induction h with
  | table => exact hq
  | filter _ _ h2 ih => simp only [Scan.only, ih, h2, Bool.and_self]
  | sample _ _ h2 ih => simp only [Scan.only, ih, h2, Bool.and_self]

theorem Aging.cond_plain (g : Aging) (c : Col) (d : Bool) : (∀ σ : Swap, (g.cond c d).rename σ = g.cond c d) ∧ ∀ q, (g.cond c d).only q = true := by
  exact ⟨fun _ => by with_unfolding_all rfl, fun _ => by with_unfolding_all rfl⟩

theorem Thin.loses {b : String} {s : Scan} (h : Thin b s) (es : List Fading) : Thin b (s.rename (losses es)) := by
  induction h with
  | table =>
    simp only [Scan.rename, losses]
    split
    · unfold Fading.scan
      split
      · split
        · exact .filter .table (Aging.cond_plain ..).1 (Aging.cond_plain ..).2
        · exact .sample .table (fun _ => by simp only [Expr.rename]) fun _ => by simp only [Expr.only]
      · exact .sample .table (fun _ => by simp only [Expr.rename]) fun _ => by simp only [Expr.only]
    · exact .table
  | filter _ h1 h2 ih => simp only [Scan.rename, h1]; exact .filter ih h1 h2
  | sample _ h1 h2 ih => simp only [Scan.rename, h1]; exact .sample ih h1 h2

section
variable {D : Decls} {w : World} {node : String} {p : String → Bool} {T T' : Tables} {ess : List (List Fading)} {base : String → String}

/-- The withs of a query play no part in a scan that reads none. -/
theorem Scan.Ev.with_any {M : Meaning} {v : List (String × Scan × Asn × Ctx)} {o : Asn} {s : Scan} {q : String → Bool} (hs : s.only q = true) {r} (h : Scan.Ev M (.mk T []) o s r) :
    Scan.Ev M (.mk T v) o s r := by
  have := h.rename (p := q) (σ := Swap.names id) (y := .mk T v) (.mk (fun _ => .mk T []) (fun _ h => h) (fun b hd n a is _ v v' o r hE => ?_)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => .none) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) hs
  · rwa [Scan.rename_id] at this
  · cases hE with
    | table h1 h2 h3 => exact .table h1 h2 h3
    | tableErr h1 => exact .tableErr h1
    | input h1 _ => cases h1

theorem places_renamed (hD : Aging.Free D) (h : Places p base ess w.env.now T T') :
    Ctx.Renamed (meaning D w node) p (nested ess base) (.mk T' []) (.mk T []) := by
  refine .mk (fun _ => .mk T []) h.work (fun b hd n a is hn v v' o r hE => ?_) (fun _ _ _ _ _ _ h => h) (fun _ _ _ => .none) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  let q : String → Bool := (· == base n)
  have hq : q (base n) = true := beq_self_eq_true _
  -- nothing more is lost
  have zero : ∀ (rest : List (List Fading)), (∀ es ∈ rest, es ∈ ess) → ∀ s : Scan, Thin (base n) s → Scan.Ev (meaning D w node) (.mk (T.working b) []) o s r →
      Thin (base n) (rest.foldl (fun s es => s.rename (losses es)) s) ∧ Scan.Ev (meaning D w node) (.mk (T.working b) []) o (rest.foldl (fun s es => s.rename (losses es)) s) r := by
    intro rest
    induction rest with
    | nil => intro _ s hs h1; exact ⟨hs, h1⟩
    | cons es rest ih =>
      intro hr s hs h1
      have hes := hr es (.head _)
      have hf : Found q id es w.env.now (T.working b) (T.working b) := by
        refine Found.working ⟨fun m hm r hr => ?_, fun _ h => h, fun _ _ => .rfl, ?_⟩ b
        · have hm : m = base n := by simpa [q] using hm
          subst hm
          cases h2 : es.find? (·.table = base n) with
          | none => exact hr
          | some f =>
            cases r with
            | error e => exact hr
            | ok t =>
              simp only
              exact ⟨t, hr, h.full n hn f (List.mem_flatten.2 ⟨es, hes, List.mem_of_find?_eq_some h2⟩) (by simpa using List.find?_some h2) t hr, Lost.none t⟩
        · rw [List.find?_eq_none]; intro g hg; simpa using h.whole g (List.mem_flatten.2 ⟨es, hes, hg⟩)
      exact ih (fun es h => hr es (.tail _ h)) _ (hs.loses es) (h1.rename (found_renamed (base := id) hD hf) (hs.only hq))
  -- the first list that names the table takes the rows
  have first : ∀ (rest : List (List Fading)), (∀ es ∈ rest, es ∈ ess) → rest.flatten.find? (·.table = base n) = ess.flatten.find? (·.table = base n) →
      Thin (base n) (rest.foldl (fun s es => s.rename (losses es)) (.table hd (base n) a is)) ∧
        Scan.Ev (meaning D w node) (.mk (T.working b) []) o (rest.foldl (fun s es => s.rename (losses es)) (.table hd (base n) a is)) r := by
    intro rest
    induction rest with
    | nil =>
      intro _ he
      refine ⟨.table, ?_⟩
      have h2 : ∀ r, T'.working b n r → T.working b (base n) r := by
        intro r hr
        cases b with
        | none =>
          have := h.tables n hn r hr
          rw [← he] at this
          exact this
        | some rows =>
          by_cases e : n = Core.workName
          · simp only [Tables.working, e, ite_true] at hr
            simp only [Tables.working, (h.apart n hn).2 e, ite_true]; exact hr
          · simp only [Tables.working, ite_eq_right e] at hr
            simp only [Tables.working, ite_eq_right fun c => e ((h.apart n hn).1 c)]
            have := h.tables n hn r hr
            rw [← he] at this
            exact this
      cases hE with
      | table h1 h3 h4 => exact .table (h2 _ h1) h3 h4
      | tableErr h1 => exact .tableErr (h2 _ h1)
      | input h1 _ => cases h1
    | cons es rest ih =>
      intro hr he
      have hes := hr es (.head _)
      rw [List.flatten_cons, List.find?_append] at he
      cases h2 : es.find? (·.table = base n) with
      | none =>
        rw [h2, Option.none_or] at he
        have : (Scan.table hd (base n) a is).rename (losses es) = .table hd (base n) a is := by simp only [Scan.rename, losses, h2]
        rw [List.foldl_cons, this]
        exact ih (fun es h => hr es (.tail _ h)) he
      | some f =>
        rw [h2, Option.some_or] at he
        have hf : f.table = base n := by simpa using List.find?_some h2
        have hw := h.whole f (List.mem_flatten.2 ⟨es, hes, List.mem_of_find?_eq_some h2⟩)
        rw [hf] at hw
        have hn' : n ≠ Core.workName := fun e => hw ((h.apart n hn).2 e)
        refine zero rest (fun es h => hr es (.tail _ h)) _ (Thin.table.loses es) ?_
        have e1 : (Scan.table hd (base n) a is).rename (losses es) = f.scan hd (base n) a is := by simp only [Scan.rename, losses, h2]
        have look : ∀ {r}, T'.working b n r → T' n r := by
          intro r h; cases b with
          | none => exact h
          | some rows => simpa only [Tables.working, ite_eq_right hn'] using h
        have back : ∀ {r}, T (base n) r → T.working b (base n) r := by
          intro r h; cases b with
          | none => exact h
          | some rows => simpa only [Tables.working, ite_eq_right hw] using h
        show Scan.Ev _ _ _ ((Scan.table hd (base n) a is).rename (losses es)) r
        rw [e1]
        cases r with
        | error e =>
          have h1 : T'.working b n (.error e) := by cases hE with | tableErr h1 => exact h1 | input h1 _ => cases h1
          have h3 := h.tables n hn _ (look h1)
          rw [← he] at h3
          exact f.scan_error (back h3)
        | ok l =>
          obtain ⟨t', h1, h4, h5⟩ := table_inv hE
          have h3 := h.tables n hn _ (look h1)
          rw [← he] at h3
          obtain ⟨t, a1, a2, a3⟩ := h3
          exact f.scan_lost (x := .mk (T.working b) []) hD (back a1) (a2 f (List.mem_flatten.2 ⟨es, hes, List.mem_of_find?_eq_some h2⟩) hf) a3 h4 h5
  obtain ⟨h1, h2⟩ := first ess (fun _ h => h) rfl
  exact h2.with_any (h1.only hq)

/-! ## One statement -/

/-- No case for the rest: a new kind of statement has to say here what it reads by itself.

意味: 文が、問い合わせの走査としてではなく、それ自身で読むテーブルと変数の名前。行を変える文の対象と、条件の変数と、行わないときに残すもの。 -/
def Command.itself : Command → List String
  | .dml t _ => [t.name]
  | .gated f c => f :: (c.itself ++ (c.kept.getD []).map (·.name))
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => []

/-- **What a statement can give while rows go.**

意味: 走査のそれぞれが、`ess` のテーブルから消えうる行のいくつかを欠いた、自分だけの内容を読むとき（`Places`）、文 `c` に許される結果が `res` であること。`now` は、文が始まった時点。文がそれ自身で読むもの
（行を変える文の対象、条件の変数、行わないときに残すもの。`Command.itself`）は、文の前のテーブル `T` にそのまま在る。 -/
def Command.Worn (M : Meaning) (now : Int) (ess : List (List Fading)) (T : Tables) (c : Command) (res : Except Err (List (List (List Value)))) : Prop :=
  ∃ (p : String → Bool) (base : String → String) (c' : Command) (T' : Tables), c = c'.rename base ∧ c'.only p = true ∧ Places p base ess now T T' ∧
    (∀ m ∈ c'.itself, ∀ r, T' m r → T (base m) r) ∧ Command.Ev M T' c' res

theorem Command.placed_kept {σ : Swap} {c : Command} : (c.placed base σ).kept = (c.rename base).kept := by cases c <;> rfl

theorem Target.all_ev {M : Meaning} {t : Target} (h : ∀ r, T' t.name r → T (base t.name) r) {res} (h1 : Stmt.Ev M T' t.all res) : Stmt.Ev M T (t.rename base).all res := by
  have key : ∀ {r}, Scan.Ev M (.mk T' []) .empty t.scan r → Scan.Ev M (.mk T []) .empty (t.rename base).scan r := by
    intro r h
    cases h with
    | table h1 h2 h3 => exact .table (h _ h1) h2 h3
    | tableErr h1 => exact .tableErr (h _ h1)
    | input h1 _ => cases h1
  cases h1 with
  | rows h1 h2 h3 => exact .rows (key h1) h2 h3
  | err h1 => exact .err (key h1)

theorem Unmoved.placed {M : Meaning} : ∀ {ts : List Target} {res}, (∀ t ∈ ts, ∀ r, T' t.name r → T (base t.name) r) → Unmoved M T' ts res →
    Unmoved M T (ts.map (·.rename base)) res := by
  intro ts res ht h
  have put : ∀ {t : Target} {r}, (∀ r, T' t.name r → T (base t.name) r) → Put t.types (Stmt.Ev M T' t.all) r → Put (t.rename base).types (Stmt.Ev M T (t.rename base).all) r :=
    fun h ⟨res, h1, h2⟩ => ⟨res, Target.all_ev h h1, h2⟩
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (put (ht _ (.head _)) h1) (ih fun t h => ht t (.tail _ h))
  | err h1 => exact .err (put (ht _ (.head _)) h1)
  | later h1 _ ih => exact .later (put (ht _ (.head _)) h1) (ih fun t h => ht t (.tail _ h))

theorem Command.placed_ev {M : Meaning} {σ : Swap} (hR : Ctx.Renamed M p σ (.mk T' []) (.mk T [])) {c : Command} (hs : c.only p = true)
    (hi : ∀ m ∈ c.itself, ∀ r, T' m r → T (base m) r) {res} (h : Command.Ev M T' c res) : Command.Ev M T (c.placed base σ) res := by
  have ev : ∀ {q : Stmt} {r}, q.scan.only p = true → Stmt.Ev M T' q r → Stmt.Ev M T (q.rename σ) r := by
    intro q r hq h
    cases h with
    | rows h1 h2 h3 => exact .rows (h1.rename hR hq) h2 h3
    | err h1 => exact .err (h1.rename hR hq)
  have put : ∀ {q : Stmt} {r}, q.scan.only p = true → Put q.types (Stmt.Ev M T' q) r → Put (q.rename σ).types (Stmt.Ev M T (q.rename σ)) r :=
    fun hq ⟨res, h1, h2⟩ => ⟨res, ev hq h1, h2⟩
  induction c generalizing res with
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at hs
    have dp : ∀ {r}, Dml.Put M (.mk T' []) t d r → Dml.Put M (.mk T []) (t.rename base) (d.rename σ) r := fun ⟨res, h1, h2⟩ =>
      ⟨res, h1.swap hR (fun h1 => by
        have ht := hi t.name (.head _)
        cases h1 with
        | table h1 h2 h3 => exact .table (ht _ h1) h2 h3
        | tableErr h1 => exact .tableErr (ht _ h1)
        | input h1 _ => cases h1) hs.2, h2⟩
    cases h with
    | dml h => exact .dml (dp h)
    | dmlErr h => exact .dmlErr (dp h)
  | create n m p q => cases h with | create h => exact .create (put hs h) | createErr h => exact .createErr (put hs h)
  | empty => cases h; exact .empty
  | drop => cases h
  | set ns q => cases h with | set h => exact .set (put hs h) | setErr h => exact .setErr (put hs h)
  | assert q =>
    cases h with
    | assert h => exact .assert (ev hs h)
    | assertFails h h1 => exact .assertFails (ev hs h) h1
    | assertErr h => exact .assertErr (ev hs h)
  | query b q => cases h with | query h => exact .query (put hs h) | queryErr h => exact .queryErr (put hs h)
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true] at hs
    have hf := hi f (.head _)
    cases h with
    | taken h1 h2 h3 => exact .taken (hf _ h1) h2 (ih hs.1.2 (fun m hm => hi m (.tail _ (List.mem_append_left _ hm))) h3)
    | shut h1 h2 h3 h4 =>
      refine .shut (hf _ h1) h2 (by rw [Command.placed_kept, Command.rename_kept, h3]; rfl) (h4.placed fun t ht => hi _ (.tail _ (List.mem_append_right _ ?_)))
      rw [h3]; exact List.mem_map_of_mem ht
    | flagErr h1 => exact .flagErr (hf _ h1)

/-- **A statement whose scans find tables that lost rows is one the model allows**, whatever kind of statement it is.

題名: 走査のそれぞれが、期限で消えうる行のいくつかを失ったテーブルを読んだ文の結果は、行が欠けていてもよいと書き加えた文に許される

`Stmt.losses_ev` と `Dml.losses_ev` を、テーブルを作る文、変数を設定する文、確かめる文、条件の付いた文を含む、スクリプトのどの文にも広げたもの。同じ文に、いくつかのテーブルについて順に書き加えたときも成り立つ。
外部の契約で答えられる処理も、`D` の契約が許す結果を持つものとして、含む。

変数:
* `D` — 解析木の宣言。`hD`: 比較や時刻の計算の名前で、外部の処理を宣言していない
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `ess` — 順に書き加える、行が期限で消えるテーブル
* `T` — 文の前のテーブルの内容
* `c` — 読んだ文
* `res` — 結果 -/
theorem Command.worn_ev (hD : Aging.Free D) {c : Command} {res} (h : c.Worn (meaning D w node) w.env.now ess T res) :
    Command.Ev (meaning D w node) T (c.lossyAll ess) res := by
  obtain ⟨p, base, c', T', rfl, h1, h2, h3, h4⟩ := h
  rw [Command.lossyAll_placed h1]
  exact Command.placed_ev (places_renamed hD h2) h1 h3 h4

/-! ## Rows that go between two statements -/

/-- **Rows of a table that go between two statements.**

意味: 文と文の間に、テーブル `table` の行のうち、`fading` で消えうるもののいくつかが消えること。`world` の時点に、`node` の名前で起きたとする。 -/
structure Loss where
  world : World
  node : String
  table : Target
  fading : Fading

/-- 意味: テーブルの内容が `T` のとき、行が消えて、`rows` が残ること。どの行も、分割の列に値を持ち（`Fading.Shown`）、消える行は、`x.world` の時点に始まる文から見て消えていてよいものだけで
（`Fading.Gone`）、残る行は、テーブルの列の値のとおりに残る。1 行も消えないことも、すべて消えることもある。残る行の値は、もう一度書き込んでも変わらない（書き込んだ行はどれもそうである。`Core.Row.write_again`）。 -/
def Loss.Leaves (D : Decls) (x : Loss) (T : Tables) (rows : List (List Value)) : Prop :=
  ∃ ts ks, Scan.Ev (meaning D x.world x.node) (.mk T []) .empty x.table.scan (.ok ts) ∧ (∀ r ∈ ts, x.fading.Shown x.table.cols r) ∧
    Lost (x.fading.Gone x.table.cols x.world.env.now) ts ks ∧ Each (fun r v => r.vals x.table.ids = some v) ks rows ∧ ∀ r ∈ rows, Core.Row.write r x.table.types = some r

theorem Loss.ev (hD : Aging.Free D) {x : Loss} {rows : List (List Value)} (h : x.Leaves D T rows) :
    Command.Ev (meaning D x.world x.node) T (x.table.loseRows x.fading) (.ok [rows]) := by
  obtain ⟨ts, ks, h1, h2, h3, h4, h5⟩ := h
  refine .dml (put_ok.2 ⟨rows, Target.lose_some hD h1 h2 h3 h4 (.refl _), ?_⟩)
  exact (mapM_back (g := id) (f := (Core.Row.write · x.table.types)) h5 : _) |> fun h => by rwa [List.map_id] at h

/-! ## The whole script -/

/-- **A script whose statements find contents of their own.** `Script.Ev`, with the tables of the outside given for every statement.

意味: スクリプトの結果として許されるもの。文ごとに、その時点の、スクリプトの外のテーブルの内容と、使う関数の意味を持つ。エラーになった文は何も変えず、その前の文がしたことは残る。 -/
inductive Script.EvAt (E : String → Option Bool) : State → List (Tables × Meaning × Command) → State × Option Err → Prop
  | done {st} : Script.EvAt E st [] (st, none)
  | next {st T M c st' cs res} : Step.Ev M E T st c (.ok st') → Script.EvAt E st' cs res → Script.EvAt E st ((T, M, c) :: cs) res
  | stop {st T M c cs e} : Step.Ev M E T st c (.error e) → Script.EvAt E st ((T, M, c) :: cs) (st, some e)

/-- 意味: 名前 `ms` に、文 `cs` を順に割り当て、その名前の、外の内容 `S` と関数の意味 `M` を付けたもの。 -/
def withMoment (S : String → Tables) (M : String → Meaning) (ms : List String) (cs : List Command) : List (Tables × Meaning × Command) := (ms.zip cs).map fun x => (S x.1, M x.1, x.2)

/-- 題名: 外の内容が文ごとに違わなければ、`Script.EvAt` は `Script.Ev` である -/
theorem Script.evAt_const {E : String → Option Bool} {S : Meaning → Tables} {M : String → Meaning} : ∀ {ms : List String} {cs : List Command} {st : State} {res},
    Script.EvAt E st (withMoment (fun n => S (M n)) M ms cs) res ↔ Script.Ev E S st (withMeaning M ms cs) res
  | [], _, _, _ => by
    simp only [withMoment, withMeaning, List.zip_nil_left, List.map_nil]
    exact ⟨fun h => by cases h; exact .done, fun h => by cases h; exact .done⟩
  | _ :: _, [], _, _ => by
    simp only [withMoment, withMeaning, List.zip_nil_right, List.map_nil]
    exact ⟨fun h => by cases h; exact .done, fun h => by cases h; exact .done⟩
  | m :: ms, c :: cs, st, res => by
    have ih := fun {st res} => Script.evAt_const (E := E) (S := S) (M := M) (ms := ms) (cs := cs) (st := st) (res := res)
    simp only [withMoment, withMeaning, List.map_cons, List.zip_cons_cons] at ih ⊢
    exact ⟨fun h => by cases h with | next h1 h2 => exact .next h1 (ih.1 h2) | stop h1 => exact .stop h1,
      fun h => by cases h with | next h1 h2 => exact .next h1 (ih.2 h2) | stop h1 => exact .stop h1⟩

/-- 意味: 消えることを書いた DELETE の文と、その見つける外の内容と、使う関数の意味。 -/
def Loss.written (D : Decls) (S : String → Tables) (x : Loss) : Tables × Meaning × Command := (S x.node, meaning D x.world x.node, x.table.loseRows x.fading)

/-- 意味: 読んだ文 1 つと、それに書き加えたもの。`world` と `node` は、文を行う時点と名前、`within` は、走査で行が欠けていてもよいとするテーブルを、書き加えた順に並べたもの、`after` は、その文の後で、次の文までに、行が消えること。 -/
structure Block where
  world : World
  node : String
  read : Command
  within : List (List Fading)
  after : List Loss

/-- 意味: 書き加えた後の文の並び。 -/
def Block.written (D : Decls) (S : String → Tables) (b : Block) : List (Tables × Meaning × Command) := (S b.node, meaning D b.world b.node, b.read.lossyAll b.within) :: b.after.map (·.written D S)

/-- 意味: 行が消えることだけが、順に起きて、状態が `st` から `st'` になること。`S` は、その意味で読んだ、スクリプトの前のテーブルの内容。 -/
inductive Losses (D : Decls) (S : String → Tables) : State → List Loss → State → Prop
  | nil {st : State} : Losses D S st [] st
  | cons {st : State} {x xs rows st'} : x.Leaves D (st.tables (S x.node)) rows → Losses D S ((x.table.name, some rows) :: st) xs st' → Losses D S st (x :: xs) st'

/-- 意味: 文が、内容を作らずに終わったときの、後の状態か、エラー。在るか、在るかどうか分からないテーブルの CREATE TABLE（`IF NOT EXISTS` なら何もせず、無ければエラー）と、DROP TABLE について述べる。`Step.Ev` の、文を行わない場合と同じ。 -/
inductive Step.Rest (E : String → Option Bool) (st : State) : Command → Except Err State → Prop
  | there {c n p} : c.creates = some (n, .new, p) → st.has E n p ≠ some false → Step.Rest E st c (.error .argument)
  | keep {c n p} : c.creates = some (n, .keep, p) → st.has E n p ≠ some false → Step.Rest E st c (.ok st)
  | drop {n quiet} : quiet = true ∨ st.has E n false ≠ some false → Step.Rest E st (.drop n quiet) (.ok ((n, none) :: st))
  | dropErr {n} : st.has E n false ≠ some true → Step.Rest E st (.drop n false) (.error .argument)

theorem Step.Rest.ev {E : String → Option Bool} {st : State} {c : Command} {res} (h : Step.Rest E st c res) {M : Meaning} {T : Tables} : Step.Ev M E T st c res := by
  cases h with
  | there a b => exact .there a b
  | keep a b => exact .keep a b
  | drop a => exact .drop a
  | dropErr a => exact .dropErr a

/-- What could have been carried out and did nothing is a CREATE TABLE IF NOT EXISTS of a table that may be there. -/
theorem Step.Rest.kept {E : String → Option Bool} {st s : State} {c : Command} (h : Step.Rest E st c (.ok s)) (hr : c.runs E st) :
    ∃ n p, c.creates = some (n, .keep, p) ∧ st.has E n p ≠ some false ∧ c.writes = [n] := by
  cases h with
  | keep a b => exact ⟨_, _, a, b, by cases c <;> cases a <;> rfl⟩
  | drop => exact hr.elim

/-- A statement is carried out, or it ends without writing a content. -/
theorem Step.Ev.parts {M : Meaning} {E : String → Option Bool} {T : Tables} {st : State} {c : Command} {res} (h : Step.Ev M E T st c res) :
    (∃ rs, c.runs E st ∧ Command.Ev M (st.tables T) c (.ok rs) ∧ res = .ok (c.writes.zip (rs.map some) ++ st)) ∨
      (∃ e, c.runs E st ∧ Command.Ev M (st.tables T) c (.error e) ∧ res = .error e) ∨ Step.Rest E st c res := by
  cases h with
  | run a b => exact .inl ⟨_, a, b, rfl⟩
  | fail a b => exact .inr (.inl ⟨_, a, b, rfl⟩)
  | there a b => exact .inr (.inr (.there a b))
  | keep a b => exact .inr (.inr (.keep a b))
  | drop a => exact .inr (.inr (.drop a))
  | dropErr a => exact .inr (.inr (.dropErr a))

/-- What makes no table and drops none is carried out. -/
theorem Step.Rest.plain {E : String → Option Bool} {st : State} {c : Command} {res} (h : Step.Rest E st c res) (h1 : c.creates = none) (h2 : ∀ n q, c ≠ .drop n q) : False := by
  cases h with
  | there a | keep a => rw [h1] at a; cases a
  | drop | dropErr => exact h2 _ _ rfl

/-- 意味: 走査で行が欠けていてもよい、読んだ文 1 つの後の状態か、エラー。文を行わないとき（在るテーブルへの IF NOT EXISTS の CREATE など）と、DROP とは、`Step.Rest` のとおり。 -/
inductive Step.Worn (D : Decls) (E : String → Option Bool) (S : String → Tables) (st : State) (b : Block) : Except Err State → Prop
  | run {rs} : b.read.runs E st → b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) (.ok rs) →
      Step.Worn D E S st b (.ok (b.read.writes.zip (rs.map some) ++ st))
  | fail {e} : b.read.runs E st → b.read.Worn (meaning D b.world b.node) b.world.env.now b.within (st.tables (S b.node)) (.error e) → Step.Worn D E S st b (.error e)
  | idle {res} : Step.Rest E st b.read res → Step.Worn D E S st b res

/-- **A run of the statements as they were read, while rows go.** The state is what the tables hold; nothing written by Flowtract is in it.

意味: 読んだ文を順に行い、文の中では、走査のそれぞれが、消えうる行のいくつかを欠いた内容を読み（`Command.Worn`）、文と文の間と最後の文の後では、消えうる行のいくつかがテーブルから消える（`Losses`）実行の、後の状態と、
エラーで終わったときはそのエラー。 -/
inductive Script.Worn (D : Decls) (E : String → Option Bool) (S : String → Tables) : State → List Block → State × Option Err → Prop
  | done {st} : Script.Worn D E S st [] (st, none)
  | next {st b bs st1 st2 res} : Step.Worn D E S st b (.ok st1) → Losses D S st1 b.after st2 → Script.Worn D E S st2 bs res → Script.Worn D E S st (b :: bs) res
  | stop {st b bs e} : Step.Worn D E S st b (.error e) → Script.Worn D E S st (b :: bs) (st, some e)

section
variable {E : String → Option Bool} {S : String → Tables}

theorem Command.lossyAll_ind {α : Type} {f : Command → α} (h : ∀ es c, f (c.lossy es) = f c) (c : Command) : f (c.lossyAll ess) = f c := by
  unfold Command.lossyAll
  induction ess generalizing c with
  | nil => rfl
  | cons es ess ih => rw [List.foldl_cons, ih, h]

theorem Command.lossyAll_writes (c : Command) : (c.lossyAll ess).writes = c.writes := c.lossyAll_ind fun es c => by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

theorem Command.lossyAll_creates (c : Command) : (c.lossyAll ess).creates = c.creates := c.lossyAll_ind fun es c => by cases c <;> rfl

theorem Command.lossyAll_runs {st : State} (c : Command) : (c.lossyAll ess).runs E st ↔ c.runs E st :=
  .of_eq (c.lossyAll_ind (f := fun c => c.runs E st) fun es c => by cases c <;> rfl)

theorem Command.lossyAll_drop (n : String) (q : Bool) : (Command.drop n q).lossyAll ess = .drop n q := by
  unfold Command.lossyAll
  induction ess with
  | nil => rfl
  | cons es ess ih => rw [List.foldl_cons]; exact ih

theorem Step.worn_ev (hD : Aging.Free D) {st : State} {b : Block} {res} (h : Step.Worn D E S st b res) :
    Step.Ev (meaning D b.world b.node) E (S b.node) st (b.read.lossyAll b.within) res := by
  obtain ⟨bw, bn, read, within, after⟩ := b
  cases h with
  | run h1 h2 =>
    have := Step.Ev.run (M := meaning D bw bn) ((Command.lossyAll_runs (ess := within) _).2 h1) (Command.worn_ev hD h2)
    rwa [Command.lossyAll_writes] at this
  | fail h1 h2 => exact .fail ((Command.lossyAll_runs _).2 h1) (Command.worn_ev hD h2)
  | idle h2 =>
    cases h2 with
    | there h3 h4 => exact .there ((Command.lossyAll_creates _).trans h3) h4
    | keep h3 h4 => exact .keep ((Command.lossyAll_creates _).trans h3) h4
    | drop h3 => simp only [Command.lossyAll_drop]; exact .drop h3
    | dropErr h3 => simp only [Command.lossyAll_drop]; exact .dropErr h3

theorem Losses.ev (hD : Aging.Free D) {st st1 : State} {xs : List Loss} (h : Losses D S st xs st1) {l : List (Tables × Meaning × Command)} {res} (h1 : Script.EvAt E st1 l res) :
    Script.EvAt E st (xs.map (·.written D S) ++ l) res := by
  induction h with
  | nil => exact h1
  | cons h2 _ ih => exact .next (.run trivial (Loss.ev hD h2)) (ih h1)

/-- **Every run in which rows go is a run of the statements that were written for it**, one that ends with an error included.

題名: 読んだ文の間でも中でも、期限で消えうる行がいつ消えた実行でも、その結果は、行が消えることを書き加えた文の並びに許される

`before` は、最初の文の前に消えるもの。条件の付いた文、ROLLBACK のために行を取っておく文、外部の契約で答えられる文も、`bs` に在ってよい。

述べていないこと: 書き加えた並びにしか許されない結果が無いこと。書き加えることが、必要なところのすべてに在ること。それは、行がどこで消えてもよい実行（`Script.Free`）について述べる `script_free` と `plan_free` が示す。

変数:
* `D` — 解析木の宣言。`hD`: 比較や時刻の計算の名前で、外部の処理を宣言していない
* `E` — スクリプトの前にテーブルが在るかどうかについて、分かっていること
* `S` — 文ごとの、スクリプトの前のテーブルの内容
* `st` — 最初の文の前の状態
* `before` — 最初の文の前に消える行
* `bs` — 読んだ文と、書き加えるもの
* `res` — 後の状態と、エラーで終わったときはそのエラー -/
theorem Script.worn_ev (hD : Aging.Free D) {st st1 : State} {before : List Loss} {bs : List Block} {res : State × Option Err}
    (h0 : Losses D S st before st1) (h : Script.Worn D E S st1 bs res) :
    Script.EvAt E st (before.map (·.written D S) ++ bs.flatMap (·.written D S)) res := by
  refine h0.ev hD ?_
  clear h0
  induction h with
  | done => exact .done
  | next h1 h2 _ ih =>
    rw [List.flatMap_cons]
    exact .next (Step.worn_ev hD h1) (h2.ev hD ih)
  | stop h1 => rw [List.flatMap_cons]; exact .stop (Step.worn_ev hD h1)
end
end

end Flowtract.GoogleSql.Tree
