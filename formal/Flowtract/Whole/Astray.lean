import Flowtract.GoogleSql.Tree.Script.LivesAt
import Flowtract.Whole.Bare
import Flowtract.Whole.Chain

/-!
# Flowtract.Whole.Astray — what is neither a success nor a failure of a job

`Astray` (`Whole.Chain`) has two cases: a statement that writes where a view or another kind of object stands, and a place without a meaning.

**A name that is taken** (`Clashes`). What stands there was not made by the job itself (`clash_found`). In the record of a run it stood there before the run, or another node of the run has left it (`found_stood`). So it is excluded for a name that no
other node of the project makes (REQ-51 for the names of the nodes) where the start has a table or nothing there: `clash_none`. That is what a printed premise says of the names it lists: `Adapter.plainObjectsPremise` for the names of Dataform, where the kind that is not
a view is meant, and the lines on the expected columns for a table that a run finds. For a table that only the text of the author names no premise is tied to it yet. One is printed that covers it: `Adapter.completeRunPremise` excludes that a statement fails because of something in the warehouse that it cannot
replace or change (`Departure.failure`). **Open, and the way to close it:** that a clash with what stood there before the run is such a departure.

**A place without a meaning** (`Outcome.unknown`). An expression or a query that the conversion accepts has an outcome wherever its tables can be read (`query_speaks`, `eval_speaks`), and a statement whose steps all have one has no unknown end (`table_speaks`, `create_speaks`).
This holds in any job, whatever variables it has and whatever functions it finds in the warehouse or makes, for a statement that calls none of these functions (`uncalled_follows`). Not shown:

* the same for a statement that reads a variable or calls a function that the job sees. The conversion accepts it only after the read or the call has been replaced, so `conv` says nothing of it as it is written;
* **that the tables can be read** (`TablesRun`, and `world` of `create_speaks`) at every moment at which a statement of a delivered node can stand. No theorem gives it; it comes before the whole script;
* a text that is computed and has no reading (`World.read`), and a CALL of a procedure of which nothing is known;
* that no `unknown` occurs in a whole script of the accepted forms.
-/

namespace Flowtract.Whole

open GoogleSql.Tree
open GoogleSql.Core (Value Err SqlType)
open GoogleSql.Tree.Reference (Code World Memory Outcome told answered wrote)

/-! ## A name that is taken -/

/-- 題名: ジョブが書く名前に、ビューか、テーブルでないものが在るなら、それは、ジョブが作ったものではなく、ジョブの外に見つけたものである -/
theorem clash_found {W : World} {f : Nat → Store} {c : Code} {m : Memory} (h : Clashes W f c m) :
    ∃ n, Writes W (bodies m) c n ∧ ((f m.now).isView n ∨ (f m.now) (.table n) = some (some .other)) := by
  obtain ⟨C, n, h1, h2⟩ := h
  refine ⟨n, h1, ?_⟩
  have key : ((written C m.tables).over (f m.now)) (.table n) = (f m.now) (.table n) ∨ ((written C m.tables).over (f m.now)) (.table n) = some none ∨ ∃ cs l, ((written C m.tables).over (f m.now)) (.table n) = some (some (.rows cs l)) := by
    unfold Store.over written
    dsimp only
    split
    · cases m.tables.lookup n with
      | none => exact .inl rfl
      | some x => cases x with
        | none => exact .inr (.inl rfl)
        | some l => exact .inr (.inr ⟨_, _, rfl⟩)
    · exact .inl rfl
  unfold Store.isView at h2 ⊢
  rcases key with e | e | ⟨_, _, e⟩
  · rwa [e] at h2
  · rw [e] at h2; rcases h2 with ⟨_, h⟩ | h <;> cases h
  · rw [e] at h2; rcases h2 with ⟨_, h⟩ | h <;> cases h

/-- **Whose object it is.** What fades by its age is a row, never the kind of the object.

題名: 実行の記録の中で、名前の下に、ビューか、テーブルでないものが在るなら、それは、実行の前から在ったか、終わったノードが残したものである

変数:
* `s` — 実行の周り
* `r` — 実行の記録
* `u` — 時刻
* `n` — 名前
* `t` — 在るもの -/
theorem found_stood {s : Site} {r : Record} {u : Nat} {n : String} {t : Thing} (h : r.Holds s u (.table n) (some (some t))) (ht : ∀ cs l, t ≠ .rows cs l) :
    s.start (.table n) = some (some t) ∨ ∃ m e, r.Left u (.table n) m e (some t) := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : some (some t) = h0 := by
    rcases h2 with h2 | ⟨_, cs, _, l, _, _, h2, _⟩
    · exact h2
    · cases h2; exact absurd rfl (ht cs l)
  subst e
  rcases h1 with ⟨m, e, t', h1, _, h2⟩ | ⟨_, h2⟩
  · cases h2; exact .inr ⟨m, e, h1⟩
  · exact .inl h2.symm

/-- 題名: 書く名前のどれにも、実行の前にビューもテーブルでないものも無く、ほかのノードがそこに残さず、途中でもないなら、書く文は、ビューの在る名前に当たらない

変数:
* `s` — 実行の周り
* `look` — ツールが始めに見たもの
* `ns` — 実行のノード
* `r` — 実行の記録
* `k` — 書くノードの名前
* `clock`、`finds` — 文の番号ごとの、時刻と、そのとき見つけるもの -/
theorem clash_none {s : Site} {look : Look} {ns : List Node} {r : Record} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {W : World} {c : Code} {m : Memory} (sees : ∀ i x, r.Shown s look ns k (clock i) x (finds i x))
    (start : ∀ n, Writes W (bodies m) c n → ¬ s.start.isView n ∧ s.start (.table n) ≠ some (some .other)) (alone : ∀ n, Writes W (bodies m) c n → (∀ u j e t, ¬ r.Left u (.table n) j e t) ∧ ∀ u, ¬ r.Midway s look ns k u (.table n)) :
    ¬ Clashes W finds c m := fun h => by
  obtain ⟨n, h1, h2⟩ := clash_found h
  have stood : ∀ t, (∀ cs l, t ≠ .rows cs l) → finds m.now (.table n) = some (some t) → s.start (.table n) = some (some t) := fun t ht e => by
    rcases sees m.now (.table n) with g | g
    · rw [e] at g
      exact (found_stood g ht).resolve_right fun ⟨j, e, g⟩ => (alone n h1).1 _ j e _ g
    · exact ((alone n h1).2 _ g).elim
  rcases h2 with ⟨q, h2⟩ | h2
  · exact (start n h1).1 ⟨q, stood _ nofun h2⟩
  · exact (start n h1).2 (stood _ nofun h2)

/-! ## A place without a meaning -/

/-- 意味: 定義の並び `F` が述べる関数の呼び出しが、どこにも無いこと。 -/
def _root_.Flowtract.GoogleSql.Tree.Asks.uncalled (F : List (String × FunDef)) : Asks := { Asks.within (fun _ => True) with call := fun f _ _ => definition F f = none }

theorem definition_cons_none {x : String × FunDef} {F : List (String × FunDef)} {f : Fn} : definition (x :: F) f = none ↔ definition [x] f = none ∧ definition F f = none := by
  unfold definition
  split
  · simp only [List.find?_cons, List.find?_nil]
    split <;> simp_all
  · simp

section
variable {D : Decls} {w : GoogleSql.Core.World} {node : String} {i : Nat}

/-- **What a job adds to the functions leaves every other function as it is.** A job can find functions in the warehouse, made by an operation before it or by hand (`Begins.funs`), and make some itself.

題名: ジョブの中でも、ジョブに見える関数の定義 (`m.funs`) を呼ばない所では、変数と関数のあるジョブでの意味が、文だけで見たときの結果をどれも許す

変数:
* `M` — 文だけで見た、関数の意味
* `m` — ジョブの状態 -/
theorem uncalled_follows {M : Meaning} (h : NoReads M) {m : Memory} : M.Follows (.uncalled m.funs) (m.meaning M) := by
  have call : ∀ {f : Fn} {F : List (String × FunDef)}, definition F f = none → ∀ {ps t vs r}, M.scalar f ps t vs r → (M.define F).scalar f ps t vs r := by
    intro f F
    induction F with
    | nil => exact fun _ _ _ _ _ hr => hr
    | cons x F ih =>
      intro hd ps t vs r hr
      obtain ⟨h1, h2⟩ := definition_cons_none.1 hd
      show ((M.define F).reading ⟨fun _ => none, [x]⟩).scalar f ps t vs r
      cases hx : f.variable? with
      | some n => exact absurd hr (h.scalar _ _ _ _ _ (by rw [hx]; rfl))
      | none => simp only [Meaning.reading, hx, h1]; exact ih h2 hr
  have form : ∀ {f : Fn} {F : List (String × FunDef)}, definition F f = none → ∀ {ps rs r}, M.form f ps rs r → (M.define F).form f ps rs r := by
    intro f F
    induction F with
    | nil => exact fun _ _ _ _ hr => hr
    | cons x F ih =>
      intro hd ps rs r hr
      obtain ⟨h1, h2⟩ := definition_cons_none.1 hd
      cases hx : f.variable? with
      | some n => exact absurd hr (h.form _ _ _ _ (by rw [hx]; rfl))
      | none => exact ⟨hx, h1, ih h2 hr⟩
  have apart : ∀ {f : Fn} {F : List (String × FunDef)}, definition F f = none → M.apart f → (M.define F).apart f := by
    intro f F
    induction F with
    | nil => exact fun _ hr => hr
    | cons x F ih =>
      intro hd hr
      obtain ⟨h1, h2⟩ := definition_cons_none.1 hd
      cases hx : f.variable? with
      | some n => exact absurd hr (h.apart _ (by rw [hx]; rfl))
      | none => exact ⟨hx, h1, ih h2 hr⟩
  have same : ∀ F : List (String × FunDef), (M.define F).cast = M.cast ∧ (M.define F).agg = M.agg ∧ (M.define F).win = M.win ∧ (M.define F).pos = M.pos ∧ (M.define F).tvf = M.tvf := by
    intro F
    induction F with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons x F ih => exact ih
  obtain ⟨e1, e2, e3, e4, e5⟩ := same m.funs
  have name : ∀ {f : Fn}, (f.variable?.isSome = true → False) → f.variable? = none := fun h => by
    rename_i f; cases hx : f.variable? with
    | none => rfl
    | some => exact (h (by rw [hx]; rfl)).elim
  have hvals : m.values.defs = m.funs := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f t as vs r (hd : definition m.funs f = none) _ hr
    have hx := name fun hx => h.scalar _ _ _ _ _ hx hr
    show ((M.define m.funs).reading m.values).scalar f _ t vs r
    simp only [Meaning.reading, hx, hvals, hd]
    exact call hd hr
  · intro f t as rs r (hd : definition m.funs f = none) hr
    exact ⟨name fun hx => h.form _ _ _ _ hx hr, hvals ▸ hd, form hd hr⟩
  · intro f t as (hd : definition m.funs f = none) hr
    exact ⟨name fun hx => h.apart _ hx hr, hvals ▸ hd, apart hd hr⟩
  · exact fun f _ _ is _ hr => absurd hr (h.inside f is)
  · intro t u s v r _ hr; exact (congrFun (congrFun (congrFun (congrFun (congrFun e1 t) u) s) v) r).mpr hr
  · intro f t rows r _ hr; exact (congrFun (congrFun (congrFun (congrFun e2 f) t) rows) r).mpr hr
  · intro f t n _ rows r _ hr; exact (congrFun (congrFun (congrFun (congrFun e3 f) t) rows) r).mpr hr
  · intro f t n b _ s r _ _ hr; exact (congrFun (congrFun (congrFun (congrFun (congrFun e4 f) t) n) s) r).mpr hr
  · intro f t n _ rows r _ hr; exact (congrFun (congrFun (congrFun (congrFun e2 f) t) rows) r).mpr hr
  · intro n sig rs as vs r _ _ hr; exact (congrFun (congrFun (congrFun (congrFun (congrFun e5 n) sig) rs) vs) r).mpr hr

/-- What an accepted expression means has an outcome also where the moment of the statement is written down. -/
theorem speaks_follows (hN : NoReads (meaning D w node)) {m : Memory} : ((meaning D w node).on i).Follows (.uncalled m.funs) (m.meaning ((meaning D w node).on i)) :=
  uncalled_follows (M := (meaning D w node).on i) ⟨hN.scalar, hN.form, hN.apart, hN.inside⟩

/-- A statement in a job that sees no function calls none. -/
theorem uncalled_bare (q : Stmt) : q.scan.Meets (.uncalled []) :=
  Scan.Meets.of (ι := Empty) (A := nofun) ⟨fun f _ _ _ => bare_definition f, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ => trivial⟩ q.scan
    nofun

/-- 題名: 変換が受け付ける問い合わせには、読むテーブルがどれも読めるなら、ジョブに見える関数の定義を呼ばないなら、ジョブの中でも、結果かエラーがある

変数:
* `D` — 宣言
* `w` — 環境と、外部の処理の答え
* `node` — 文の名前
* `i` — 文の番号
* `W` — スクリプトの周り
* `m` — 状態
* `q` — 問い合わせ -/
theorem query_speaks (hw : Regular D w) (hN : NoReads (meaning D w node)) {W : World} {m : Memory} (hT : TablesRun D (m.tables.tables (W.before m.tables ((meaning D w node).on i))))
    {q : Stmt} (hf : q.scan.Meets (.uncalled m.funs)) {cols : List (String × SqlType)} {p : GoogleSql.Core.Rel} (h : q.conv D = .ok (cols, p)) : ¬ told (W.Query ((meaning D w node).on i) m q) none := fun hn =>
  let ⟨r, h1, _⟩ := Stmt.run (node := node) hw hT h
  hn ⟨r, (h1.wider (Meaning.Wider.moment _ i).1 fun _ _ h => h).still (speaks_follows hN) (fun _ _ _ h => h) hf⟩

/-- 題名: 変換が受け付ける式には、読むテーブルがどれも読めるなら、ジョブに見える関数の定義を呼ばないなら、ジョブの中でも、値かエラーがある

変数:
* `D` — 宣言
* `w` — 環境と、外部の処理の答え
* `node` — 文の名前
* `i` — 文の番号
* `W` — スクリプトの周り
* `m` — 状態
* `e` — 式 -/
theorem eval_speaks (hw : Regular D w) (hN : NoReads (meaning D w node)) {W : World} {m : Memory} (hT : TablesRun D (m.tables.tables (W.before m.tables ((meaning D w node).on i))))
    {e : Expr} (hf : e.Meets (.uncalled m.funs)) {p : GoogleSql.Core.Expr × List Hoist} (h : e.conv D [] {} [] = .ok p) : ¬ told (W.Eval ((meaning D w node).on i) m e) none := fun hn =>
  let ⟨r, h1⟩ := Expr.run (node := node) hw (x := .mk _ []) (W := []) ⟨hT, trivial⟩ (O := {}) (o := .empty) ⟨[], Sees.empty _ _⟩ e h .empty nofun
  hn ⟨r, (h1.wider (Meaning.Wider.moment _ i).1 (.mk (fun _ => .mk (m.tables.tables (W.before m.tables ((meaning D w node).on i))) []) (fun _ _ h => h) nofun nofun)).still (speaks_follows hN) _ (.plain fun _ _ _ h => h) hf⟩
end

/-- 題名: テーブルについての文 1 つに、始まりうるどの時刻にも、結果かエラーがあるなら、その文は、意味の無い所に行き着かない -/
theorem table_speaks {W : World} {c : Command} {m : Memory} {n : Nat}
    (h : ∀ m' M, W.Ages m m' → W.At m' M → ∃ x, Step.Ev (m'.meaning M) W.there (W.before m'.tables M) m'.tables c x) : ¬ (Code.tables [c]).Run W n m .unknown := fun hr => by
  have hr : W.During m (fun m M => answered (W.Steps M m [c] m.tables) fun r o => o = wrote m r) .unknown := by
    cases n <;> exact hr.elim (fun h => by cases h.2.2) (·.2)
  obtain ⟨m', M, h1, h2, ⟨r, -, h3⟩ | ⟨⟨x, h3, h4⟩, -⟩⟩ := hr
  · cases r <;> cases h3
  · cases x with
    | none => exact h3 (h m' M h1 h2)
    | some x => cases x <;> cases h4

/-- **CREATE OR REPLACE TABLE of an accepted query**, the statement that makes a table anew.

題名: 変換が受け付ける問い合わせからテーブルを作り直す文は、読むテーブルがどの時刻にも読めるなら、ジョブに見える関数の定義を呼ばないなら、ジョブの中でも、意味の無い所に行き着かない

変数:
* `D` — 宣言
* `W` — スクリプトの周り
* `m` — 文の前の状態
* `T` — 作るテーブル
* `temp` — 一時テーブルかどうか
* `q` — 問い合わせ -/
theorem create_speaks {D : Decls} {W : World} {m : Memory} {T : String} {temp : Bool} {q : Stmt} (hf : q.scan.Meets (.uncalled m.funs)) {cols : List (String × SqlType)} {p : GoogleSql.Core.Rel} (h : q.conv D = .ok (cols, p))
    (world : ∀ m' M, W.Ages m m' → W.At m' M → ∃ w node i, M = (meaning D w node).on i ∧ Regular D w ∧ NoReads (meaning D w node) ∧ TablesRun D (m'.tables.tables (W.before m'.tables M))) (n : Nat) :
    ¬ (Code.tables [.create T .replace temp q]).Run W n m .unknown := by
  refine table_speaks fun m' M h1 h2 => ?_
  obtain ⟨w, node, i, rfl, hw, hN, hT⟩ := world m' M h1 h2
  have e : m'.funs = m.funs := by obtain ⟨_, _, _, _, _, rfl⟩ := h1; rfl
  obtain ⟨r, hr⟩ := Classical.not_not.1 (query_speaks (W := W) hw hN hT (e ▸ hf) h)
  cases e : r >>= stored q.types with
  | ok rows => exact ⟨_, .run (.inl rfl) (.create ⟨r, hr, e.symm⟩)⟩
  | error x => exact ⟨_, .fail (.inl rfl) (.createErr ⟨r, hr, e.symm⟩)⟩

end Flowtract.Whole
