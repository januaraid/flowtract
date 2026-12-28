import Flowtract.GoogleSql.Tree.Script.LivesAt
import Flowtract.Whole.Bare
import Flowtract.Whole.Chain

/-!
# Flowtract.Whole.Astray — what is neither a success nor a failure of a job

`Astray` (`Whole.Chain`) has two cases: a statement that writes where a view or another kind of object stands, and a place without a meaning.

**A name that is taken** (`Clashes`). What stands there was not made by the job itself (`clash_found`). In the record of a run it stood there before the run, or another node of the run has left it (`found_stood`). So it is excluded for a name that no
other node of the project makes (REQ-51 for the names of the nodes) where the start has a table or nothing there: `clash_none`. That is what a printed premise says of the names it lists: `Adapter.plainObjectsPremise` for the names of Dataform, where the kind that is not
a view is meant, and the lines on the expected columns for a table that a run finds. For a table that only the text of the author names no premise says it; this stays open.

**A place without a meaning** (`Outcome.unknown`). An expression or a query that the conversion accepts has an outcome wherever its tables can be read (`query_speaks`, `eval_speaks`), and a statement whose steps all have one has no unknown end (`table_speaks`, `create_speaks`).
This is shown for a job that has made no variable and no function. Not shown: the same behind a DECLARE or a CREATE FUNCTION, where a variable or a function of the script is read; a text that is computed and has no reading (`World.read`); a CALL of a procedure of which nothing is known; and
so that no `unknown` occurs in a whole script of the accepted forms.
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

section
variable {D : Decls} {w : GoogleSql.Core.World} {node : String} {i : Nat}

/-- What an accepted expression means has an outcome also where the moment of the statement is written down. -/
theorem speaks_wider (hN : NoReads (meaning D w node)) {m : Memory} (hv : m.vars = []) (hf : m.funs = []) : (meaning D w node).Wider (m.meaning ((meaning D w node).on i)) := by
  have hN' : NoReads ((meaning D w node).on i) := ⟨hN.scalar, hN.form, hN.apart, hN.inside⟩
  exact (Meaning.Wider.moment _ i).1.trans (bare_wider hN' hv hf).1

/-- 題名: 変換が受け付ける問い合わせには、読むテーブルがどれも読めるなら、変数も関数も作っていないジョブの中で、結果かエラーがある

変数:
* `D` — 宣言
* `w` — 環境と、外部の処理の答え
* `node` — 文の名前
* `i` — 文の番号
* `W` — スクリプトの周り
* `m` — 状態
* `q` — 問い合わせ -/
theorem query_speaks (hw : Regular D w) (hN : NoReads (meaning D w node)) {W : World} {m : Memory} (hv : m.vars = []) (hf : m.funs = []) (hT : TablesRun D (m.tables.tables (W.before m.tables ((meaning D w node).on i))))
    {q : Stmt} {cols : List (String × SqlType)} {p : GoogleSql.Core.Rel} (h : q.conv D = .ok (cols, p)) : ¬ told (W.Query ((meaning D w node).on i) m q) none := fun hn =>
  let ⟨r, h1, _⟩ := Stmt.run (node := node) hw hT h
  hn ⟨r, h1.wider (speaks_wider hN hv hf) fun _ _ h => h⟩

/-- 題名: 変換が受け付ける式には、読むテーブルがどれも読めるなら、変数も関数も作っていないジョブの中で、値かエラーがある

変数:
* `D` — 宣言
* `w` — 環境と、外部の処理の答え
* `node` — 文の名前
* `i` — 文の番号
* `W` — スクリプトの周り
* `m` — 状態
* `e` — 式 -/
theorem eval_speaks (hw : Regular D w) (hN : NoReads (meaning D w node)) {W : World} {m : Memory} (hv : m.vars = []) (hf : m.funs = []) (hT : TablesRun D (m.tables.tables (W.before m.tables ((meaning D w node).on i))))
    {e : Expr} {p : GoogleSql.Core.Expr × List Hoist} (h : e.conv D [] {} [] = .ok p) : ¬ told (W.Eval ((meaning D w node).on i) m e) none := fun hn =>
  let ⟨r, h1⟩ := Expr.run (node := node) hw (x := .mk _ []) (W := []) ⟨hT, trivial⟩ (O := {}) (o := .empty) ⟨[], Sees.empty _ _⟩ e h .empty nofun
  hn ⟨r, h1.wider (speaks_wider hN hv hf) (.mk (fun _ => .mk (m.tables.tables (W.before m.tables ((meaning D w node).on i))) []) (fun _ _ h => h) nofun nofun)⟩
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

題名: 変換が受け付ける問い合わせからテーブルを作り直す文は、読むテーブルがどの時刻にも読めるなら、変数も関数も作っていないジョブの中で、意味の無い所に行き着かない

変数:
* `D` — 宣言
* `W` — スクリプトの周り
* `m` — 文の前の状態
* `T` — 作るテーブル
* `temp` — 一時テーブルかどうか
* `q` — 問い合わせ -/
theorem create_speaks {D : Decls} {W : World} {m : Memory} (hv : m.vars = []) (hf : m.funs = []) {T : String} {temp : Bool} {q : Stmt} {cols : List (String × SqlType)} {p : GoogleSql.Core.Rel} (h : q.conv D = .ok (cols, p))
    (world : ∀ m' M, W.Ages m m' → W.At m' M → ∃ w node i, M = (meaning D w node).on i ∧ Regular D w ∧ NoReads (meaning D w node) ∧ TablesRun D (m'.tables.tables (W.before m'.tables M))) (n : Nat) :
    ¬ (Code.tables [.create T .replace temp q]).Run W n m .unknown := by
  refine table_speaks fun m' M h1 h2 => ?_
  obtain ⟨w, node, i, rfl, hw, hN, hT⟩ := world m' M h1 h2
  have e : m'.vars = m.vars ∧ m'.funs = m.funs := by obtain ⟨_, _, _, _, _, rfl⟩ := h1; exact ⟨rfl, rfl⟩
  obtain ⟨r, hr⟩ := Classical.not_not.1 (query_speaks (W := W) hw hN (e.1.trans hv) (e.2.trans hf) hT h)
  cases e : r >>= stored q.types with
  | ok rows => exact ⟨_, .run (.inl rfl) (.create ⟨r, hr, e.symm⟩)⟩
  | error x => exact ⟨_, .fail (.inl rfl) (.createErr ⟨r, hr, e.symm⟩)⟩

end Flowtract.Whole
