import Flowtract.GoogleSql.Tree.Script.ReferenceWorked
import Flowtract.GoogleSql.Tree.Script.ReferenceLimits
import Flowtract.GoogleSql.Tree.Script.ReferenceFit
import Flowtract.GoogleSql.Tree.Script.KeysAsked
import Flowtract.GoogleSql.Tree.Script.ReferenceAltered
import Flowtract.GoogleSql.Tree.Script.Said.Transaction
import Flowtract.GoogleSql.Tree.Script.Said.Fields
import Flowtract.GoogleSql.Tree.Script.Said.Loops

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceWorkedForms — the premises of the forms can hold

The theorems of `Said/` on transactions, CASE and handlers, SET of several variables, passed-over statements and checks, and loops have premises on what was read and on the world. For each of them there is here one written script
and one list of read statements for which every premise is proved, in a world with one table and with the meaning of the functions that the conversion gives (`clock`), at any time and for any world of the core.

The trees are written here in the shape the reader accepts; that the analyzer gives them for the texts beside them is not claimed. One instance per form shows that the premises are not empty, and says nothing about other scripts, above
all not that every delivered translation meets them.

Every example begins where a script begins (`Scene.first`: nothing is written, no variable is there) and declares its variables first (`declares`), as the theorems on a whole script ask (`Like.start`, `nodes_permit`). A name that ends in
`_part` is of the script behind the declarations.
-/

namespace Flowtract.GoogleSql.Tree.Reference.WorkedForms

open Core (Value Err Each)
open Control (Flow)
open Worked (int col empty)

/-! ## The world -/

/-- 意味: 契約も外部の処理も無い宣言。 -/
def decls : Decls := { tables := fun _ => none }
/-- 意味: 時刻ごとの、関数の意味。変換が与えるもの。 -/
def clock (w : Nat → Core.World) (k : Nat) : Meaning := meaning decls (w k) "mart.t"
/-- 意味: `mart.places` の行。`id` のほかの列は、値の意味を持たない。 -/
def places' (l : List Int) : List Tree.Stored := l.map fun n i => if i = 0 then some (some (Core.Datum.int n)) else none
/-- 意味: 前からあるテーブル。`mart.t` に、値 1 の行が 1 つある。`mart.places` に、`id` が 1 の行と 2 の行があり、その列 `place` は GEOGRAPHY で、値の意味を持たない。`w` は無く、読むと失敗する。 -/
def before (_ : Meaning) : Tables := fun n r => (n = "mart.t" ∧ r = .ok ([[some (Core.Datum.int 1)]].map store)) ∨ (n = "mart.places" ∧ r = .ok (places' [1, 2])) ∨ (n = "w" ∧ r = .error .argument)
/-- 意味: `mart.t` と `mart.places` だけがあり、行も列も変えない文がどれも成功する周り。 -/
def world (w : Nat → Core.World) : World where
  there n := some (n == "mart.t" || n == "mart.places")
  before _ := before
  meaning k _ _ := clock w k
  isZone _ := False
  read _ _ := .refused
  outside _ _ _ _ := False
  refuses _ _ := False
  gone _ _ _ := False
/-- 意味: `mart.t`。列は INT64 の `k` 1 つ。 -/
def table : Target := ⟨"mart.t", [⟨1, "mart.t", "k", int⟩], []⟩
/-- 意味: `mart.t` に書いた行が、その列に合うこと。 -/
def fits : AtPlace := Laid [(table, false)]
/-- 意味: 変数と控えの名前。 -/
def held (n : String) : Bool := ["x", "y", "b", "r", "$case", "flowtract_saved_0"].contains n
/-- 意味: 時刻ごとに選べる意味。 -/
def can (w : Nat → Core.World) (_ : List Nat × Reading Nat) (k : Nat) (M : Meaning) : Prop := M = clock w k
/-- 意味: 変数 `V` の見える場所で読んだ文 `o` と条件 `e`。 -/
def at_ (w : Nat → Core.World) (V : List (String × Ty)) (o : Original) (e : Expr := .lit boolTy .null false 0) : List Nat × Reading Nat := ([], ⟨0, true, clock w 0, typesOf V, o, e⟩)
/-- 意味: 文の無い場所。条件と、読まない場所に使う。 -/
def nothing : Original := .other (.assert ⟨[], .singleRow ⟨[], false, []⟩, false⟩)
/-- 意味: 整数の定数。 -/
def lit (n : Int) : Expr := .lit int (.int n) false 0
/-- 意味: BOOL の定数。 -/
def truth (b : Bool) : Expr := .lit boolTy (.bool b) false 0
/-- 意味: 変数を読む式。 -/
def var (n : String) (t : Ty) : Expr := .call ⟨variablePrefix ++ n, ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩ t []
/-- 意味: `SET n = e`。 -/
def put (n : String) (t : Ty) (e : Expr) : Original := .set ⟨[n], [⟨2, "", n, t⟩], [.col ⟨1, "$query", n, t⟩ false], .project ⟨[⟨1, "$query", n, t⟩], false, []⟩ [(⟨1, "$query", n, t⟩, e)] (.singleRow ⟨[], false, []⟩)⟩

variable {w : Nat → Core.World}

theorem no_externs {Q : Extern → Prop} : ∀ e ∈ decls.externs, Q e := fun _ h => absurd h List.not_mem_nil
theorem limiting (k : Nat) : (clock w k).Limiting := limiting_meaning (D := decls) no_externs
theorem generates (k : Nat) : Generates (clock w k) := generates_meaning (D := decls) no_externs
theorem totals (k : Nat) : Totals (clock w k) := totals_meaning (D := decls) no_externs rfl rfl

theorem flat_nil : Flat [] := fun f d h => by unfold definition at h; split at h <;> cases h

/-- 意味: 変数 `V` だけが見え、テーブルについて `J` が成り立つこと。 -/
def scene (V : List (String × Ty)) (J : AtPlace := .any) : Scene := { vars := (keeping V).vars, holds := J }
/-- What the statements of these transactions write is among the tables that are put back. -/
theorem quiet {X : String → Bool} {p : Code} (h : p.plainB X = true) : p.Writes (world w) [] (X · = true) := (Code.plainB_ok h).writes nofun nofun
/-- 意味: 元に戻すテーブルの名前であるかを、計算で確かめるもの。 -/
def backs (ss : List Tree.Saved) (n : String) : Bool := (ss.map (·.target.name)).contains n
theorem backs_mem {ss : List Tree.Saved} (n : String) (h : backs ss n = true) : n ∈ ss.map (·.target.name) ∨ (world w).Lasting := .inl (List.contains_iff_mem.1 h)
theorem some_can (a : List Nat × Reading Nat) (k : Nat) : ∃ M, can w a k M := ⟨_, rfl⟩
theorem any_still : (world w).Still (fun _ => True) (fun _ => True) before := fun _ _ _ _ _ _ _ => Iff.rfl
theorem no_held (M : Meaning) (n : String) (r : Except Err (List Tree.Stored)) (h : held n = true) : ¬ before M n r := by
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact absurd h (by decide +kernel)

/-- 意味: 例で使う、対応。読む名前には条件が無い。 -/
abbrev Fits (w : Nat → Core.World) : Scene → Code → Flow (List Nat × Reading Nat) → Scene → Prop := Matched (world w) before held (fun _ => True) (fun _ => True) (can w) (places Nat)

theorem at_ok {Γ : Scene} {V : List (String × Ty)} {o : Original} {e : Expr} (hV : Γ.vars = (keeping V).vars) (hd : Γ.funs = []) (hn : ∀ x ∈ V, V.lookup x.1 = some x.2) : At (world w) Γ (can w) (at_ w V o e) :=
  ⟨rfl, .flat (fun x hx => by rw [hV] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hn y hy) hd.symm (hd ▸ flat_nil), fun _ _ _ => rfl⟩

theorem lit_assigns {t : Ty} {l : Lit} (h : t = int ∨ t = boolTy) : Assigns t .keep (.lit t l false 0) (.lit t l false 0) := by
  have hs : (Expr.lit t l false 0).coercion t = .same := by rcases h with rfl | rfl <;> cases l <;> rfl
  rcases h with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, .inl hs, taken_keep hs⟩

/-- 題名: 見える変数に定数を入れる `SET` は、それを読んだ文に対応する -/
theorem put_fits {Γ : Scene} {V : List (String × Ty)} {n : String} {t : Ty} {l : Lit} (hV : Γ.vars = (keeping V).vars) (hd : Γ.funs = []) (hn : ∀ x ∈ V, V.lookup x.1 = some x.2) (h : t = int ∨ t = boolTy) (hm : (n, t) ∈ V)
    (hP : held n = true) : Fits w Γ (.set n (.lit t l false 0)) (.stmt (at_ w V (put n t (.lit t l false 0))) .done) Γ := by
  have ha := at_ok (w := w) (o := put n t (.lit t l false 0)) (e := .lit boolTy .null false 0) hV hd hn
  have hq : t.sql?.isSome = true := (lit_assigns (l := l) h).type
  obtain ⟨⟨h1, h2, b, e', h3, h4, h5, h6, h7⟩, h8, h9, h10⟩ := gives_one (S := before) (rd := fun _ => True) (wr := fun _ => True) ha (fun k M hM => by cases hM; exact limiting k) (u := t) (l := .keep) (n := n)
    ⟨_, lit_assigns h, .same rfl hq⟩ fun _ => ⟨trivial, nofun, fun b hb => by cases hb; exact ⟨⟨trivial, trivial⟩, trivial⟩⟩
  exact .set h8 h1 h2 h3 h4 h5 h6 h7 (by rw [hV]; exact List.mem_map_of_mem (f := fun y : String × Ty => (y.1, y.2, Core.Conv.keep)) hm) hP h9 h10

/-! ## The beginning of a script -/

/-- 意味: 変数 `V` を、後ろのものから順に宣言する文。どれも `DEFAULT NULL`。 -/
def declares : List (String × Ty) → Code
  | [] => .skip
  | (n, t) :: V => .seq (declares V) (.declare [n] (some t) .keep (some (.lit t .null false 0)))
/-- 意味: その、読んだもの。 -/
def opens (w : Nat → Core.World) : List (String × Ty) → Flow (List Nat × Reading Nat)
  | [] => .done
  | (n, t) :: V => (opens w V).append (.stmt (at_ w V (put n t (.lit t .null false 0))) .done)
/-- 意味: 整数か BOOL の、名前の違う変数の並び。 -/
def Plain : List (String × Ty) → Prop
  | [] => True
  | (n, t) :: V => (t = int ∨ t = boolTy) ∧ held n = true ∧ n ∉ (keeping V).vars.map (·.1) ∧ (∀ x ∈ V, V.lookup x.1 = some x.2) ∧ Plain V

theorem declares_fit : ∀ {V : List (String × Ty)}, Plain V → Fits w (.first []) (declares V) (opens w V) (scene V (.since []))
  | [], _ => .skip
  | (n, t) :: V, ⟨h1, h2, h3, h4, h5⟩ => by
    obtain ⟨g1, g2, g3, g4⟩ := gives_one (S := before) (rd := fun _ => True) (wr := fun _ => True) (Γ := scene V (.since [])) (at_ok (w := w) (o := put n t (.lit t .null false 0)) (e := .lit boolTy .null false 0) rfl rfl h4)
      (fun k M hM => by cases hM; exact limiting k) (u := t) (l := .keep) (n := n) ⟨_, lit_assigns h1, .same rfl (lit_assigns (l := .null) h1).type⟩ fun _ => ⟨trivial, nofun, fun b hb => by cases hb; exact ⟨⟨trivial, trivial⟩, trivial⟩⟩
    exact .seq (declares_fit h5) (.declare (as := [at_ w V (put n t (.lit t .null false 0))]) (fun e he => by cases he; exact g2) ⟨g1, trivial⟩ rfl (by simp) (fun m hm => by cases List.mem_singleton.1 hm; exact h3)
      (fun m hm => by cases List.mem_singleton.1 hm; exact h2) g3 g4)

/-- 題名: 変数の宣言の後のスクリプトが対応するなら、始まりからの全体も対応する。始まりでは何も書いていないので、書いたテーブルについての条件は、書いていないときに成り立てばよい -/
theorem from_first {V : List (String × Ty)} {J : AtPlace} {p : Code} {f : Flow (List Nat × Reading Nat)} {Γ' : Scene} (hV : Plain V) (hJ : ∀ n, J n none) (h : Fits w (scene V J) p f Γ') :
    Fits w (.first []) (.seq (declares V) p) ((opens w V).append f) Γ' :=
  .seq (declares_fit hV) (.weaker (fun n x hx => (show x = none from hx) ▸ hJ n) h)

/-! ## 1. Transactions

```sql
BEGIN TRANSACTION;
TRUNCATE TABLE mart.t;
ROLLBACK TRANSACTION;

BEGIN TRANSACTION;
TRUNCATE TABLE mart.t;
SET x = 1;
COMMIT TRANSACTION;
``` -/

/-- 意味: `TRUNCATE TABLE mart.t`。 -/
def clear : Command := .dml table .truncate
/-- 意味: `mart.t` の行の控え。 -/
def kept : Tree.Saved := ⟨table, false, "flowtract_saved_0"⟩
/-- 意味: INT64 の変数 `x` だけが見えること。 -/
def xs : List (String × Ty) := [("x", int)]

theorem xs_plain : Plain xs := ⟨.inl rfl, by decide, by decide, by decide, trivial⟩
theorem fits_none (n : String) : fits n none := fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨nofun, nofun⟩

theorem stood : Stood (world w) before table := .inr ⟨[[some (.int 1)]], fun r hr => by cases List.mem_singleton.1 hr; exact ⟨rfl, by decide +kernel⟩, rfl, fun _ r => ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h.2 | exact absurd h (by decide), fun h => .inl ⟨rfl, h⟩⟩⟩

/-- 題名: 1 つの文は、それを読んだ文に対応する -/
theorem one_fits {Γ : Scene} {V : List (String × Ty)} {c : Command} (hV : Γ.vars = (keeping V).vars) (hd : Γ.funs = []) (hn : ∀ x ∈ V, V.lookup x.1 = some x.2) (hb : Γ.saved = none ∨ c.barred = some false)
    (hP : ∀ n ∈ c.writes ++ c.dropped, held n = false) (hm : c.Meets (.within fun _ => True)) (hh : c.Leaves Γ.holds.written) : Fits w Γ (.tables [c]) (.stmt (at_ w V (.other c)) .done) Γ :=
  inside_matched (a := at_ w V (.other c)) rfl (at_ok hV hd hn).sees hb hP (fun _ => ⟨trivial, fun d hc => by cases hc; exact ⟨hm, fun _ _ => trivial⟩, nofun⟩) rfl (fun _ _ _ => rfl) hh

theorem clear_fits {Γ : Scene} (hV : Γ.vars = (keeping xs).vars) (hd : Γ.funs = []) (hJ : Γ.holds = fits) : Fits w Γ (.tables [clear]) (.stmt (at_ w xs (.other clear)) .done) Γ :=
  one_fits hV hd (by decide) (.inr rfl) (by decide) ⟨trivial, trivial⟩ (hJ ▸ command_laid (t := table) ⟨rfl, rfl, rfl, trivial⟩ fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨rfl, rfl⟩)

theorem inside_fits (v : Saved) : Fits w { scene xs fits with saved := some v } (.seq (.tables [clear]) (.set "x" (lit 1))) ((Flow.stmt (at_ w xs (.other clear)) .done).append (.stmt (at_ w xs (put "x" int (lit 1))) .done))
    { scene xs fits with saved := some v } :=
  .seq (clear_fits rfl rfl rfl) (put_fits rfl rfl (by decide) (.inl rfl) (by decide) (by decide))

theorem rollback_part : ∃ f, Fits w (scene xs fits) (.seq .start (.seq (.tables [clear]) .rollback)) f (scene xs fits) :=
  ⟨_, rolled_matched some_can any_still no_held (V := (keeping xs).vars) (ss := [kept]) (as := [at_ w xs (.other kept.save)]) (bs := [at_ w xs (.other kept.back)]) (f := .stmt (at_ w xs (.other clear)) .done)
    (restoredB_ok (by simp only [restoredB, changesB, eachB, at_, Flow.map, List.map]; decide +kernel)) rfl rfl
    (fun s hs K h => by cases List.mem_singleton.1 hs; exact (h _ List.mem_cons_self rfl).2 K rfl) (fun s hs _ => by cases List.mem_singleton.1 hs; exact stood) backs_mem (quiet (by decide +kernel)) fun _ => clear_fits rfl rfl rfl⟩

/-- 題名: `ROLLBACK` で終わるトランザクションから始まる例は、`rolled_matched` の前提をすべて満たす -/
theorem rollback_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq .start (.seq (.tables [clear]) .rollback))) f (scene xs fits) := let ⟨_, h⟩ := rollback_part (w := w); ⟨_, from_first xs_plain fits_none h⟩

/-- 題名: `COMMIT` で終わるトランザクションから始まる例は、`committed_matched` の前提をすべて満たす -/
theorem commit_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq .start (.seq (.seq (.tables [clear]) (.set "x" (lit 1))) .commit))) f (scene xs fits) := ⟨_, from_first xs_plain fits_none (committed_matched rfl inside_fits)⟩

/-! ### With a condition on what is read and written

The examples above allow every name to be read and every content to be written. Here only `mart.t` may be read, and nothing else may be written; that the rows fit its column is the condition at the place (`Scene.holds`); `mart.t` is there before the script, and the
contents before it are as they were whatever the script writes (`World.Still`).

```sql
BEGIN TRANSACTION;
TRUNCATE TABLE mart.t;
INSERT INTO mart.t (k) VALUES (2);
ROLLBACK TRANSACTION;
``` -/

/-- 意味: `INSERT INTO mart.t (k) VALUES (2)`。 -/
def more : Command := .dml table (.insert [(.singleRow ⟨[], false, []⟩, [lit 2])])
/-- 意味: 読んでよく、書いてよい名前。`mart.t` だけ。 -/
def only (n : String) : Prop := n = "mart.t"
theorem only_still : (world w).Still only only before := fun _ _ _ _ _ _ _ => Iff.rfl

theorem more_writes : more.Writes table := ⟨rfl, rfl, rfl, fun s hs => by cases List.mem_singleton.1 hs; rfl⟩

theorem bounded_step {c : Command} (v : Saved) (h : c.Writes table) (hb : c.barred = some false) (hP : ∀ n ∈ c.writes ++ c.dropped, held n = false) (hm : c.Meets (.within only)) :
    Matched (world w) before held only only (can w) (places Nat) { Scene.first [] with saved := some v, holds := fits } (.tables [c]) (.stmt (at_ w [] (.other c)) .done) { Scene.first [] with saved := some v, holds := fits } :=
  inside_matched (a := at_ w [] (.other c)) rfl (at_ok (V := []) rfl rfl nofun).sees (.inr hb) hP
    (fun _ => ⟨trivial, fun d hc => by cases hc; exact ⟨hm, fun n hn => by rw [(writes_name h).1, (writes_name h).2.1] at hn; exact List.mem_singleton.1 hn⟩, nofun⟩) rfl (fun _ _ _ => rfl)
    (command_laid h fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨rfl, rfl⟩)

/-- 題名: 読んでよいものも書いてよいものも `mart.t` に限っても、始まりから、取り消すトランザクションの例は対応する -/
theorem bounded_fits : ∃ f, Matched (world w) before held only only (can w) (places Nat) (.first []) (.seq .start (.seq (.seq (.tables [clear]) (.tables [more])) .rollback)) f (.first []) :=
  ⟨_, rolled_matched some_can only_still no_held (V := []) (ss := [kept]) (as := [at_ w [] (.other kept.save)]) (bs := [at_ w [] (.other kept.back)]) (f := (Flow.stmt (at_ w [] (.other clear)) .done).append (.stmt (at_ w [] (.other more)) .done))
    (restoredB_ok (by simp only [restoredB, changesB, eachB, at_, Flow.map, Flow.append, List.map]; decide +kernel)) rfl rfl nofun (fun s hs _ => by cases List.mem_singleton.1 hs; exact stood) backs_mem (quiet (by decide +kernel)) fun v =>
      .weaker (fun n x hx => (show x = none from hx) ▸ fits_none n) (.seq (bounded_step v ⟨rfl, rfl, rfl, trivial⟩ rfl (by decide) ⟨rfl, trivial⟩)
        (bounded_step v more_writes rfl (by decide) (by simp [more, table, lit, Command.Meets, Dml.Meets, Expr.Meets, Target.scan, Scan.Meets, Asks.within, only])))⟩

/-! ### A table made again with other columns before the transaction

```sql
CREATE TEMP TABLE w AS SELECT 1 AS a;
CREATE OR REPLACE TEMP TABLE w AS SELECT 1 AS a, 2 AS b;
BEGIN TRANSACTION;
DELETE FROM w WHERE TRUE;
ROLLBACK TRANSACTION;
``` -/

/-- 意味: 1 行の問い合わせ `SELECT 1 AS a` と `SELECT 1 AS a, 2 AS b`。 -/
def oneA : Stmt := ⟨[("a", ⟨1, "$query", "a", int⟩)], .project ⟨[⟨1, "$query", "a", int⟩], false, []⟩ [(⟨1, "$query", "a", int⟩, lit 1)] (.singleRow ⟨[], false, []⟩), false⟩
def oneAB : Stmt := ⟨[("a", ⟨1, "$query", "a", int⟩), ("b", ⟨2, "$query", "b", int⟩)],
  .project ⟨[⟨1, "$query", "a", int⟩, ⟨2, "$query", "b", int⟩], false, []⟩ [(⟨1, "$query", "a", int⟩, lit 1), (⟨2, "$query", "b", int⟩, lit 2)] (.singleRow ⟨[], false, []⟩), false⟩
/-- 意味: 列が 1 つの `w` と、列が 2 つの `w`。 -/
def w1 : Target := ⟨"w", [⟨1, "w", "a", int⟩], []⟩
def w2 : Target := ⟨"w", [⟨1, "w", "a", int⟩, ⟨2, "w", "b", int⟩], []⟩
/-- 意味: `w` を作る 2 つの文と、`DELETE FROM w WHERE TRUE`。 -/
def make1 : Command := .create "w" .new true oneA
def make2 : Command := .create "w" .replace true oneAB
def wipe : Command := .dml w2 (.delete (truth true))
/-- 意味: `w` の行の控え。 -/
def kept2 : Tree.Saved := ⟨w2, true, "flowtract_saved_0"⟩

theorem none_laid {I : AtPlace} {k : String} : ∀ n x, n ≠ k → I n x → Laid [] n x := fun _ _ _ _ _ h => absurd h List.not_mem_nil
theorem none_leaves {k : String} (c : Command) : c.Leaves ((Laid []).except k).written := leaves_any (fun _ _ _ _ h => absurd h List.not_mem_nil) c

/-- 題名: 列の違う `w` を 2 度作ってから、`w` の行を消すトランザクションを取り消す例は、`Matched.made` と `rolled_matched` の前提をすべて満たす。`w` の行が合う列は、`BEGIN` での 2 つの列である -/
theorem remade_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq (.tables [make1]) (.seq (.tables [make2]) (.seq .start (.seq (.tables [wipe]) .rollback))))) f (scene xs (Laid [(w2, true)])) :=
  ⟨_, from_first xs_plain (J := .any) (fun _ => trivial) <| .seq (Γ1 := scene xs (Laid [(w1, true)]))
      (Matched.made (Γ' := scene xs ((Laid []).except "w")) (t := w1) (ts := []) ⟨rfl, nofun, rfl, rfl⟩ none_laid (one_fits (Γ := scene xs ((Laid []).except "w")) (V := xs) (c := make1) rfl rfl (by decide) (.inl rfl) (by decide) (by simp [make1, oneA, lit, Command.Meets, Scan.Meets, Computed.Meets, Expr.Meets]) (none_leaves _)))
    (.seq (Γ1 := scene xs (Laid [(w2, true)]))
      (Matched.made (Γ' := scene xs ((Laid []).except "w")) (t := w2) (ts := []) ⟨rfl, nofun, rfl, rfl⟩ none_laid (one_fits (Γ := scene xs ((Laid []).except "w")) (V := xs) (c := make2) rfl rfl (by decide) (.inl rfl) (by decide) (by simp [make2, oneAB, lit, Command.Meets, Scan.Meets, Computed.Meets, Expr.Meets]) (none_leaves _)))
      (rolled_matched some_can any_still no_held (V := (keeping xs).vars) (J := Laid [(w2, true)]) (ss := [kept2]) (as := [at_ w xs (.other kept2.save)]) (bs := [at_ w xs (.other kept2.back)]) (f := .stmt (at_ w xs (.other wipe)) .done)
        (restoredB_ok (by simp only [restoredB, changesB, eachB, at_, Flow.map, List.map]; decide +kernel)) rfl rfl
        (fun s hs K h => by cases List.mem_singleton.1 hs; exact (h _ List.mem_cons_self rfl).2 K rfl) (fun s hs h => by cases List.mem_singleton.1 hs; exact absurd rfl ((h _ List.mem_cons_self rfl).1 rfl))
        backs_mem (quiet (by decide +kernel)) fun v => one_fits rfl rfl (by decide) (.inr rfl) (by decide) (by simp [wipe, w2, truth, Command.Meets, Dml.Meets, Expr.Meets, Asks.within, Target.scan, Scan.Meets])
          (command_laid (t := w2) ⟨rfl, rfl, rfl, trivial⟩ fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨rfl, rfl⟩)))⟩

/-! ### A column added before the transaction

```sql
ALTER TABLE mart.t ADD COLUMN c INT64;
BEGIN TRANSACTION;
UPDATE mart.t SET c = 1 WHERE TRUE;
ROLLBACK TRANSACTION;
``` -/

/-- 意味: 見えるテーブル `mart.t`。 -/
def seenT : ScopeTable := { name := "mart.t", cols := [("k", int)] }
/-- 意味: 読んだ `ADD COLUMN c INT64`。 -/
def addC : RawAction := .add none ("c", int, none, none, ⟨2, "mart.t", "c", int⟩, none)
/-- 意味: 列を加えた後の `mart.t`。 -/
def table2 : Target := ⟨"mart.t", [⟨1, "mart.t", "k", int⟩, ⟨2, "mart.t", "c", int⟩], []⟩
/-- 意味: `UPDATE mart.t SET c = 1 WHERE TRUE`。 -/
def raise1 : Command := .dml table2 (.update (truth true) [none, some (lit 1)])
/-- 意味: 列が 2 つの `mart.t` の行の控え。 -/
def kept3 : Tree.Saved := ⟨table2, false, "flowtract_saved_0"⟩
/-- 意味: 文の後の、読んだ列。 -/
def grown : List AlteredColumn := match [addC].foldlM (alterStep seenT.even) (seenT.altered, []) with
  | .ok y => y.1
  | .error _ => []

theorem grown_read : [addC].foldlM (alterStep seenT.even) (seenT.altered, []) = .ok (grown, []) := by
  have h : (match [addC].foldlM (alterStep seenT.even) (seenT.altered, []) with | .ok y => y.2.isEmpty | .error _ => false) = true := by decide +kernel
  unfold grown
  split at h
  · rename_i y e; rw [e, ← List.isEmpty_iff.1 h]
  · cases h

/-- 意味: `ALTER TABLE mart.t ADD COLUMN c INT64`。 -/
def grow : Code := .alter "mart.t" seenT.before (writtenActions seenT.even [addC])

/-- 題名: 前に何を書いていても、`mart.t` に列を加える文は、`Matched.altered` の前提をすべて満たし、その後では、書いた行が加えた後の列に合う -/
theorem grow_part {J : AtPlace} : ∃ f, Fits w (scene xs J) grow f (scene xs (Laid [(table2, true)])) := by
  have hr : seenT.replaced false grown = [.create "mart.t" .replace false (seenT.remake grown)] := by
    rw [ScopeTable.replaced, show seenT.sameAs grown = false by decide +kernel]; rfl
  have hc := altered_read (S := before) (E := (world w).there) (t := seenT) (actions := [addC]) false (by decide +kernel) (by decide +kernel) (by decide +kernel) grown_read (by decide +kernel) (by decide +kernel)
  rw [hr] at hc
  refine ⟨_, Matched.altered (Γ := scene xs J) (Γ' := scene xs ((Laid []).except "mart.t")) (t := table2) (ts := []) (fun cs h => ?_) none_laid
      (Matched.alter (Γ := scene xs ((Laid []).except "mart.t")) (as := [at_ w xs (.other (.create "mart.t" .replace false (seenT.remake grown)))]) (P := held) trivial trivial (fun c h => ?_) rfl (fun _ h => h) (timely_all fun j k h a ha => ?_) hc (fun _ _ _ _ h => ?_) ⟨⟨?_, rfl, by decide⟩, trivial⟩)⟩
  · obtain ⟨ds, h1, h2⟩ := alters_read (by decide +kernel) (by decide +kernel) grown_read (by decide +kernel) h
    cases h1
    have hl : cs.length = 2 := (Core.Each.length h2).symm.trans (by decide +kernel)
    refine ⟨fun h3 => ?_, hl, ?_⟩
    · have := congrArg List.length h3
      simp [hl, starting, ScopeTable.before, seenT] at this
    · rw [← new_types h2]; decide +kernel
  · cases List.mem_singleton.1 h; exact ⟨fun _ _ => trivial, none_leaves _⟩
  · cases List.mem_singleton.1 ha; rfl
  · exact absurd h (by decide +kernel)
  · exact (at_ok (w := w) (o := .other clear) (e := truth true) (Γ := scene xs ((Laid []).except "mart.t")) rfl rfl (by decide)).sees

theorem raise1_part {Γ : Scene} (hV : Γ.vars = (keeping xs).vars) (hd : Γ.funs = []) (hJ : Γ.holds = Laid [(table2, true)]) : Fits w Γ (.tables [raise1]) (.stmt (at_ w xs (.other raise1)) .done) Γ :=
  one_fits hV hd (by decide) (.inr rfl) (by decide) (by simp [raise1, table2, truth, lit, Command.Meets, Dml.Meets, Expr.Meets, Asks.within, Target.scan, Scan.Meets])
    (hJ ▸ command_laid (t := table2) ⟨rfl, rfl, rfl, rfl⟩ fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨rfl, rfl⟩)

/-- 題名: 前から在る `mart.t` に列を加えてから、その列を変えるトランザクションを取り消す例は、`Matched.altered` と `rolled_matched` の前提をすべて満たす。前からある行が、加えた後の列に合うことは、求めない -/
theorem grown_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq grow (.seq .start (.seq (.tables [raise1]) .rollback)))) f (scene xs (Laid [(table2, true)])) :=
  let ⟨_, h⟩ := grow_part (w := w) (J := .any)
  ⟨_, from_first xs_plain (fun _ => trivial) (.seq h
    (rolled_matched some_can any_still no_held (V := (keeping xs).vars) (J := Laid [(table2, true)]) (ss := [kept3]) (as := [at_ w xs (.other kept3.save)]) (bs := [at_ w xs (.other kept3.back)]) (f := .stmt (at_ w xs (.other raise1)) .done)
      (restoredB_ok (by simp only [restoredB, changesB, eachB, at_, Flow.map, List.map]; decide +kernel)) rfl rfl
      (fun s hs K h => by cases List.mem_singleton.1 hs; exact (h _ List.mem_cons_self rfl).2 K rfl) (fun s hs h => by cases List.mem_singleton.1 hs; exact absurd rfl ((h _ List.mem_cons_self rfl).1 rfl))
      backs_mem (quiet (by decide +kernel)) fun v => raise1_part rfl rfl rfl))⟩

/-! ### A script that begins with a transaction and changes the columns behind it

```sql
BEGIN TRANSACTION;
TRUNCATE TABLE mart.t;
ROLLBACK TRANSACTION;
ALTER TABLE mart.t ADD COLUMN c INT64;
UPDATE mart.t SET c = 1 WHERE TRUE;
```

and the same with `CREATE OR REPLACE TABLE mart.t AS SELECT 1 AS a, 2 AS b` for the last two. -/

/-- 題名: 取り消したトランザクションの後で `mart.t` に列を加え、その列を変える例は、始まりから対応する -/
theorem undone_grown_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq (.seq .start (.seq (.tables [clear]) .rollback)) (.seq grow (.tables [raise1])))) f (scene xs (Laid [(table2, true)])) :=
  let ⟨_, h1⟩ := rollback_part (w := w)
  let ⟨_, h2⟩ := grow_part (w := w) (J := fits)
  ⟨_, from_first xs_plain fits_none (.seq h1 (.seq h2 (raise1_part rfl rfl rfl)))⟩

/-- 意味: 列を 2 つに変えて作り直した `mart.t`。 -/
def table3 : Target := ⟨"mart.t", [⟨1, "mart.t", "a", int⟩, ⟨2, "mart.t", "b", int⟩], []⟩
/-- 意味: `CREATE OR REPLACE TABLE mart.t AS SELECT 1 AS a, 2 AS b`。 -/
def make3 : Command := .create "mart.t" .replace false oneAB

/-- 題名: 取り消したトランザクションの後で、`mart.t` を別の列で作り直す例は、始まりから対応する -/
theorem undone_remade_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq (.seq .start (.seq (.tables [clear]) .rollback)) (.tables [make3]))) f (scene xs (Laid [(table3, true)])) :=
  let ⟨_, h1⟩ := rollback_part (w := w)
  ⟨_, from_first xs_plain fits_none (.seq h1 (Matched.made (Γ' := scene xs ((Laid []).except "mart.t")) (t := table3) (ts := []) ⟨rfl, nofun, rfl, rfl⟩ none_laid
    (one_fits (Γ := scene xs ((Laid []).except "mart.t")) (V := xs) (c := make3) rfl rfl (by decide) (.inl rfl) (by decide) (by simp [make3, oneAB, lit, Command.Meets, Scan.Meets, Computed.Meets, Expr.Meets]) (none_leaves _))))⟩

/-! ## 2. CASE with a value, BEGIN … END, a handler that always fails

```sql
BEGIN
  CASE 1 WHEN 1 THEN SET x = 1; ELSE SET x = 2; END CASE;
EXCEPTION WHEN ERROR THEN RAISE;
END;
``` -/

/-- 意味: 値の変数も見えること。 -/
def cs : List (String × Ty) := ("$case", int) :: xs
/-- 意味: `CASE` の値と 1 が等しいこと。 -/
def same : Expr := .call ⟨"GoogleSQL:$equal", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩ boolTy [var "$case" int, lit 1]

theorem case_part : ∃ f, Fits w (scene xs) (.hold "$case" (lit 1) (.ifs same (.set "x" (lit 1)) (.set "x" (lit 2)))) f (scene xs) :=
  ⟨_, hold_matched (Γ := scene xs) (a := at_ w xs (put "$case" int (lit 1))) (e := lit 1) (N := []) (at_ok rfl rfl (by decide)) (fun k M hM => by cases hM; exact limiting k)
    (fun _ => ⟨trivial, nofun, fun b hb => by cases hb; exact ⟨⟨trivial, trivial⟩, trivial⟩⟩) ⟨⟨_, lit_assigns (.inl rfl), .same rfl (by decide +kernel)⟩, by decide, by decide⟩
    (choice_matched (rd := fun _ => True) (wr := fun _ => True) (c := at_ w cs nothing same) (a := at_ w cs nothing) (b := at_ w cs nothing) (at_ok (V := cs) rfl rfl (by decide))
      (fun _ => ⟨⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩, fun c hc => by cases hc; exact ⟨trivial, nofun⟩, nofun⟩)
      (put_fits (V := cs) rfl rfl (by decide) (.inl rfl) (by decide) (by decide)) (put_fits (V := cs) rfl rfl (by decide) (.inl rfl) (by decide) (by decide))) rfl⟩

/-- 題名: 分岐と、必ず失敗するハンドラーの例は、`hold_matched`、`choice_matched`、`guarded_matched` の前提をすべて満たす -/
theorem handler_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.guarded (.hold "$case" (lit 1) (.ifs same (.set "x" (lit 1)) (.set "x" (lit 2)))) (.raise none))) f (scene xs) :=
  let ⟨_, h⟩ := case_part (w := w)
  ⟨_, from_first xs_plain (fun _ => trivial) <| guarded_matched (g := .raise ([], Reading.off (clock w 0) 0) .done) (a := at_ w xs nothing) (N := []) h rfl .raise (shutB_ok rfl)⟩

/-! ## 3. SET of several variables

```sql
SET (x, y) = (1, 2);
SET (x, y) = (SELECT AS STRUCT 1, 2);
``` -/

/-- 意味: `x` と `y` が見えること。 -/
def xys : List (String × Ty) := [("x", int), ("y", int)]
theorem xys_plain : Plain xys := ⟨.inl rfl, by decide, by decide, by decide, .inl rfl, by decide, by decide, by decide, trivial⟩
/-- 意味: 2 つの整数の STRUCT。 -/
def pair : Ty := .struct [("a", int), ("b", int)]
/-- 意味: 問い合わせの、STRUCT の列。 -/
def whole : Col := ⟨5, "$query", "s", pair⟩
/-- 意味: `(1, 2)`。 -/
def both : Expr := .makeStruct pair [lit 1, lit 2]
/-- 意味: `(SELECT AS STRUCT 1, 2)`。 -/
def chosen : Expr := .subquery pair "SCALAR" [] none (.project ⟨[⟨3, "$q", "t", pair⟩], false, []⟩ [(⟨3, "$q", "t", pair⟩, both)] (.singleRow ⟨[], false, []⟩))
/-- 意味: `x` と `y` への代入が書く列。 -/
def targets : List Col := [⟨0, "", "x", int⟩, ⟨1, "", "y", int⟩]
/-- 意味: `(1, 2)` を、項目ごとに計算する代入。 -/
def apart : Assign := ⟨["x", "y"], targets, [.col ⟨6, "$query", "a", int⟩ false, .col ⟨7, "$query", "b", int⟩ false],
  layered (.singleRow ⟨[], false, []⟩) [(⟨6, "$query", "a", int⟩, lit 1), (⟨7, "$query", "b", int⟩, lit 2)]⟩
/-- 意味: その項目。 -/
def lays : List Lay := [⟨lit 1, ⟨6, "$query", "a", int⟩, lit 1, int⟩, ⟨lit 2, ⟨7, "$query", "b", int⟩, lit 2, int⟩]
/-- 意味: `(SELECT AS STRUCT 1, 2)` を計算してから、項目を取り出す代入。 -/
def picking : Assign := ⟨["x", "y"], targets, [.col ⟨6, "$query", "a", int⟩ false, .col ⟨7, "$query", "b", int⟩ false],
  .project ⟨[⟨6, "$query", "a", int⟩, ⟨7, "$query", "b", int⟩], false, []⟩ [(⟨6, "$query", "a", int⟩, .getField int (.col whole false) 0), (⟨7, "$query", "b", int⟩, .getField int (.col whole false) 1)]
    (.project ⟨[whole], false, []⟩ [(whole, chosen)] (.singleRow ⟨[], false, []⟩))⟩

/-- 題名: `(1, 2)` を 2 つの変数に入れる例は、`fields_matched` の前提をすべて満たす -/
theorem fields_fits : ∃ f, Fits w (.first []) (.seq (declares xys) (.fields ["x", "y"] both)) f (scene xys) := by
  have h : laysB apart = some lays := by rfl
  exact ⟨_, from_first xys_plain (J := .any) (fun _ => trivial) <| fields_matched (a := at_ w xys (.set apart)) (ls := lays) (t := pair) (at_ok rfl rfl (by decide)) (fun k M hM => by cases hM; exact limiting k)
    (fun _ => ⟨trivial, nofun, fun b hb => by cases hb; simp [apart, layered, lit, Scan.Meets, Computed.Meets, Expr.Meets]⟩) rfl (laysB_ok h).1 (laysB_ok h).2 rfl (by decide) ⟨by simp [scene, keeping, xys], by simp [scene, keeping, xys], trivial⟩ (by decide)
    fun k M _ _ y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, .lit rfl⟩
      · cases List.mem_singleton.1 hy; exact ⟨_, .lit rfl⟩⟩

/-- 題名: `(SELECT AS STRUCT 1, 2)` を 2 つの変数に入れる例は、`picked_matched` の前提をすべて満たす -/
theorem picked_fits : ∃ f, Fits w (.first []) (.seq (declares xys) (.fields ["x", "y"] chosen)) f (scene xys) := by
  have h : picksB picking = some (chosen, whole, [⟨6, "$query", "a", int⟩, ⟨7, "$query", "b", int⟩]) := by rfl
  exact ⟨_, from_first xys_plain (J := .any) (fun _ => trivial) <| picked_matched (a := at_ w xys (.set picking)) (at_ok rfl rfl (by decide))
    (fun _ => ⟨trivial, nofun, fun b hb => by cases hb; simp [picking, chosen, both, lit, Scan.Meets, Computed.Meets, Expr.Meets, Expr.Meets?, Exprs.Meets, Asks.within]⟩) rfl (picksB_ok h).1 rfl (by decide) ⟨by simp [scene, keeping, xys], by simp [scene, keeping, xys], trivial⟩
    (by decide) (by decide +kernel) fun _ _ _ _ => (picksB_ok h).2 _ _ _ _⟩

/-! ## 4. A statement that is passed over, and the checks of keys

```sql
GRANT `roles/bigquery.dataViewer` ON TABLE mart.t TO "group:readers@example.com";
INSERT INTO mart.t (k) VALUES (2);
-- mart.t has PRIMARY KEY (k) NOT ENFORCED and FOREIGN KEY (k) REFERENCES mart.places (id) NOT ENFORCED; mart.places has a column `place` GEOGRAPHY
``` -/

/-- 題名: 読み飛ばした GRANT の例は、`passed_matched` の前提をすべて満たす -/
theorem grant_fits (what : String) : Fits w (.first []) (.seq (declares xs) (.passed what "TABLE mart.t")) ((opens w xs).append .done) (scene xs) :=
  from_first xs_plain (fun _ => trivial) <| passed_matched (ts := [passedNote what "TABLE mart.t" grantEffect]) rfl (fun _ _ _ _ => id) ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩

/-- 意味: `mart.t` と、読むだけの `mart.places` が見え、`mart.t` に主キーと外部キーがあること。`mart.places` の列 `place` は、値の意味を持たない。 -/
def keyed : Tree.Scope :=
  { target := "mart.t", tables := [seenT], seen := [("mart.places", [("id", some int), ("place", none)])], known := [("mart.t", ⟨none, ["k"], none⟩), ("mart.t", ⟨some "fk", ["k"], some ("mart.places", ["id"])⟩)] }
/-- 意味: `mart.t` に書いた行がその列に合い、`mart.places` には書いていないこと。 -/
def apartly : AtPlace := ⟨fun n x => fits n x ∧ (n = "mart.places" → x = none), fun h h1 => ⟨fits.fewer h h1.1, fun e => nomatch h1.2 e⟩⟩

theorem apartly_none (n : String) : apartly n none := ⟨fits_none n, fun _ => rfl⟩

theorem more_leaves : more.Leaves apartly.written := by
  exact command_leaves more_writes fun K hK => ⟨fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨nofun, fun K' e => by cases e; exact hK⟩, fun e => absurd e (by decide)⟩

/-- 題名: 途中のどの状態でも、キーのあるテーブルと、その指すテーブルの行には、値の意味を持つどの列の値もある。値の意味を持たない `place` については、何も求めない -/
theorem keyed_full {M : Meaning} {st : State} (h : apartly.Met st) : Tree.Scope.Full keyed (st.tables (before M)) := by
  have h0 : ∀ {c : List (String × Option Ty)} {i : Nat}, (∀ j, j ≠ 0 → ∀ a t, c[j]? = some (a, some t) → False) → Valued c i → i = 0 := fun hc ⟨a, t, h1, _⟩ => Classical.byContradiction fun hi => hc _ hi a t h1
  have h1 : Stocked (st.tables (before M)) "mart.t" [("k", some int)] := stocked_state (J := apartly) h (fun K hK r hr i hi => by
      have := ((hK.1 _ List.mem_cons_self rfl).2 K rfl r hr).1
      rw [h0 (fun j hj a t e => by cases j with | zero => exact hj rfl | succ j => cases e) hi, this]; decide) fun _ => by
    refine ⟨⟨_, .inl ⟨rfl, rfl⟩⟩, fun K hK r hr i hi => ?_⟩
    rcases hK with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · cases e; cases List.mem_singleton.1 hr
      rw [h0 (fun j hj a t e => by cases j with | zero => exact hj rfl | succ j => cases e) hi]; exact ⟨_, rfl⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  have h2 : Stocked (st.tables (before M)) "mart.places" [("id", some int), ("place", none)] := stocked_state (J := apartly) h (fun K hK => by cases hK.2 rfl) fun _ => by
    refine ⟨⟨_, .inr (.inl ⟨rfl, rfl⟩)⟩, fun K hK r hr i hi => ?_⟩
    rcases hK with ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, _⟩
    · exact absurd e (by decide)
    · cases e; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
      rw [h0 (fun j hj a t e => by
        match j, hj, e with
        | 0, hj, _ => exact hj rfl
        | 1, _, e => cases e
        | _ + 2, _, e => cases e) hi]; exact ⟨_, rfl⟩
    · exact absurd e (by decide)
  intro t ht k hk
  cases List.mem_singleton.1 ht
  have hk : k ∈ [(⟨none, ["k"], none⟩ : TableKey), ⟨some "fk", ["k"], some ("mart.places", ["id"])⟩] := by
    rw [show [(⟨none, ["k"], none⟩ : TableKey), ⟨some "fk", ["k"], some ("mart.places", ["id"])⟩] = (keysOf keyed.known true seenT.name [] [] keyed.keys).eraseDups by decide +kernel]; exact hk
  refine ⟨h1, fun r hr cols hc => ?_⟩
  rcases List.mem_cons.1 hk with rfl | hk
  · cases hr
  · cases List.mem_singleton.1 hk; cases hr; cases hc; exact h2

/-- 意味: 文の後に確かめるもの。主キーと外部キーの 2 つ。 -/
def asked : List Command := keyed.keyChecks keyed [more]

theorem asked_two : asked.length = 2 := by decide +kernel

theorem keys_part : ∃ f, Fits w (scene xs apartly) (.tables [more]) f (scene xs apartly) := by
  have some : ∀ {as : List (List Nat × Reading Nat)} {cs : List Command}, as = cs.map (fun c => at_ w xs (.other c)) → (∀ c ∈ cs, ∀ n ∈ c.writes ++ c.dropped, held n = false) → Reads (places Nat) (scene xs apartly) held as cs := by
    rintro _ cs rfl h
    induction cs with
    | nil => trivial
    | cons c cs ih => exact ⟨⟨(at_ok (w := w) (V := xs) (o := .other c) (e := truth true) rfl rfl (by decide)).sees, rfl, h c List.mem_cons_self⟩, ih fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
  have weigh : ∀ {M : Meaning} {T : Tables} {c : Command}, Weighs M T c → c.writes ++ c.dropped = [] := weighs_leaves
  have full : ∀ c ∈ asked, c.writes ++ c.dropped = [] := fun c hc => weigh (keyChecks_weigh (totals (w := w) 0) (keyed_full (M := clock w 0) (st := []) fun n => ⟨fun u hu _ => by cases List.mem_singleton.1 hu; exact ⟨nofun, fun _ e => by cases e⟩, fun _ => rfl⟩) c hc)
  refine ⟨_, checked_matched (I := fun M _ st => Totals M ∧ apartly.Met st) (as := (more :: asked).map fun c => at_ w xs (.other c)) (ks := []) (cs' := [more]) (ls := asked)
    (fun c hc => by cases List.mem_singleton.1 hc; exact ⟨by simp [more, table, lit, Command.Meets, Dml.Meets, Expr.Meets, Target.scan, Scan.Meets, Asks.within], fun _ _ => trivial⟩)
    (fun c hc => by cases List.mem_singleton.1 hc; exact ⟨fun _ _ => trivial, more_leaves⟩) (.inl rfl) (fun _ _ _ a ha => ?_) (.refl _) (fun k M hm hM => ?_) nofun (fun M N st t hi hd => ?_) full
    (some rfl fun c hc n hn => ?_)⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl
  · cases hM _ List.mem_cons_self; exact ⟨(totals k).meaning _, hm.holds⟩
  · refine keyChecks_weigh hi.1 (keyed_full ?_)
    rcases hd with ⟨u, h1, h2⟩ | ⟨_, h1, _⟩
    · cases h2; exact command_met hi.2 more_leaves h1
    · cases h1
  · rcases List.mem_cons.1 hc with rfl | hc
    · cases List.mem_singleton.1 hn; rfl
    · rw [full c hc] at hn; cases hn

/-- 題名: 後に主キーと外部キーを確かめる INSERT の例は、`checked_matched` の前提をすべて満たす。外部キーの指すテーブルには、値の意味を持たない列がある -/
theorem keys_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.tables [more])) f (scene xs apartly) := let ⟨_, h⟩ := keys_part (w := w); ⟨_, from_first xs_plain apartly_none h⟩

/-- What the checks ask is this (`check_within`). That the two ASSERT are computed to TRUE is not proved here.

題名: 1 の行があるところに 2 の行を加えた `mart.t` は、主キーを守り、`mart.places` を指す外部キーも守る -/
theorem keys_kept : KeyStands [0] ([[some (Core.Datum.int 1)], [some (Core.Datum.int 2)]].map store) ∧ RefStands [0] [0] ([[some (Core.Datum.int 1)], [some (Core.Datum.int 2)]].map store) (places' [1, 2]) := by
  refine ⟨⟨fun r hr k hk => ?_, ?_⟩, fun r hr => .inr ?_⟩
  · cases List.mem_singleton.1 hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    intro h; obtain ⟨v, w, h1, h2, h3⟩ := h; cases h1; cases h2; revert h3; decide +kernel
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, fun k hk => by cases List.mem_singleton.1 hk; exact ⟨_, _, rfl, rfl, by decide +kernel⟩⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun k hk => by cases List.mem_singleton.1 hk; exact ⟨_, _, rfl, rfl, by decide +kernel⟩⟩

/-- 題名: キーを確かめる INSERT の後で、そのテーブルに列を加える例は、始まりから対応する。INSERT の所での列についての条件は、列を加える前までのものである -/
theorem keys_grown_fits : ∃ f, Fits w (.first []) (.seq (declares xs) (.seq (.tables [more]) grow)) f (scene xs (Laid [(table2, true)])) :=
  let ⟨_, h1⟩ := keys_part (w := w)
  let ⟨_, h2⟩ := grow_part (w := w) (J := apartly)
  ⟨_, from_first xs_plain apartly_none (.seq h1 h2)⟩

/-! ## 5. Loops

```sql
WHILE b DO SET b = FALSE; END WHILE;
REPEAT SET b = TRUE; UNTIL b END REPEAT;
LOOP SET b = TRUE; IF b THEN BREAK; END IF; SET x = 1; END LOOP;
FOR r IN (SELECT b FROM UNNEST([STRUCT(1 AS a, 2 AS b), STRUCT(3 AS a, 4 AS b)])) DO SET x = 1; END FOR;
``` -/

/-- 意味: `b` と `x` が見えること。 -/
def bs : List (String × Ty) := [("b", boolTy), ("x", int)]
theorem bs_plain : Plain bs := ⟨.inr rfl, by decide, by decide, by decide, .inl rfl, by decide, by decide, by decide, trivial⟩

/-- 意味: 検査が 1 つの繰り返しの 1 回。 -/
def turn (w : Nat → Core.World) (f g : Flow (List Nat × Reading Nat)) : Turn (List Nat × Reading Nat) :=
  ⟨scene bs, scene bs, scene bs, at_ w bs nothing (var "b" boolTy), at_ w bs nothing, at_ w bs nothing, at_ w bs nothing, f, g⟩

theorem judges {f g : Flow (List Nat × Reading Nat)} : Judges (world w) (can w) (var "b" boolTy) (scene bs) (turn w f g).c := ⟨at_ok rfl rfl (by decide), rfl⟩

theorem asks_b : (var "b" boolTy).Meets (.within fun _ => True) := by simp [var, Expr.Meets, Exprs.Meets, Asks.within]
theorem put_b (b : Bool) : Fits w (scene bs) (.set "b" (truth b)) (.stmt (at_ w bs (put "b" boolTy (truth b))) .done) (scene bs) := put_fits rfl rfl (by decide) (.inr rfl) (by decide) (by decide)
theorem put_x : Fits w (scene bs) (.set "x" (lit 1)) (.stmt (at_ w bs (put "x" int (lit 1))) .done) (scene bs) := put_fits rfl rfl (by decide) (.inl rfl) (by decide) (by decide)

theorem linked {f g : Flow (List Nat × Reading Nat)} : ∀ k, Turns (scene bs) (scene bs) (List.replicate k (turn w f g))
  | 0 => rfl
  | k + 1 => ⟨rfl, ⟨[], rfl⟩, linked k⟩

/-- 題名: WHILE の例は、`k` 回と最後の検査を書き並べたものに対応し、どの `k` についても、`whilst_matched` の前提をすべて満たす -/
theorem whilst_fits (k : Nat) : Fits w (.first []) (.seq (declares bs) (.whilst (var "b" boolTy) (.set "b" (truth false))))
    ((opens w bs).append (whilstOf (turn w .done .done) (List.replicate k (turn w (.stmt (at_ w bs (put "b" boolTy (truth false))) .done) .done)))) (scene bs) :=
  from_first bs_plain (fun _ => trivial) <| whilst_matched asks_b judges rfl (linked k) fun t ht => by rw [List.eq_of_mem_replicate ht]; exact ⟨judges, put_b false⟩

/-- 題名: REPEAT の例は、`k + 1` 回を書き並べたものに対応し、どの `k` についても、`repeats_matched` の前提をすべて満たす -/
theorem repeats_fits (k : Nat) : Fits w (.first []) (.seq (declares bs) (.repeats (.set "b" (truth true)) (var "b" boolTy)))
    ((opens w bs).append (repeatsOf (turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) .done) (List.replicate k (turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) .done)))) (scene bs) :=
  from_first bs_plain (fun _ => trivial) <| repeats_matched (N := []) (l := turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) .done) asks_b (put_b true) rfl judges rfl (linked k) fun t ht => by
    rw [List.eq_of_mem_replicate ht]; exact ⟨judges, put_b true⟩

/-- 題名: LOOP の例は、`k + 1` 回を書き並べたものに対応し、どの `k` についても、`loop_matched` の前提をすべて満たす。最後の回は、検査までである -/
theorem loop_fits (k : Nat) : Fits w (.first []) (.seq (declares bs) (.loop (.seq (.set "b" (truth true)) (.seq (.ifs (var "b" boolTy) .leave .skip) (.set "x" (lit 1))))))
    ((opens w bs).append (loopOf (turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) .done) (List.replicate k (turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) (.stmt (at_ w bs (put "x" int (lit 1))) .done))))) (scene bs) :=
  from_first bs_plain (fun _ => trivial) <| loop_matched (N := []) (l := turn w (.stmt (at_ w bs (put "b" boolTy (truth true))) .done) .done) asks_b (put_b true) rfl judges rfl (linked k) fun t ht => by
    rw [List.eq_of_mem_replicate ht]; exact ⟨judges, put_b true, put_x⟩

/-! ### FOR over some fields of the elements -/

/-- 意味: 配列の要素の型。 -/
def element : Ty := .struct [("a", int), ("b", int)]
/-- 意味: `[STRUCT(1 AS a, 2 AS b), STRUCT(3 AS a, 4 AS b)]`。 -/
def items : Expr := .lit (.array element) (.array [.struct [.int 1, .int 2], .struct [.int 3, .int 4]]) false 0
/-- 意味: `UNNEST` の要素の列、`WITH OFFSET` の列、選んだ列。 -/
def cell : Col := ⟨1, "$array", "s", element⟩
def place : Col := ⟨3, "$array_offset", "i", int⟩
def chosenCol : Col := ⟨2, "$query", "b", int⟩
/-- 意味: `UNNEST(items)` の行から、`s.b` を計算したもの。`off` は、`WITH OFFSET` の列。 -/
def picks (off : Option Col) (k : Head) : Scan := .project k [(chosenCol, .getField int (.col cell false) 1)] (.array ⟨cell :: off.toList, false, []⟩ none [items] [cell] off none false)
/-- 意味: `SELECT s.b FROM UNNEST(items) AS s WITH OFFSET AS i ORDER BY i`。 -/
def some' : Stmt := ⟨[("b", chosenCol)], .orderBy ⟨[chosenCol], true, []⟩ (picks (some place) ⟨[chosenCol, place], false, []⟩) [⟨place, false, false, ""⟩], false⟩
/-- 意味: `SELECT s.b FROM UNNEST(items) AS s`。 -/
def loose : Stmt := ⟨[("b", chosenCol)], picks none ⟨[chosenCol], false, []⟩, false⟩
/-- 意味: 行の変数の型。 -/
def rowTy : Ty := .struct [("b", int)]
/-- 意味: 行の変数に、`b` が `n` の行を入れる文。 -/
def fill (n : Int) : Original := put "r" rowTy (.lit rowTy (.struct [.int n]) false 0)
/-- 意味: `b` が `n` の行の回。 -/
def round (w : Nat → Core.World) (n : Int) : Round (List Nat × Reading Nat) := ⟨at_ w xs (fill n), .stmt (at_ w (("r", rowTy) :: xs) (put "x" int (lit 1))) .done, [some (.int n)], scene xs, scene (("r", rowTy) :: xs)⟩

/-- No page says in which order the rounds would come.

題名: ORDER BY の無い `UNNEST` から 2 行を選ぶ問い合わせの行を、読み取りは受け付けない -/
theorem loose_refused : loose.rounds = none := by
  have h : loose.rounds.isNone = true := by decide +kernel
  exact Option.isNone_iff_eq_none.1 h

/-- 題名: STRUCT の配列から、項目の一部を `WITH OFFSET` の順に選ぶ FOR の例は、始まりから、`each_matched` の前提をすべて満たし、回の行は、配列の順の 2 と 4 である -/
theorem for_fits : Fits w (.first []) (.seq (declares xs) (.each "r" (.query some' true) (.set "x" (lit 1)))) ((opens w xs).append (turnsOf [round w 2, round w 4])) (scene xs) := by
  have h : some'.rounds = some [[("b", int, .int 2)], [("b", int, .int 4)]] := by
    have h : (match some'.rounds with | some rs => sameAll (RoundRow.same 9) rs [[("b", int, .int 2)], [("b", int, .int 4)]] | none => false) = true := by decide +kernel
    split at h
    · rename_i rs e; rw [e, sameAll_eq (fun _ _ => RoundRow.same_eq) h]
    · cases h
  refine from_first xs_plain (fun _ => trivial) <| each_matched (t := ((Ty.struct [("b", int)]).sql?).getD .bool) (by simp [Rows.Uses, some', picks, items, Scan.Meets, Scan.Meets?, Computed.Meets, Exprs.Meets, Expr.Meets, Expr.Meets?]) (fun N m r hN hr => ?_) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    ⟨rfl, ⟨[("r", rowTy, .keep)], rfl⟩, rfl, ⟨[("r", rowTy, .keep)], rfl⟩, rfl⟩ (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨K, h1, h2⟩ := listed_rounds (W := (world w).frozen before) (N := N) (m := m) (b := true) (by cases hN; exact generates _) h nofun
    cases h1
    exact h2 r hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · cases List.mem_singleton.1 hr; rfl
  · have := put_fits (w := w) (Γ := scene (("r", rowTy) :: xs)) (V := ("r", rowTy) :: xs) (n := "x") (l := .int 1) rfl rfl (by decide +kernel) (.inl rfl) (by decide +kernel) (by decide)
    rcases List.mem_cons.1 hr with rfl | hr
    · exact this
    · cases List.mem_singleton.1 hr; exact this

end Flowtract.GoogleSql.Tree.Reference.WorkedForms
