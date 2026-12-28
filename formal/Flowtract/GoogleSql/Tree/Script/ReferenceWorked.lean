import Flowtract.GoogleSql.Tree.Script.ReferenceStraight

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceWorked — the premises of `sim_permits` can hold together

`sim_permits` has many premises, and nothing in it says that they can be met at once. Here is a script for which they are, all proved: one variable, and one table that the script makes from it,

```sql
DECLARE x INT64 DEFAULT 1;
CREATE TABLE made AS SELECT x AS y;
```

in a world without other tables, for any meaning of the functions, which may depend on the time (`worked_permits`); and the script can end normally there (`worked_runs`), so what `worked_permits` says is not empty.
It is one instance and says nothing about other scripts, above all not that what the product reads meets the premises.
-/

namespace Flowtract.GoogleSql.Tree.Reference.Worked

open Core (Value Err Each)
open Control (Flow Out)

/-- 意味: INT64。 -/
def int : Ty := .simple "INT64"
/-- 意味: 変数 `x` を読む関数。 -/
def readXFn : Fn := ⟨variablePrefix ++ "x", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩
/-- 意味: 変数 `x` を読む式。 -/
def readX : Expr := .call readXFn int []
/-- 意味: 定数 1。 -/
def one : Expr := .lit int (.int 1) false 0
/-- 意味: 番号 `i` の、INT64 の列。 -/
def col (i : Nat) (n : String) : Col := ⟨i, "", n, int⟩
/-- 意味: `SELECT x AS y`。 -/
def rows : Stmt := ⟨[("y", col 2 "y")], .project ⟨[col 2 "y"], false, []⟩ [(col 2 "y", readX)] (.singleRow ⟨[], false, []⟩), false⟩
/-- 意味: `CREATE TABLE made AS SELECT x AS y`。 -/
def make : Command := .create "made" .new false rows
/-- 意味: 書かれたスクリプト。 -/
def code : Code := .seq (.declare ["x"] (some int) .keep (some one)) (.tables [make])
/-- 意味: 読んだスクリプト。場所は、`false` が DECLARE、`true` が CREATE TABLE。 -/
def flow : Flow Bool := .stmt false (.stmt true .done)
/-- 意味: ほかのテーブルの無い周り。関数の意味は、現在の時刻が `k` のとき `clock k` である。 -/
def world (clock : Nat → Meaning) : World where
  there _ := some false
  before _ _ _ _ := False
  meaning k _ _ := clock k
  isZone _ := False
  read _ _ := .refused
  outside _ _ _ _ := False
  refuses _ _ := False
  gone _ _ _ := False
/-- 意味: `x` だけが見えること。 -/
def onlyX : VarTypes := ⟨fun n => if n = "x" then some int else none, []⟩
/-- 意味: どの変数も見えないこと。 -/
def none' : VarTypes := ⟨fun _ => none, []⟩
/-- 意味: `DECLARE x` を読んだ代入。 -/
def start : Assign := ⟨["x"], [col 1 "x"], [one], .singleRow ⟨[], false, []⟩⟩
/-- 意味: 読んだ部分。意味は、時刻 0 のものにしておく。`Parts.under` が、選んだものに変える。 -/
def parts (clock : Nat → Meaning) : Parts Bool where
  read _ := True
  meaning _ := clock 0
  vars a := if a then onlyX else none'
  stmt a := if a then .other make else .set start
  cond _ := one
/-- 意味: 条件の変数の名前。このスクリプトには条件が無いので、使われない。 -/
def flag (i : Nat) : String := String.ofList (List.replicate (i + 1) 'f')
/-- 意味: 変数のテーブルの名前であること。 -/
def held (n : String) : Bool := n == "x" || n.toList.head? == some 'f'
/-- 意味: 時刻ごとに選べる意味。 -/
def can (clock : Nat → Meaning) (_ : Bool) (k : Nat) (M : Meaning) : Prop := M = clock k
/-- 意味: 前からあるものの内容。何も無い。 -/
def empty (_ : Meaning) : Tables := fun _ _ => False
/-- 意味: 分岐の無い並びに書いた文。 -/
def written (μ : Bool → Meaning) : List (Meaning × VarTypes × Original) := [(μ false, none', .set start), (μ true, onlyX, .other make)]

theorem flat_nil : Flat [] := fun f d h => by unfold definition at h; split at h <;> cases h

theorem worked_matched (clock : Nat → Meaning) : Matched (world clock) empty held (fun _ => True) (fun _ => True) (can clock) (parts clock) {} code flow { vars := [("x", int, .keep)] } := by
  have any : ∀ {Γ : Scene} {β : Type} {Q : Meaning → Memory → β → Prop} (a : Bool), ((world clock).frozen empty).Timely Γ (can clock a) Q := fun a => timely_all (Can := can clock a) fun _ _ _ => rfl
  refine Matched.seq (f := .stmt false .done) (g := .stmt true .done)
    (.declare (as := [false]) (ns := ["x"]) (fun e he => by cases he; trivial) ⟨⟨any _, .flat nofun rfl flat_nil, start, one, rfl, rfl, rfl, .plain (by decide) rfl (by decide), fun _ M _ => ?_⟩, trivial⟩ rfl (by decide) (by simp) (by decide) rfl rfl)
    (.tables (as := [true]) (cs := [make]) (cs' := [make]) (I := fun _ _ _ => True) (by simp [Code.Uses, make, rows, readX, Command.Meets, Expr.Meets, Exprs.Meets, Scan.Meets, Computed.Meets, Asks.within]) (fun _ _ => ⟨fun _ _ => trivial, leaves_any (fun _ _ => trivial) _⟩) (.inl rfl) (timely_all fun _ _ _ _ _ => rfl) (.refl _) (fun _ _ _ _ => trivial) ⟨⟨.flat (fun x hx => ?_) rfl flat_nil, rfl, by decide⟩, trivial⟩)
  · refine takes_taken (.inl rfl) (Limits.keep _) fun V T v hv => .inl ?_
    cases hv with | lit h => cases h; exact ⟨_, rfl, .inl rfl⟩
  · cases List.mem_singleton.1 hx; rfl

theorem flag_apart {i j : Nat} (h : flag i = flag j) : i = j := by
  have := congrArg (fun s : String => s.toList.length) h
  simpa [flag] using this

theorem flag_ne (i : Nat) : "x" ≠ flag i := fun h => by
  have := congrArg (fun s : String => s.toList.head?) h
  simp [flag, List.replicate_succ] at this

theorem worked_all (clock : Nat → Meaning) (μ : Bool → Meaning) :
    ∃ q, Control.Op.All (Parts.under (parts clock) μ) flag held ⟨[], none', [], {}⟩ [.run none false, .run none true] (written μ) q := by
  refine ⟨⟨[], onlyX, ["x"], {}⟩, .cons (ws := [_]) (m := ⟨[], onlyX, ["x"], {}⟩) (.plain (a := false) (τ := none') trivial ⟨nofun, rfl⟩ ?_ ?_)
    (.cons (ws := [_]) (us := []) (.plain (a := true) (τ := onlyX) trivial ⟨fun _ _ h => h, rfl⟩ ?_ ?_) .nil)⟩
  · refine ⟨nofun, fun c hc => ?_, trivial, fun n t h => .inl ?_, nofun, nofun⟩
    · cases List.mem_singleton.1 hc; rfl
    · simp only [onlyX] at h
      split at h
      · rename_i e; cases e; cases h; rfl
      · cases h
  · refine ⟨nofun, nofun, fun n hn => ?_⟩
    cases List.mem_singleton.1 hn
    exact ⟨flag_ne, fun _ => List.mem_singleton_self _⟩
  · refine ⟨fun _ _ h => h, trivial, trivial, fun n t h => ?_, nofun, nofun⟩
    simp only [onlyX] at h
    split at h
    · rename_i e; cases e
      exact ⟨by decide, by decide, by cases h; rfl⟩
    · cases h
  · exact ⟨nofun, fun _ h => h, fun n hn => by cases List.mem_singleton.1 hn; decide⟩

/-- **The premises of `sim_permits` are met together.**

題名: 変数を 1 つ宣言し、それを読んでテーブルを 1 つ作るスクリプトは、`sim_permits` の前提をすべて満たし、書かれたスクリプトの普通に終わるどの実行も、読んだ文の並びに、後戻りしない時刻の下で、許されるか、並びが失敗しうる

変数:
* `clock` — 時刻ごとの、関数の意味
* `n` — 追う深さ
* `t` — 書かれたスクリプトの終わりの状態 -/
theorem worked_permits (clock : Nat → Meaning) {n : Nat} {t : Memory} (h : code.Run (world clock) n {} (.on t)) : ∃ τ μ, Chosen (can clock) 0 [false, true] τ μ ∧
    ((∃ u u', Level (world clock) empty held (fun _ => True) { vars := [("x", int, .keep)] } t u ∧ u.1.More held (world clock).there empty u' ∧ Original.Wears (world clock).there empty noLoss [] (written μ) (u', none)) ∨
      ∃ u' e, Original.Wears (world clock).there empty noLoss [] (written μ) (u', some e)) := by
  have hC : ∀ a k, ∃ M, can clock a k M := fun _ _ => ⟨_, rfl⟩
  have hs := straight_sim (W := world clock) (rd := fun _ => True) (wr := fun _ => True) (S := empty) (P := held) (R := parts clock) (Can := can clock) hC
    (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h) ((worked_matched clock).weaker (Γ := .first []) fun _ _ _ => trivial)
  obtain ⟨τ, μ, h1, h2⟩ := (sim_permits (name := flag) (ops := [.run none false, .run none true]) (k := 0) (ws := written) (b := ⟨[], none', [], {}⟩) hs Like.start
    (by decide) (fun _ _ _ _ _ _ _ ⟨_, _, _, h⟩ => h) hC (fun i => by simp [held, flag, List.replicate_succ]) (fun _ _ => flag_apart) (fun _ _ _ _ h => h) rfl (fun _ μ _ => worked_all clock μ) (fun _ _ _ _ _ _ _ _ _ h => h) rfl (fun _ => rfl) ⟨nofun, nofun⟩ n).1 t (.inl h)
  exact ⟨τ, μ, h1, h2.imp_left fun ⟨u, u', h3, h4⟩ => ⟨u, u', h3, h4⟩⟩

/-- 題名: そのスクリプトは、普通に終わり、値 1 の行を 1 つ持つテーブルを残しうる

変数:
* `clock` — 時刻ごとの、関数の意味
* `n` — 追う深さ -/
theorem worked_runs (clock : Nat → Meaning) (n : Nat) : ∃ t, code.Run (world clock) n {} (.on t) ∧ t.tables = [("made", some [[some (.int 1)]])] := by
  let m1 : Memory := ({} : Memory).declare int .keep [("x", some (.int 1))]
  suffices h : ∀ below, Code.Step (world clock) below code {} (.on { m1 with tables := [("made", some [[some (.int 1)]])] }) by
    exact ⟨{ m1 with tables := [("made", some [[some (.int 1)]])] }, by cases n <;> exact h _, rfl⟩
  intro below
  refine .inl ⟨m1, ?_, ?_⟩
  · -- the variable
    refine (ite_eq_right (by decide)).mpr ((ite_eq_right (by decide)).mpr ⟨[{}], {}, rfl, passing_self _ 1, .inl ⟨.ok [some (.int 1)], ⟨[some (.ok (some (.int 1)))], ?_, .inl ⟨[_], rfl, rfl⟩⟩, rfl⟩⟩)
    exact ⟨⟨clock 0, rfl, some (.ok (some (.int 1))), .lit rfl, some (.ok (some (.int 1))), rfl, .ok (some (.int 1)), .inl rfl, rfl⟩, trivial⟩
  · -- the table
    have hx : Expr.Ev (m1.meaning (clock 0)) (.mk (m1.tables.tables ((world clock).before m1.tables (clock 0))) []) .empty .empty readX (.ok (some (.int 1))) := by
      refine .call (by decide +kernel) .nil ?_
      have hv : (readXFn : Fn).variable? = some "x" := by decide +kernel
      simp only [Memory.meaning, Meaning.reading]
      rw [show Fn.variable? _ = some "x" from hv]
      exact .inl ⟨trivial, _, rfl, rfl⟩
    have hq : Stmt.Ev (m1.meaning (clock 0)) (m1.tables.tables ((world clock).before m1.tables (clock 0))) rows (.ok [[some (.int 1)]]) := by
      refine .rows (l := [Asn.only [2] (Asn.empty.with (.of [2] [some (.int 1)]))]) (vs := [[some (.int 1)]]) (.project .singleRow (.cons (.cons hx .nil) .nil) ?_) ?_ (.refl _)
      · exact .refl _
      · rfl
    refine .inr ⟨fun h => (by cases h.1), _, clock 0, .refl, rfl, .inl ⟨.ok _, ⟨some (.ok _), ?_, rfl⟩, rfl⟩⟩
    exact .run (c := make) (rs := [[[some (.int 1)]]]) (.inr (show some false ≠ some true by decide)) (.create ⟨_, hq, rfl⟩)

end Flowtract.GoogleSql.Tree.Reference.Worked
