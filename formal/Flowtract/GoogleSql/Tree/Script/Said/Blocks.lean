import Flowtract.GoogleSql.Tree.Script.ReferenceSaid

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Blocks — blocks, conditions and CASE with a value, from what was read

* `block_matched` — `BEGIN … END`.
* `guarded_matched` — `BEGIN … EXCEPTION WHEN ERROR`, with a handler that always fails (`Shut`). Its statements are not read, so of them it is asked only that they cannot end normally; `raises_fails` has it from the written handler.
* `choice_matched` — a condition where any `Scene` is seen: IF, WHEN of a CASE without a value, and WHEN of a CASE with one, whose condition compares the variable that keeps the value.
* `hold_matched` — `CASE x`: one statement is read that keeps the value of `x` in a variable (`Keeps`), then the ladder of conditions.

The scenes are any: a transaction may be open, functions may be defined. For such a scene the meaning that a place can have is asked for two times, that of BEGIN and that of the statement (`At`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd : String → Prop} {wr : Writes} {Γ Γ' : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-- 意味: 場所 `a` を読んだものが、`Γ` の変数と関数を読め、`Γ` のどの時刻の意味も選べること。開いているトランザクションの中では、始まりの時刻 `j` と、文の時刻 `k` が違ってよい。 -/
structure At (W : World) (Γ : Scene) (Can : List Nat × Reading α → Nat → Meaning → Prop) (a : List Nat × Reading α) : Prop where
  on : a.2.on = true
  sees : VarTypes.Sees a.2.vars Γ
  can : ∀ j k, (Γ.saved = none → j = k) → Can a j (W.meaning j k Γ.zone)

/-- At the outermost level this is what `Stands` and the premise of `said_matched` give. -/
theorem Stands.at_scene {V : Scope} {b : α} {a : List Nat × Reading α} (h : Stands V b a.2) (hC : ∀ k, Can a k (W.meaning k k none)) : At W { vars := V } Can a :=
  ⟨h.2.1, .flat h.2.2.2 h.2.2.1 fun f d h => (by unfold definition at h; split at h <;> cases h), fun j k h => by cases h rfl; exact hC _⟩

/-- 意味: 場所 `a` を読んだものが、変数 `n` に、書かれた式 `e` の値を入れる文であること。 -/
def Puts1 (a : List Nat × Reading α) (u : Ty) (l : Core.Conv) (e : Expr) (n : String) : Prop := ∃ e', Assigns u l e e' ∧ Puts n u e' a.2.stmt

/-- 題名: 変数 1 つに式の値を入れると読んだ文は、どの見えるものの下でも、書かれた式の値を入れる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ` — 見えるもの
* `Can` — 場所ごとの、選べる意味
* `a` — 場所と、読んだもの
* `u`、`l` — 変数の型と制限
* `e` — 書かれた式
* `n` — 変数 -/
theorem gives_one {a : List Nat × Reading α} {u : Ty} {l : Core.Conv} {e : Expr} {n : String} (ha : At W Γ Can a) (hL : ∀ k M, Can a k M → M.Limiting) (h : Puts1 a u l e n) (hu : a.2.Uses rd wr) :
    GivesOne (W.frozen S) Can (places α) Γ u l e n a ∧ e.Meets (.within rd) ∧ u.sql?.isSome = true ∧ Ty.steady u = true := by
  obtain ⟨e', h2, h4⟩ := h
  obtain ⟨b, hb⟩ := h4.assign
  rw [hb] at h4
  obtain ⟨c1, c2, c3⟩ := h4.computes h2.known
  exact ⟨⟨timely_all (W := W.frozen S) ha.can, ha.sees, b, e', hb, c1, c2, c3, fun _ _ hM => h2.takes (hL _ _ hM)⟩, h2.reads (h4.reads ((hu ha.on).2.2 _ hb)), h2.known, h2.steady⟩

/-! ## Blocks and handlers -/

/-- 題名: ブロックは、中の文を順に読んだものに対応し、後には、ブロックの前の変数だけが見える

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — ブロックの前と、中の終わりに見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `N` — 中で宣言した変数
* `p` — 中の文
* `f` — その、読んだもの -/
theorem block_matched {β : Type} {R : Parts β} {Can : β → Nat → Meaning → Prop} {N : Scope} {p : Code} {f : Flow β} (h : Matched W S P rd wr Can R Γ p f Γ') (hv : Γ'.vars = N ++ Γ.vars) :
    Matched W S P rd wr Can R Γ (.block p) f { Γ' with vars := Γ.vars } := .block h hv

/-- 意味: 読んだものが、必ず失敗し、中の文を読んでいないこと。 -/
def Shut (r : Flow (Reading α)) : Prop := r.fails = true ∧ ∀ b ∈ r.places, b.on = false

/-- 意味: `Shut` の検査。 -/
def shutB (r : Flow (Reading α)) : Bool := r.fails && r.places.all fun b => !b.on

theorem shutB_ok {r : Flow (Reading α)} (h : shutB r = true) : Shut r := by
  simpa [shutB, Shut] using h

theorem off_places {M : Meaning} {g : Flow α} : ∀ b ∈ (g.map (Reading.off M)).places, b.on = false := fun b hb => by
  rw [places_map] at hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
  rfl

/-- 題名: 必ず失敗するハンドラーと分岐は、読み取りが読まずに残すので、`Shut` に当たる

`Control.Flow.Reads` の `guarded`、`failsYes`、`failsNo` は、この形のものだけを作る。

変数:
* `M` — 読まない部分に置く、関数の意味
* `g` — 書かれた文の並び -/
theorem read_shut {M : Meaning} {g : Flow α} (h : g.fails = true) : Shut (g.map (Reading.off M)) := ⟨by rw [map_fails]; exact h, off_places⟩

/-- 意味: 書かれた文の並びの形から、普通には終わらないと分かること。どの道も RAISE に行き着く。 -/
def Code.raises : Code → Bool
  | .raise _ => true
  | .seq p q => p.raises || q.raises
  | .ifs _ p q => p.raises && q.raises
  | .block p | .hold _ _ p => p.raises
  | .guarded p h => p.raises && h.raises
  | _ => false

/-- 題名: どの道も RAISE に行き着く文の並びは、普通には終わらない

変数:
* `W` — スクリプトの周り -/
theorem raises_fails (W : World) : ∀ {p : Code}, p.raises = true → p.Fails W
  | .raise _, _ => .raise
  | .seq p q, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact .left (raises_fails W h)
    · exact .right (raises_fails W h)
  | .ifs _ p q, h => .ifs (raises_fails W (Bool.and_eq_true_iff.1 h).1) (raises_fails W (Bool.and_eq_true_iff.1 h).2)
  | .block p, h => .block (raises_fails W h)
  | .hold n e p, h => fun k m t ho => by
    have hp := raises_fails W (p := p) h
    obtain ⟨below, hr⟩ := run_step W k
    rw [hr] at ho
    obtain ⟨j, M, _, _, ⟨r, _, h2⟩ | ⟨_, h2⟩⟩ := ho
    · cases r with
      | error => cases h2
      | ok v =>
        rcases h2 with ⟨w, _, x, h3, h4⟩ | ⟨_, _, h3⟩
        · cases x <;> cases h4
          exact hp k _ _ (by rw [hr]; exact h3)
        · cases h3
    · cases h2
  | .guarded p g, h => fun k m t ho => by
    have hp := raises_fails W (p := p) (Bool.and_eq_true_iff.1 h).1
    have hg := raises_fails W (p := g) (Bool.and_eq_true_iff.1 h).2
    obtain ⟨below, hr⟩ := run_step W k
    rw [hr] at ho
    obtain ⟨x, h1, h2⟩ := ho
    cases x <;> cases h2
    rcases h1 with ⟨u, _, h3⟩ | ⟨⟨x, h3, h4⟩, _⟩
    · exact hg k _ _ (by rw [hr]; exact h3)
    · cases x <;> cases h4
      exact hp k _ _ (by rw [hr]; exact h3)
  | .skip, h | .tables _, h | .function .., h | .declare .., h | .set .., h | .fields .., h | .whilst .., h | .repeats .., h | .loop _, h | .each .., h | .leave, h | .next, h | .return, h | .procedure .., h
  | .call .., h | .execute .., h | .outside .., h | .start, h | .commit, h | .rollback, h | .alter .., h | .passed .., h | .zone _, h => by cases h

/-- 題名: ハンドラーが必ず失敗するブロックは、中の文と、読まないハンドラーに対応する

ハンドラーの中の文は読まないので、書かれたハンドラーについては、普通に終わらないことだけを求める。

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — ブロックの前と、中の終わりに見えるもの
* `Can` — 場所ごとの、選べる意味
* `N` — 中で宣言した変数
* `p`、`h` — 中の文とハンドラー
* `f`、`g` — その、読んだもの
* `a` — ハンドラーの場所 -/
theorem guarded_matched {N : Scope} {p h : Code} {f g : Flow (List Nat × Reading α)} {a : List Nat × Reading α} (hp : Matched W S P rd wr Can (places α) Γ p f Γ') (hv : Γ'.vars = N ++ Γ.vars)
    (hh : h.Fails W) (hg : Shut (g.map (·.2))) : Matched W S P rd wr Can (places α) Γ (.guarded p h) (.guarded f a g .done) { Γ' with vars := Γ.vars } :=
  .guarded hp hv hh (by have := hg.1; rwa [map_fails] at this) (unread_places hg.2)

/-! ## Conditions -/

/-- 題名: 条件による分岐は、どの見えるものの下でも、読んだ条件による分岐に対応する

`CASE x WHEN v` の条件は、`x` の値を持つ変数と `v` の比較として読んである。

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と後に見えるもの
* `Can` — 場所ごとの、選べる意味
* `c`、`a`、`b` — 条件と、2 つの部分の場所
* `p`、`q` — 2 つの部分
* `f`、`g` — その、読んだもの -/
theorem choice_matched {p q : Code} {f g : Flow (List Nat × Reading α)} {c a b : List Nat × Reading α} (hc : At W Γ Can c) (hu : c.2.Uses rd wr)
    (hp : Matched W S P rd wr Can (places α) Γ p f Γ') (hq : Matched W S P rd wr Can (places α) Γ q g Γ') : Matched W S P rd wr Can (places α) Γ (.ifs c.2.cond p q) (.ifs c a b f g .done) Γ' :=
  .ifs (hu hc.on).1 (timely_all (W := W.frozen S) hc.can) hc.sees hp hq

/-! ## CASE with a value -/

/-- 意味: 場所 `a` を読んだものが、`CASE e` の値を、ほかの変数の名前でない変数 `n` に、`e` の型のまま入れる文であること。 -/
structure Keeps (P : String → Bool) (Γ : Scene) (a : List Nat × Reading α) (e : Expr) (n : String) : Prop where
  puts : Puts1 a e.type .keep e n
  new : n ∉ Γ.vars.map (·.1)
  held : P n = true

/-- 題名: `CASE x` は、`x` の値を変数に入れる文と、その変数の見える所で読んだ条件の並びに対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と、中の終わりに見えるもの
* `Can` — 場所ごとの、選べる意味
* `a` — `x` の場所と、読んだもの
* `e` — `x`
* `n` — 値を持つ変数
* `N` — 中で宣言した変数
* `p` — 条件の並び
* `f` — その、読んだもの -/
theorem hold_matched {a : List Nat × Reading α} {e : Expr} {n : String} {N : Scope} {p : Code} {f : Flow (List Nat × Reading α)} (ha : At W Γ Can a) (hL : ∀ k M, Can a k M → M.Limiting) (hu : a.2.Uses rd wr)
    (h : Keeps P Γ a e n) (hp : Matched W S P rd wr Can (places α) { Γ with vars := (n, e.type, .keep) :: Γ.vars } p f Γ') (hv : Γ'.vars = N ++ (n, e.type, .keep) :: Γ.vars) :
    Matched W S P rd wr Can (places α) Γ (.hold n e p) (.stmt a f) { Γ' with vars := Γ.vars } := by
  obtain ⟨h1, h2, h3, h4⟩ := gives_one (S := S) ha hL h.puts hu
  have d : Matched W S P rd wr Can (places α) Γ (.declare [n] none .keep (some e)) (.stmt a .done) { Γ with vars := (n, e.type, .keep) :: Γ.vars } :=
    .declare (as := [a]) (fun x hx => by cases hx; exact h2) ⟨h1, trivial⟩ rfl (by simp) (fun m hm => by cases List.mem_singleton.1 hm; exact h.new) (fun m hm => by cases List.mem_singleton.1 hm; exact h.held) h3 h4
  exact .hold h.new (.block (N := N ++ [(n, e.type, .keep)]) (.seq (f := .stmt a .done) d hp) (by rw [hv]; simp))

/-- 意味: `Keeps` の検査。`V` は、見える変数の名前と型。あれば、`CASE` の値の式と、それを持つ変数。 -/
def keepsB [DecidableEq α] (P : String → Bool) (V : List (String × Ty)) (b : α) (x : Reading α) : Option (Expr × String) :=
  ((gaveB V b x).filter fun y => decide (y.2.1 = y.2.2.type) && !(V.map (·.1)).contains y.1 && P y.1).map fun y => (y.2.2, y.1)

theorem keepsB_ok [DecidableEq α] {V : List (String × Ty)} {b : α} {a : List Nat × Reading α} {e : Expr} {n : String} (h : keepsB P V b a.2 = some (e, n)) :
    Stands (keeping V) b a.2 ∧ Keeps P { vars := keeping V } a e n := by
  obtain ⟨⟨n', u, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h3⟩ := Option.filter_eq_some_iff.1 h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h3
  cases h2
  obtain ⟨⟨rfl, h4⟩, h5⟩ := h3
  obtain ⟨h6, h7⟩ := gaveB_ok h1
  exact ⟨h6, h7, by simpa [keeping] using h4, h5⟩

end Flowtract.GoogleSql.Tree.Reference
