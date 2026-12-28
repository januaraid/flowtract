import Flowtract.GoogleSql.Tree.Script.Said.Checks
import Flowtract.GoogleSql.Tree.Script.Listed

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Loops — WHILE, REPEAT, LOOP and FOR, from what was read

The reader writes a loop out for a number of rounds. Every round is read for itself, so every round has its own scene; what the forms ask is that each of them reads the same written condition and the same written body.

* `whilst_matched`, `repeats_matched`, `loop_matched` — the three loops with one test. No bound on the rounds is assumed: behind the last round that was read stands RAISE, so a run that would go on fails there.
* `each_matched` — FOR: the rounds are the rows. `listed_elements` and `listed_sorted` have the premise on the rows for the queries the reader accepts: UNNEST of an array of constants, whose elements are taken in their order, and
  a query ordered by the offset. A query that takes some of the fields only and has no ORDER BY has no order in the reference (`listed_short`).
* `unturned_matched` — FOR without a row: the body is not read; what is read is the query, which is there to give no row.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd : String → Prop} {wr : Writes} {Γ Γ' : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-! ## Where a loop ends

For the statement that leaves a loop (`Shape.leave`, `Control.Loop.out`) nothing is read: `ItemKind.passed` gives no command. So `.done` stands there. -/

theorem done_rests (v : State × Nat) : (readsAny Can (places α) W.there S).Ends .done v (.on v) := rfl

/-! ## The rounds -/

/-- 意味: 1 つの検査で抜ける繰り返しの、読んだ 1 回。

* `before`、`mid`、`after` — 回の前と、検査の前と、回の終わりに見えるもの
* `c`、`a`、`b` — 検査の場所と、2 つの道の場所
* `r` — 行き着かないことを表す RAISE の場所
* `f`、`g` — 検査の前と後に読んだもの -/
structure Turn (α : Type) where
  before : Scene
  mid : Scene
  after : Scene
  c : α
  a : α
  b : α
  r : α
  f : Flow α
  g : Flow α

/-- 意味: 回 `ts` が、`Γ` から始まり、前の回の変数が終わった所から次の回が始まって、`Γ'` に着くこと。 -/
def Turns (Γ' : Scene) : Scene → List (Turn α) → Prop
  | Γ, [] => Γ = Γ'
  | Γ, t :: ts => t.before = Γ ∧ (∃ N, t.after.vars = N ++ Γ.vars) ∧ Turns Γ' { t.after with vars := Γ.vars } ts

/-- 意味: 場所 `c` を読んだ条件が、見えるもの `Γ` の下の、書かれた条件 `e` であること。 -/
def Judges (W : World) (Can : List Nat × Reading α → Nat → Meaning → Prop) (e : Expr) (Γ : Scene) (c : List Nat × Reading α) : Prop := At W Γ Can c ∧ c.2.cond = e

/-- 意味: 書き並べた WHILE。どの回も、検査、本体の順。最後の検査では、抜けるか、行き着かない。 -/
def whilstOf (l : Turn α) : List (Turn α) → Flow α
  | [] => .ifs l.c l.a l.b (.raise l.r .done) l.g .done
  | t :: ts => .ifs t.c t.a t.b (t.f.append (whilstOf l ts)) (.raise t.r .done) .done

/-- 意味: 書き並べた REPEAT。どの回も、本体、検査の順。 -/
def repeatsOf (l : Turn α) : List (Turn α) → Flow α
  | [] => l.f.append (.ifs l.c l.a l.b l.g (.raise l.r .done) .done)
  | t :: ts => t.f.append (.ifs t.c t.a t.b (.raise t.r .done) (repeatsOf l ts) .done)

/-- 意味: 書き並べた LOOP。どの回も、検査の前の文、検査、後の文の順。 -/
def loopOf (l : Turn α) : List (Turn α) → Flow α
  | [] => l.f.append (.ifs l.c l.a l.b l.g (.raise l.r .done) .done)
  | t :: ts => t.f.append (.ifs t.c t.a t.b (.raise t.r .done) (t.g.append (loopOf l ts)) .done)

/-! ## WHILE, REPEAT, LOOP -/

/-- **WHILE.** Nothing is assumed about how often the body runs.

題名: どの回も同じ条件と同じ本体を読み、抜ける所で何も読んでいないなら、書き並べた WHILE は、書かれた WHILE に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と後に見えるもの
* `Can` — 場所ごとの、選べる意味
* `e` — 書かれた条件
* `p` — 書かれた本体
* `l` — 最後の検査
* `ts` — 本体のある回 -/
theorem whilst_matched {e : Expr} {p : Code} {l : Turn (List Nat × Reading α)} (he : e.Meets (.within rd)) (hl : Judges W Can e Γ' l.c) (hg : l.g = .done) :
    ∀ {ts : List (Turn (List Nat × Reading α))} {Γ : Scene}, Turns Γ' Γ ts → (∀ t ∈ ts, Judges W Can e t.before t.c ∧ Matched W S P rd wr Can (places α) t.before p t.f t.after) →
      Matched W S P rd wr Can (places α) Γ (.whilst e p) (whilstOf l ts) Γ'
  | [], _, h, _ => by
    cases h
    obtain ⟨h1, rfl⟩ := hl
    exact .whilstLast (R := places α) he (timely_all (W := W.frozen S) h1.can) h1.sees (hg ▸ done_rests)
  | t :: ts, _, ⟨h1, ⟨N, h2⟩, h3⟩, hb => by
    subst h1
    obtain ⟨⟨h4, h5⟩, h6⟩ := hb t List.mem_cons_self
    have h7 := whilst_matched he hl hg h3 fun u hu => hb u (List.mem_cons_of_mem _ hu)
    subst h5
    exact .whilstTurn (R := places α) he (timely_all (W := W.frozen S) h4.can) h4.sees h6 h2 h7

/-- **REPEAT.** The condition is computed after the body, where the variables of the body are no longer visible.

題名: どの回も同じ本体と同じ条件を読み、抜ける所で何も読んでいないなら、書き並べた REPEAT は、書かれた REPEAT に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と、最後の回の前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `e` — 書かれた条件
* `p` — 書かれた本体
* `l` — 最後の回
* `ts` — その前の回 -/
theorem repeats_matched {e : Expr} {p : Code} {l : Turn (List Nat × Reading α)} {N : Scope} (he : e.Meets (.within rd)) (hp : Matched W S P rd wr Can (places α) Γ' p l.f l.after) (hv : l.after.vars = N ++ Γ'.vars)
    (hl : Judges W Can e { l.after with vars := Γ'.vars } l.c) (hg : l.g = .done) :
    ∀ {ts : List (Turn (List Nat × Reading α))} {Γ : Scene}, Turns Γ' Γ ts →
      (∀ t ∈ ts, Judges W Can e { t.after with vars := t.before.vars } t.c ∧ Matched W S P rd wr Can (places α) t.before p t.f t.after) →
      Matched W S P rd wr Can (places α) Γ (.repeats p e) (repeatsOf l ts) { l.after with vars := Γ'.vars }
  | [], _, h, _ => by
    cases h
    obtain ⟨h1, rfl⟩ := hl
    exact .repeatsLast (R := places α) hp hv he (timely_all (W := W.frozen S) h1.can) h1.sees (hg ▸ done_rests)
  | t :: ts, _, ⟨h1, ⟨N, h2⟩, h3⟩, hb => by
    subst h1
    obtain ⟨⟨h4, h5⟩, h6⟩ := hb t List.mem_cons_self
    have h7 := repeats_matched he hp hv hl hg h3 fun u hu => hb u (List.mem_cons_of_mem _ hu)
    subst h5
    exact .repeatsTurn (R := places α) h6 h2 he (timely_all (W := W.frozen S) h4.can) h4.sees h7

/-- **LOOP with one `IF c THEN BREAK; END IF`** among its own statements.

題名: どの回も同じ文と同じ条件を読み、抜ける所で何も読んでいないなら、書き並べた LOOP は、書かれた LOOP に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と、最後の回の前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `e` — 書かれた条件
* `p`、`q` — `IF e THEN BREAK` の前と後の文
* `l` — 最後の回
* `ts` — その前の回 -/
theorem loop_matched {e : Expr} {p q : Code} {l : Turn (List Nat × Reading α)} {N : Scope} (he : e.Meets (.within rd)) (hp : Matched W S P rd wr Can (places α) Γ' p l.f l.mid) (hv : l.mid.vars = N ++ Γ'.vars)
    (hl : Judges W Can e l.mid l.c) (hg : l.g = .done) :
    ∀ {ts : List (Turn (List Nat × Reading α))} {Γ : Scene}, Turns Γ' Γ ts →
      (∀ t ∈ ts, Judges W Can e t.mid t.c ∧ Matched W S P rd wr Can (places α) t.before p t.f t.mid ∧ Matched W S P rd wr Can (places α) t.mid q t.g t.after) →
      Matched W S P rd wr Can (places α) Γ (.loop (.seq p (.seq (.ifs e .leave .skip) q))) (loopOf l ts) { l.mid with vars := Γ'.vars }
  | [], _, h, _ => by
    cases h
    obtain ⟨h1, rfl⟩ := hl
    exact .loopLast (R := places α) hp hv he (timely_all (W := W.frozen S) h1.can) h1.sees (hg ▸ done_rests)
  | t :: ts, _, ⟨h1, ⟨N, h2⟩, h3⟩, hb => by
    subst h1
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hb t List.mem_cons_self
    have h8 := loop_matched he hp hv hl hg h3 fun u hu => hb u (List.mem_cons_of_mem _ hu)
    subst h5
    exact .loopTurn (R := places α) h6 he (timely_all (W := W.frozen S) h4.can) h4.sees h7 h2 h8

/-! ### What the reader writes has this shape

`Control.Loop.turns` is what a loop becomes. For the same places in every round it is `whilstOf`, `repeatsOf` or `loopOf`; the rounds that were read differ from it by what was read at each place. -/

/-- 意味: 場所で書いた繰り返しの、続ける 1 回。見えるものは、ここでは使わない。 -/
def turnAt (d : Control.Loop α) (A B : Flow α) : Turn α := ⟨{ vars := [] }, { vars := [] }, { vars := [] }, d.c, if d.want then d.out else d.back, if d.want then d.back else d.out, d.out, A, B⟩

/-- 意味: 場所で書いた繰り返しの、抜ける回。 -/
def lastAt (d : Control.Loop α) (A : Flow α) : Turn α := { turnAt d A (.stmt d.out .done) with r := d.back }

theorem turns_whilst {d : Control.Loop α} (h : d.want = false) (B : Flow α) : ∀ k, d.turns .done B k = whilstOf (lastAt d .done) (List.replicate k (turnAt d B .done))
  | 0 => by simp [Control.Loop.turns, Control.Loop.test, whilstOf, lastAt, turnAt, h, Flow.append]
  | k + 1 => by
    rw [List.replicate_succ, whilstOf, ← turns_whilst h B k]
    simp [Control.Loop.turns, Control.Loop.test, turnAt, h, Flow.append]

theorem turns_repeats {d : Control.Loop α} (h : d.want = true) (A : Flow α) : ∀ k, d.turns A .done k = repeatsOf (lastAt d A) (List.replicate k (turnAt d A .done))
  | 0 => by simp [Control.Loop.turns, Control.Loop.test, repeatsOf, lastAt, turnAt, h]
  | k + 1 => by
    rw [List.replicate_succ, repeatsOf, ← turns_repeats h A k]
    simp [Control.Loop.turns, Control.Loop.test, turnAt, h, Flow.append]

theorem turns_loop {d : Control.Loop α} (h : d.want = true) (A B : Flow α) : ∀ k, d.turns A B k = loopOf (lastAt d A) (List.replicate k (turnAt d A B))
  | 0 => by simp [Control.Loop.turns, Control.Loop.test, loopOf, lastAt, turnAt, h]
  | k + 1 => by
    rw [List.replicate_succ, loopOf, ← turns_loop h A B k]
    simp [Control.Loop.turns, Control.Loop.test, turnAt, h]

/-! ## FOR -/

theorem _root_.Flowtract.GoogleSql.Tree.Generates.reading {M : Meaning} (h : Generates M) (V : Values) : Generates (M.reading V) := by
  have h1 : ∀ f : Fn, f.name = generateName ∨ f.name = makeArrayName → f.variable? = none ∧ definition V.defs f = none := fun f hf => by
    have h2 : f.variable? = none := by unfold Fn.variable?; rcases hf with e | e <;> rw [e] <;> decide +kernel
    exact ⟨h2, by unfold definition; rw [ite_eq_right]; rintro ⟨_, _, h3⟩; rcases hf with e | e <;> rw [e] at h3 <;> revert h3 <;> decide +kernel⟩
  refine ⟨fun f t ds l res hf hs hd => ?_, fun f t vs res hf hs => ?_, fun f ps rs res hf hr => h.form _ _ _ _ hf hr.2.2⟩
  · simp only [Meaning.reading, (h1 f (.inl hf)).1, (h1 f (.inl hf)).2]
    exact h.value f t ds l res hf hs hd
  · simp only [Meaning.reading, (h1 f (.inr hf)).1, (h1 f (.inr hf)).2]
    exact h.makes f t vs res hf hs

theorem _root_.Flowtract.GoogleSql.Tree.Generates.define {M : Meaning} (h : Generates M) : ∀ ds : List (String × FunDef), Generates (M.define ds)
  | [] => h
  | _ :: ds => .reading (Generates.define h ds) _

/-- **The elements of the array, in their order.** That FOR over `UNNEST([…])` takes them in their order is what `Rows.elements` says; the documentation says that the order is defined there, and that it is this one is trusted.

題名: FOR が、定数の配列の要素を回すとき、行の並びは、いつも、その要素の並びである

変数:
* `W` — スクリプトの周り
* `N` — 関数の意味
* `m` — 状態
* `e` — 配列の式
* `t` — 要素の型
* `ls` — 要素の定数
* `us` — その値
* `fs` — 行の項目
* `K` — 要素を行にしたもの -/
theorem listed_elements {N : Meaning} (hN : Generates N) {m : Memory} {e : Expr} {t : Ty} {ls : List Lit} {us : List Value} {fs : List (String × Ty)} {K : List (List Value)} (h : e.listed = some (t, ls)) (hv : Lit.value?.all ls = some us)
    (hK : us.mapM (elementRow (match e.type with | .array (.struct _) => false | _ => true) fs.length) = some K) {r : Except Err (List (List Value))} (hr : W.Listed N m (.elements e fs) (some r)) : r = .ok K := by
  have hs : ∀ res, W.Eval N m e res ↔ res = .ok (some (.arr us)) := listed_settled (.reading (hN.define _) _) h hv _
  obtain ⟨x, h1, h2⟩ := hr
  cases x with
  | none => exact absurd ⟨_, (hs _).2 rfl⟩ h1
  | some x =>
    cases (hs x).1 h1
    have h3 : some r = (us.mapM (elementRow (match e.type with | .array (.struct _) => false | _ => true) fs.length)).map .ok := h2
    rw [hK] at h3
    exact Option.some.inj h3

/-- 題名: FOR の問い合わせが、`WITH OFFSET` の列の順に並べたものなら、行の並びは、いつも、読んだ定数の行の並びである

変数:
* `W` — スクリプトの周り
* `N` — 関数の意味
* `m` — 状態
* `q` — 問い合わせ
* `rs` — 読んだ行 -/
theorem listed_sorted {N : Meaning} (hN : Generates N) {m : Memory} {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) {hd : Head} {i : Scan} {is : List OrderItem} (hq : q.scan = .orderBy hd i is) :
    ∃ K, rs.mapM RoundRow.values = some K ∧ ∀ r, W.Listed N m (.query q true) (some r) → r = .ok K := by
  have hM : Generates (m.meaning N) := .reading (hN.define _) _
  obtain ⟨K, h1, A, h2, h3, h4⟩ := rounds_read (x := .mk (m.tables.tables (W.before m.tables N)) []) (o := .empty) hM h
  refine ⟨K, h1, fun r hr => ?_⟩
  obtain ⟨x, h5, h6⟩ := hr
  cases x with
  | none => exact absurd ⟨_, h2.2⟩ h5
  | some x =>
    obtain ⟨l, rfl, _⟩ := h2.1 x h5
    cases h4 ⟨hd, i, is, hq⟩ _ h5
    have h7 : some r = (A.mapM (Asn.vals · (q.output.map (·.2.id)))).map .ok := h6
    rw [h3] at h7
    exact Option.some.inj h7

/-- **Where no order is said.** A query without ORDER BY that takes some of the fields only is written as `Rows.query q false`, and the reference lets its rows come in any order. So the rounds follow only where there is no
order to speak of; for more than one row the premise of `each_matched` is not met, and the order is not proved.

題名: ORDER BY の無い FOR の問い合わせでも、行が 1 つ以下なら、行の並びは、いつも、読んだ定数の行の並びである

変数:
* `W` — スクリプトの周り
* `N` — 関数の意味
* `m` — 状態
* `q` — 問い合わせ
* `rs` — 読んだ行 -/
theorem listed_short {N : Meaning} (hN : Generates N) {m : Memory} {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) (h1 : rs.length ≤ 1) :
    ∃ K, rs.mapM RoundRow.values = some K ∧ ∀ r, W.Listed N m (.query q false) (some r) → r = .ok K := by
  obtain ⟨K, h2, h3⟩ := rounds_ev (T := m.tables.tables (W.before m.tables N)) (.reading (hN.define _) m.values) h
  refine ⟨K, h2, fun r hr => ?_⟩
  obtain ⟨L, rfl, h4⟩ := (h3 r).1 hr
  have h5 := (each_mapM.1 h2).length
  match K, h5 with
  | [], _ => rw [List.perm_nil.1 h4]
  | [k], _ => rw [List.perm_singleton.1 h4]
  | _ :: _ :: _, h5 => simp only [List.length_cons] at h5; omega

/-- 意味: 読んだ文 `o` が、項目が `fs` の変数 `x` に、定数の行を入れるものなら、その行。 -/
def filled? (x : String) (fs : List (String × Ty)) : Original → Option (List Value)
  | .set a => if a.tables = [x] ∧ a.cols.map (·.type) = [.struct fs] then (Original.set a).round.bind RoundRow.values else none
  | _ => none

theorem filled_ok {x : String} {fs : List (String × Ty)} {o : Original} {row : List Value} (h : filled? x fs o = some row) :
    ∃ a, o = .set a ∧ a.tables = [x] ∧ a.cols.map (·.type) = [.struct fs] ∧ ∃ y, (Original.set a).round = some y ∧ y.values = some row := by
  unfold filled? at h
  split at h
  · split at h
    · rename_i h1
      obtain ⟨y, h2, h3⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨_, rfl, h1.1, h1.2, y, h2, h3⟩
    · cases h
  · cases h

/-- **FOR**, round by round.

題名: 行ごとに、変数に行を入れ、同じ本体を読むなら、書き並べた FOR は、書かれた FOR に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ`、`Γ'` — 前と後に見えるもの
* `Can` — 場所ごとの、選べる意味
* `x` — 行の変数の名前
* `rows` — 書かれた行の並び
* `t` — 行の、SQL の型
* `p` — 書かれた本体
* `rs` — 読んだ回 -/
theorem each_matched {x : String} {rows : Rows} {t : Core.SqlType} {p : Code} {rs : List (Round (List Nat × Reading α))} (hu : rows.Uses rd)
    (hr : ∀ N m r, W.At m N → (W.frozen S).Listed N m rows (some r) → r = .ok (rs.map (·.row))) (ht : (Ty.struct rows.fields).sql? = some t) (hy : t.storedAsIs = true) (hx : x ∉ Γ.vars.map (·.1)) (hP : P x = true)
    (hl : Linked Γ' Γ rs) (hf : ∀ r ∈ rs, filled? x rows.fields r.a.2.stmt = some r.row)
    (hp : ∀ r ∈ rs, Matched W S P rd wr Can (places α) (r.scene x (.struct rows.fields)) p r.f r.after) : Matched W S P rd wr Can (places α) Γ (.each x rows p) (turnsOf rs) Γ' :=
  .each hu hr ht hy hx hP hl (fun r h => by
    obtain ⟨a, h1, h2, h3, y, h4, h5⟩ := filled_ok (hf r h)
    exact ⟨a, h1, h2, h3, fun N T => (round_ev h4 h5 _).2 rfl⟩) hp

/-- 題名: 行の無い FOR では、本体を読まず、行の問い合わせだけを読んでよい

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書くテーブルの名前と内容の条件
* `Γ` — 前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `x` — 行の変数の名前
* `rows` — 書かれた行の並び
* `t` — 行の、SQL の型
* `p` — 書かれた本体
* `as` — 読んだ問い合わせの場所
* `ls` — 読んだ問い合わせ -/
theorem unturned_matched {x : String} {rows : Rows} {t : Core.SqlType} {p : Code} {as : List (List Nat × Reading α)} {ls : List Command} (hu : rows.Uses rd)
    (hr : ∀ N m r, W.At m N → (W.frozen S).Listed N m rows (some r) → r = .ok []) (ht : (Ty.struct rows.fields).sql? = some t) (hy : t.storedAsIs = true) (hx : x ∉ Γ.vars.map (·.1)) (hP : P x = true) (hs : Γ.saved = none)
    (hc : ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone)) (hl : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c)
    (hks : ∀ c ∈ ls, c.writes ++ c.dropped = []) (hq : Reads (places α) Γ P as ls) : Matched W S P rd wr Can (places α) Γ (.each x rows p) (as.foldr .stmt .done) Γ := by
  have h := idle_before (idle_matched (rd := rd) hs hc hl hks hq) (Matched.each (rs := []) (p := p) (Γ' := Γ) hu hr ht hy hx hP rfl nofun nofun)
  rwa [show turnsOf ([] : List (Round (List Nat × Reading α))) = .done from rfl, flow_append_done] at h

end Flowtract.GoogleSql.Tree.Reference
