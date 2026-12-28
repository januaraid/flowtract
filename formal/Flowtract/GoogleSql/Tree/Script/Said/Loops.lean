import Flowtract.GoogleSql.Tree.Script.Said.Checks
import Flowtract.GoogleSql.Tree.Script.Listed

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Loops — WHILE, REPEAT, LOOP and FOR, from what was read

The reader writes a loop out for a number of rounds. Every round is read for itself, so every round has its own scene; what the forms ask is that each of them reads the same written condition and the same written body.

* `whilst_matched`, `repeats_matched`, `loop_matched` — the three loops with one test. No bound on the rounds is assumed: behind the last round that was read stands RAISE, so a run that would go on fails there.
* `each_matched` — FOR: the rounds are the rows. `listed_unnested` and `listed_sorted` have the premise on the rows for the queries the reader accepts: UNNEST of an array of constants without ORDER BY, whatever it selects of the elements,
  taken in their order, and a query ordered by the offset.
* `unturned_matched` — FOR without a row: the body is not read; what is read is the query, which is there to give no row.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd : String → Prop} {wr : Writes} {Γ Γ' : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-! ## Where a loop ends

For the statement that leaves a loop (`Shape.leave`, `Control.Loop.out`) nothing is read: `ItemKind.passed` gives no command. So `.done` stands there. -/

theorem done_rests (v : State × Nat) : (readsAny Can (places α) W.there S).Ends .done v (.on v) := rfl

/-- 題名: 読み飛ばす場所（繰り返しを抜ける所、ブロックの終わり）のために読む文は、無い

変数:
* `env`、`s` — 読むための設定と、その場所の前に見えるもの
* `it` — その場所
* `m`、`read` — 解析器の答えと、その読み方
* `os`、`t` — 読んだ文と、後に見えるもの -/
theorem leave_empty {env : Env} {s t : Tree.Scope} {it : Script.Item} {m : Proto.Msg} {read : Proto.Msg → V (RawStmt × List (Col × String))} {os : List Original} (hk : it.kind = .passed false)
    (h : it.steps env s m read = .ok (os, t)) : os = [] ∧ t = s := by
  unfold Script.Item.steps at h
  rw [hk] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- **Nothing is read where a loop is left.** `turns_whilst` and the two beside it give `.stmt d.out .done` as the last part of what the reader writes; read with no statement for that place, it is `.done`, which `whilst_matched`,
`repeats_matched` and `loop_matched` ask of `l.g`.

題名: 抜ける場所のために読んだ文が無ければ、そこを読んだものは、何もしない

変数:
* `M`、`u` — 読まない部分に置く意味と、条件の下にあること
* `a` — 抜ける場所
* `r` — 読んだもの -/
theorem out_rests {M : Meaning} {u : Bool} {a : α} {r : Flow (Reading α)} (h : (Flow.stmt a .done).Reads M u [[]] r) : r = .done := by
  cases h with
  | stmt h => cases h; rfl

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

`Control.Loop.turns` is what a loop becomes. For the same places in every round it is `whilstOf`, `repeatsOf` or `loopOf`; the rounds that were read differ from it by what was read at each place. The place where the loop is left gives
nothing (`leave_empty`, `out_rests`). **No theorem says yet** that what was read in all rounds of a delivered translation comes from one written condition and one written body; the forms have it as a premise on every round. -/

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

/-- 意味: 要素の列 `c` から計算する式が、`c` のフィールドを取り出すだけなら、そのフィールド。 -/
def picked? (c : Col) : Expr → Option Pick
  | .getField _ (.col d false) i => if d.id = c.id then some (.field i) else none
  | _ => none

/-- 意味: 出力の列 `o` が要素の列 `c` から選ぶもの。`cs` は、計算する列。 -/
def pickOf (c : Col) (cs : List (Col × Expr)) (o : Col) : Option Pick :=
  match (cs.map fun x => (x.1.id, x.2)).lookup o.id with
  | some e => picked? c e
  | none => if o.id = c.id then some .whole else none

/-- 意味: 読んだ問い合わせが、`ORDER BY` の無い `SELECT … FROM UNNEST(e)` で、要素かそのフィールドを選ぶだけのものなら、書かれた FOR の行。 -/
def unnested? (q : Stmt) : Option Rows := match q.scan with
  | .project _ cs (.array _ none [e] [c] none none false) => (q.output.mapM fun o => (pickOf c cs o.2).map fun p => (o.1, o.2.type, p)).map (.elements e)
  | _ => none

theorem cell_picked {c : Col} {cs : List (Col × Expr)} {t : Ty} {l : Lit} {v : Value} {o : Col} {w : Ty × Lit} {p : Pick} (h : cellAt c cs t l o = some w) (hp : pickOf c cs o = some p) (hv : l.value? = some v) :
    w.2.value? = p.of v := by
  unfold cellAt at h
  unfold pickOf at hp
  split at h
  · rename_i e he
    rw [he] at hp
    dsimp only at hp
    unfold picked? at hp
    split at hp
    · rename_i t0 d i
      split at hp
      · rename_i hd
        cases hp
        simp only [Expr.fieldAt, hd, ite_true] at h
        split at h
        · rename_i fs ls
          obtain ⟨f, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨l1, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
          obtain ⟨xs, h5, rfl⟩ := Option.map_eq_some_iff.1 (by simpa only [Lit.value?] using hv : (Lit.value?.all ls).map (fun vs => some (.struct vs)) = some v)
          obtain ⟨u, h6, h7⟩ := (all_value.1 h5).get h3
          exact h7.trans h6.symm
        · cases h
      · cases hp
    · cases hp
  · rename_i he
    rw [he] at hp
    split at h
    · rename_i e
      simp only [e, ite_true] at hp
      cases h; cases hp; exact hv
    · cases h

theorem row_picked {c : Col} {cs : List (Col × Expr)} {t : Ty} {l : Lit} {v : Value} (hv : l.value? = some v) : ∀ {out : List (String × Col)} {r : RoundRow} {fs : List (String × Ty × Pick)},
    Each (fun p z => (cellAt c cs t l p.2).map (variableKey p.1, ·) = some z) out r → Each (fun (o : String × Col) f => (pickOf c cs o.2).map (fun p => (o.1, o.2.type, p)) = some f) out fs →
      r.values = elementRow (fs.map (·.2.2)) v
  | [], [], [], _, _ => rfl
  | p :: out, z :: r, f :: fs, h, hf => by
    obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 h.1
    obtain ⟨k, h2, rfl⟩ := Option.map_eq_some_iff.1 hf.1
    have h3 := row_picked hv h.2 hf.2
    unfold RoundRow.values elementRow at h3 ⊢
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, h3, ← cell_picked h1 h2 hv]

theorem mapM_each {β γ δ : Type} {f : β → Option δ} {g : γ → Option δ} : ∀ {l : List β} {m : List γ}, Each (fun a b => f a = g b) l m → l.mapM f = m.mapM g
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.mapM_cons, List.mapM_cons, h.1, mapM_each h.2]

/-- **The elements of the array, in their order**, for whatever the query selects of them. That FOR takes them in their order is what `Rows.elements` says, on the trusted reading of the documentation that is stated there; what is proved is
that the rounds that were read are these rows, in this order.

題名: FOR が、ORDER BY の無い `SELECT … FROM UNNEST(e)` の行を回すとき、要素かそのフィールドのどれを選んでも、行の並びは、いつも、読んだ定数の行の並びである

変数:
* `W` — スクリプトの周り
* `N` — 関数の意味
* `m` — 状態
* `q` — 問い合わせ
* `rs` — 読んだ行
* `rows` — 書かれた FOR の行 -/
theorem listed_unnested {N : Meaning} (hN : Generates N) {m : Memory} {q : Stmt} {rs : List RoundRow} {rows : Rows} (h : q.rounds = some rs) (hq : unnested? q = some rows) :
    ∃ K, rs.mapM RoundRow.values = some K ∧ ∀ r, W.Listed N m rows (some r) → r = .ok K := by
  obtain ⟨out, scan, ar⟩ := q
  unfold Stmt.rounds at h
  unfold unnested? at hq
  dsimp only at h hq
  split at hq
  · rename_i hd cs g e c
    dsimp only at h
    obtain ⟨t, ls, us, vs, h0, h1, h2, -⟩ := roundsFrom_values N (.mk (fun _ _ => False) []) .empty h
    obtain ⟨fs, h3, rfl⟩ := Option.map_eq_some_iff.1 hq
    unfold roundsFrom at h
    rw [h0] at h
    dsimp only [Option.bind_some] at h
    split at h
    · have h4 : rs.mapM RoundRow.values = us.mapM (elementRow (fs.map (·.2.2))) := mapM_each (each_imp (fun r _ v _ ⟨l, h6, h5⟩ => by
        obtain ⟨tls, _, h7⟩ := Option.bind_eq_some_iff.1 h6
        exact row_picked h5 (each_mapM.1 h7) (each_mapM.1 h3)) (each_via (each_mapM.1 h) (all_value.1 h1)))
      refine ⟨vs, h2, fun r hr => ?_⟩
      have hs : ∀ res, W.Eval N m e res ↔ res = .ok (some (.arr us)) := listed_settled (.reading (hN.define _) _) h0 h1 _
      obtain ⟨x, h5, h6⟩ := hr
      cases x with
      | none => exact absurd ⟨_, (hs _).2 rfl⟩ h5
      | some x =>
        cases (hs x).1 h5
        have h7 : some r = (us.mapM (elementRow (fs.map (·.2.2)))).map .ok := h6
        rw [← h4, h2] at h7
        exact Option.some.inj h7
    · cases h
  · cases hq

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
