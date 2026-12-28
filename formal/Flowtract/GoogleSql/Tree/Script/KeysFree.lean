import Flowtract.GoogleSql.Tree.Script.Free
import Flowtract.GoogleSql.Tree.Script.KeysRun
import Flowtract.GoogleSql.Tree.Script.KeysStand
import Flowtract.GoogleSql.Tree.Script.OnlyTrue

/-!
# Flowtract.GoogleSql.Tree.Script.KeysFree — a run in which rows expire passes the checks also on the rows as they are

In a run of `Script.Free` a check may pass only because its scans missed rows. Where no permitted run fails, the check passes also on the rows that are there (`Script.Free.near`): it has an outcome on them
(`check_runs`), and an error would be one of a permitted run. So everything `KeysStand` says of `Script.Near` holds of a run in which rows go at any moment.

意味: 行が期限で消える実行でも、どの実行にもエラーが許されないなら、キーの確認は、行を在るとおりに読んでも通ること。
-/

namespace Flowtract.GoogleSql.Tree

open Core

/-- 意味: 文 `c` がキーの確認で、読むテーブルのどれにも、`T` に内容かエラーがあり、どの行にも、確認が知る、値の意味を持つ列の値があること。 -/
def Command.Answerable (T : Tables) (c : Command) : Prop := ∃ (s : Scope) (n : String) (cols : List (String × Option Ty)) (k : TableKey), s.checkOf n cols k = some c ∧ Valued T n cols ∧
  ∀ r, k.refers = some r → ∀ pcols, s.columns? r.1 = some pcols → Valued T r.1 pcols

section
variable (D : Decls) (W : String → World) (E : String → Option Bool) (S : String → Tables) (A : Wear)

/-- 意味: 行がどこで消える実行にも、エラーが許されないこと。成立した検証から言えるはずだが、まだつないでいない（docs/completion-plan.md 5.17）。 -/
def Script.Safe (st : State) (C : Shapes) (xs : List Timed) : Prop := ∀ st1 e, ¬ Script.Free D W E S A st C xs (st1, some e)

/-- 意味: 実行がキーの確認に着くとき、確認の読むテーブルのどれにも内容があり、どの行にも、確認が知る列の値があること（`Command.Answerable`）。 -/
def Script.Shown (st : State) (C : Shapes) (xs : List Timed) : Prop :=
  ∀ ws x ys st1, xs = ws ++ x :: ys → Script.Free D W E S A st C ws (st1, none) → x.read.unguarded.IsCheck → x.read.unguarded.Answerable (st1.tables (S x.node))
end

/-- 意味: 時点 `ks` のどれかに、スクリプトの外に在る内容。 -/
def everSeen (S : String → Tables) (ks : List String) : Meaning → Tables := fun _ n r => ∃ k ∈ ks, S k n r

variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear}

theorem Command.free_whole {M : Meaning} {now : Int} {L : String → Option Fading} {T : Tables} {c : Command} {res} (h : Command.Ev M T c res) : c.Free M now L T res :=
  ⟨fun _ => true, id, c, T, (Command.rename_id c).symm, Command.only_true c, ⟨fun _ _ _ h => .inl h, fun _ h => h, fun _ _ => .rfl⟩, fun _ _ _ h => h, h⟩

/-- A check that a run passes, on the rows as they are: it has an outcome there. -/
theorem check_whole {M : Meaning} (hM : CheckGiven M) {T T' : Tables} {base : String → String} {c c' : Command} {rs} (e : c = c'.rename base) (hi : ∀ m ∈ c'.itself, ∀ r, T' m r → T (base m) r)
    (h : Command.Ev M T' c' (.ok rs)) (ha : c.unguarded.Answerable T) : ∃ res, Command.Ev M T c res := by
  obtain ⟨s, n, cols, k, hc, h1, h2⟩ := ha
  obtain ⟨q, hq⟩ := checkOf_assert hc
  obtain ⟨res, hr⟩ := check_runs hM hc h1 h2
  cases c with
  | gated f b =>
    cases c' <;> cases e
    cases h with
    | taken a b _ => exact ⟨res, .taken (hi _ List.mem_cons_self _ a) b hr⟩
    | shut a b _ _ =>
      have hq : Command.rename base _ = .assert q := hq
      exact ⟨.ok [], .shut (ts := []) (hi _ List.mem_cons_self _ a) b (by rw [hq]; rfl) .nil⟩
  | _ => exact ⟨res, hr⟩

theorem Script.Safe.rest {st st1 st2 : State} {C C1 : Shapes} {x : Timed} {xs : List Timed} (h : Script.Safe D W E S A st C (x :: xs)) (a : A.Dated C st (S x.node)) (b : A.Meets S st x)
    (c : Step.Free D W E S A st C x (.ok (st1, C1))) (d : A.Dated C1 st1 (S x.node)) (e : A.Gap W C1 x st1 st2) : Script.Safe D W E S A st2 C1 xs :=
  fun _ _ hr => h _ _ (.next a b c d e hr)

theorem Script.Shown.rest {st st1 st2 : State} {C C1 : Shapes} {x : Timed} {xs : List Timed} (h : Script.Shown D W E S A st C (x :: xs)) (a : A.Dated C st (S x.node)) (b : A.Meets S st x)
    (c : Step.Free D W E S A st C x (.ok (st1, C1))) (d : A.Dated C1 st1 (S x.node)) (e : A.Gap W C1 x st1 st2) : Script.Shown D W E S A st2 C1 xs :=
  fun ws y ys st3 hx hr => h (x :: ws) y ys st3 (by rw [hx]; rfl) (.next a b c d e hr)

theorem Went.untouched {M : Meaning} {T : Tables} {st st' : State} {c : Command} (h : Went M T st c st') {n : String} (h1 : n ∉ c.writes) (h2 : n ∉ c.dropped) : st'.lookup n = st.lookup n := by
  cases h with
  | wrote => exact zip_untouched h1
  | same => rfl
  | dropped h =>
    subst h
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun h => h2 (List.mem_singleton.2 h)]

/-- **A run in which rows expire passes every check also on the rows as they are.**

題名: 行がどこで消える実行にもエラーが許されないなら、エラーなく終わったどの実行でも、キーの確認は、行を在るとおりに読んでも通る

変数:
* `D` — 宣言
* `W`、`S` — 文の名前ごとの、時点と、スクリプトの外の内容
* `E` — テーブルが在るかどうか
* `A` — どのテーブルの行が期限で消えうるか
* `gone` — スクリプトが書いた後に、行が期限で消えうるテーブル
* `still` — どの文も書かず、消さないテーブル。その行が期限で消えることは、文ごとの外の内容 `S` に含まれる
* `ks` — 文の名前
* `xs` — 読んだ文
* `st`、`C` — 最初の文の前の状態
* `st'` — 後の状態 -/
theorem Script.Free.near {gone still ks : List String} (hD : ∀ w n, CheckGiven (meaning D w n)) (hg : ∀ n, A.age n ≠ .never → n ∈ gone ∨ n ∈ still) :
    ∀ {xs : List Timed} {st st' : State} {C : Shapes}, (∀ x ∈ xs, x.node ∈ ks) → (∀ x ∈ xs, ∀ n ∈ still, n ∉ x.read.writes ∧ n ∉ x.read.dropped) → (∀ n ∈ still, st.lookup n = none) →
      Script.Safe D W E S A st C xs → Script.Shown D W E S A st C xs → Script.Free D W E S A st C xs (st', none) →
      Script.Near (everSeen S ks) gone still st (xs.map fun x => (meaning D (W x.node) x.node, x.read)) st'
  | [], _, _, _, _, _, _, _, _, h => by cases h; exact .done
  | x :: xs, st, st', C, hk, hs, h0, safe, shown, h => by
    cases h with
    | next a b c d e hr =>
      rename_i st1 C1 st2
      have went : Went (meaning D (W x.node) x.node) (S x.node) st x.read st1 := ?went
      have out : ∀ n ∈ still, st1.lookup n = none := fun n hn => (went.untouched (hs x List.mem_cons_self n hn).1 (hs x List.mem_cons_self n hn).2).trans (h0 n hn)
      have fade : Fades gone st1 st2 := ?fade
      refine .next (T := S x.node) (st1 := st1) (fun n rows h => ⟨meaning D (W x.node) x.node, x.node, hk x List.mem_cons_self, h⟩) (hs x List.mem_cons_self) went fade
        (Script.Free.near hD hg (fun y hy => hk y (List.mem_cons_of_mem _ hy)) (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (fun n hn => ((fade n).resolve_right fun ⟨_, _, _, _, h, _⟩ => by rw [out n hn] at h; cases h).trans (out n hn)) (safe.rest a b c d e) (shown.rest a b c d e) hr)
      case went =>
        cases c with
        | idle h => exact step_went h.ev
        | run hc h =>
          split
          · rename_i hsh
            refine .same fun q e => ?_
            have : x.read.target? = none := by
              generalize x.read = c at e
              cases c <;> first | cases e | skip
              all_goals first | rfl | (rename_i b; have e : b = .assert q := e; subst e; rfl)
            simp [Wear.shares, this] at hsh
          · obtain ⟨p, base, c', T', e1, -, -, hi, hev⟩ := h
            refine .wrote e1 hi hev fun hck => ?_
            obtain ⟨res, h1⟩ := check_whole (hD _ _) e1 hi hev (shown [] x xs st rfl .done hck)
            cases res with
            | ok rs => exact ⟨rs, h1⟩
            | error e => exact absurd (.stop a b (.fail hc (Command.free_whole h1))) (safe st e)
      case fade =>
        unfold Wear.Gap at e
        split at e
        · exact e ▸ .refl
        · intro n
          rcases e n with h | ⟨f, rows, rows', h1, h2, h3, lost, h4, -⟩
          · exact .inl h
          · refine .inr ⟨(hg n fun h0 => ?_).resolve_right fun hn => (by rw [out n hn] at h2; cases h2), rows, rows', lost, h2, h3, h4⟩
            unfold Wear.now at h1
            rw [h2, Option.isSome_some, ite_eq_left rfl, h0] at h1
            obtain ⟨cols, -, h1⟩ := Option.bind_eq_some_iff.1 h1
            cases h1

end Flowtract.GoogleSql.Tree
