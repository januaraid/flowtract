import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceTime — whether the time matters to a statement is seen from the functions it calls

A statement to which the time does not matter needs one meaning only. `World.Timeless` asks of a statement that what it can do at any time it can do under one meaning. This file derives it: if two meanings agree on every function but those of a set `p`, a statement that calls none of `p`
has the same outcomes under both (`Expr.Ev.still` and `Command.Ev.still`, with the question `Asks.still`).

* `Asks.still p rd` — the statement calls no function of `p`, at any depth, and reads tables of `rd` only.
* `AsksTime F` — **the set `p` for the time**, computed: the functions that ask for the current time by the table of the product (`nowKind?`), a conversion with a format (`$cast_format`, which fills in the current year
  and month), and every function the script defines whose body calls one of these, through any number of definitions. `Reaches` is the same for any other set, so that others can be
  added. Nothing of the table is missing (`nowKind_complete`, `meaning_agrees` in `Script.ReferenceClock`). **What it leaves out**: what may differ between two statements for another reason than the clock. That is
  * a function answered by a contract (`Decls.extern?`): what stands behind it can change at any moment;
  * a function whose result rests on something beside its arguments, as `Core.BuiltinFn.rests` lists it: SESSION_USER (the user), the functions that use a key of Cloud KMS, the rules of a named time zone, the version of the
    engine, and what the documentation leaves open.
  **For a statement that calls one of these, also through a function of the script, `World.Agrees (AsksTime F)` must not be assumed**: whoever uses it puts them into the base of `Reaches`, or gives the statement the
  meaning of its own time (`timely_all`).
* `World.Agrees p rd S` — the premise on the world: at any time the meaning differs only on `p`, and what is read of what was there before has the same content.
* `timeless_eval`, `timeless_given`, `timeless_step` — for a condition, an assigned value and a statement on tables. With `World.Timeless.timely` they give the premises of `Matched`. A statement that calls one of `p` needs none
  of this: all meanings of a time are open to its place (`timely_all`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: `p` に当たる関数の呼び出しがどこにも無く、読むテーブルの名前が、どれも `rd` に当たること。 -/
def Asks.still (p : Fn → Prop) (rd : String → Prop) : Asks := { Asks.within rd with call := fun f _ _ => ¬ OrInside p f }

/-- 意味: `M` で許される関数の結果が、`p` に当たらない関数では、どれも `M'` でも許され、関数のほかの意味が同じであること。 -/
structure Meaning.Agrees (p : Fn → Prop) (M M' : Meaning) : Prop where
  own : ∀ f : Fn, ¬ p f.inside
  scalar : ∀ f ps t vs r, ¬ OrInside p f → M.scalar f ps t vs r → M'.scalar f ps t vs r
  form : M'.form = M.form
  cast : M'.cast = M.cast
  agg : M'.agg = M.agg
  win : M'.win = M.win
  pos : M'.pos = M.pos
  tvf : M'.tvf = M.tvf
  apart : M'.apart = M.apart
  inside : M'.inside = M.inside

theorem Meaning.Agrees.follows {p : Fn → Prop} {rd : String → Prop} {M M' : Meaning} (h : M.Agrees p M') : M.Follows (.still p rd) M' where
  scalar f t _ vs r hf _ hr := h.scalar f _ t vs r hf hr
  form _ _ _ _ _ _ hr := h.form ▸ hr
  apart _ _ _ _ hr := h.apart ▸ hr
  inside f _ _ _ hf hr := ⟨h.inside ▸ hr, fun hi => by
    generalize he : f.inside = g at hi
    cases hi with
    | self hp => exact h.own f (he ▸ hp)
    | inside hp => exact hf (Fn.inside_inj he ▸ hp)⟩
  cast _ _ _ _ _ _ hr := h.cast ▸ hr
  agg _ _ _ _ _ hr := h.agg ▸ hr
  win _ _ _ _ _ _ _ hr := h.win ▸ hr
  pos _ _ _ _ _ _ _ _ _ hr := h.pos ▸ hr
  framed _ _ _ _ _ _ _ hr := h.agg ▸ hr
  tvf _ _ _ _ _ _ _ _ hr := h.tvf ▸ hr

/-! ### Functions of the script -/

/-- 意味: スクリプトが定義した関数のうち、`p` に当たらないものの本体のどこにも、`p` に当たる関数の呼び出しが無いこと。後から置き換えられた定義も数える。 -/
def DefsAvoid (p : Fn → Prop) (ds : List (String × FunDef)) : Prop := ∀ x ∈ ds, ∀ f d, definition [x] f = some d → ¬ p f → d.body.Meets (.still p fun _ => True)

/-- 意味: `base` に当たる関数か、本体が、そのような関数を、いくつの定義を通してでも呼ぶ、スクリプトの関数。 -/
inductive Reaches (base : Fn → Prop) (ds : List (String × FunDef)) : Fn → Prop
  | base {f : Fn} : base f → Reaches base ds f
  | body {x : String × FunDef} {f g : Fn} {d : FunDef} : x ∈ ds → definition [x] f = some d → ¬ d.body.Meets (.still (· = g) fun _ => True) → Reaches base ds g → Reaches base ds f

theorem OrInside.one {p : Fn → Prop} {f : Fn} (h : OrInside p f) : ∃ g, p g ∧ OrInside (· = g) f := by
  induction h with
  | self h => exact ⟨_, h, .self rfl⟩
  | inside _ ih => obtain ⟨g, h1, h2⟩ := ih; exact ⟨g, h1, .inside h2⟩

/-- 題名: `base` の関数か、定義を通してそれを呼ぶ関数、のどれでもない関数の本体は、そのような関数を呼ばない

変数:
* `base` — 関数の集まり
* `ds` — スクリプトが定義した関数 -/
theorem reaches_avoid (base : Fn → Prop) (ds : List (String × FunDef)) : DefsAvoid (Reaches base ds) ds := fun _ hx _ d hd hf =>
  Expr.Meets.of (A := fun g : { g // Reaches base ds g } => .still (· = g.1) fun _ => True)
    ⟨fun _ _ _ h hr => have ⟨g, h1, h2⟩ := hr.one; h ⟨g, h1⟩ h2, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ => trivial⟩ d.body
    fun g => Classical.byContradiction fun h => hf (.body hx hd h g.2)

/-- 意味: 現在の時刻を使う関数か、書式を指定した変換か、定義を通してそれを呼ぶ、スクリプトの関数。 -/
def AsksTime (ds : List (String × FunDef)) : Fn → Prop := Reaches (fun f => f.variable? = none ∧ ((nowKind? f.name).isSome = true ∨ f.name = castFormatName)) ds

/-- 題名: 関数の中の一部だけを表す名前は、時刻を使う関数の名前ではない

変数:
* `ds` — スクリプトが定義した関数
* `f` — 関数 -/
theorem asksTime_own (ds : List (String × FunDef)) (f : Fn) : ¬ AsksTime ds f.inside := by
  intro h
  generalize he : f.inside = g at h
  cases h with
  | base h => subst he; obtain ⟨n, hn⟩ := Fn.inside_variable f; rw [hn] at h; cases h.1
  | body _ hd => subst he; rw [definition_inside] at hd; cases hd

theorem Apart.agrees {M M' : Meaning} (ha : M'.apart = M.apart) (hi : M'.inside = M.inside) {a s : Expr} (h : Apart M a s) : Apart M' a s := by
  induction h with
  | sub => exact .sub
  | operand hk _ ih => exact .operand hk ih
  | extern h => exact .extern (ha ▸ h)
  | inside h => exact .inside (hi ▸ h)
  | call hm _ ih => exact .call hm ih
  | cast _ ih => exact .cast ih
  | makeStruct hm _ ih => exact .makeStruct hm ih
  | getField _ ih => exact .getField ih
  | withExpr _ ih => exact .withExpr ih

theorem Meaning.Agrees.reading {p : Fn → Prop} {M M' : Meaning} (h : M.Agrees p M') {V : Values} (hd : DefsAvoid p V.defs) : (M.reading V).Agrees p (M'.reading V) where
  own := h.own
  scalar f ps t vs r hf := by
    have ok : ∀ {g d}, definition V.defs g = some d → ¬ p g → d.body.Meets (.still p fun _ => True) := fun h1 h2 => have ⟨x, h3, h4⟩ := definition_mem h1; hd x h3 _ _ h4 h2
    simp only [Meaning.reading]
    split
    · refine Or.imp_right fun ⟨g, is, h1, h2, h3⟩ => ⟨g, is, h1, h2, ?_⟩
      have hg : ¬ p g := fun hg => hf (h1 ▸ .inside (.self hg))
      split at h3
      · rename_i d hd1
        obtain ⟨e, h4, q, h5, h6, h7, h8⟩ := h3
        have h9 := h5.still h.follows (ok hd1 hg)
        exact ⟨e, h4, q, h9.1, h6, h7, h8.still h.follows _ (.plain fun _ _ _ h => h) h9.2⟩
      · exact ⟨h.inside ▸ h3.1, h.scalar f ps t vs r hf h3.2⟩
    · split
      · rename_i d hd1
        exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.still h.follows _ (.plain fun _ _ _ h => h) (ok hd1 fun hp => hf (.self hp))⟩
      · exact h.scalar f ps t vs r hf
  form := by simp only [Meaning.reading, h.form]
  cast := h.cast
  agg := h.agg
  win := h.win
  pos := h.pos
  tvf := h.tvf
  apart := by simp only [Meaning.reading, h.apart]
  inside := by
    funext f is
    simp only [Meaning.reading, h.inside]
    split
    · exact propext ⟨fun ⟨q, h1, h2⟩ => ⟨q, h1.agrees h.apart.symm h.inside.symm, h2⟩, fun ⟨q, h1, h2⟩ => ⟨q, h1.agrees h.apart h.inside, h2⟩⟩
    · rfl

theorem Meaning.Agrees.define {p : Fn → Prop} {M M' : Meaning} (h : M.Agrees p M') : ∀ {F : List (String × FunDef)}, DefsAvoid p F → (M.define F).Agrees p (M'.define F)
  | [], _ => h
  | _ :: _, hd => (h.define fun x hx => hd x (List.mem_cons_of_mem _ hx)).reading fun _ hx => by cases List.mem_singleton.1 hx; exact hd _ List.mem_cons_self

namespace Reference

variable {W : World} {F : List (String × FunDef)} {p : Fn → Prop} {rd : String → Prop} {S : Meaning → Tables} {M : Meaning}

/-- **The premise on the world**: what is read of what was there before the script, and all functions but those of `p`, do not depend on the time. That is a fact about them; the statement itself is looked at by
`Asks.still`. Views and tables whose names are not of `rd` may depend on the time.

意味: 既定の時間帯を設定していないどの状態の、どの時刻でも、関数の意味が `M` と違うのは `p` に当たる関数だけで、`rd` の名前の内容 `S` が、`M` のときの内容であること。 -/
def World.Agrees (W : World) (p : Fn → Prop) (rd : String → Prop) (S : Meaning → Tables) (M : Meaning) : Prop :=
  ∀ m N, m.zone = none → W.At m N → N.Agrees p M ∧ ∀ n r, rd n → S N n r → S M n r

theorem tables_agree {N : Meaning} {st : State} (h : ∀ n r, rd n → S N n r → S M n r) : ∀ n r, rd n → st.tables (S N) n r → st.tables (S M) n r := by
  intro n r hn hr
  unfold State.tables at hr ⊢
  split <;> simp_all

/-- 題名: 時刻で変わる関数を呼ばず、時刻で変わるものを読まない式の値は、時刻によらない

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `p` — 時刻で変わる関数であること
* `rd` — 時刻で変わらない、読んでよい名前であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `e` — 式 -/
theorem timeless_eval (h : W.Agrees p rd S M) (hF : DefsAvoid p F) {e : Expr} (he : e.Meets (.still p rd)) : (W.frozen S).Timeless F M fun N m => (W.frozen S).Eval N m e := by
  intro m N hz hf hN r hr
  obtain ⟨h1, h2⟩ := h m N hz hN
  subst hf
  exact Expr.Ev.still ((h1.define hF).reading (V := m.values) hF).follows hr _ (.plain (tables_agree h2)) he

/-- 題名: 時刻で変わる関数を呼ばず、時刻で変わるものを読まない式の値を、変数に入れた結果は、時刻によらない

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `p` — 時刻で変わる関数であること
* `rd` — 時刻で変わらない、読んでよい名前であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `u` — 変数の型
* `l` — 変数の制限
* `e` — 式 -/
theorem timeless_given (h : W.Agrees p rd S M) (hF : DefsAvoid p F) {u : Ty} {l : Core.Conv} {e : Expr} (he : e.Meets (.still p rd)) :
    (W.frozen S).Timeless F M fun N m r => (W.frozen S).Given N m u l e (some r) := by
  intro m N hz hf hN r ⟨x, h1, h2⟩
  have hc := (h m N hz hN).1.cast
  match x, h1, h2 with
  | some x, h1, h2 =>
    refine ⟨some x, timeless_eval h hF he m N hz hf hN x h1, ?_⟩
    cases x with
    | error => exact h2
    | ok v =>
      have h2 : Converts N (e.coercion u) e.type u l v (some r) := h2
      show Converts M (e.coercion u) e.type u l v (some r)
      simp only [Converts, Answer.next, Coerced, ← hc] at h2 ⊢
      exact h2
  | none, _, h2 => cases h2

/-- 題名: 時刻で変わる関数を呼ばず、時刻で変わるものを読まない、テーブルについての文の結果は、時刻によらない

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `p` — 時刻で変わる関数であること
* `rd` — 時刻で変わらない、読んでよい名前であること
* `M` — 比べる、関数の意味
* `F` — スクリプトが定義した関数
* `c` — 文 -/
theorem timeless_step (h : W.Agrees p rd S M) (hF : DefsAvoid p F) {c : Command} (hc : c.Meets (.still p rd)) :
    (W.frozen S).Timeless F M fun N m => Step.Ev (m.meaning N) W.there (S N) m.tables c := by
  intro m N hz hf hN r hr
  obtain ⟨h1, h2⟩ := h m N hz hN
  subst hf
  have hM : (m.meaning N).Follows _ (m.meaning M) := ((h1.define hF).reading (V := m.values) hF).follows (rd := rd)
  have hT := tables_agree (st := m.tables) h2
  cases hr with
  | run h3 h4 => exact .run h3 (h4.still hM hT hc)
  | fail h3 h4 => exact .fail h3 (h4.still hM hT hc)
  | there h3 h4 => exact .there h3 h4
  | keep h3 h4 => exact .keep h3 h4
  | drop h3 => exact .drop h3
  | dropErr h3 => exact .dropErr h3

end Reference

end Flowtract.GoogleSql.Tree
