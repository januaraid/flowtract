import Flowtract.GoogleSql.Tree.Script.Said.Functions
import Flowtract.GoogleSql.Tree.Script.ReferenceStraight
import Flowtract.GoogleSql.Tree.Script.Functions

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Makes — statements that make a function or a procedure of the script

Nothing is read for them. What has to be shown is that they cannot fail for a reason of the script itself, and that what is visible afterwards is what the reader has in its scope.

* `functionOf_news` — what the reader has after CREATE FUNCTION: the new function in front of the others, under a name that was not used.
* `makes_matched` — the statement as it is written corresponds to nothing, and the functions seen behind it are those of the reader (`ownedDefs`), so that `functions_matched` holds for the statements that follow.
* `functionOf_makes` — the reader gives the condition.

For CREATE OR REPLACE PROCEDURE the constructor `Matched.procedure` is all there is: the reader keeps no scope of procedures, a CALL finds the procedure in the parse (`Around.find?`).

That BigQuery does not refuse the body is a premise (`World.refuses`: the SQL is valid), except for a temporary function whose body reads no table and calls only functions that are known (`knownB`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 読み取りの結果 `m` で、見える関数が、前のもの `s` から、`name` という名前の関数を除いただけのものか、その前に、その名前の新しい関数を 1 つ置いたものであること。新しい関数は、後に残るもの（OR REPLACE で、その名前の関数を
前に作っていない）か、一時的なもの（OR REPLACE でなく、その名前の、本体を読む関数が無い）である。 -/
def MadeOne (s : Scope) (name lasts mode : String) (m : V (List Command × Scope)) : Prop := ∀ y, m = .ok y → ∀ made ∈ y.2.funs, made ∉ s.funs →
  made.name = name ∧ y.2.funs = made :: s.funs.filter (fun g => !sameName g.name name) ∧
    ((lasts ≠ "CREATE_TEMP" ∧ mode = "CREATE_OR_REPLACE" ∧ (s.functions ++ s.callable).any (sameName · name) = false) ∨ (lasts = "CREATE_TEMP" ∧ mode = "CREATE_DEFAULT" ∧ s.callable.find? (sameName · name) = none))

theorem functionOf_news {s : Scope} {f : RawFunction} : MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 (s.functionOf f) := by
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 ((refuse r : V α) >>= k) := fun _ h => by cases h
  have hb : ∀ {α : Type} {m : V α} {k : α → V (List Command × Scope)}, (∀ a, MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 (k a)) → MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 (m >>= k) := fun hk y hy => by
    obtain ⟨a, -, h2⟩ := bind_ok.1 hy
    exact hk a y h2
  have hi : ∀ {c : Prop} [Decidable c] {a b : V (List Command × Scope)}, (c → MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 a) → (¬c → MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 b) →
      MadeOne s (pathName f.1.2.1) f.1.2.2.1 f.1.2.2.2 (if c then a else b) := fun ha hb => by split <;> first | exact ha ‹_› | exact hb ‹_›
  unfold Scope.functionOf notCovered
  dsimp only
  repeat' first
    | with_reducible refine hi (fun _ => ?_) fun _ => ?_
    | with_reducible exact hr
    | with_reducible refine hb fun _ => ?_
    | split
  all_goals
    intro y hy
    cases hy
  all_goals
    intro made hm hn
    first
    | (exfalso; exact hn (List.mem_filter.1 hm).1)
    | skip
  all_goals
    obtain rfl := (List.mem_cons.1 hm).resolve_right fun h => hn (List.mem_filter.1 h).1
    refine ⟨rfl, rfl, ?_⟩
    by_cases hl : f.1.2.2.1 = "CREATE_TEMP"
    · refine .inr ⟨hl, ?_⟩
      clear hr hb hi
      first
      | (exfalso; simp_all; done)
      | (refine ⟨?_, Option.eq_none_iff_forall_ne_some.2 fun g hg => ?_⟩ <;> simp_all; done)
    · exact .inl ⟨hl, by simp_all, by simp_all⟩

/-- 題名: 文が新しい関数を作ったなら、その文は、読めた CREATE FUNCTION で、後に見える関数は、その文から読んだものである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `g` — 新しい関数 -/
theorem item_makes {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) {g : ScopeFun} (hg : g ∈ r.2.funs) (hn : g ∉ s.funs) :
    ∃ st f joined y, it.raw env s m = .ok (st, joined) ∧ st.coded env s.target = .function f ∧ s.functionOf f = .ok y ∧ y.2.funs = r.2.funs := by
  obtain ⟨x, h1, he⟩ : ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ x.2.funs = r.2.funs := by
    obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, ht, rfl⟩ := read_passed h
    exact ⟨(raw, z.2), p.steps, by simp only [Scope.unzoned]; split <;> rfl⟩
  rw [← he] at hg ⊢
  let Q : V (List Original × Scope) → Prop := fun v => ∀ x, v = .ok x → g ∈ x.2.funs → ∃ st f joined y, it.raw env s m = .ok (st, joined) ∧ st.coded env s.target = .function f ∧ s.functionOf f = .ok y ∧ y.2.funs = x.2.funs
  have old : ∀ {v : V (List Original × Scope)}, Draws s.readables v → Q v := fun hv x e hx => by
    rcases mem_readables.1 (hv x e (mem_readables.2 (.inl ⟨g, hx, rfl⟩))) with ⟨g', h1, h2⟩ | ⟨_, _, h2⟩
    · cases h2; exact absurd h1 hn
    · cases h2
  have bind : ∀ {β : Type} {v : V β} {k : β → V (List Original × Scope)}, (∀ b, v = .ok b → Q (k b)) → Q (v >>= k) := fun hk x e => by
    obtain ⟨b, h1, h2⟩ := bind_ok.1 e
    exact hk b h1 x h2
  suffices hs : Q (it.steps env s m (it.raw env s)) from hs x h1 hg
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact old setOf_functions
    · exact old draws_refuse
  · refine old (draws_ok ?_)
    split <;> exact fun _ h => h
  · exact old (draws_ok fun _ h => h)
  · exact fun x e hx => by cases e; exact absurd hx hn
  · refine old (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ e => draws_ok ?_)
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok e
    exact fun _ h => h
  · split <;> exact bind fun _ _ => old (draws_ok fun _ h => h)
  · refine old (draws_ok ?_)
    unfold Scope.inZone
    rw [unzoned_functions]
    exact fun _ h => h
  · exact old draws_refuse
  · refine bind fun a ha => bind fun b hb => bind fun _ _ x e hx => ?_
    cases e
    obtain ⟨cs, hb, -⟩ := told_commands hb
    rcases commands_functions (cs, b.2) hb _ (mem_readables.2 (.inl ⟨g, hx, rfl⟩)) with h | ⟨f, e, -⟩
    · rcases mem_readables.1 h with ⟨g', h1, h2⟩ | ⟨_, _, h2⟩
      · cases h2; exact absurd h1 hn
      · cases h2
    · rw [e] at hb
      exact ⟨a.1, f, a.2, (cs, b.2), ha, e, hb, rfl⟩
  · exact old (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions)
  · exact old (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions)
  · exact old (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions)
  · refine old (draws_bind fun _ _ => draws_bind fun _ _ => ?_)
    split
    · exact draws_refuse
    split
    · exact setOf_functions
    · exact draws_notCovered
  · refine bind fun a ha => bind fun b hb x e hx => ?_
    cases e
    obtain ⟨_, _, _, -, e⟩ := refilled_from hb
    rw [e] at hx; exact absurd hx hn
  · refine old (draws_bind fun _ _ => draws_bind fun _ _ => ?_)
    split
    · exact draws_ok fun _ h => h
    · exact draws_refuse

namespace Reference

open Control (Flow)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Can : α → Nat → Meaning → Prop} {R : Parts α} {Γ : Scene}

mutual
/-- 意味: 式が呼ぶ関数が、どれも、組み込みのものか、`F` にあるスクリプトの関数で、式が問い合わせを含まないことの検査。 -/
def knownB (F : List (String × FunDef)) : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => ("GoogleSQL:".toList.isPrefixOf f.name.toList || hasMeaning f.name || (definition F f).isSome) && knownsB F as
  | .makeStruct _ as => knownsB F as
  | .cast _ a _ | .getField _ a _ => knownB F a
  | .withExpr _ _ _ b => knownB F b
  | .subquery .. => false
/-- 意味: どの式も、`knownB` の検査を通ること。 -/
def knownsB (F : List (String × FunDef)) : List Expr → Bool
  | [] => true
  | a :: as => knownB F a && knownsB F as
end

theorem knownB_meets {F : List (String × FunDef)} (a : Expr) : knownB F a = true → a.Meets (.known F) := by
  induction a using knownB.induct (motive_2 := fun as => knownsB F as = true → Exprs.Meets (.known F) as) <;>
    simp_all [knownB, knownsB, Expr.Meets, Exprs.Meets, Asks.known, Asks.known.Known, or_assoc]

/-- 意味: 関数 `f` を作る文が、見える関数 `fs` の所で、スクリプト自身のために失敗することがなく、本体が `d` として読めること。どの関数も、`f` と、大文字と小文字だけの違いも含めて、違う名前である。
一時的な関数は OR REPLACE の無い文で、後に残る関数は OR REPLACE のある文で作る。 -/
structure Makes (env : Env) (fs : List ScopeFun) (f : ScopeFun) (mode : CreateMode) (temp : Bool) (d : FunDef) : Prop where
  read : f.written env = .ok d
  fresh : ∀ g ∈ fs, sameName g.name f.name = false
  how : (temp = true ∧ mode = .new) ∨ (temp = false ∧ mode = .replace)

/-- 意味: `Makes` の条件の検査。通れば、本体を読んだもの。 -/
def makesB (env : Env) (fs : List ScopeFun) (f : ScopeFun) (mode : CreateMode) (temp : Bool) : Option FunDef :=
  if fs.all (fun g => !sameName g.name f.name) ∧ ((temp = true ∧ mode = .new) ∨ (temp = false ∧ mode = .replace)) then (f.written env).toOption else none

theorem makesB_ok {env : Env} {fs : List ScopeFun} {f : ScopeFun} {mode : CreateMode} {temp : Bool} {d : FunDef} (h : makesB env fs f mode temp = some d) : Makes env fs f mode temp d := by
  unfold makesB at h
  split at h
  · rename_i hc
    refine ⟨?_, fun g hg => by simpa using List.all_eq_true.1 hc.1 g hg, hc.2⟩
    cases hw : f.written env with
    | ok e => rw [hw] at h; cases h; rfl
    | error e => rw [hw] at h; cases h
  · cases h

theorem functionOwn_inj {a b : String} (h : functionOwn a = functionOwn b) : a = b := by
  have h1 := congrArg String.toList h
  simp only [functionOwn, String.toList_append, List.append_cancel_left_eq] at h1
  exact String.toList_inj.1 h1

/-- 題名: 関数を作る文は、読んだ側に何も無くてよく、後の文から見える関数は、読み取りの見ている関数の、書かれた定義である

後の文には、`functions_matched` を使える。本体の検査で断られないことは、一時的な関数の本体がテーブルを読まず、組み込みの関数とスクリプトの作った関数だけを呼ぶなら、要らない。ほかでは、SQL が正しいという前提に当たる。

変数:
* `env` — 読み取りが木の外に尋ねること
* `fs` — 前に見える関数
* `f` — 作る関数
* `mode` — OR REPLACE か
* `temp` — 一時的な関数であること
* `d` — 本体を読んだもの -/
theorem makes_matched {env : Env} {fs : List ScopeFun} {f : ScopeFun} {mode : CreateMode} {temp : Bool} {d : FunDef} (h : Makes env fs f mode temp d) (hf : Γ.funs = ownedDefs env fs)
    (hs : temp = false → Γ.saved = none) (ha : (temp = true ∧ d.body.mentions = [] ∧ d.body.Meets (.known Γ.funs)) ∨ ∀ m, ¬ W.refuses m (.function (functionOwn f.name) d)) :
    Matched W S P rd wr Can R Γ (.function (functionOwn f.name) mode temp d) .done { Γ with funs := ownedDefs env (f :: fs) } := by
  have e : ownedDefs env (f :: fs) = (functionOwn f.name, d) :: Γ.funs := by
    rw [hf]; unfold ownedDefs; rw [List.filterMap_cons, h.read]
  rw [e]
  refine .function ?_ ha
  rcases h.how with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h1, h2, List.lookup_eq_none_iff.2 fun x hx => bne_iff_ne.2 fun e1 => ?_⟩
    rw [hf] at hx
    obtain ⟨g, hg, hx⟩ := List.mem_filterMap.1 hx
    split at hx
    · cases hx
      have := h.fresh g hg
      rw [functionOwn_inj e1.symm] at this
      simp [sameName] at this
    · cases hx
  · exact .inr ⟨h1, h2, hs h1⟩

/-- 題名: 読み取りが CREATE FUNCTION から新しい関数を得たなら、一時的なものでも、後に残るものでも、作る文は、スクリプト自身のために失敗することがない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `f` — CREATE FUNCTION の写し
* `y` — 実行する文と、次の文の前に見えるもの
* `made` — 新しい関数
* `d` — その本体を読んだもの -/
theorem functionOf_makes {env : Env} {s : Tree.Scope} {f : RawFunction} {y : List Command × Tree.Scope} {made : ScopeFun} {d : FunDef} (h : s.functionOf f = .ok y) (hy : made ∈ y.2.funs)
    (hn : made ∉ s.funs) (hd : made.written env = .ok d) :
    y.2.funs = made :: s.funs ∧ Makes env s.funs made (if f.1.2.2.1 = "CREATE_TEMP" then .new else .replace) (decide (f.1.2.2.1 = "CREATE_TEMP")) d := by
  obtain ⟨h1, h2, h3⟩ := functionOf_news y h made hy hn
  have fresh : ∀ g ∈ s.funs, sameName g.name made.name = false := fun g hg => by
    rw [h1]
    rcases h3 with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · simpa using List.any_eq_false.1 h3 g.name (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hg)))
    · simpa using List.find?_eq_none.1 h3 g.name (List.mem_append_left _ (List.mem_map_of_mem hg))
  refine ⟨h2.trans (congrArg _ (List.filter_eq_self.2 fun g hg => by rw [← h1, fresh g hg]; rfl)), hd, fresh, ?_⟩
  by_cases hc : f.1.2.2.1 = "CREATE_TEMP" <;> simp [hc]

end Reference

end Flowtract.GoogleSql.Tree
