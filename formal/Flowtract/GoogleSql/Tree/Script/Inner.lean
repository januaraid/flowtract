import Flowtract.GoogleSql.Tree.Script.Kept
import Flowtract.GoogleSql.Tree.Script.VariablesCheck

/-!
# Flowtract.GoogleSql.Tree.Script.Inner — the body of a function that calls other functions of the script

A function of the script is kept with the calls in its body already replaced (`ScopeFun.body`). When it is made, this body is compared with the one that was written, whose calls stay calls of
definitions of their own (`Script.Kept`). Both read the parameters as columns. `ScopeFun.inner_permits` says what a yes means: nothing the written body permits is lost. The functions it
calls were compared in the same way when they were made.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)
open Core (Value Err)

deriving instance DecidableEq for ScopeFun

/-- 意味: 関数を作る文の答えの中の、本体の式。答えは、文の種類、作る文の種類、文の順に包まれている。 -/
def functionBody? (m : Msg) : Option Msg :=
  match oneMsg m "resolved_statement" with
  | some (.mk _ [(_, [.msg (.mk _ [(_, [.msg c])])])]) => oneMsg c "function_expression"
  | _ => none

/-- 意味: 関数 `f` の本体が `body` のときの、定義。引数は、番号が `n` からの列にする。 -/
def ScopeFun.stated (env : Env) (f : ScopeFun) (n : Nat) (body : Msg) : V FunDef := do
  let cols := f.params.zipIdx.map fun p => (p.1.1, argumentColumn (n + p.2) p.1.1 (ty.write p.1.2), ty.write p.1.2)
  let ps ← mapV colRule.parse (cols.map (·.2.1))
  let b ← (rules env Proto.maxDepth).1.parse (withArguments (cols.map fun c => (c.1, columnRead c.2.1 c.2.2)) body)
  .ok ⟨ps, f.type, b⟩

/-- 意味: どちらの式の列の番号とも重ならない番号の、最初のもの。 -/
def freeAfter (a b : Msg) : Nat := max (lastColumn a) (lastColumn b) + 1

/-- A body that cannot be read is no matter here: a call of the function cannot be read either.

意味: 関数 `f` の本体が、書かれた本体 `kept` の中の呼び出しを、定義 `sites` の本体に置き換えただけのものであることの検査。`kenv` は `kept` を、`env` は `f` の本体を読むときに木の外に尋ねること、
`n` は深さの上限。読めない本体では、何も確かめない。 -/
def ScopeFun.innerB (env kenv : Env) (n : Nat) (f : ScopeFun) (kept : Msg) (sites : List CallSite) : Bool :=
  match f.stated env (freeAfter kept f.body) f.body with
  | .error _ => true
  | .ok d => match f.stated kenv (freeAfter kept f.body) kept, mapV (·.definition env) sites with
    | .ok k, .ok ds => decide (k.params = d.params) && Expr.readsB ⟨fun _ => none, ds⟩ n [] false k.body d.body
    | _, _ => false

/-- 意味: 関数 `f` の、書かれた本体 `kept` に許される結果が、どれも、中の呼び出しを置き換えた本体にも許されること。`kept` の中の呼び出しは、引数を計算してから、その値の上で、呼ばれる関数の
本体（`sites`）を計算する。`M` は、組み込みの関数と外部の処理の意味で、呼び出しの一部だけが失敗することは無い（`Meaning.Whole`）。置き換えた本体が読めない関数については、何も述べない。 -/
def ScopeFun.Follows (env kenv : Env) (f : ScopeFun) (kept : Msg) (sites : List CallSite) : Prop :=
  ∀ d, f.stated env (freeAfter kept f.body) f.body = .ok d →
    ∃ k ds, f.stated kenv (freeAfter kept f.body) kept = .ok k ∧ mapV (·.definition env) sites = .ok ds ∧
      ∀ (M : Meaning) [M.Whole] (vs : List Value) (res : Except Err Value), k.Ev (M.reading ⟨fun _ => none, ds⟩) vs res → d.Ev M vs res

/-- **Nothing that the body as it is written permits is lost when the calls in it are replaced.** A call in the body computes its arguments first and then the body of the function it calls.

題名: 関数の本体の中で呼ぶ関数を先に置き換えても、書かれたとおりの本体に許される結果は、どれも、置き換えた本体に許される

変数:
* `env` — 本体を読むときに尋ねること
* `kenv` — 書かれた本体を読むときに尋ねること
* `n` — 検査の深さの上限
* `f` — 関数
* `kept` — 書かれた本体
* `sites` — 残した呼び出し -/
theorem ScopeFun.inner_permits {env kenv : Env} {n : Nat} {f : ScopeFun} {kept : Msg} {sites : List CallSite} (h : f.innerB env kenv n kept sites = true) :
    f.Follows env kenv kept sites := by
  intro d hd
  unfold ScopeFun.innerB at h
  rw [hd] at h
  dsimp only at h
  split at h
  · rename_i k ds h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨k, ds, h1, h2, fun M _ vs res hv => ⟨h.1 ▸ hv.1, ?_⟩⟩
    have hk : Ctx.Keeps ⟨fun _ => none, ds⟩ (.mk (fun _ _ => False) []) (.mk (fun _ _ => False) []) :=
      .mk (fun _ => .mk (fun _ _ => False) []) rfl (fun _ _ _ h => h) (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    exact h.1 ▸ hv.2.reads hk (Expr.readsB_sound (τ := ⟨fun _ => none, ds⟩) ⟨fun _ => rfl, rfl⟩ n h.2) ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ h => by cases h⟩
  · cases h

end Flowtract.GoogleSql.Tree
