import Flowtract.Effects

/-!
# Flowtract.Effects.Starts — every program an operation starts, and its limits

`Effects.spawn_bound` is about the effect `spawn`. A program is started by two other effects too, both of
`setup` only: a step of its plan that starts elan or curl, and the question to the toolchain that was found.
The theorems here are about all of them together.
-/

namespace Flowtract.Effects

open Flowtract Flowtract.Cli

/-- Whether an effect of Flowtract starts a program.

意味: プログラムを起動する働きかけかどうか。操作のプログラムの起動、elan か curl を起動する setup の手順、見つけたツールチェーンの
lean と lake に版を聞くことの 3 つ。

例: `describe` が、変換のプログラムを起動すること。 -/
def Effect.starts : Effect → Bool
  | .spawn _ | .askToolchain => true
  | .provision s => s.fetches
  | _ => false

/-- 題名: プログラムを起動する働きかけのうち許されるのは、その操作に決められたプログラムの起動と、setup が、ツールチェーンを取得する elan か curl を起動すること（--plan yes では起動しない）と、見つけたツールチェーンに版を聞くことだけである

**Everything an operation starts**, whatever the effect is.

変数:
* `g` — 許可の根拠。例: `flowtract describe` の呼び出しから作った許可の根拠
* `e` — 許可された、プログラムを起動する働きかけ。例: 変換のプログラムの起動 -/
theorem start_bound (g : Grant) (e : Effect) (hs : e.starts = true) (h : allowed g e = true) :
    (∃ p, e = .spawn p ∧ p ∈ programs g.invocation.operation) ∨
      (g.invocation.operation = .setup ∧
        (e = .askToolchain ∨ ∃ s, e = .provision s ∧ s.fetches = true ∧ g.invocation.get .plan = none)) := by
  cases e with
  | spawn p => exact .inl ⟨p, rfl, ((spawn_bound g p).1 h).1⟩
  | askToolchain => exact .inr ⟨by simpa [allowed] using h, .inl rfl⟩
  | provision s =>
    have hp := (provision_only_setup g s).1 h
    exact .inr ⟨hp.1, .inr ⟨s, rfl, hs, hp.2⟩⟩
  | _ => cases hs

/-- 題名: プログラムを起動する働きかけが許される操作は、どれも時間の上限とメモリの上限のオプションを受け付ける

**No program is started by an operation whose limits cannot be named**, `setup` included.

変数:
* `g` — 許可の根拠。例: `flowtract setup` の呼び出しから作った許可の根拠
* `e` — 許可された、プログラムを起動する働きかけ。例: elan を起動する手順 -/
theorem limits_cover_starts (g : Grant) (e : Effect) (hs : e.starts = true) (h : allowed g e = true) :
    Opt.timeLimit ∈ g.invocation.operation.allowed ∧ Opt.memoryLimit ∈ g.invocation.operation.allowed := by
  rcases start_bound g e hs h with ⟨p, _, hp⟩ | ⟨ho, _⟩
  · exact limits_cover_programs _ (List.ne_nil_of_mem hp)
  · rw [ho]; decide

end Flowtract.Effects
