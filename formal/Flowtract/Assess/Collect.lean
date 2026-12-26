import Flowtract.Assess.Run

/-!
# Flowtract.Assess.Collect — the answers a translation needs, collected in one conversation

`Translate.step` keeps nothing between its rounds: a chain of `n` tables takes `n` rounds, and every round converts again what
the rounds before converted. The session of a diagnosis asks for the same answers and converts every statement once. Here it is
used for one target of `translate`, `instruct` and `verify`; the translation itself is still the answer of `Translate.step`.
-/

namespace Flowtract.Assess

open Flowtract.Translate (StepInput StepOutput Response)

/-- 意味: `translate` への引き渡しと同じ対象、成果物、宣言、契約、解析器についての診断の入力。 -/
def Input.collecting (i : StepInput) : Input :=
  { options := i.read.options.filter fun o => [Cli.Opt.framework, .dialect, .engine, .compiled, .compiledIncremental, .compiledFullRefresh, .project,
      .target].any (·.name == o.1)
    read := i.read
    declared := some (i.schemasConstant, i.schemas, i.schemasSha256)
    contracts := i.contracts
    metadata := none
    bundle := i.bundle
    descriptor := i.descriptor }

/-- **The answers one translation needs.** A diagnosis asks more than the translation of a target does: of a node with an update it asks
about the queries as they are written as well, and `Translate.step` refuses an answer to a request it does not make. The choice is
the one `assess` makes for its own verdict (`targetInput`).

意味: 診断で集めた答えのうち、対象 `t` の依存閉包のノードの変換が使うもの。閉包が決まらなければ空。 -/
def Session.forTarget {sha : ByteArray → String} (s : Session sha) (t : String) : List Response :=
  match targetClosure s.base.shared.nodes s.base.shared.order t with
  | some C => answersFor s.pool C
  | none => []

/-- 意味: 集めた答え `answers` での `Translate.step` の結果。変換が渡され、その変換の要求が、診断のあいだに解析器へ送った要求（`asked`）と
バイト列として同じときだけ返す。そうでなければ「なし」で、シェルは答えを使わず、1 段ずつ進める。 -/
def collected (sha : ByteArray → String) (i : StepInput) (asked : Std.HashMap String String) (answers : List Response) : Option StepOutput :=
  match Translate.step sha { i with responses := answers } with
  | .done format toFile T => if asAsked asked T.exchanges then some (.done format toFile T) else none
  | _ => none

/-- 題名: まとめて集めた答えで渡される変換は、`translate` の 1 段の答えそのものであり、どの答えも、その変換が出す要求への答えである

**What is delivered from the collected answers is the answer of `Translate.step`**, and every answer it used was given to
the very request it makes.

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — `translate` への引き渡し（答えはまだ無い）
* `asked` — 解析器へ送った要求の識別値
* `answers` — 集めた答え
* `o` — 渡された結果 -/
theorem collected_step {sha : ByteArray → String} {i : StepInput} {asked : Std.HashMap String String} {answers : List Response} {o : StepOutput}
    (h : collected sha i asked answers = some o) :
    Translate.step sha { i with responses := answers } = o ∧
      ∃ format toFile T, o = .done format toFile T ∧ ∀ x ∈ T.exchanges, asked[x.id]? = some x.requestSha256 := by
  unfold collected at h
  split at h
  · rename_i f t T hs
    split at h
    · rename_i ha
      cases h
      exact ⟨hs, f, t, T, rfl, fun x hx => by simpa using List.all_eq_true.1 ha x hx⟩
    · cases h
  · cases h

end Flowtract.Assess
