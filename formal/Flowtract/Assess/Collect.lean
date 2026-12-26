import Flowtract.Assess.Run

/-!
# Flowtract.Assess.Collect — the answers a translation needs, collected in one conversation

`Translate.step` keeps nothing between its rounds: a chain of `n` tables takes `n` rounds, and every round converts again what
the rounds before converted. The session of a diagnosis keeps what it read. Here it is used for one target of `translate`, `instruct` and
`verify`, with two differences (`Project.collecting`): of a node whose statements are sent it asks what `Translate.step` asks, and not about its
queries as they are written; and it judges no target. The translation is the answer of `Translate.step`, which converts every statement once more,
with all answers there.

That the session asks for all a translation needs is no theorem. As soon as a node of the closure has an obstacle the conversation ends: `Translate.step` refuses with the answers there are
(`refusedEarly`), or, as where an answer is missing or a request was another one, the shell goes on in rounds.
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
    collects := true
    bundle := i.bundle
    descriptor := i.descriptor }

/-- 意味: 診断で集めた答えのうち、対象 `t` の依存閉包のノードについてのもの。閉包が決まらなければ空。 -/
def Session.forTarget {sha : ByteArray → String} (s : Session sha) (t : String) : List Response :=
  match targetClosure s.base.shared.nodes s.base.shared.order t with
  | some C => answersFor s.pool C
  | none => []

/-- 意味: 診断の終わったノードのうち、対象 `t` の依存閉包にあって、妨げのあるもの。1 つでもあれば、変換は渡されそうにないので、残りの答えを
集めない。断るかどうかと、その理由は、`Translate.step` だけが決める（`refusedEarly`）。 -/
def Session.obstructed {sha : ByteArray → String} (s : Session sha) (t : String) : List NodeReport :=
  match targetClosure s.base.shared.nodes s.base.shared.order t with
  | some C => s.state.finished.filter fun r => !r.obstacles.isEmpty && C.contains r.name
  | none => []

/-- 意味: 集めた答え `answers` での `Translate.step` の結果。変換が渡され、その変換の要求が、診断のあいだに解析器へ送った要求（`asked`）と
バイト列として同じ（`asAsked`）ときだけ返す。そうでなければ「なし」で、シェルは答えを使わず、1 段ずつ進める。 -/
def collected (sha : ByteArray → String) (i : StepInput) (asked : Std.HashMap String String) (answers : List Response) : Option StepOutput :=
  match Translate.step sha { i with responses := answers } with
  | .done format toFile T => if asAsked asked T.exchanges then some (.done format toFile T) else none
  | _ => none

/-- 題名: まとめて集めた答えで渡される変換は、`translate` の 1 段の答えそのものであり、その変換のどの要求も、同じ名前で送ったと書き留めた要求と、識別値が同じである

**What is delivered from the collected answers is the answer of `Translate.step`**, and the digest of every request it makes is the one written
down for that name in `asked`. In a session this is the request the name was first sent with (`Session.ask_first`). That the answer under the name
was given to that request is the work of the shell and is trusted.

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

/-- 意味: 途中まで集めた答え `answers` で、`Translate.step` が対象を対応範囲の外として断るなら、その結果。ほかの場合（答えが足りない、変換が
渡される、など）は「なし」で、シェルは答えを使わず、1 段ずつ進める。断った結果は要求の記録を持たないので、答えが同じ要求へのものであることは、
ここでは確かめない。 -/
def refusedEarly (sha : ByteArray → String) (i : StepInput) (answers : List Response) : Option StepOutput :=
  match Translate.step sha { i with responses := answers } with
  | .stopped (.unsupported e) m => some (.stopped (.unsupported e) m)
  | _ => none

/-- **A refusal from the answers collected so far is the answer of `Translate.step`**; no translation is ever delivered in this way. -/
theorem refusedEarly_step {sha : ByteArray → String} {i : StepInput} {answers : List Response} {o : StepOutput} (h : refusedEarly sha i answers = some o) :
    Translate.step sha { i with responses := answers } = o ∧ ∃ e m, o = .stopped (.unsupported e) m := by
  unfold refusedEarly at h
  split at h
  · rename_i e m hs
    cases h
    exact ⟨hs, e, m, rfl⟩
  · cases h

end Flowtract.Assess
