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

/-- 意味: `held` の答えから始めて、`Translate.step` が求める要求に、識別値の同じ要求への答え（`rest` のもの）だけを足して進め、対応範囲の外として
断られたら、その結果と、使った答え。求められた要求の答えが `rest` にあっても、送った要求（`asked`）と識別値が違えば「なし」。`rest` に無い要求は、
答えないままにする。足せる答えが無くなっても断られなければ「なし」。 -/
def refusedWith (sha : ByteArray → String) (i : StepInput) (asked : Std.HashMap String String) :
    Nat → List Response → List Response → Option (StepOutput × List Response)
  | 0, _, _ => none
  | fuel + 1, held, rest =>
    match Translate.step sha { i with responses := held } with
    | .stopped (.unsupported e) m => some (.stopped (.unsupported e) m, held)
    | .need rs _ =>
      let more := rest.filter fun a => rs.any (·.id == a.id)
      if more.isEmpty then none
      else if more.all fun a => rs.any fun r => r.id == a.id && asked[a.id]? == some (sha r.payload) then
        refusedWith sha i asked fuel (held ++ more) (rest.filter fun a => !rs.any (·.id == a.id))
      else none
    | _ => none

/-- 意味: 途中まで集めた答えで、`Translate.step` が対象を対応範囲の外として断るなら、その結果と、使った答え。`rest` は、妨げのあるノードについての答えで、
`held` はほかのノードについての答え。`held` だけでは断られず、`rest` の答えを求めることを先に確かめる。同じ要求への答えであることを確かめるのは
`rest` だけで、`held` の答えは名前だけで取る。集めるときと変換とで、ノードが見るテーブルの列が同じに決まること（`known`、`Translate.tablesAfter`）は、
定理にしていない。答えが 1 つも無くても断られるなら（対応しない設定、契約の無い外部のプログラム）、その結果にする。「なし」なら、シェルは答えを
使わず、1 段ずつ進める。 -/
def refusedEarly (sha : ByteArray → String) (i : StepInput) (asked : Std.HashMap String String) (held rest : List Response) :
    Option (StepOutput × List Response) :=
  match Translate.step sha { i with responses := held } with
  | .need _ _ => refusedWith sha i asked (rest.length + 1) held rest
  | _ =>
    match Translate.step sha { i with responses := [] } with
    | .stopped (.unsupported e) m => some (.stopped (.unsupported e) m, [])
    | _ => none

/-- 意味: 答え `a` を、`Translate.step` が求め、その要求の識別値が、同じ名前で送ったと書き留めたものと同じであること。 -/
def AskedSame (sha : ByteArray → String) (i : StepInput) (asked : Std.HashMap String String) (a : Response) : Prop :=
  ∃ given rs left, Translate.step sha { i with responses := given } = .need rs left ∧ ∃ r ∈ rs, r.id = a.id ∧ asked[a.id]? = some (sha r.payload)

theorem refusedWith_step {sha : ByteArray → String} {i : StepInput} {asked : Std.HashMap String String} {o : StepOutput} {used : List Response} :
    ∀ {fuel : Nat} {held rest : List Response}, refusedWith sha i asked fuel held rest = some (o, used) →
      Translate.step sha { i with responses := used } = o ∧ (∃ e m, o = .stopped (.unsupported e) m) ∧
        ∀ a ∈ used, a ∈ held ∨ (a ∈ rest ∧ AskedSame sha i asked a) := by
  intro fuel
  induction fuel with
  | zero => intro held rest h; cases h
  | succ fuel ih =>
    intro held rest h
    unfold refusedWith at h
    split at h
    · rename_i e m hs
      cases h
      exact ⟨hs, ⟨e, m, rfl⟩, fun a ha => .inl ha⟩
    · rename_i rs left hs
      dsimp only at h
      split at h
      · cases h
      split at h
      · rename_i hall
        obtain ⟨h1, h2, h3⟩ := ih h
        refine ⟨h1, h2, fun a ha => ?_⟩
        rcases h3 a ha with hm | ⟨hr, hq⟩
        · rcases List.mem_append.1 hm with hm | hm
          · exact .inl hm
          · obtain ⟨r, hr, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 hall a hm)
            simp only [Bool.and_eq_true, beq_iff_eq] at hd
            exact .inr ⟨(List.mem_filter.1 hm).1, held, rs, left, hs, r, hr, hd.1, hd.2⟩
        · exact .inr ⟨(List.mem_filter.1 hr).1, hq⟩
      · cases h
    · cases h

/-- **A refusal from the answers collected so far is the answer of `Translate.step` to answers that were collected**, and each of those about a node
with an obstacle was asked for by `Translate.step` with the request that was sent. About the answers for the other nodes (`held`) it says only that they
were collected under the names `Translate.step` looks for. No translation is ever delivered in this way. -/
theorem refusedEarly_step {sha : ByteArray → String} {i : StepInput} {asked : Std.HashMap String String} {held rest used : List Response} {o : StepOutput}
    (h : refusedEarly sha i asked held rest = some (o, used)) :
    Translate.step sha { i with responses := used } = o ∧ (∃ e m, o = .stopped (.unsupported e) m) ∧
      ∀ a ∈ used, a ∈ held ∨ (a ∈ rest ∧ AskedSame sha i asked a) := by
  unfold refusedEarly at h
  split at h
  · exact refusedWith_step h
  · split at h
    · rename_i e m hs
      cases h
      exact ⟨hs, ⟨e, m, rfl⟩, fun a ha => nomatch ha⟩
    · cases h

end Flowtract.Assess
