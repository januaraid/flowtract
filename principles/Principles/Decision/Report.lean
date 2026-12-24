import Principles.Decision.Proofs

/-!
# Principles.Decision.Report — the lists a completion report is made of

The lists are made from the verdicts, not written by hand. Every matter stands in exactly one of
the four lists (`in_exactly_one_list`), and a matter that needs the owner at once stands in the
first list whatever the verdict (`urgent_is_told`).
-/

namespace Principles.Decision

/-- 意味: 判定ごとの一覧。 -/
def listOf (rs : List Rule) (ms : List Matter) (v : Verdict) : List Matter :=
  ms.filter fun m => m.verdict rs == v

/-- 意味: 直ちに知らせる事項。印を付けたものと、重大な危険があると答えたもの。 -/
def urgent (ms : List Matter) : List Matter :=
  ms.filter fun m => m.urgent || m.answers.any fun a => a.question == .graveDanger && a.value

/-- 題名: どの判断事項も、判定に対応する一覧に載り、ほかの一覧には載らない -/
theorem in_exactly_one_list (rs : List Rule) (ms : List Matter) (m : Matter) (h : m ∈ ms)
    (v : Verdict) : m ∈ listOf rs ms v ↔ m.verdict rs = v := by
  simp [listOf, h]

/-- 題名: 直ちに知らせる事項は、判定によらず、直ちに知らせる事項の一覧に載る -/
theorem urgent_is_told (ms : List Matter) (m : Matter) (h : m ∈ ms) (hu : m.urgent = true) :
    m ∈ urgent ms := by simp [urgent, h, hu]

/-- 題名: 重大な危険があると答えた事項は、印が無くても、直ちに知らせる事項の一覧に載る -/
theorem danger_is_told (ms : List Matter) (m : Matter) (h : m ∈ ms) (a : Answer) (ha : a ∈ m.answers)
    (hq : a.question = .graveDanger) (hv : a.value = true) : m ∈ urgent ms := by
  simp only [urgent, List.mem_filter, Bool.or_eq_true, List.any_eq_true]
  exact ⟨h, .inr ⟨a, ha, by simp [hq, hv]⟩⟩

/-- The questions of the rules with this effect that hold the matter up. -/
def Matter.missing (rs : List Rule) (m : Matter) : List Question :=
  ((m.findings rs).filter (·.state.isNone)).flatMap (·.missing) |>.eraseDups

private def bullets (xs : List String) : String := String.join (xs.map fun x => s!"- {x}\n")

private def answerText (m : Matter) (q : Question) : String :=
  let why := match m.answers.find? (·.question == q) with
    | some a => if a.why.isEmpty then "" else s!"（{a.why}）"
    | none => if m.leavesOut q.area then "（この領域に触れないと述べた）" else ""
  match m.facts.holds q with
  | some true => s!"はい: {q.text}{why}"
  | some false => s!"いいえ: {q.text}{why}"
  | none =>
    if q.needsRecord && m.stated q == some true then s!"記録が見つからない: {q.text}{why}"
    else s!"分からない: {q.text}{why}"

/-- The grounds of one verdict: the rules that apply or might, with the facts they used. -/
def grounds (rs : List Rule) (m : Matter) : String :=
  let fs := (m.findings rs).filter (·.state != some false)
  let effect : Effect → String
    | .forbid => "禁止" | .investigate => "調査" | .owner => "オーナー" | .delegate => "実装者"
  let line (f : Finding) : String :=
    let head := if f.state == some true then "当てはまる" else "当てはまるか分からない"
    s!"- [{effect f.rule.effect}] {citeOf f.rule.key} — {head}。{f.rule.why}\n" ++
      String.join (f.rule.applies.questions.map fun q => s!"  - {answerText m q}\n")
  let quoted := m.records.map fun r =>
    s!"- 引用（{if r.found then "見つかった" else "**見つからない**"}）「{r.question.text}」について、{r.file}: {r.quote}\n"
  let none := if fs.isEmpty then
    "- 当てはまる規則が無い。いまの原則では決められないので、オーナーの判断とする。\n" else ""
  let seen := (m.observed.filter m.leavesOut).map fun a =>
    s!"- 食い違い: 「{((reprStr a).splitOn ".").getLastD ""}」に触れないと述べたが、変更に見えている。\n"
  let same := if m.contradicts && seen.isEmpty then "- 食い違い: 述べた答えどうしが合わない。\n" else ""
  let several := if (fs.map (·.rule.effect)).eraseDups.length > 1 then
    "- 種類の違う規則が当たった。禁止、調査、オーナー、実装者の順に優先する。\n" else ""
  String.join (fs.map line) ++ none ++ String.join quoted ++ String.join seen ++ same ++ several

def verdictText : Verdict → String
  | .implementer => "実装者が決められる"
  | .owner => "オーナーの判断が要る"
  | .needsFacts => "情報が足りない"
  | .forbidden => "禁止されている"

private def table (rs : List Rule) (ms : List Matter) (eff : Effect) (withMissing : Bool) : String :=
  let row (m : Matter) : String :=
    let cites := ((m.findings rs).filter fun f => f.state == some true && f.rule.effect == eff).map
      fun f => match rows.find? (·.rules.any (·.key == f.rule.key)) with
        | some r => s!"{r.principle}-{r.number}"
        | none => f.rule.key
    let open_ := (m.missing rs).map (s!"「{·.text}」かどうか") ++
      (((m.findings rs).filter fun f => f.state == some true && f.rule.effect == eff).map (·.rule.why)) ++
      (if m.contradicts then ["述べたことどうし、または見えている変更と、食い違っている。"] else [])
    let last := if withMissing then " / ".intercalate open_
      else "、".intercalate cites.eraseDups
    let cell (x : String) := x.replace "|" "\\|"  -- no text of a matter makes a cell of its own
    s!"| {m.id} | {cell m.title} | {cell m.choice} | {cell last} |\n"
  if ms.isEmpty then "無い。\n" else
    s!"| 番号 | 事項 | 内容 | {if withMissing then "足りないこと" else "原則（番号-条件）"} |\n|---|---|---|---|\n" ++
      String.join (ms.map row)

/-- The lists, for people. `unclaimed` are changes the tool saw and no matter speaks of. -/
def render (title : String) (rs : List Rule) (ms : List Matter) (unclaimed : List String)
    (details : Bool) : String :=
  let l := listOf rs ms
  let count v := (l v).length
  let used := ms.flatMap fun m => ((m.findings rs).filter (·.state == some true)).map
    fun f => (f.rule.key, m.id)
  let usedLines := rs.filterMap fun r =>
    match used.filter (·.1 == r.key) with
    | [] => none
    | us => some s!"{citeOf r.key}（{r.why}）: {"、".intercalate (us.map (·.2))}"
  s!"# 判断事項の判定: {title}\n\n" ++
  "判定は、書かれた事実を、登録された規則のすべてに照らした結果である。事実が正しいことは確かめていない。\n\n" ++
  s!"全 {ms.length} 件: オーナー {count .owner}、情報不足 {count .needsFacts}、禁止 {count .forbidden}、実装者 {count .implementer}\n\n" ++
  (if (urgent ms).isEmpty then "" else
    "## 直ちに知らせること\n\n" ++ bullets ((urgent ms).map fun m => s!"{m.id} {m.title}") ++ "\n") ++
  "## オーナーの判断が要る事項\n\n" ++ table rs (l .owner) .owner false ++
  "\n## 情報が足りない事項\n\n" ++ table rs (l .needsFacts) .investigate true ++
  "\n## 禁止されている事項\n\n" ++ table rs (l .forbidden) .forbid false ++
  "\n## 実装者が決めた事項\n\n" ++ table rs (l .implementer) .delegate false ++
  "\n## 記録の無い変化\n\n" ++ (if unclaimed.isEmpty then "無い。\n" else bullets unclaimed) ++
  "\n## 引用した記録に拠る、実装者の判断\n\n" ++
    "引用した文がその点を本当に決めているときだけ、実装者の判断である。決めているかは道具には分からないので、人が読んで確かめる。\n\n" ++
    (let qs := (l .implementer).flatMap fun m => (m.records.filter fun r =>
        r.found && m.facts.holds r.question == some true).map fun r =>
          s!"{m.id}: {r.question.text} — {r.file}「{r.quote}」"
      if qs.isEmpty then "無い。\n" else bullets qs) ++
  "\n## 申告に拠る、実装者の判断\n\n" ++
    "道具には、変わったことは見えるが、弱くなったかは見えない。次の申告が違えば、判定も違う。\n\n" ++
    (let ns := (l .implementer).flatMap fun m => m.notes.map fun n => s!"{m.id}: {n}"
      if ns.isEmpty then "無い。\n" else bullets ns) ++
  "\n## 当てはまった原則\n\n" ++ (if usedLines.isEmpty then "無い。\n" else bullets usedLines) ++
  (if details then "\n## 判定の根拠\n\n" ++ String.join (ms.map fun m =>
    s!"### {m.id} {m.title}\n\n判定: **{verdictText (m.verdict rs)}**\n\n{grounds rs m}\n") else "")

end Principles.Decision
