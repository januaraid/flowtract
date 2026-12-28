import Flowtract.Assess.Run

/-!
# Flowtract.Assess.Standing — each table counted once

The classes of a table overlap; where it stands does not. The counts at the top of a diagnosis and those of
a summary are both made here.
-/

namespace Flowtract.Assess

/-- Where a table stands, for the counts at the top: exactly one of these, while the classes of a
table can be several.

意味: 冒頭の件数のための、テーブルの位置づけ。区分はいくつも当てはまりうるが、位置づけは 1 つに決まる。 -/
inductive Standing where
  | within
  | outside
  | defective
  | missingInformation
  | undetermined
  | needsDefinition
  deriving DecidableEq, Repr

def Standing.all : List Standing := [.within, .needsDefinition, .missingInformation, .undetermined, .outside, .defective]

/-- 題名: 位置づけの一覧には、どの位置づけも載っている -/
theorem Standing.mem_all (s : Standing) : s ∈ Standing.all := by cases s <;> decide

/-- 意味: 区分から位置づけを決める。対応していない機能が 1 つでも見つかっていれば、ほかに分からないことがあっても
「範囲外」。欠陥と情報の不足は、「追加の定義が必要」より先に見る。それらが残るうちは、定義だけで範囲に入るとは言えないからである。
「判定できない」もののうち、渡せば済む情報が足りないもの（`lacks`）は、解析できなかっただけのものと分ける。契約が無いことの結果に
すぎない「判定できない」は、「追加の定義が必要」を隠さない。`undecided` は、それ以外の「判定できない」妨げがあるか。 -/
def standing (cs : List Class) (lacks undecided : Bool) : Standing :=
  if cs.contains .inRange then .within
  else if cs.contains .unsupported then .outside
  else if cs.contains .defectiveInput then .defective
  else if lacks then .missingInformation
  else if cs.contains .additionalDefinition && !undecided then .needsDefinition
  else .undetermined

/-- 意味: 対象に、渡せば済む情報の不足（スキーマ、宣言、コンパイル結果）による妨げがあるか。 -/
def TargetReport.lacks (t : TargetReport) : Bool := t.obstacles.any (·.feature.lacks)

/-- 意味: 「判定できない」に区分される妨げが、別に挙がっている妨げの結果にすぎないか。解析器が、知らない関数かモデルの名前を挙げて文を断った
ことは、その関数かモデルの契約が無いことの結果である（関数かモデルは、別の妨げとして挙がる）。上流のノードの列が分からないことは、
そのノードを解析できなかったことの結果である（そのノードは同じ依存閉包にあり、理由はそこに挙がる）。 -/
def Obstacle.follows (o : Obstacle) : Bool :=
  match o.feature with
  | .matter .rejected => (notFound? o.detail).isSome || (o.detail.splitOn "Model not found: ").length > 1
  | .matter .upstreamColumns => true
  | _ => false

/-- 意味: 対象に、ほかの妨げの結果ではない「判定できない」妨げがあるか。 -/
def TargetReport.undecided (t : TargetReport) : Bool := t.obstacles.any fun o => o.cls == .undetermined && !o.follows

/-- 意味: 診断の対象の位置づけ。 -/
def TargetReport.standing (t : TargetReport) : Standing := Assess.standing t.classes t.lacks t.undecided

def Standing.word : Standing → String
  | .missingInformation => "missingInformation"
  | .within => "within"
  | .outside => "outside"
  | .defective => "defectiveInput"
  | .undetermined => "undetermined"
  | .needsDefinition => "needsDefinition"

def Standing.text : Standing → String
  | .within => Class.inRange.name ++ ": the SQL can be converted (nothing is proved by this)"
  | .needsDefinition => Class.inRange.name ++ " only after an external contract is declared for a function or a model; no other obstacle was found, as far as the SQL could be examined without it"
  | .outside => "outside the range: a feature this version does not support was found (information can be missing besides)"
  | .missingInformation => Class.undetermined.name ++ " yet, because information is missing: the columns of an input table, the declaration of a table the SQL reads, or a compile result of dbt; no unsupported feature was found so far"
  | .undetermined => Class.undetermined.name ++ ": the SQL could not be analysed or not be examined as a whole, and no missing information was found; no unsupported feature was found so far"
  | .defective => "not judged: the compiled project has a defect there"

/-- 意味: 位置づけが `s` である対象の数。 -/
def standingCount (ts : List TargetReport) (s : Standing) : Nat :=
  (ts.filter fun t => t.standing == s).length

/-- 題名: 位置づけごとの件数を足すと、対象の数にちょうど等しい。二重に数えられる対象も、抜ける対象も無い

**The counts at the top add up**: every table is in exactly one of them.

変数:
* `ts` — 数える対象。例: 最終テーブルのすべて -/
theorem standingCount_total (ts : List TargetReport) :
    (Standing.all.map (standingCount ts)).sum = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Standing.all, standingCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.filter_cons, List.length_cons] at ih ⊢
    cases t.standing <;> simp <;> omega

/-- 題名: 冒頭で「範囲内」に数えられるのは、区分が「範囲内」の対象だけである

変数:
* `t` — 診断の対象 -/
theorem standing_within (t : TargetReport) : t.standing = .within ↔ .inRange ∈ t.classes := by
  unfold TargetReport.standing standing
  constructor
  · intro h
    split at h
    · rename_i hc
      simpa using hc
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
  · intro h
    simp [h]

/-- 題名: 渡せば済む情報が足りない対象は、範囲外か成果物の欠陥に数えられるのでなければ、「情報が足りない」に数えられる

**A missing schema, declaration or compile result is never counted as something that merely could not be analysed**, and never
as within the range or as waiting for a contract.

変数:
* `t` — 診断の対象
* `o` — その対象か、依存閉包のノードの妨げ。例: 外部の入力テーブルのスキーマが分からない -/
theorem missing_information_counted (t : TargetReport) (o : Obstacle) (ho : o ∈ t.obstacles) (hl : o.feature.lacks = true) :
    t.standing = .missingInformation ∨ t.standing = .outside ∨ t.standing = .defective := by
  have h1 : t.classes.contains .inRange = false := by
    cases hc : t.classes.contains Class.inRange with
    | false => rfl
    | true =>
      have hn := ((inRange_iff _ _).1 (List.contains_iff_mem.1 hc)).2
      rw [hn] at ho
      cases ho
  have h2 : t.lacks = true := List.any_eq_true.2 ⟨o, ho, hl⟩
  unfold TargetReport.standing standing
  rw [h1, h2]
  cases t.classes.contains Class.unsupported <;> cases t.classes.contains Class.defectiveInput <;> simp

/-- The class "additional definition needed" is there only because of an obstacle of that class. -/
private theorem listed_obstacle (converted : Bool) (os : List Obstacle) (h : .additionalDefinition ∈ classesOf converted os) :
    ∃ o ∈ os, o.cls = .additionalDefinition := by
  unfold classesOf at h
  cases os with
  | nil => cases converted <;> simp at h
  | cons a rest =>
    obtain ⟨o, ho, he⟩ := List.any_eq_true.1 (List.mem_filter.1 h).2
    exact ⟨o, ho, by simpa using he⟩

/-- 題名: 「契約があれば範囲内」に数えられる対象には、契約で除ける妨げが必ずあり、残りの妨げは、契約が無いことか上流のノードの妨げの結果だけである

**A table is counted as waiting for a contract only if nothing else was found in its closure**: no unsupported feature, no
defect, no missing information, and nothing else that is not known. Another obstacle can appear after the contract is declared.

変数:
* `t` — 診断の対象
* `h` — その対象が「契約があれば範囲内」に数えられること -/
theorem needs_definition (t : TargetReport) (h : t.standing = .needsDefinition) :
    (∃ o ∈ t.obstacles, o.cls = .additionalDefinition) ∧
      ∀ o ∈ t.obstacles, o.cls = .additionalDefinition ∨ (o.cls = .undetermined ∧ o.follows = true) := by
  unfold TargetReport.standing standing at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i _ hUnsupported hDefective _ hNeeds
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hNeeds
    obtain ⟨hc, hu⟩ := hNeeds
    refine ⟨?_, fun o ho => ?_⟩
    · exact listed_obstacle t.converted t.obstacles (List.contains_iff_mem.1 hc)
    · have hl : o.cls ∈ t.classes := obstacle_class_listed t.converted t.obstacles o ho
      cases hk : o.cls with
      | inRange => exact absurd hk (Feature.cls_ne_inRange o.feature)
      | additionalDefinition => exact .inl rfl
      | unsupported => rw [hk] at hl; exact absurd (List.contains_iff_mem.2 hl) hUnsupported
      | defectiveInput => rw [hk] at hl; exact absurd (List.contains_iff_mem.2 hl) hDefective
      | undetermined =>
        refine .inr ⟨rfl, ?_⟩
        cases hf : o.follows with
        | true => rfl
        | false =>
          have : t.undecided = true := List.any_eq_true.2 ⟨o, ho, by simp [hk, hf]⟩
          rw [hu] at this
          cases this
  · cases h

/-- 意味: 範囲内の対象のうち、外部の処理について、プロジェクトの契約か、BigQuery の文書から取った性質に頼るもの。 -/
def withinUnderContract (ts : List TargetReport) : List TargetReport :=
  ts.filter fun t => t.standing == .within && (t.marks.contains .contract || t.marks.contains .documented)

/-- 題名: 冒頭で「外部契約に頼る」に数えられるのは、「範囲内」で、外部契約に頼る印か、BigQuery の文書から取った性質に頼る印の付いた対象のすべてであり、それだけである

**No table that needs a contract hides among those within the range.** That the mark stands wherever a contract is
called is `contract_marked`.

変数:
* `ts` — 数える対象
* `t` — その 1 つ -/
theorem mem_withinUnderContract (ts : List TargetReport) (t : TargetReport) :
    t ∈ withinUnderContract ts ↔ t ∈ ts ∧ .inRange ∈ t.classes ∧ (.contract ∈ t.marks ∨ .documented ∈ t.marks) := by
  unfold withinUnderContract
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, standing_within, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]

/-- The counts of some tables, each table in one of them.

意味: 対象の並びの件数。全体の数、「範囲内」のうち外部契約に頼るものの数、位置づけごとの数。 -/
structure Counts where
  total : Nat
  underContract : Nat
  standings : List (Standing × Nat)

/-- 意味: 対象の並び `ts` の件数。0 件の位置づけも載せる。 -/
def Counts.of (ts : List TargetReport) : Counts :=
  ⟨ts.length, (withinUnderContract ts).length, Standing.all.map fun s => (s, standingCount ts s)⟩

end Flowtract.Assess
