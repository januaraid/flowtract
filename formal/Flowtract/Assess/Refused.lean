import Flowtract.Adapter.Refused
import Flowtract.Assess.Diagnosis

/-!
# Flowtract.Assess.Refused — "BigQuery does not accept this" beside "Flowtract does not support this"

An obstacle of the class "unsupported" can be a gap of Flowtract, or something that does not run at all. For the second, the diagnosis says who
refuses it and on which ground. It is said only where a rule states it: a setting of `Flowtract.Adapter.nevers`, an output column that no table
can have, a set operation the language does not have. An obstacle without this mark can still be refused by BigQuery, and a statement
the analyzer rejects is never marked, because the analyzer is not BigQuery. The mark changes no class.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Never Refuser nevers)

/-- 意味: 受け付けない相手と、その根拠を述べた文と、文の根拠。 -/
structure Refusal where
  by_ : Refuser
  ground : String
  grounds : List Ground
  held : grounds ≠ []
  deriving DecidableEq

/-- 意味: 種別 `kind` のノードについて、成果物の記載から分かった理由の文 `detail` が、規則 `r` の述べるものか。 -/
def _root_.Flowtract.Adapter.Never.says (r : Never) (kind detail : String) : Bool :=
  (r.kinds.isEmpty || r.kinds.contains kind) && (r.reason ++ ": ").toList.isPrefixOf detail.toList

/-- 意味: GoogleSQL の文法に無い集合演算と、変換がそれを断る文。 -/
def setOperations : List (String × String) :=
  [("INTERSECT_ALL", "INTERSECT ALL"), ("EXCEPT_ALL", "EXCEPT ALL")].map fun p =>
    ((GoogleSql.Tree.ReadRefusal.value "ResolvedSetOperationScan" "op_type" p.1 GoogleSql.Tree.setOperationsRead).describe, p.2)

/-- **Who refuses what an obstacle is about, where a rule says so.**

意味: 種別 `kind` のノードの妨げ `o` が、Flowtract の対応範囲によらず、BigQuery かツールが受け付けないものについてなら、その相手と根拠。
規則の無いものでは「なし」で、受け付けられるとは言わない。 -/
def refusal? (kind : String) (o : Obstacle) : Option Refusal :=
  match o.basis with
  | .artifact => (nevers.find? (·.says kind o.detail)).map fun r => ⟨r.by_, r.ground, r.grounds, r.held⟩
  | .analysis =>
    if o.feature = .matter .outputColumn ∧ o.part = some .create then
      some ⟨.bigQuery, "a table or a view cannot have such a column, and the statement that creates it fails",
        [.states "data-definition-language#column_name_and_column_schema"], List.cons_ne_nil _ _⟩
    else (setOperations.find? (·.1.toList.isPrefixOf o.detail.toList)).map fun p =>
      ⟨.bigQuery, "the documented syntax of BigQuery has INTERSECT and EXCEPT with DISTINCT only, and no " ++ p.2,
        [.states "query-syntax#set_operators"], List.cons_ne_nil _ _⟩
  | _ => none

/-- 題名: 読み取りが、受け付けられない設定の規則によって断ったノードには、その理由の妨げが挙がり、受け付けない相手が必ず示される

**A node the reading refuses by one of the rules has an obstacle that says who refuses it.**

変数:
* `n` — 成果物のノード
* `r` — 受け付けられない設定の規則
* `value` — 書かれていた値
* `hm` — コンパイル結果が足りないノードではないこと
* `h` — 読み取りが、この規則の理由で断っていること
* `hk` — ノードの種別が、規則の当てはまるものであること -/
theorem refused_marked (n : Adapter.RawNode) (r : Never) (value : String) (hr : r ∈ nevers) (hm : Adapter.missingResultKind n.kind = false)
    (h : r.on value ∈ n.unsupported) (hk : r.kinds = [] ∨ Adapter.kindName n.kind ∈ r.kinds) :
    ∃ o ∈ artifactObstacles n, o.detail = r.reason ++ ": " ++ value ∧ (refusal? (Adapter.kindName n.kind) o).isSome = true := by
  refine ⟨⟨Feature.ofSetting r.reason, none, .artifact, r.reason ++ ": " ++ value, [], none⟩, List.mem_append_left _ (List.mem_append_left _ ?_), rfl, ?_⟩
  · rw [hm]
    exact List.mem_map.2 ⟨_, (n.mem_reasons _).2 h, rfl⟩
  · simp only [refusal?, Option.isSome_map, List.find?_isSome]
    refine ⟨r, hr, ?_⟩
    rw [Never.says, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rcases hk with hk | hk
      · simp [hk]
      · simp [hk]
    · simp [String.toList_append, List.append_assoc]

/-- 題名: 解析器が断った文と、解析できなかった文の妨げには、BigQuery が受け付けないとは示さない

**No claim about BigQuery where only the analyzer or the words of the SQL speak.**

変数:
* `kind` — ノードの種別
* `o` — 妨げ -/
theorem refusal_grounded (kind : String) (o : Obstacle) (h : o.basis ≠ .artifact) (h' : o.basis ≠ .analysis) : refusal? kind o = none := by
  unfold refusal?
  split
  · exact absurd ‹_› h
  · exact absurd ‹_› h'
  · rfl

end Flowtract.Assess
