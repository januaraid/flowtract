import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Rounding — which rounding a column with a precision has

A column `NUMERIC(P, S)` rounds what is written to it. The mode is written for the column (`rounding_mode`), or for its table
(`default_rounding_mode`), or it is the default of the dataset, which no statement of the script says. Only the last case is a fact to
confirm outside (`roundingNotes_iff`). A column with `ROUND_HALF_EVEN` rounds with the function `ROUND` first and is then brought to its
precision; the second step changes nothing (`rounded_once`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 題名: 丸め方について外で確かめることが挙がるのは、桁数の指定があり、丸め方がどこにも書かれていない列か、列の中の欄や要素があるとき、ちょうどそのときである

列に書かれた丸め方が優先し、無ければテーブルに書かれた既定の丸め方に従う。どちらも無い列だけが、データセットの設定による。配列や STRUCT の列の中の欄と要素も同じで、そのうち丸め方の書かれていない所は `unsaid` にある。

変数:
* `name` — テーブルの名前。例: `mart.prices`
* `cs` — 作る列の、名前と制限
* `c` — そのうちの 1 つ。例: 桁数の指定が NUMERIC(10, 2) の `amount` -/
theorem roundingNotes_iff (name : String) (cs : List (String × Limit)) :
    roundingNotes name cs ≠ [] ↔ ∃ c ∈ cs, (c.2.digits.isSome = true ∧ c.2.even = none) ∨ c.2.unsaid ≠ [] := by
  simp only [roundingNotes, ne_eq, ite_eq_left_iff, List.cons_ne_nil, imp_false, Decidable.not_not, List.isEmpty_iff, List.flatMap_eq_nil_iff, Bool.and_eq_true,
    Option.isNone_iff_eq_none, List.append_eq_nil_iff, List.map_eq_nil_iff, ite_eq_right_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h fun c hc => ⟨fun hq => hn ⟨c, hc, .inl hq⟩, Classical.byContradiction fun hu => hn ⟨c, hc, .inr hu⟩⟩
  · rintro ⟨c, hc, hq⟩ h
    exact hq.elim (h c hc).1 fun hu => hu (h c hc).2

/-- 題名: ALTER TABLE が加える列に、桁数の指定があり、丸め方がどこにも書かれていない所があれば、外で確かめるという文が必ず記録に残る

列を後の文が消しても、記録は残る。述べるのは、文の前に見えるテーブルについてで、そこから LIKE や COPY で作った別の名前のテーブルの列は、それを作る文が記録に残す（`rounded_once`）。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `name` — テーブルの名前
* `quiet` — IF EXISTS と書かれていること
* `actions` — 文の操作。例: `ADD COLUMN x NUMERIC(5, 2)`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の前に在るテーブル
* `cs` — 文の後の列
* `c` — その 1 つ
* `ns` — 列の、名前と制限
* `n` — 記録に残る文 -/
theorem altered_rounds {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) {t : ScopeTable} (ht : s.table? name = some t) :
    ∃ cs : List AlteredColumn, r.2.table? name = some { t with cols := cs.map fun c => (c.name, c.type), limits := cs.map (·.limit), defaults := cs.map (·.initial) } ∧
      ∀ c ∈ cs, c.source = .fresh → (c.limit.digits.isSome = true ∧ c.limit.even = none) ∨ c.limit.unsaid ≠ [] → ∃ ns, ∃ n ∈ roundingNotes name ns, n ∈ r.2.notes := by
  unfold Scope.alterOf at h
  rw [ht] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  obtain ⟨x, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  cases h
  have hn : t.name = name := by simpa using List.find?_some ht
  refine ⟨x.1, by simp [Scope.withTable, Scope.table?, hn], fun c hc h1 h2 => ?_⟩
  let ns : List (String × Limit) := (x.1.filter fun c => decide (c.source = .fresh)).map fun c => (c.name, c.limit)
  have hm : (c.name, c.limit) ∈ ns := List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [h1]⟩, rfl⟩
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ ((roundingNotes_iff name ns).2 ⟨_, hm, h2⟩)
  exact ⟨_, n, hn, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hn))⟩

open Core (roundDiv)
open Core.NumberFact (halfEven halfAway)

/-- Dividing a multiple of the unit leaves nothing to round. -/
theorem roundDiv_multiple (k u : Int) (h : 0 < u) : roundDiv (k * u) u = k := by
  have hu : 0 < u.natAbs := Int.natAbs_pos.2 (by omega)
  have e : (2 * (k * u).natAbs + u.natAbs) / (2 * u.natAbs) = k.natAbs := by
    rw [Int.natAbs_mul, show 2 * (k.natAbs * u.natAbs) + u.natAbs = u.natAbs * (2 * k.natAbs + 1) by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm u.natAbs, Nat.mul_assoc, Nat.mul_left_comm], show 2 * u.natAbs = u.natAbs * 2 from Nat.mul_comm .., Nat.mul_div_mul_left _ _ hu]
    omega
  rw [roundDiv, e, Int.sign_mul, Int.sign_eq_one_of_pos h, Int.mul_one, Int.mul_one, Int.sign_mul_natAbs]

/-- 題名: 偶数の側へ丸めた値は、同じ桁への 2 度めの丸めで変わらない

ROUND_HALF_EVEN と書かれた列に書く値は、先に偶数の側へ丸め、それから桁数に合わせる。2 度めは、0 から遠いほうへの丸めだが、値はもう単位の整数倍である。

変数:
* `x` — 最小の単位を 1 とする整数で書いた値
* `u` — 丸める桁の単位。正の整数。例: 小数点以下 9 桁の数を 2 桁に丸めるなら 10 の 7 乗 -/
theorem rounded_once (x u : Int) (h : 0 < u) : halfAway (halfEven x u) u = halfEven x u := by
  unfold halfAway halfEven
  split <;> rw [roundDiv_multiple _ _ h]

end Flowtract.GoogleSql.Tree
