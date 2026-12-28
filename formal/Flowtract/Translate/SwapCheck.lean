import Flowtract.Adapter.Sent
import Flowtract.GoogleSql.Tree.Script.Swaps

/-!
# The check of the statements that replace partitions

For a dbt model whose update replaces the partitions its new rows are of (`insert_overwrite` without
`partitions`, `microbatch`, with or without `copy_partitions`), the statements as they were read have
to be of the shape `Tree.script_swaps` speaks about, with the partition the declaration names. A
script of another shape is refused.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Swapping Slicing Command)
open GoogleSql.Core (RunWorld)

/-- 意味: dbt の設定に書かれた、時刻を区切る大きさ。 -/
def partitionPart : String → Option GoogleSql.Core.TimePart
  | "hour" => some .hour
  | "day" => some .day
  | "month" => some .month
  | "year" => some .year
  | _ => none

/-- 意味: 分割の宣言 `p` のとき、列の値から分割を決める仕方。日付の列を日で分けるときは日付そのもの、時刻の列は区切りの始まり、整数の列は幅の始まり（幅が 1 なら値そのもの）。 -/
def slicingOf (p : Adapter.PartitionSpec) : Option Slicing :=
  if p.dataType == "int64" then match p.range with
    | some (start, _, interval) => if interval == "1" then some .whole else do some (.range (← start.toInt?) (← interval.toInt?))
    | none => some .whole
  else if p.truncated then (partitionPart p.granularity).map fun q => .by_ (.lib (.time (.trunc q)))
  else some (.by_ (.builtin (.typed ⟨.date, [.date]⟩)))

/-- 意味: 名前 `n` の列の位置。大文字と小文字は区別せず、逆引用符は除いて比べる。 -/
def placeOf (names : List String) (n : String) : Option Nat :=
  names.findIdx? fun c => GoogleSql.Tree.sameColumn c (String.ofList (n.toList.filter (· != '`')))

/-- 意味: 更新が、新しい行の属する分割を置き換えるものであるときの、分割の宣言。ほかでは「なし」。 -/
def _root_.Flowtract.Adapter.RawNode.swapped (n : Adapter.RawNode) : Option Adapter.PartitionSpec :=
  match (n.incremental.map (·.statement) : Option Adapter.UpdateStatement) with
  | some (.dbt d) => match d.method with
    | .overwriteDynamic p => some p
    | _ => none
  | _ => none

/-- 意味: 置き換えに使う名前が互いに違い、文の並び `cs` が、`s` のとおりに分割を置き換える文を含むこと。 -/
def swapHolds (s : Swapping) (cs : List Command) : Bool := s.var != s.temp && s.var != s.target && s.temp != s.target && s.stands cs

/-- **What the statements replace**, found from the declaration and the names of the columns.

意味: 列が `names` の対象 `target` について、文の並び `cs` が、分割の宣言 `p` のとおりに分割を置き換えるときの、置き換えに使うもの。新しい行のテーブルは、`cs` が問い合わせから作るもの、変数は、`cs` が値を入れるものから探す。
新しい行のどの列が対象のどの列になるかは、列の名前で決まる。見つからなければ「なし」。 -/
def swapOf (target : String) (names : List String) (p : Adapter.PartitionSpec) (cs : List Command) : Option Swapping := do
  let slicing ← slicingOf p
  let place ← placeOf names p.field
  cs.findSome? fun
    | .create temp .replace _ q => do
      let made := q.output.map (·.1)
      let source ← placeOf made p.field
      let order ← names.mapM (placeOf made)
      cs.findSome? fun
        | .set [var] _ =>
          let s : Swapping := ⟨target, temp, var, place, order, source, slicing⟩
          if swapHolds s cs then some s else none
        | _ => none
    | _ => none

/-- 題名: 見つかった置き換えは、宣言された対象、列、分割の仕方のもので、文の並びは、そのとおりに分割を置き換える文を含む

変数:
* `target`、`names` — 対象と、その列の名前
* `p` — 分割の宣言
* `cs` — 文の並び
* `s` — 見つかった置き換え -/
theorem swapOf_ok {target : String} {names : List String} {p : Adapter.PartitionSpec} {cs : List Command} {s : Swapping} (h : swapOf target names p cs = some s) :
    s.target = target ∧ slicingOf p = some s.slicing ∧ placeOf names p.field = some s.place ∧
      (∃ t q, .create s.temp .replace t q ∈ cs ∧ names.mapM (placeOf (q.output.map (·.1))) = some s.order ∧ placeOf (q.output.map (·.1)) p.field = some s.source) ∧
      swapHolds s cs = true := by
  unfold swapOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨g, h1, k, h2, h3⟩ := h
  obtain ⟨c, hc, h3⟩ := List.exists_of_findSome?_eq_some h3
  split at h3
  · simp only [Option.bind_eq_some_iff] at h3
    obtain ⟨source, h4, order, h5, h6⟩ := h3
    obtain ⟨c', -, h6⟩ := List.exists_of_findSome?_eq_some h6
    split at h6
    · split at h6
      · rename_i h7; cases h6
        exact ⟨rfl, h1, h2, ⟨_, _, hc, h5, h4⟩, h7⟩
      · cases h6
    · cases h6
  · cases h3

private theorem date_shared (R : RunWorld) (n m : String) (vs : List GoogleSql.Core.Value) :
    (GoogleSql.Core.Fn.builtin (.typed ⟨.date, [.date]⟩)).app (R.env n) vs = (GoogleSql.Core.Fn.builtin (.typed ⟨.date, [.date]⟩)).app (R.env m) vs :=
  R.shared n m rfl

/-- 題名: 宣言された分割の値は、どのノードのどの文で求めても同じである

変数:
* `p` — 分割の宣言
* `g` — それが定める、分割を決める仕方
* `R` — 実行の世界
* `n`、`m` — 2 つの文が使う、関数の意味を決める名前
* `v` — 列の値 -/
theorem slicingOf_shared {p : Adapter.PartitionSpec} {g : Slicing} (h : slicingOf p = some g) (R : RunWorld) (n m : String) (v : GoogleSql.Core.Value) :
    g.value (R.env n) v = g.value (R.env m) v := by
  unfold slicingOf at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, _, -, h⟩ := h
        cases h; rfl
    · cases h; rfl
  · split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h; exact date_shared R n m [v]

end Flowtract.Translate
