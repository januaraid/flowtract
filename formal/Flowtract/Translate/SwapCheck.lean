import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Sent
import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Named
import Flowtract.GoogleSql.Tree.Script.Swaps

/-!
# The check of the statements that replace partitions

For an update that replaces the partitions its new rows are of (dbt: `insert_overwrite` without
`partitions`, `microbatch`, with or without `copy_partitions`; Dataform: `INSERT_OVERWRITE`), the statements as they were read have
to be of the shape `Tree.script_swaps` speaks about, with the partition the declaration names. A
script of another shape ends as a failure of Flowtract's own, because it wrote these statements. The exception is an update whose condition for
deleting rows the user extended (`incrementalPredicates` of Dataform): that text is the user's, so a shape that is not recognised is no failure, and
nothing is claimed of it beyond the meaning of the statements themselves.

For dbt's `insert_overwrite` with `partitions` the user names the partitions, and the statement has to be the MERGE `Tree.Dml.names` describes.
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
  else some (.by_ (.lib (.time .dateOf)))

/-- 意味: 名前 `n` の列の位置。大文字と小文字は区別せず、逆引用符は除いて比べる。 -/
def placeOf (names : List String) (n : String) : Option Nat :=
  names.findIdx? fun c => GoogleSql.Tree.sameColumn c (String.ofList (n.toList.filter (· != '`')))

/-- 意味: 分割を置き換える更新の、宣言。`field` は分割の列、`slicing` はその値から分割を決める仕方（読めなければ「なし」）。`narrowed` は、消す行を絞る条件を、利用者が加えたか。`listed` は、
置き換える分割が、新しい行の属するものではなく、利用者の書いた一覧のものか。 -/
structure Replacing where
  field : String
  slicing : Option Slicing
  narrowed : Bool := false
  listed : Bool := false
  deriving DecidableEq

/-- 意味: Dataform の `partitionBy` の文字列が定める、分割の列と、その値から分割を決める仕方。列だけの式ではその値、`DATE(列)` では日付、単位のある式ではその単位の始まり、整数の範囲では、作った配列での位置。
配列を作れないか、小さい順でなければ、仕方は「なし」。 -/
def writtenSlicing (text : String) : Option (String × Option Slicing) :=
  (Adapter.Dataform.partitionBy? text).map fun p => (p.1,
    match Adapter.Dataform.rangeWritten? text, p.2 with
    | some (a, b, i), _ => do
      let bs ← GoogleSql.Tree.writtenBounds? [← a.toInt?, ← b.toInt?, ← i.toInt?]
      if GoogleSql.Core.ascending (bs.map fun b => some (.int b)) then some (.bucket bs) else none
    | none, some u => match Adapter.clauseWords false [] text.toList with
      | some [_] => some .whole
      | some [_, _, _, _] => some (.by_ (.lib (.time .dateOf)))
      | _ => some (.by_ (.lib (.time (.trunc (GoogleSql.Tree.unitPart u)))))
    | none, none => none)

/-- 意味: 更新が、新しい行の属する分割か、利用者の挙げた分割を置き換えるものであるときの、その宣言。ほかでは「なし」。 -/
def replacingOf : Adapter.UpdateStatement → Option Replacing
  | .dbt d => match d.method with
    | .overwriteDynamic p => some ⟨p.field, slicingOf p, false, false⟩
    | .overwriteStatic p _ => some ⟨p.field, slicingOf p, false, true⟩
    | _ => none
  | .dataform d => match d.method with
    | .overwrite by_ => (writtenSlicing by_).map fun x => ⟨x.1, x.2, d.restriction != "", false⟩
    | _ => none
  | _ => none

/-- 意味: ノードの更新についての `replacingOf`。 -/
def _root_.Flowtract.Adapter.RawNode.swapped (n : Adapter.RawNode) : Option Replacing := (n.incremental.map (·.statement)).bind replacingOf

/-- 意味: 置き換えに使う名前が互いに違い、文の並び `cs` が、`s` のとおりに分割を置き換える文を含むこと。 -/
def swapHolds (s : Swapping) (cs : List Command) : Bool := s.var != s.temp && s.var != s.target && s.temp != s.target && s.stands cs

/-- **What the statements replace**, found from the declaration and the names of the columns.

意味: 列が `names` の対象 `target` について、文の並び `cs` が、分割の宣言 `p` のとおりに分割を置き換えるときの、置き換えに使うもの。新しい行のテーブルは、`cs` が問い合わせから作るもの、変数は、`cs` が値を入れるものから探す。
新しい行のどの列が対象のどの列になるかは、列の名前で決まる。見つからなければ「なし」。 -/
def swapOf (target : String) (names : List String) (p : Replacing) (cs : List Command) : Option Swapping := do
  let slicing ← p.slicing
  let place ← placeOf names p.field
  cs.findSome? fun
    | .create temp .replace _ q => do
      let made := q.output.map (·.1)
      let source ← placeOf made p.field
      let order ← names.mapM (placeOf made)
      cs.findSome? fun
        | .set [var] _ =>
          let s : Swapping := ⟨target, temp, var, place, order, source, slicing, p.narrowed⟩
          if swapHolds s cs then some s else none
        | _ => none
    | _ => none

/-- 意味: 列が `names` の対象 `target` について、文の並び `cs` が、宣言 `p` の列と仕方で分割を決め、一覧にある分割を消して新しい行を加える MERGE（`GoogleSql.Tree.Dml.names`）を含むこと。 -/
def namesRight (target : String) (names : List String) (p : Replacing) (cs : List Command) : Bool :=
  p.slicing.any fun g => (placeOf names p.field).any fun k => GoogleSql.Tree.namesAmong target k g cs

/-- 題名: 見つかった置き換えは、宣言された対象、列、分割の仕方のもので、文の並びは、そのとおりに分割を置き換える文を含む

変数:
* `target`、`names` — 対象と、その列の名前
* `p` — 分割の宣言
* `cs` — 文の並び
* `s` — 見つかった置き換え -/
theorem swapOf_ok {target : String} {names : List String} {p : Replacing} {cs : List Command} {s : Swapping} (h : swapOf target names p cs = some s) :
    s.target = target ∧ p.slicing = some s.slicing ∧ s.narrowed = p.narrowed ∧ placeOf names p.field = some s.place ∧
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
        exact ⟨rfl, h1, rfl, h2, ⟨_, _, hc, h5, h4⟩, h7⟩
      · cases h6
    · cases h6
  · cases h3

/-- 題名: 小さい順の整数の配列での位置は、どのノードのどの文で求めても同じである

変数:
* `bs` — 配列の整数
* `R` — 実行の世界
* `n`、`m` — 2 つの文が使う、関数の意味を決める名前
* `v` — 列の値 -/
theorem bucket_shared {bs : List Int} (h : GoogleSql.Core.ascending (bs.map fun b => some (.int b)) = true) (R : RunWorld) (n m : String) (v : GoogleSql.Core.Value) :
    (Slicing.bucket bs).value (R.env n) v = (Slicing.bucket bs).value (R.env m) v := by
  have other : (GoogleSql.Core.TwofoldFact.rangeBucket .int64).other [v, GoogleSql.Tree.boundsValue bs] = none := by
    simp [GoogleSql.Core.TwofoldFact.other, GoogleSql.Core.TwofoldFact.second, GoogleSql.Tree.boundsValue, h]
  have known : (GoogleSql.Core.BuiltinFn.twofold (.rangeBucket .int64)).entry.known [v, GoogleSql.Tree.boundsValue bs] = some ((GoogleSql.Core.TwofoldFact.rangeBucket .int64).first [v, GoogleSql.Tree.boundsValue bs]) := by
    show (GoogleSql.Core.TwofoldFact.rangeBucket .int64).known _ = _
    simp [GoogleSql.Core.TwofoldFact.known, GoogleSql.Core.TwofoldFact.strict, other]
  have fixed : ∀ E : GoogleSql.Core.Env, (Slicing.bucket bs).value E v = (GoogleSql.Core.TwofoldFact.rangeBucket .int64).first [v, GoogleSql.Tree.boundsValue bs] := fun E => by
    show E.fns.value (.twofold (.rangeBucket .int64)) _ = _
    unfold GoogleSql.Core.Fns.value; rw [known]
  rw [fixed, fixed]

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
    · cases h; rfl

theorem writtenSlicing_shared {text f : String} {g : Slicing} (h : writtenSlicing text = some (f, some g)) (R : RunWorld) (n m : String) (v : GoogleSql.Core.Value) :
    g.value (R.env n) v = g.value (R.env m) v := by
  unfold writtenSlicing at h
  obtain ⟨p, -, h⟩ := Option.map_eq_some_iff.1 h
  have h := (Prod.mk.inj h).2
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, bs, -, h⟩ := h
    split at h
    · rename_i h1; cases h; exact bucket_shared h1 R n m v
    · cases h
  · split at h <;> cases h <;> rfl
  · cases h

/-- 題名: 分割を置き換える更新の、宣言された分割の値は、どのノードのどの文で求めても同じである

変数:
* `n` — 成果物のノード
* `q` — その更新の宣言
* `g` — それが定める、分割を決める仕方
* `R` — 実行の世界
* `a`、`b` — 2 つの文が使う、関数の意味を決める名前
* `v` — 列の値 -/
theorem swapped_shared {n : Adapter.RawNode} {q : Replacing} {g : Slicing} (h : n.swapped = some q) (hg : q.slicing = some g) (R : RunWorld) (a b : String) (v : GoogleSql.Core.Value) :
    g.value (R.env a) v = g.value (R.env b) v := by
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
  unfold replacingOf at h
  split at h
  · split at h <;> cases h <;> exact slicingOf_shared hg R a b v
  · split at h
    · obtain ⟨⟨f, x⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      cases hg
      exact writtenSlicing_shared h1 R a b v
    · cases h
  · cases h

end Flowtract.Translate
