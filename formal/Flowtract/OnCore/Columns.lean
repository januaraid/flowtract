import Flowtract.OnCore.Obligation
import Flowtract.Schema

/-!
# Flowtract.OnCore.Columns — the output columns a specification states, against those of the SQL

The names of the columns of the final table are its interface to the people and systems that read
it. A statement of a requirement says them (`ReqDef.columns`). Here is what is wrong with a list
of columns as a specification writes it (`columnFaults`), and where two lists differ
(`columnDifferences`): by position, so that two exchanged columns of the same type are two
differences. Names are compared exactly, letter case included; whether two names of one list are
the same is decided without regard to letter case, as BigQuery does (`Schema.nameKey`).

Not covered: the columns of the real table, views downstream, descriptions of columns, the order of
fields inside a STRUCT, and a renaming by the framework or by BigQuery.
-/

namespace Flowtract.OnCore

open Flowtract.GoogleSql.Core

/-- 意味: 仕様が述べる出力の列の一覧そのものの欠陥。列が 1 つも無い、名前が空の列がある（位置は先頭が 0）、同じ名前の列が 2 つ以上ある（BigQuery と同じく、大文字と小文字の違いを除いて比べる）、のいずれか。

例: `order_id` と `Order_ID` の 2 列を述べる仕様は「同じ名前の列が 2 つ以上ある」。 -/
inductive ColumnFault where
  | noColumns
  | emptyName (position : Nat)
  | repeatedName (name : String)
  deriving DecidableEq, Repr

/-- 意味: 仕様が述べる出力の列の一覧の欠陥を挙げたもの。欠陥が無ければ空。

例: `[⟨"order_id", .int64⟩, ⟨"", .int64⟩]` には、位置 1 の「名前が空」。 -/
def columnFaults (cs : List OutputColumn) : List ColumnFault :=
  (if cs.isEmpty then [.noColumns] else []) ++
  (cs.zipIdx.filter (·.1.name == "")).map (fun x => .emptyName x.2) ++
  (cs.zipIdx.filter fun x => x.1.name != "" &&
    (cs.take x.2).any fun d => Schema.nameKey d.name == Schema.nameKey x.1.name).map
      (fun x => .repeatedName x.1.name)

/-- 題名: 欠陥の無い列の一覧には、列が 1 つ以上あり、どの名前も空でなく、大文字と小文字の違いを除いて同じ名前は 2 つと無い

変数:
* `cs` — 仕様が述べる出力の列の一覧。例: `order_id`、`amount_cents` の 2 列 -/
theorem columnFaults_nil (cs : List OutputColumn) (h : columnFaults cs = []) :
    cs ≠ [] ∧ (∀ c ∈ cs, c.name ≠ "") ∧ (cs.map fun c => Schema.nameKey c.name).Nodup := by
  simp only [columnFaults, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hne : ∀ c ∈ cs, c.name ≠ "" := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have := h2 (cs[k], k) (by simp [List.mem_zipIdx_iff_getElem?])
    simpa using this
  refine ⟨?_, hne, ?_⟩
  · intro he; simp [he] at h1
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    have := h3 (cs[j], j) (by simp [List.mem_zipIdx_iff_getElem?])
    apply this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq]
    exact ⟨hne _ (List.getElem_mem _), cs[i],
      List.mem_iff_getElem.2 ⟨i, by simp [List.length_take]; omega, by simp⟩, heq⟩

/-- 意味: 出力の列の、位置ごとの食い違い 1 件。位置（先頭が 0）と、仕様が述べる列と、SQL の出力の列。一方に
その位置の列が無ければ「なし」。 -/
structure ColumnDifference where
  position : Nat
  stated : Option OutputColumn
  actual : Option OutputColumn
  deriving DecidableEq, Repr

/-- **Where the stated columns and the columns of the SQL differ**, by position.

意味: 仕様が述べる出力の列と、SQL の出力の列の、食い違いの一覧（位置の順）。名前は、大文字と小文字の違いも
区別して比べる。

例: 仕様が `order_id`、`amount_cents`、SQL が `amount_cents`、`order_id` の順なら、位置 0 と位置 1 の 2 件。 -/
def columnDifferences (stated actual : List OutputColumn) : List ColumnDifference :=
  (List.range (max stated.length actual.length)).filterMap fun k =>
    if stated[k]? = actual[k]? then none else some ⟨k, stated[k]?, actual[k]?⟩

/-- 題名: 食い違いの一覧にあるのは、その位置の列が仕様と SQL で違うもの全部であり、それだけである

変数:
* `s` — 仕様が述べる出力の列。例: `order_id`、`amount_cents`
* `a` — SQL の出力の列。例: `amount_cents`、`order_id`
* `d` — 食い違い 1 件。例: 位置 0、仕様は `order_id`、SQL は `amount_cents` -/
theorem mem_columnDifferences (s a : List OutputColumn) (d : ColumnDifference) :
    d ∈ columnDifferences s a ↔
      d.stated = s[d.position]? ∧ d.actual = a[d.position]? ∧ d.stated ≠ d.actual := by
  simp only [columnDifferences, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, -, hk⟩
    split at hk
    · cases hk
    · cases hk; exact ⟨rfl, rfl, by assumption⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨d.position, ?_, ?_⟩
    · false_or_by_contra
      rename_i hn
      apply h3
      rw [h1, h2, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [← h1, ← h2, ite_eq_right h3]

/-- 題名: 食い違いが 1 件も無いのは、仕様が述べる列と SQL の出力の列が、数・順序・名前・型のすべてで同じとき、かつそのときに限る

変数:
* `s` — 仕様が述べる出力の列。例: `order_id`、`amount_cents`
* `a` — SQL の出力の列。例: 同じ 2 列 -/
theorem columnDifferences_nil_iff (s a : List OutputColumn) : columnDifferences s a = [] ↔ s = a := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro k
    false_or_by_contra
    rename_i hk
    have : (⟨k, s[k]?, a[k]?⟩ : ColumnDifference) ∈ columnDifferences s a :=
      (mem_columnDifferences _ _ _).2 ⟨rfl, rfl, hk⟩
    rw [h] at this; cases this
  · rintro rfl; simp [columnDifferences]

/-- 題名: 型が同じでも名前の違う 2 つの列を入れ替えると、入れ替えた 2 つの位置の両方が食い違いとして挙がる

変数:
* `x`、`y` — 入れ替わった 2 つの列。例: `order_id` と `amount_cents`（どちらも INT64） -/
theorem exchanged_columns_differ (x y : OutputColumn) (h : x.name ≠ y.name) :
    columnDifferences [x, y] [y, x] = [⟨0, some x, some y⟩, ⟨1, some y, some x⟩] := by
  have h1 : x ≠ y := fun e => h (by rw [e])
  simp [columnDifferences, List.range_succ, h1, h1.symm]

/-- 意味: 文字の符号位置を、`U+` と 4 桁以上の 16 進数で書いた文。例: 空白は `U+0020`。 -/
def codePoint (c : Char) : String :=
  let d := (Nat.toDigits 16 c.toNat).map Char.toUpper
  "U+" ++ String.ofList (List.replicate (4 - d.length) '0' ++ d)

/-- 意味: 画面で見えない文字かどうか。空白、制御文字、書式のための文字、前の文字に重なる記号。 -/
def invisible (c : Char) : Bool :=
  let n := c.toNat
  [(0, 0x20), (0x7F, 0xA0), (0xAD, 0xAD), (0x300, 0x36F), (0x61C, 0x61C), (0x115F, 0x1160), (0x1680, 0x1680),
    (0x17B4, 0x17B5), (0x180B, 0x180F), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x206F), (0x3000, 0x3000),
    (0x3099, 0x309A), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0),
    (0xE0000, 0xE0FFF)].any fun r => r.1 ≤ n && n ≤ r.2

/-- 意味: 英字と見間違えうる文字かどうか。ASCII でも、漢字・かな・ハングルでもない文字（ギリシア文字、キリル文字、
全角の英数字など）。 -/
def likeLatin (c : Char) : Bool :=
  126 < c.toNat && (c.toNat < 0x2E80 || (0xFF01 ≤ c.toNat && c.toNat ≤ 0xFF5E))

/-- 意味: 列の名前 `name` を別の名前 `other` と並べて見たとき、目では違いが分からないかもしれない文字を、
何文字目か（先頭を 1 と数える）と符号位置で書いた文。挙げるのは、見えない文字と、同じ位置の文字と違っていて
英字と見間違えうる文字だけである。2 つの名前が同じか、そのような文字が無ければ、空の文字列。 -/
def unusualCharacters (name other : String) : String :=
  if name = other then "" else
    ", ".intercalate ((name.toList.zipIdx.filter fun x =>
        invisible x.1 || (likeLatin x.1 && other.toList[x.2]?.any fun o => o != x.1 && (o.toNat ≤ 126 || likeLatin o))).map
      fun x => "character " ++ toString (x.2 + 1) ++ ": " ++ codePoint x.1)

/-- 意味: 理由を述べる文に、別の名前と並べて書く列の名前。目では違いが分からないかもしれない文字があれば、
その位置と符号位置を添える。 -/
def shownName (name other : String) : String :=
  let u := unusualCharacters name other
  if u = "" then name else name ++ " (" ++ u ++ ")"

#guard shownName "order_id" "orderid" == "order_id"
#guard shownName "id " "id" == "id  (character 3: U+0020)"
#guard shownName "\u03bfrder" "order" == "\u03bfrder (character 1: U+03BF)"
#guard shownName "注文番号" "order_id" == "注文番号"
#guard shownName "注文 番号" "注文番号" == "注文 番号 (character 3: U+0020)"
#guard shownName "a b" "a b" == "a b"

/-- 意味: 食い違いの中に、型の違いか、一方にしか無い位置（数の違い）があるか。名前だけの違いなら「いいえ」。 -/
def typesDiffer (ds : List ColumnDifference) : Bool :=
  ds.any fun d => d.stated.map (·.type) != d.actual.map (·.type)

/-- 題名: 食い違いに型か数の違いが無いのは、仕様が述べる列と SQL の出力の列の型の並びが同じとき、かつそのときに限る

変数:
* `s` — 仕様が述べる出力の列。例: `order_id`（INT64）、`amount_cents`（INT64）
* `a` — SQL の出力の列。例: `amount_cents`（INT64）、`order_id`（INT64） -/
theorem typesDiffer_false_iff (s a : List OutputColumn) :
    typesDiffer (columnDifferences s a) = false ↔ s.map (·.type) = a.map (·.type) := by
  simp only [typesDiffer, List.any_eq_false, bne_iff_ne, ne_eq, Classical.not_not]
  constructor
  · intro h
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map]
    by_cases hk : s[k]? = a[k]?
    · rw [hk]
    · exact h ⟨k, s[k]?, a[k]?⟩ ((mem_columnDifferences _ _ _).2 ⟨rfl, rfl, hk⟩)
  · intro h d hd
    obtain ⟨h1, h2, _⟩ := (mem_columnDifferences _ _ _).1 hd
    rw [h1, h2, ← List.getElem?_map, ← List.getElem?_map, h]

example : columnDifferences [⟨"order_id", .int64⟩] [⟨"Order_ID", .int64⟩] =
    [⟨0, some ⟨"order_id", .int64⟩, some ⟨"Order_ID", .int64⟩⟩] := by decide

example : columnFaults [⟨"a", .int64⟩, ⟨"A", .bool⟩, ⟨"", .bool⟩] = [.emptyName 2, .repeatedName "A"] := by
  decide

end Flowtract.OnCore
