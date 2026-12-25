import Flowtract.Verify.Reads

/-!
# Flowtract.Verify.ReadNames — which name a requirement writes for a reading of an input

What is asked is not whether the readings of an input are the same, but whether the requirement needs them told apart. "The order number is
not NULL" holds whichever reading is meant, so the plain name of the table is enough. "The sales are the sum of the order amounts" depends on it,
so it names the reading.

* An input that one statement reads has the plain name `t`.
* If several statements read it, every reading is named `t@<node>`. Where one node has several such statements in one run, the table the statement
  writes is added, `t@<node>/<table>`, and its place among the statements of the node that read `t` and write this table, `(1/2)`, if there are several.
  The plain name then names no reading.

The creation, the update and the full refresh of a node are its cases. One run has one of them, so the statements of different cases may share a name.
The names are decided from all cases together: a requirement is written once for all of them.

**Stated limit.** Two statements of a node that read the same input and write the same table are told apart by their order. If they change places, the
names stay and mean the statement that is now first or second. Nothing notices this, so every name is shown with the statement it stands for
(`standsFor`).
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

/-! ## The names -/

/-- 意味: 入力を読む文 1 つ。`table` は書くテーブル、`number` はノードの SQL の中で何番目の文か（1 から）、`line` は文の最初の行。 -/
structure ReadBy where
  table : String
  number : Nat
  line : String
  deriving DecidableEq, Repr

/-- 意味: ノード 1 つが、ある入力を読む文。`cases` は、実行の場合の呼び名（作成、更新、全件更新）と、その場合に入力を読む文の並び。

例: `mart.sales` が、作成では 1 つの文で、更新では 2 つの文で `raw.orders` を読む。 -/
structure NodeReads where
  node : String
  cases : List (String × List ReadBy)
  deriving DecidableEq, Repr

/-- 意味: 読み取りの場所。ノード、実行の場合の番号（0 から）、文。 -/
structure ReadPlace where
  node : String
  case : Nat
  statement : ReadBy
  deriving DecidableEq, Repr

/-- 意味: 入力を読む文があること。 -/
def NodeReads.reads (r : NodeReads) : Bool := r.cases.any (!·.2.isEmpty)

/-- 意味: どの場合にも、入力を読む文が 1 つまでであること。 -/
def NodeReads.once (r : NodeReads) : Bool := r.cases.all (·.2.length ≤ 1)

/-- 意味: 書くテーブルの並びが `ws` である文のうち、`i` 番目（0 から）で、`w` を書くものの、名前の `@` の後の部分。 -/
def NodeReads.label (r : NodeReads) (ws : List String) (w : String) (i : Nat) : String :=
  if r.once then r.node else
    r.node ++ "/" ++ w ++ (if ws.count w ≤ 1 then "" else "(" ++ toString ((ws.take (i + 1)).count w) ++ "/" ++ toString (ws.count w) ++ ")")

/-- 意味: ノードの読み取りの、名前の `@` の後の部分と、場所。 -/
def NodeReads.labelled (r : NodeReads) : List (String × ReadPlace) :=
  r.cases.zipIdx.flatMap fun (x, c) => x.2.zipIdx.map fun (s, i) => (r.label (x.2.map (·.table)) s.table i, ⟨r.node, c, s⟩)

/-- 意味: 入力を読む文が、どの実行でも 1 つまでであること。読むノードが 1 つで、そのどの場合にも、読む文が 1 つまで。 -/
def single (rs : List NodeReads) : Bool :=
  match rs.filter (·.reads) with
  | [] => true
  | [r] => r.once
  | _ => false

/-- **The readings of the input `t`, with their names.**

意味: 入力 `t` の読み取りの、名前と場所。 -/
def readings (t : String) (rs : List NodeReads) : List (String × ReadPlace) :=
  (rs.flatMap (·.labelled)).map fun x => (if single rs then t else t ++ "@" ++ x.1, x.2)

/-- 意味: 入力 `t` の読み取りの名前。同じ名前は 1 度だけ。 -/
def readNames (t : String) (rs : List NodeReads) : List String := ((readings t rs).map (·.1)).eraseDups

/-- 意味: 1 つの実行に現れる 2 つの読み取りが、同じ名前を持たないこと。

テーブルの名前に `@` や `/` があると、違う読み取りの名前が同じ文字列になりうる。変換は、そのときに断る。 -/
def distinctIn (names : List (String × ReadPlace)) : Bool :=
  names.all fun x => names.all fun y => x.1 != y.1 || x.2 == y.2 || (x.2.node == y.2.node && x.2.case != y.2.case)

/-- 題名: 確かめた名前では、同じ名前を持つ 2 つの読み取りは、同じ文か、同じ実行には現れない、同じノードの別の場合の文である

変数:
* `names` — 読み取りの名前と場所
* `x`、`y` — そのうちの 2 つ -/
theorem distinctIn_sound {names : List (String × ReadPlace)} (h : distinctIn names = true) {x y : String × ReadPlace} (hx : x ∈ names) (hy : y ∈ names)
    (e : x.1 = y.1) : x.2 = y.2 ∨ (x.2.node = y.2.node ∧ x.2.case ≠ y.2.case) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy
  simpa [e] using this

/-- The name of a reading is never the plain name. -/
theorem at_ne (t s : String) : t ++ "@" ++ s ≠ t := fun e => by
  have := congrArg (·.toList.length) e
  simp only [String.toList_append, List.length_append] at this
  have h1 : "@".toList.length = 1 := rfl
  omega

/-- 題名: 複数の文が読む入力では、テーブル名だけの名前は、どの読み取りの名前でもない

変数:
* `t` — 入力のテーブルの名前。例: `raw.orders`
* `rs` — それを読むノード -/
theorem plain_no_reading {t : String} {rs : List NodeReads} (h : single rs = false) : t ∉ readNames t rs := by
  intro hm
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.mem_eraseDups.1 hm)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp only [h, Bool.false_eq_true, ↓reduceIte] at e
  exact at_ne _ _ e

private theorem single_append {rs : List NodeReads} {r : NodeReads} (hr : r.reads = true) (h : single (rs ++ [r]) = true) :
    rs.filter (·.reads) = [] := by
  unfold single at h
  rw [List.filter_append] at h
  simp only [List.filter_cons, hr, ↓reduceIte, List.filter_nil] at h
  match e : rs.filter (·.reads) with
  | [] => exact e
  | [a] => rw [e] at h; cases h
  | a :: b :: l => rw [e] at h; cases h

private theorem labelled_reads {a : NodeReads} {y : String × ReadPlace} (hy : y ∈ a.labelled) : a.reads = true := by
  obtain ⟨⟨x, c⟩, hw, hi⟩ := List.mem_flatMap.1 hy
  obtain ⟨⟨s, i⟩, hi, -⟩ := List.mem_map.1 hi
  refine List.any_eq_true.2 ⟨x, List.fst_mem_of_mem_zipIdx hw, ?_⟩
  have := List.fst_mem_of_mem_zipIdx hi
  cases e : x.2 with
  | nil => rw [e] at this; cases this
  | cons => rfl

/-- 題名: 入力を読むノードを後から加えても、既に使われている名前が、別の読み取りを指すようにはならない

**A statement added later never changes what a requirement says.** A name the readings had is either still the name of the same readings, or, if it is the plain
name, the name of none; then the plain name says nothing that does not hold of every reading (`plain_any`).

変数:
* `t` — 入力のテーブルの名前。例: `raw.orders`
* `rs` — それを読むノード。例: `mart.sales`
* `r` — 後から加えた、それを読むノード。例: `mart.customers`
* `x` — 加える前の読み取りの、名前と場所 -/
theorem later_reader {t : String} {rs : List NodeReads} {r : NodeReads} (hr : r.reads = true) {x : String × ReadPlace} (hx : x ∈ readings t rs) :
    x ∈ readings t (rs ++ [r]) ∨ (x.1 = t ∧ t ∉ readNames t (rs ++ [r])) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hn : single (rs ++ [r]) = false := by
    cases hs : single (rs ++ [r]) with
    | false => rfl
    | true =>
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      have : a ∈ rs.filter (·.reads) := List.mem_filter.2 ⟨ha, labelled_reads hy⟩
      rw [single_append hr hs] at this; cases this
  cases h : single rs with
  | true => exact .inr ⟨by simp, plain_no_reading hn⟩
  | false =>
    refine .inl (List.mem_map.2 ⟨y, ?_, by simp [hn]⟩)
    rw [List.flatMap_append]; exact List.mem_append_left _ hy

/-! ## What a name stands for -/

/-- 意味: 入力と、その読み取りの名前と、名前のそれぞれが指す文（人に見せる文字列）。読む文が 1 つなら、名前は、テーブルの名前だけである。 -/
structure InputNames where
  table : String
  names : List String
  standsFor : List (String × String) := []
  deriving DecidableEq, Repr

/-- The statement a reading stands for: its place and its first line. -/
def readPlaceText (rs : List NodeReads) (p : ReadPlace) : String :=
  let r := rs.find? (·.node == p.node)
  let case := if (r.map (·.cases.length)).getD 0 ≤ 1 then "" else ((r.bind (·.cases[p.case]?)).map fun x => " (" ++ x.1 ++ ")").getD ""
  "statement " ++ toString p.statement.number ++ " of " ++ p.node ++ case ++ ": " ++ p.statement.line

/-- 意味: 入力 `t` の、読み取りの名前と、それが指す文。 -/
def inputNames (t : String) (rs : List NodeReads) : InputNames :=
  ⟨t, readNames t rs, (readings t rs).map fun x => (x.1, readPlaceText rs x.2)⟩

/-- 題名: どの読み取りの名前にも、それが指す文が添えられる

変数:
* `t` — 入力のテーブルの名前
* `rs` — それを読むノード
* `n` — 読み取りの名前。例: `raw.orders@ops.load/tmp(1/2)` -/
theorem names_shown {t : String} {rs : List NodeReads} {n : String} (h : n ∈ (inputNames t rs).names) :
    ∃ s, (n, s) ∈ (inputNames t rs).standsFor := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h)
  exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- 意味: どの読み取りかを、名前で言う必要がありうる入力。 -/
def InputNames.several (x : InputNames) : Bool := !x.names.contains x.table

/-! ## What an assumption declares -/

/-- 意味: 前提の宣言するテーブルの名前の、誤り。

* `plain` — 複数の文が読む入力 `t` を、テーブル名だけで挙げ、読み取り `names` のすべてを挙げてはいない
* `gone` — 入力 `t` の読み取りを指す形の名前 `name` が、読み取りの名前 `names` のどれでもない -/
inductive NameFault where
  | plain (t : String) (names : List String)
  | gone (name t : String) (names : List String)
  deriving DecidableEq, Repr

/-- 意味: 宣言された名前 `n` が、入力 `x` について誤っていれば、その誤り。`declared` は、同じ前提の宣言する名前のすべて。 -/
def nameFault? (declared : List String) (n : String) (x : InputNames) : Option NameFault :=
  if n = x.table then
    if x.several && !x.names.all declared.contains then some (.plain x.table x.names) else none
  else if (x.table ++ "@").toList.isPrefixOf n.toList && !x.names.contains n then some (.gone n x.table x.names)
  else none

/-- 意味: 前提の宣言する名前 `declared` の、最初の誤り。 -/
def declaredFault? (inputs : List InputNames) (declared : List String) : Option NameFault :=
  declared.findSome? fun n => inputs.findSome? (nameFault? declared n)

/-- 題名: 前提の宣言する名前に誤りが無いなら、複数の文が読む入力をテーブル名だけで挙げる前提は、その読み取りのすべてを挙げており、読み取りを指す形の名前は、どれも読み取りの名前である

変数:
* `inputs` — 入力と、その読み取りの名前
* `declared` — 前提の宣言するテーブルの名前 -/
theorem declaredFault_none {inputs : List InputNames} {declared : List String} (h : declaredFault? inputs declared = none) {x : InputNames} (hx : x ∈ inputs) :
    (x.table ∈ declared → x.table ∉ x.names → ∀ r ∈ x.names, r ∈ declared) ∧
      ∀ n ∈ declared, n ≠ x.table → (x.table ++ "@").toList <+: n.toList → n ∈ x.names := by
  have key : ∀ n ∈ declared, nameFault? declared n x = none := fun n hn => List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h n hn) x hx
  refine ⟨fun ht hs r hr => ?_, fun n hn hne hp => ?_⟩
  · have := key _ ht
    by_cases hd : r ∈ declared
    · exact hd
    · have hc : (!x.names.contains x.table && !x.names.all declared.contains) = true := by
        rw [Bool.and_eq_true]
        exact ⟨by simpa using hs, by simpa using ⟨r, hr, hd⟩⟩
      simp only [nameFault?, ↓reduceIte, InputNames.several, hc] at this
      cases this
  · have := key _ hn
    simp only [nameFault?, hne, ↓reduceIte] at this
    split at this
    · cases this
    · rename_i hc
      by_cases hd : n ∈ x.names
      · exact hd
      · exact absurd (show ((x.table ++ "@").toList.isPrefixOf n.toList && !x.names.contains n) = true by
          rw [Bool.and_eq_true]
          exact ⟨List.isPrefixOf_iff_prefix.2 hp, by simpa using hd⟩) hc

/-! ## The plain name in a statement: a hint, no refusal -/

/-- **A hint only.** `literals` are the texts written in a statement and in the definitions it uses. A name that is put together at another place is not
found, and a text that only looks like the name of a table is.

意味: 複数の文が読む入力のうち、文の中にテーブル名だけの名前が書かれ、前提の宣言する名前 `declared` には無いもの。 -/
def unnamed (inputs : List InputNames) (literals declared : List String) : List InputNames :=
  inputs.filter fun x => x.several && literals.contains x.table && !declared.contains x.table

/-! ## A counterexample may leave the plain name out -/

/-- 意味: 反例が内容を挙げていない、複数の文が読む入力の、テーブル名だけの名前と、それが指すとする読み取り。内容の挙げられた読み取りのうち、最初のもの。 -/
def takenAs (inputs : List InputNames) (data : List (String × Table)) : List (String × String) :=
  inputs.filterMap fun x =>
    if x.several && !data.any (·.1 == x.table) then (x.names.find? fun r => data.any (·.1 == r)).map (x.table, ·) else none

/-- 意味: 反例のデータに、テーブル名だけの名前の内容を補ったもの。 -/
def completed (inputs : List InputNames) (data : List (String × Table)) : List (String × Table) :=
  data ++ (takenAs inputs data).filterMap fun x => (data.lookup x.2).map (x.1, ·)

/-- 題名: 補った反例のデータは、挙げられた内容を変えない

変数:
* `inputs` — 入力と、その読み取りの名前
* `data` — 反例の挙げた、名前と行
* `n` — 名前
* `rows` — 反例の挙げた、その内容 -/
theorem completed_keeps {inputs : List InputNames} {data : List (String × Table)} {n : String} {rows : Table} (h : data.lookup n = some rows) :
    (completed inputs data).lookup n = some rows := by
  simp [completed, List.lookup_append, h]

/-! ## What people read -/

/-- The names in a message. -/
def listed (ns : List String) : String := ", ".intercalate ns

def NameFault.text : NameFault → String
  | .plain t ns => "the assumption is about " ++ t ++ ", which several statements read, each perhaps with another content. Name the readings it is about: " ++ listed ns ++
      ". If the table does not change while the pipeline runs, state Flowtract.Verify.unchanged with all of them"
  | .gone n t ns =>
    if ns = [t] then n ++ " is no reading: only one statement reads " ++ t ++ " now, and its reading has the plain name " ++ t
    else if ns.isEmpty then n ++ " is no reading: no statement reads " ++ t
    else n ++ " is no reading of " ++ t ++ "; its readings are " ++ listed ns

/-- The hint for a statement that writes the plain name. -/
def InputNames.hint (x : InputNames) : String :=
  "the statement seems to write " ++ x.table ++ ", which several statements read (" ++ listed x.names ++ "). The plain name means none of them: such a proposition can be " ++
    "proved only if it holds whichever reading is meant. If it is about one of them, write its name; if the business text does not say which, ask"

/-- The sentence of the report about an input with several readings. -/
def InputNames.sentence (x : InputNames) : String :=
  x.table ++ " is read by several statements, and it may change between them. Nothing is assumed of the plain name " ++ x.table ++
    ": a proposition that uses it is proved only if it holds whichever reading is meant. The names of the readings, with the statements they stand for:"

/-- The lines below the sentence: every name with its statement. -/
def InputNames.lines (x : InputNames) : List String := x.standsFor.map fun y => y.1 ++ " — " ++ y.2

/-- What a counterexample without the plain name was taken to mean. -/
def takenText (x : String × String) : String := "the counterexample gives no rows for " ++ x.1 ++ "; the plain name was taken as the reading " ++ x.2

/-! ## Examples -/

/-- `raw.orders` read by one node (created or updated), by two, and three times in one node. -/
private def sales : NodeReads := ⟨"mart.sales", [("creation", [⟨"mart.sales", 1, "SELECT"⟩]), ("update", [⟨"mart.sales", 1, "SELECT"⟩])]⟩
private def customers : NodeReads := ⟨"mart.customers", [("creation", [⟨"mart.customers", 1, "SELECT"⟩])]⟩
private def load : NodeReads := ⟨"ops.load", [("creation", [⟨"ops.load", 1, "CREATE"⟩, ⟨"tmp", 2, "INSERT a"⟩, ⟨"tmp", 4, "INSERT b"⟩])]⟩

example : readNames "raw.orders" [sales] = ["raw.orders"] := by decide +kernel
example : readNames "raw.orders" [sales, customers] = ["raw.orders@mart.sales", "raw.orders@mart.customers"] := by decide +kernel
example : (inputNames "raw.orders" [load]).lines = ["raw.orders@ops.load/ops.load — statement 1 of ops.load: CREATE",
    "raw.orders@ops.load/tmp(1/2) — statement 2 of ops.load: INSERT a", "raw.orders@ops.load/tmp(2/2) — statement 4 of ops.load: INSERT b"] := by decide +kernel
example : declaredFault? [⟨"a", ["a@x", "a@y"], []⟩] ["a"] = some (.plain "a" ["a@x", "a@y"]) ∧
    declaredFault? [⟨"a", ["a@x", "a@y"], []⟩] ["a", "a@x", "a@y"] = none ∧ declaredFault? [⟨"a", ["a"], []⟩] ["a@x"] = some (.gone "a@x" "a" ["a"]) := by decide +kernel

end Flowtract.Verify
