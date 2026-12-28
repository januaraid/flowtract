import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.Translate.ReadNames — which name a requirement writes for a reading of an input

What is asked is not whether the readings of an input are the same, but whether the requirement needs them told apart. "The order number is
not NULL" holds whichever reading is meant, so the plain name of the table is enough. "The sales are the sum of the order amounts" depends on it,
so it names the reading.

* An input that one statement reads has the plain name `t`.
* If several statements read it, every reading is named `t@<node>`. Where one node has several such statements in one run, the table the statement
  writes is added, `t@<node>/<table>`, and its place among the statements of the node that read `t` and write this table, `(1/2)`, if there are several.
  The plain name then names no reading.

A target that is a view is evaluated by whoever reads it after the run. This reading is one like any other, and has the name `t@<target>`.

The creation, the update and the full refresh of a node are its cases. One run has one of them, so the statements of different cases may share a name.
The names are decided from all cases together: a requirement is written once for all of them.

**Stated limit.** Two statements of a node that read the same input and write the same table are told apart by their order. If they change places, the
names stay and mean the statement that is now first or second. Nothing notices this, so every name is shown with the statement it stands for
(`standsFor`).
-/

namespace Flowtract.Translate

/-- 意味: ノード `n` の処理が、`n` のほかに後のノードへ残すテーブルと、その最後の版の名前。操作のほかには無い。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.others (n : String) : GoogleSql.Tree.Stage → List (String × String)
  | .script _ outs => outs.filter (·.1 != n)
  | _ => []

/-- 意味: 処理の並び `es` の操作が、自分の名前のほかに後のノードへ残すテーブルの名前。 -/
def _root_.Flowtract.GoogleSql.Tree.Stages.leaves (es : GoogleSql.Tree.Stages) : List String := es.flatMap fun x => (x.2.others x.1).map (·.1)

/-! ## The names -/

/-- **What the same run may have done to a table before a statement reads it.**

意味: ある文が入力を読む前に、同じ実行の文が、その入力に書いていること。`own` は、同じノードの、それより前の文が書くこと。`earlier` は、書くもののうち、読むノードが待つほかのノードと、どのモデルよりも先に動く
フック。`perhaps` は、書くもののうち、読むノードより先に書いているかが分からないものと、読むノードより後に動いても、テーブルをビューか外部テーブルにして、次の実行に、その実行の行を見せうるもの。閉包の外の要素（`Adapter.writersBeside`）も入る。`unseen` は、実行するもののすべては成果物から分からず、先に書いたかもしれない要素。書く文に条件があっても、書くものに数える。 -/
structure WrittenInRun where
  own : Bool := false
  earlier : List String := []
  perhaps : List String := []
  unseen : List String := []
  deriving DecidableEq, Repr

/-- 意味: 読むより先に書くか、先に書いたかもしれないか、この実行の行を見せうる要素で、そのことが文に見えるもの。同じノードの前の文（`own`）は、名前では挙げない。 -/
def WrittenInRun.writers (w : WrittenInRun) : List String := w.earlier ++ w.perhaps

/-- **What an assumption may be about.**

意味: 読む前に、この実行の文が書くとも、書いたかもしれないとも、この実行の行を見せるビューがそこに在りうるとも、文からは見えないこと。このとき、見つかる行は、実行の前から在るものである。実行するもののすべては成果物から分からない要素（`unseen`）については、何も言わない。 -/
def WrittenInRun.untouched (w : WrittenInRun) : Bool := !w.own && w.writers.isEmpty

/-- 意味: 名前を並べた文字列。多ければ、初めの 5 つと、残りの数。 -/
def shownNames (ns : List String) : String := if ns.length ≤ 5 then ", ".intercalate ns else ", ".intercalate (ns.take 5) ++ " and " ++ toString (ns.length - 5) ++ " more"

/-- 意味: 読み取りの説明に添える印。何も書いていなければ空。 -/
def WrittenInRun.mark (w : WrittenInRun) : String :=
  String.join ((if w.own then [" [an earlier statement of this node has written the table in the same run]"] else []) ++
    (if w.earlier.isEmpty then [] else [" [in the same run, before this node: written by " ++ shownNames w.earlier ++ ", as far as the SQL shows]"]) ++
    (if w.perhaps.isEmpty then [] else [" [perhaps holding rows of this run, because of " ++ shownNames w.perhaps ++ "]"]) ++
    (if w.unseen.isEmpty then [] else [" [not all that these entries run can be seen in the artifact, so one of them may have written it before in the same run: " ++ shownNames w.unseen ++ "]"]))

/-- 意味: 入力を読む文 1 つ。`table` は書くテーブル、`number` は、行を作る文のうち、ノードの SQL の中で何番目か（1 から。対象のビューを実行の後に読む者なら 0）、`line` は文の最初の行（分からなければ空）。 -/
structure ReadBy where
  table : String
  number : Nat
  line : String
  written : WrittenInRun := {}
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
def namedReadings (t : String) (rs : List NodeReads) : List (String × ReadPlace) :=
  (rs.flatMap (·.labelled)).map fun x => (if single rs then t else t ++ "@" ++ x.1, x.2)

/-- 意味: 入力 `t` の読み取りの名前。同じ名前は 1 度だけ。 -/
def readNames (t : String) (rs : List NodeReads) : List String := ((namedReadings t rs).map (·.1)).eraseDups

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

private theorem single_append {rs rs' : List NodeReads} {r : NodeReads} (hr : r.reads = true) (h : single (rs ++ r :: rs') = true) :
    (rs ++ rs').filter (·.reads) = [] := by
  unfold single at h
  simp only [List.filter_append, List.filter_cons, hr, ↓reduceIte] at h
  rw [List.filter_append]
  match e : rs.filter (·.reads), e' : rs'.filter (·.reads) with
  | [], [] => rw [e, e']; rfl
  | [], b :: l => rw [e, e'] at h; cases h
  | [a], l => rw [e] at h; cases h
  | a :: b :: l, _ => rw [e] at h; cases h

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
* `rs`、`rs'` — それを読むノード。`r` の前のものと、後のもの。例: `mart.sales`
* `r` — 後から加えた、それを読むノード。例: `mart.customers`
* `x` — 加える前の読み取りの、名前と場所 -/
theorem later_reader {t : String} {rs rs' : List NodeReads} {r : NodeReads} (hr : r.reads = true) {x : String × ReadPlace} (hx : x ∈ namedReadings t (rs ++ rs')) :
    x ∈ namedReadings t (rs ++ r :: rs') ∨ (x.1 = t ∧ t ∉ readNames t (rs ++ r :: rs')) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hn : single (rs ++ r :: rs') = false := by
    cases hs : single (rs ++ r :: rs') with
    | false => rfl
    | true =>
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      have : a ∈ (rs ++ rs').filter (·.reads) := List.mem_filter.2 ⟨ha, labelled_reads hy⟩
      rw [single_append hr hs] at this; cases this
  cases h : single (rs ++ rs') with
  | true => exact .inr ⟨by simp, plain_no_reading hn⟩
  | false =>
    refine .inl (List.mem_map.2 ⟨y, ?_, by simp [hn]⟩)
    obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
    exact List.mem_flatMap.2 ⟨a, (List.mem_append.1 ha).elim (List.mem_append_left _) fun h => List.mem_append_right _ (.tail _ h), hy⟩

/-! ## What a name stands for -/

/-- 意味: 入力と、その読み取りの名前と、名前のそれぞれが指す文（人に見せる文字列）。読む文が 1 つなら、名前は、テーブルの名前だけである。 -/
structure InputNames where
  table : String
  names : List String
  standsFor : List (String × String) := []
  /-- 意味: `standsFor` の行ごとの、文のノードと、実行の場合の番号（0 は作成、1 は更新、2 は全件更新）。 -/
  places : List (String × Nat) := []
  /-- 意味: 名前と、それが指す読み取りの 1 つについて、その文の場所（`readerText`）と、同じ実行の文がその前に書いていること。 -/
  written : List (String × String × WrittenInRun) := []
  /-- 意味: 閉包のノードが書く入力で、プロジェクトのほかの要素もその名前を、書くのとは区別できない所に書いているとき、その要素の名前。 -/
  others : List String := []
  deriving DecidableEq, Repr

/-- 意味: 読み取りのそれぞれが、宣言された列を持つ任意の行を見つけうるとされる理由の文。`others` の要素が無ければ空。 -/
def openRowsText (others : List String) : String :=
  if others.isEmpty then "" else "Every reading may find any rows of the declared columns, also after this node wrote the table, because others (entries of the project, or whoever calls a procedure that it makes, also one that this node makes) write the table, create it where it is missing, or name it in a place that Flowtract cannot tell from a write: " ++
    shownNames others ++ ". "

/-- 意味: 名前 `n` の指す入力テーブル。読み取りの名前なら、その入力テーブル。ほかの名前なら、そのもの。 -/
def inputNamed (inputs : List InputNames) (n : String) : String := ((inputs.find? fun x => x.names.contains n).map (·.table)).getD n

/-- 意味: 読み取りの文の場所。何番目の問い合わせか、どのノードか、ノードにいくつかの場合があれば、どの場合か。例: `query 2 of mart.sales (update)`。 -/
def readerText (rs : List NodeReads) (p : ReadPlace) : String :=
  if p.statement.number = 0 then "whoever reads " ++ p.statement.table ++ " after the run" else
  let r := rs.find? (·.node == p.node)
  let case := if (r.map (·.cases.length)).getD 0 ≤ 1 then "" else ((r.bind (·.cases[p.case]?)).map fun x => " (" ++ x.1 ++ ")").getD ""
  "query " ++ toString p.statement.number ++ " of " ++ p.node ++ case

/-- The statement a reading stands for: its place and its first line. -/
def readPlaceText (rs : List NodeReads) (p : ReadPlace) : String :=
  if p.statement.number = 0 then readerText rs p else
  readerText rs p ++ ", which writes " ++ p.statement.table ++
    (if p.statement.line.isEmpty then "" else ": " ++ p.statement.line) ++
    p.statement.written.mark

/-- 意味: 入力 `t` の、読み取りの名前と、それが指す文。 -/
def inputNames (t : String) (rs : List NodeReads) : InputNames :=
  ⟨t, readNames t rs, (namedReadings t rs).map fun x => (x.1, readPlaceText rs x.2), (namedReadings t rs).map fun x => (x.2.node, x.2.case),
    (namedReadings t rs).map fun x => (x.1, readerText rs x.2, x.2.statement.written), []⟩

/-- 意味: 名前 `n` の指しうる読み取りごとの、文の場所と、同じ実行の文がその前に書いていること。入力のテーブルの名前だけなら、その入力のどの読み取りも指しうる。 -/
def writtenBefore (inputs : List InputNames) (n : String) : List (String × WrittenInRun) :=
  (inputs.flatMap fun x => if x.table == n then x.written.map (·.2) else (x.written.filter (·.1 == n)).map (·.2)).eraseDups

/-- 意味: 名前 `n` の指しうるテーブルに、文が読む前に、この実行の文が書いていること。入力とその読み取りは `inputs` に、実行をまたいで内容を持つテーブルは `kept` に、名前ごとにある。 -/
def rowsBefore (inputs : List InputNames) (kept : List (String × WrittenInRun)) (n : String) : List WrittenInRun :=
  (writtenBefore inputs n).map (·.2) ++ (kept.filter (·.1 == n)).map (·.2)

/-- 題名: どの読み取りの名前にも、それが指す文が添えられる

変数:
* `t` — 入力のテーブルの名前
* `rs` — それを読むノード
* `n` — 読み取りの名前。例: `raw.orders@ops.load/tmp(1/2)` -/
theorem names_shown {t : String} {rs : List NodeReads} {n : String} (h : n ∈ (inputNames t rs).names) :
    ∃ s, (n, s) ∈ (inputNames t rs).standsFor := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h)
  exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- 意味: 名前 `n` が、場合 `branch` に指す文。`branch` は、ノードの場合の番号。その場合に、その名前で読む文が無ければ「なし」。 -/
def InputNames.statement (x : InputNames) (branch : String → Nat) (n : String) : Option String :=
  (x.standsFor.zip x.places).findSome? fun y => if y.1.1 = n ∧ branch y.2.1 = y.2.2 then some y.1.2 else none

/-- 意味: どの読み取りかを、名前で言う必要がありうる入力。 -/
def InputNames.several (x : InputNames) : Bool := !x.names.contains x.table

/-- 意味: 名前の違う読み取りが 2 つ以上あること。報告が、名前のそれぞれに、それが指す文を添えて並べる入力。 -/
def InputNames.apart (x : InputNames) : Bool := 2 ≤ x.names.length

/-- The sentence of the report about an input with several readings. -/
def InputNames.sentence (x : InputNames) : String :=
  if !x.several then x.table ++ " is read by several statements, and it may change between them. " ++ openRowsText x.others ++ "The names of the readings, with the statements they stand for:" else
  x.table ++ " is read by several statements, and it may change between them. " ++ openRowsText x.others ++ "Nothing is assumed of the plain name " ++ x.table ++
    ": a proposition that uses it is proved only if it holds whichever reading is meant. The names of the readings, with the statements they stand for:"

/-- The lines below the sentence: every name with its statement. -/
def InputNames.lines (x : InputNames) : List String := x.standsFor.map fun y => y.1 ++ " — " ++ y.2

/-! ## Examples -/

/-- `raw.orders` read by one node (created or updated), by two, and three times in one node. -/
private def sales : NodeReads := ⟨"mart.sales", [("creation", [⟨"mart.sales", 1, "SELECT", {}⟩]), ("update", [⟨"mart.sales", 1, "SELECT", {}⟩])]⟩
private def customers : NodeReads := ⟨"mart.customers", [("creation", [⟨"mart.customers", 1, "SELECT", {}⟩])]⟩
private def load : NodeReads := ⟨"ops.load", [("creation", [⟨"ops.load", 1, "CREATE", {}⟩, ⟨"tmp", 2, "INSERT a", {}⟩, ⟨"tmp", 4, "INSERT b", {}⟩])]⟩

example : readNames "raw.orders" [sales] = ["raw.orders"] := by decide +kernel
example : readNames "raw.orders" [sales, customers] = ["raw.orders@mart.sales", "raw.orders@mart.customers"] := by decide +kernel
example : (inputNames "raw.orders" [load]).lines = ["raw.orders@ops.load/ops.load — query 1 of ops.load, which writes ops.load: CREATE",
    "raw.orders@ops.load/tmp(1/2) — query 2 of ops.load, which writes tmp: INSERT a", "raw.orders@ops.load/tmp(2/2) — query 4 of ops.load, which writes tmp: INSERT b"] := by decide +kernel

end Flowtract.Translate
