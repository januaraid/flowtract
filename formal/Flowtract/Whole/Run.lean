import Flowtract.Whole.Columns

/-!
# Flowtract.Whole.Run — one run of the nodes a tool runs, as it is

What an official tool does with its nodes, said without anything Flowtract computes: the nodes, what each sends, in which order they may run, what each of them finds and leaves, and what a reader finds behind the run.
The meaning of one script is `Tree.Reference.Code`. Nothing here knows how Flowtract plans a pipeline.

**The rule of this file** is that of `Reference`: a run that can happen must be permitted. Where it is not said what happens, every behaviour in question is permitted.

* A run is a **record** (`Record`): for every node that began, when it began, which of its statements stood at which moment (`Course.stood`), what they found, and how it ended. Names, premises and assumptions speak about this record, also when a node stopped. They
  speak of a moment only if a statement stood there.
* A name has **three states** (`Store`): the run did not touch it and no node has it (its content is that of the surroundings, `Site.outer`), it is absent, it holds something. So a table that is dropped does not come back.
* **What a node finds** (`Shown`) is what the last node that ended before left, or what stood there at the start. A node that is under way at that moment and sends several statements may have left anything in the names it writes; one that
  sends a single statement has left nothing yet.
* A node whose text has no meaning here **stops** (`Jobs.mute`). A missing answer of the analyzer makes a claim about all runs fail, and never makes the run disappear.

**Left out**, each with the sentence or the trust text it belongs to: a job that is sent again, somebody else who writes, rows and tables that disappear by age, a run of some of the nodes only, a right that is missing. The departures of
`Whole.Means` name them. Not said by any sentence yet, so open for the breadth: the state a transaction reads (its beginning, and not that of the statement), and the content of tables of other kinds (`Thing.other`), of which nothing is known.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table)
open GoogleSql.Tree (Stmt Meaning Tables State store Command FunDef)
open GoogleSql.Tree.Reference (Code World Outcome Memory Procedure Place Trail Thinned)

/-! ## What stands in the warehouse -/

/-- 意味: 倉庫に置かれるものの名前。テーブルとビューは、1 つの名前空間を持つ。 -/
inductive Key where
  | table (name : String)
  | function (name : String)
  | procedure (name : String)
  deriving DecidableEq

/-- 意味: 倉庫に置かれるもの。テーブルの列と行、ビューの問い合わせ、ほかの種類の表（マテリアライズドビュー、外部テーブル、スナップショットなど）、関数、手続き。ほかの種類の表の内容は、周りの内容（`Site.outer`）を指す。 -/
inductive Thing where
  | rows (cs : Columns) (l : Table)
  | view (q : Stmt)
  | other
  | function (d : FunDef)
  | procedure (p : Procedure)

/-- 意味: テーブルやビューの名前に在りうるもの。関数と手続きは、別の名前の空間（`Key`）にある。 -/
def Thing.standing : Thing → Prop
  | .rows .. | .view _ | .other => True
  | .function _ | .procedure _ => False

/-- 意味: 読む者に見える列。ほかの種類の表では、ここでは決めない。 -/
def Thing.shown : Thing → Option Columns
  | .rows cs _ => some cs
  | .view q => some q.shown
  | _ => none

/-- **What a name holds, in three states.**

意味: 名前ごとの、置かれているもの。外側の「なし」は、実行もその前の宣言も、何も述べない名前で、周りの内容（`Site.outer`）を指す。`some none` は、無いこと。 -/
abbrev Store := Key → Option (Option Thing)

/-- 意味: 書いたもの `w` を、`s` の上に重ねたもの。 -/
def Store.over (w s : Store) : Store := fun k => (w k).or (s k)

/-- 意味: 何も書いていないこと。 -/
def Store.none : Store := fun _ => .none

/-- 意味: 名前 `k` に `t` を置くか、「なし」なら消したもの。 -/
def Store.put (s : Store) (k : Key) (t : Option Thing) : Store := fun x => if x = k then some t else s x

/-- 意味: その名前に、ビューがあること。 -/
def Store.isView (s : Store) (n : String) : Prop := ∃ q, s (.table n) = some (some (.view q))

/-- 意味: その名前に、テーブルがあること。 -/
def Store.isTable (s : Store) (n : String) : Prop := ∃ cs l, s (.table n) = some (some (.rows cs l))

/-- 意味: その名前に在るのがテーブルなら `b` はその列、テーブルでなければ「なし」であること。周りの内容と、ほかの種類の表の列は、ここでは決めない。 -/
def Columned : Option (Option Thing) → Option Columns → Prop
  | some (some (.rows cs _)), b => b = some cs
  | some none, b | some (some (.view _)), b => b = none
  | _, _ => True

/-! ## What a node sends -/

/-- **One step of a job.** A statement that makes a view has no form in `Code`, because the state of a script holds rows. A block without a handler is written as the acts in it, one after the other, so a view that such a block makes is an act, too.

意味: ジョブの中の 1 つの働き。

* `code` — テーブルについての文と、手続きの言語の文
* `view` — 名前 `name` のビューを、問い合わせ `q` として作り直す文
* `drop` — 名前 `name` の、ビュー（`view` が真のとき）かテーブルを、あれば消す文 -/
inductive Act where
  | code (c : Code)
  | view (name : String) (q : Stmt)
  | drop (view : Bool) (name : String)

/-- 意味: 名前の下にあるものの種類。`other` は、マテリアライズドビュー、外部テーブル、スナップショットなど。 -/
inductive Object where
  | absent | table | view | other
  deriving DecidableEq

/-- **What the warehouse answers when the tool looks at it once.**

意味: ツールが、ある時点に倉庫に尋ねて得るもの。名前の下にあるものの種類、テーブルの列、そのほかの問い（分割の仕方、付いている権限など）への答え。`answer` は、問いの文字列から答えの文字列を返し、答えが何であるかは、ここでは何も決めない。 -/
structure Sight where
  object : String → Object
  columns : String → Columns
  answer : String → String

/-- 意味: 見えたもの `x` が、そのときの倉庫 `s` と合うこと。`s` が何も述べない名前については、何も言わない。 -/
def Sight.Fits (x : Sight) (s : Store) : Prop := ∀ n, match s (.table n) with
  | some none => x.object n = .absent
  | some (some (.rows cs _)) => x.object n = .table ∧ x.columns n = cs
  | some (some (.view _)) => x.object n = .view
  | some (some .other) => x.object n = .other
  | _ => True

/-- 意味: 実行の前にツールが知っているもの。そのとき倉庫に見たものと、全件更新を求められたか（`asked`）。 -/
structure Look extends Sight where
  asked : Bool

/-- **One text of a job, with its meaning and with what the analyzer may truly say of it.** The three belong together, so that no text is sent of which it is not said what it asks of the surroundings.

意味: ジョブの中の、送る文字列 1 つ。

* `text` — 文字列。1 つの文か、`BEGIN … END` のように、中に文を持つ 1 つの文
* `acts` — BigQuery が受け取る働きの並び。受け取れないか、意味を言えないなら「なし」
* `resolves` — 並び `l` が、この文字列の中の、解析器に尋ねうるどの文についても、その文字列と、BigQuery がそれをどう解くかを正しく述べる答えを挙げていること。そういう並びが 1 つも分からないこともある。消すだけの文のように、解く名前も値も無いものでは、空の並びでよい -/
structure Line where
  text : String
  acts : Option (List Act)
  resolves : List (String × Proto.Msg) → Prop

/-- 意味: 1 つのジョブとして送る文字列の、働きの全体。どれか 1 つでも意味を言えなければ「なし」。 -/
def actsOf (ls : List Line) : Option (List Act) := (ls.mapM Line.acts).map List.flatten

/-- **What the tool sends for a node, one step after the other.** Between two jobs the tool may look at the warehouse, and what it does next may depend on what it sees at that moment.

意味: ツールがノードのためにすること。

* `done` — もう何も送らず、ノードは普通に終わる
* `stop` — もう何も送らず、ツールは、ノードが失敗したものとする
* `look` — いま倉庫に尋ね、見えたものに応じて続ける
* `job` — ジョブを 1 つ送り、普通に終わったら続ける。終わらなければ、そこで止まる
* `delete` — ジョブを送らず、BigQuery の API を呼んで、名前 `name` の下にあるものを、種類を問わずに消し、消せたら続ける。何も無ければ、何もせずに続ける。送る文字列は無いので、ジョブの行（`Line`）ではない。dbt が、モデルの名前にあるものを消すときの方法である
  （dbt-bigquery 1.12.5、`dbt/adapters/bigquery/impl.py` 274-284 行、`delete_table(…, not_found_ok=True)`） -/
inductive Sending where
  | done
  | stop
  | look (next : Sight → Sending)
  | job (ls : List Line) (next : Sending)
  | delete (name : String) (next : Sending)

/-- 意味: 途中で何が見えたかによって送りうる、ジョブの並びの 1 つ。どのジョブも普通に終わるとしたもの。API で消すこと（`delete`）は、ジョブでないので、ここには現れない（`Sending.Deletes`）。 -/
inductive Sending.Path : Sending → List (List Line) → Prop
  | done : Path .done []
  | stop : Path .stop []
  | look {f x js} : Path (f x) js → Path (.look f) js
  | job {ls p js} : Path p js → Path (.job ls p) (ls :: js)
  | delete {n p js} : Path p js → Path (.delete n p) js

/-- 意味: 途中で何が見えたかによって、名前 `n` の下にあるものを、API で消しうること。 -/
inductive Sending.Deletes (n : String) : Sending → Prop
  | here {p} : Deletes n (.delete n p)
  | later {m p} : Deletes n p → Deletes n (.delete m p)
  | look {f x} : Deletes n (f x) → Deletes n (.look f)
  | job {ls p} : Deletes n p → Deletes n (.job ls p)

/-- 意味: ツールが実行するノード。`after` は、先に終わっているべきノード。`fades` は、そのテーブルかその行が、期限によって消えると、プロジェクトが宣言していること。`sends` は、実行の前に見たものごとの、送るもの。 -/
structure Node where
  name : String
  after : List String
  fades : Bool
  sends : Look → Sending

/-! ## The surroundings of a run -/

/-- **What surrounds a run.**

意味: 実行の周り。時刻は、実行の全体で 1 つの並びの番号で表し、番号の大きい時刻は、小さい時刻より早くない。

* `world` — ノードごとの、関数の意味、時間帯の名前、外の処理、文を断るかどうか、計算した文字列の読み方。前からある内容（`there`、`before`）と、消えてよい行（`gone`）は使わない。2 つのノードは、同じ時刻でも、別々の乱数を得る
* `reader` — 実行の後に対象を読む者の、時刻ごとの関数の意味
* `outer` — どのノードも作らないテーブルの、時刻ごとの内容
* `gone` — 時刻 `u` に、ノードのテーブル `n` のその行が、期限によって消えていてよいこと
* `start` — 実行の前の倉庫。ノードの名前については、あるか無いかを、必ず述べる -/
structure Site where
  world : String → World
  reader : Nat → Meaning
  outer : Nat → Tables
  gone : Nat → String → List Value → Prop
  start : Store

/-- 意味: 名前 `n` を読んだときの内容。ビューは、いま、いま書いてあるもの `st` の上で評価する。`d` は、ビューがビューを読む深さの上限。無いテーブルを読むと、エラーになる。 -/
def seen (outer : Tables) (s : Store) (st : State) (M : Meaning) : Nat → Tables
  | 0, _, _ => False
  | d + 1, n, r => match s (.table n) with
    | none => outer n r
    | some (some (.rows _ l)) => r = .ok (l.map store)
    | some (some (.view q)) => ∃ res, Stmt.Ev M (st.tables (seen outer s st M d)) q res ∧ r = res.map (·.map store)
    | some (some .other) => outer n r
    | some _ => r = .error .argument

/-- 意味: 名前 `n` を読んだときの内容（`seen`）。ビューがビューを読む深さは、いくつでもよい。 -/
def Sees (outer : Tables) (s : Store) (st : State) (M : Meaning) : Tables := fun n r => ∃ d, seen outer s st M d n r

open Classical in
/-- **The world of one node.** A statement of the node bears the number of its own moment, and `clock` says which moment of the run that is. So the number of a statement names what it found, in the record of the run.

意味: ノード `k` の文の周り。文の番号 `i` の時刻は `clock i`、見つけるものは `finds i`、それまでのジョブが残したもののうち、ジョブの状態 `Memory.tables` に無いものは `mine`。`Meaning.moment` は、文の番号になる。あるか分からないテーブルについては、`there` は「なし」。 -/
noncomputable def Site.around (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (mine : Store) : World :=
  { s.world k with
    there := fun n =>
      if ∀ i, ∃ t, mine.over (finds i) (.table n) = some (some t) then some true
      else if ∀ i, mine.over (finds i) (.table n) = some none then some false
      else none
    before := fun st M => Sees (s.outer (clock M.moment)) (mine.over (finds M.moment)) st M
    gone := fun i => s.gone (clock i)
    meaning := fun t i z => { (s.world k).meaning (clock t) (clock i) z with moment := i } }

/-! ## The jobs of a node -/

/-- A name with a dataset stays behind the job; a temporary table does not, whether it is written `t` or `_SESSION.t`.

意味: 名前が、ジョブの後に残るものの名前であること。 -/
def lasting (n : String) : Bool := n.toList.contains '.' && !(n.toLower.startsWith "_session.")

/-- 意味: ジョブが書いたテーブルのうち、後に残るもの。`C` は、その列。 -/
def written (C : String → Columns) (st : State) : Store
  | .table n => if lasting n then (st.lookup n).map (·.map (.rows (C n))) else none
  | _ => none

open Classical in
/-- 意味: 状態 `m` のジョブが残す関数と手続き。`f` は、ジョブが始めに見つけたもので、変わっていないものは入らない。 -/
noncomputable def routines (f : Store) (m : Memory) : Store
  | .table _ => none
  | .function n => if lasting n then match m.funs.lookup n with
      | some d => if f (.function n) = some (some (.function d)) then none else some (some (.function d))
      | none => none
    else none
  | .procedure n => if lasting n then match m.procs.lookup n with
      | some p => if f (.procedure n) = some (some (.procedure p)) then none else some (some (.procedure p))
      | none => none
    else none

/-- 意味: 前のジョブが残したもの `w` のうち、次のジョブの状態が、始めから持つテーブル `n` の中身。消したテーブルでは、内側の「なし」。ビューは持たない。 -/
def Store.held (w : Store) (n : String) : Option (Option (List (List Value))) := if lasting n then match w (.table n) with
    | some (some (.rows _ l)) => some (some l)
    | some .none => some .none
    | _ => .none
  else .none

/-- 意味: 前のジョブが残したもの `w` のうち、次のジョブの状態が持たないもの。 -/
def Store.rest (w : Store) : Store
  | .table n => if (w.held n).isSome then .none else w (.table n)
  | k => w k

/-- 意味: 前のジョブが残したテーブルの列。 -/
def Store.columns (w : Store) (n : String) : Option Columns := match w (.table n) with
  | some (some (.rows cs _)) => some cs
  | _ => .none

/-- **A job starts with the tables the jobs of the node before it have left, as if it had written them itself.** So their rows go by their age as those of its own tables do, by `World.Ages`: what is gone stays gone.

意味: ジョブの始まりの状態。変数も、一時テーブルも、開いたトランザクションも無い。テーブルは、同じノードの前のジョブが残した `w` のもの。`f` にある関数と手続きは、どれもその名前で見える。 -/
structure Begins (f w : Store) (t : Nat) (m : Memory) : Prop where
  now : m.now = t
  tables : ∀ n, m.tables.lookup n = w.held n
  vars : m.vars = []
  callers : m.callers = []
  zone : m.zone = none
  saved : m.saved = none
  depth : m.depth = 0
  funs : ∀ n d, m.funs.lookup n = some d ↔ f (.function n) = some (some (.function d))
  procs : ∀ n p, m.procs.lookup n = some p ↔ f (.procedure n) = some (some (.procedure p))

/-- 意味: 見つけた手続きの本体。 -/
def Store.bodies (f : Store) (x : String) (c : Code) : Prop := ∃ ps, f (.procedure x) = some (some (.procedure ⟨ps, c⟩))

/-- 意味: 状態 `m` で見える手続きの本体。ジョブが始めに見つけたものと、同じジョブの、前の文字列が作ったもの。 -/
def bodies (m : Memory) (x : String) (c : Code) : Prop := ∃ ps, m.procs.lookup x = some ⟨ps, c⟩

/-- 意味: 働きの並び `as` のどこかで見えうる手続きの本体。`base` にあるものと、`as` の作るもの。どの手続きを呼ぶか分からないところでは、どの本体でもよい。 -/
def Seen (W : World) (base : String → Code → Prop) (as : List Act) (x : String) (p : Code) : Prop := base x p ∨ ∃ c mo ps, Act.code c ∈ as ∧ Within W (fun _ _ => True) c (.procedure x mo ps p)

/-- 意味: ジョブの働きが、名前 `n` のテーブルかビューを変えること。 -/
def Act.writes (W : World) (known : String → Code → Prop) : Act → String → Prop
  | .code c, n => Writes W known c n
  | .view x _, n | .drop _ x, n => x = n

/-- 意味: スクリプトの一部 `c` を、状態 `m` から `m'` まで行ったとき、書いたテーブルの列が、`K` から `K'` になっていてよいこと。まだ書いていないテーブルの列は、その間のどれかの番号で見つけたものとする。`found` は、番号ごとの、見つけるもの。 -/
def Carries (W : World) (known : String → Code → Prop) (found : Nat → Store) (m m' : Memory) (K K' : String → Option Columns) (c : Code) : Prop :=
  ∀ n, ∃ b, (if (m.tables.lookup n).isSome = true then b = K n else ∃ i, m.now ≤ i ∧ (i ≤ m'.now ∨ i = m.now) ∧ Columned (found i (.table n)) b) ∧ Code.columns W known n c b (K' n)

/-- 意味: 残るテーブルの列が `C` であってよいこと。`K` は、書いたテーブルの列。開いたままのトランザクションは取り消されるので、そのときは、何でもよい。 -/
def Keeps (m : Memory) (K : String → Option Columns) (C : String → Columns) : Prop := m.saved = none → ∀ n c, K n = some c → C n = c

/-- **Which statement of a node.**

意味: ノードの中の文。何番目のジョブの、何番目の働きの、スクリプトの中のどの場所か。番号は 0 から。繰り返しの中の文は、回ごとに違う（`Place`）。 -/
structure Mark where
  job : Nat
  act : Nat
  place : Place

/-- 意味: 文ごとの、行われた時刻の番号。行われなかった文には、どの番号も無い。 -/
abbrev Marks := Mark → Nat → Prop

/-- 意味: `j` 番目のジョブの `a` 番目の働きが `l` のとおりに行ったこと。 -/
def marks (j a : Nat) (l : Trail) : Marks := fun x i => x.job = j ∧ x.act = a ∧ (x.place, i) ∈ l

/-- 意味: 2 つを合わせたもの。 -/
def Marks.and (A B : Marks) : Marks := fun x i => A x i ∨ B x i

/-- 意味: 何も行わなかったこと。 -/
def Marks.none : Marks := fun _ _ => False

/-- **The rest of a job, from a state on.** The second of the result is the moment at which it ended; `none`: the job did not end normally, by an error, a place without a meaning, or because it never ends. The last argument is the record of what stood when.

意味: `j` 番目のジョブの、`a` 番目の働きからの残りを、状態 `m` から行った結果。`w` は、ノードがそれまでに残したもののうち、`m` が持たないもの（ビュー、関数、手続きと、決まった形の文で消したもの）。残したものと、最後の文の番号と、いつどの文が行われたか。

* RETURN は、ジョブを普通に終える
* ビューの上に書く文と、テーブルの名前にビューを作る文は、失敗してもよい（`clash`、`kind`）。`clash` では、どこまで行ったかを決めない。ノードがテーブルにした名前は、ビューではない
* ビューについての文は、開いたトランザクションの中では、失敗する
* ビューを作る文と、消す文は、行を読まないので、行われた時刻の記録に入れない
* 文の間と、ジョブの終わりには、期限によって消えてよい行が消えていてもよい（`World.Ages`）
* `K` は、ジョブが書いたテーブルの、いまの列。行と同じく、文ごとに変わる（`Carries`） -/
inductive Job (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (f : Store) (j : Nat) : Nat → Store → (String → Option Columns) → Memory → List Act → Option (Store × Nat) → Marks → Prop
  | done {a w K C m m'} : (s.around k clock finds w).Ages m.settled m' → Keeps m K C → Job s k clock finds f j a w K m [] (some ((written C m'.tables).over ((routines f m).over w), m'.now)) .none
  | next {a w K K' m c cs d m' l r S} : c.Walk (s.around k clock finds w) d [] m (.on m') l → Carries (s.around k clock finds w) (bodies m) (fun i => w.over (finds i)) m m' K K' c →
      Job s k clock finds f j (a + 1) w K' m' cs r S → Job s k clock finds f j a w K m (.code c :: cs) r ((marks j a l).and S)
  | returned {a w K K' C m c cs d m' m'' l} : c.Walk (s.around k clock finds w) d [] m (.returned m') l → Carries (s.around k clock finds w) (bodies m) (fun i => w.over (finds i)) m m' K K' c → Keeps m' K' C →
      (s.around k clock finds w).Ages m'.settled m'' → Job s k clock finds f j a w K m (.code c :: cs) (some ((written C m''.tables).over ((routines f m').over w), m''.now)) (marks j a l)
  | stops {a w K m c cs d o l} : c.Walk (s.around k clock finds w) d [] m o l → (∀ m', o ≠ .on m' ∧ o ≠ .returned m') → o ≠ .going → Job s k clock finds f j a w K m (.code c :: cs) none (marks j a l)
  | endless {a w K m c cs} {l : Nat → Trail} : (∀ d, c.Walk (s.around k clock finds w) d [] m .going (l d)) → Job s k clock finds f j a w K m (.code c :: cs) none fun x i => ∃ d, marks j a (l d) x i
  | clash {a w K C m c cs n S} : Writes (s.around k clock finds w) (bodies m) c n → (((written C m.tables).over w).over (finds m.now)).isView n ∨ (((written C m.tables).over w).over (finds m.now)) (.table n) = some (some .other) → Job s k clock finds f j a w K m (.code c :: cs) none S
  | view {a w K m m' n q cs r S} : m.saved = none → (s.around k clock finds w).Ages m m' →
      Job s k clock finds f j (a + 1) (w.put (.table n) (some (.view q))) K { m' with tables := m'.tables.filter fun x => x.1 != n } cs r S →
      Job s k clock finds f j a w K m (.view n q :: cs) r S
  | kind {a w K C m n q cs i} : m.now ≤ i → ¬ (((written C m.tables).over w).over (finds i)) (.table n) = some none → ¬ (((written C m.tables).over w).over (finds i)).isView n →
      Job s k clock finds f j a w K m (.view n q :: cs) none .none
  | drop {a w K C m m' v n cs r S} : m.saved = none → (s.around k clock finds w).Ages m m' →
      (if v then ¬ (((written C m'.tables).over w).over (finds m'.now)).isTable n else ¬ (((written C m'.tables).over w).over (finds m'.now)).isView n) →
      Job s k clock finds f j (a + 1) (w.put (.table n) none) K { m' with tables := m'.tables.filter fun x => x.1 != n } cs r S →
      Job s k clock finds f j a w K m (.drop v n :: cs) r S
  | other {a w K C m v n cs i} : m.now ≤ i → ¬ (((written C m.tables).over w).over (finds i)) (.table n) = some none →
      ¬ (if v then (((written C m.tables).over w).over (finds i)).isView n else (((written C m.tables).over w).over (finds i)).isTable n) → Job s k clock finds f j a w K m (.drop v n :: cs) none .none
  | open {a w K m x cs} : m.saved.isSome = true → (∀ c, x ≠ .code c) → Job s k clock finds f j a w K m (x :: cs) none .none

/-- **What the tool does for a node, from its `j`-th job on**, over what the jobs before have left (`w`), from the number `t` on.

意味: ノードのためにすることを、`j` 番目のジョブから、順に行った結果。前のジョブが普通に終わらなければ、後のことはしない。

* `look` — 尋ねるのは、前のジョブが終わった後の、ある番号 `i` の時点である。見えたものは、そのときの倉庫と合う。次のジョブは、それより後に始まる
* `deleted`、`refused` — API で消すのは、前のことが終わった後の、ある番号 `i` の時点である。消せれば、その名前には何も無い。権限が無いなど、消せないこともあり、そのときは、そこで止まる。どちらになるかは、ここでは決めない
* `mute` — 意味を言えない文字列のあるジョブは、普通に終わらず、その中のどの文がいつ行われたかも決まらない -/
inductive Jobs (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) : Nat → Store → Nat → Sending → Option (Store × Nat) → Marks → Prop
  | nil {j w t} : Jobs s k clock finds j w t .done (some (w, t)) .none
  | stop {j w t} : Jobs s k clock finds j w t .stop none .none
  | look {j w t i x next r S} : t ≤ i → x.Fits (w.over (finds i)) → Jobs s k clock finds j w i (next x) r S → Jobs s k clock finds j w t (.look next) r S
  | cons {j w t m w' t' ls as next r S S'} : actsOf ls = some as → Begins (w.over (finds t)) w t m → Job s k clock finds (w.over (finds t)) j 0 w.rest w.columns m as (some (w', t')) S →
      Jobs s k clock finds (j + 1) w' t' next r S' → Jobs s k clock finds j w t (.job ls next) r (S.and S')
  | stops {j w t m ls as next S} : actsOf ls = some as → Begins (w.over (finds t)) w t m → Job s k clock finds (w.over (finds t)) j 0 w.rest w.columns m as none S → Jobs s k clock finds j w t (.job ls next) none S
  | mute {j w t ls next S} : actsOf ls = none → (∀ x i, S x i → x.job = j ∧ t ≤ i) → Jobs s k clock finds j w t (.job ls next) none S
  | deleted {j w t i n next r S} : t ≤ i → Jobs s k clock finds j (w.put (.table n) none) i next r S → Jobs s k clock finds j w t (.delete n next) r S
  | refused {j w t n next} : Jobs s k clock finds j w t (.delete n next) none .none

/-! ## A run -/

/-- 意味: 始まったノードの、その後。`ended` は、普通に終わった時刻と、残したもの。`stopped` は、普通に終わらなかったこと。`underway` は、記録の終わりに、まだ途中だったこと。 -/
inductive Fate where
  | ended (at_ : Nat) (left : Store)
  | stopped
  | underway

/-- **The record of one node.** Its statements are numbered in the order of time. `stood` says which statement stood at which number: only there did the node read anything, and only there does a premise, a name or an assumption say something of the run.

意味: 始まったノード 1 つの記録。

* `begins` — 始まった時刻
* `clock`、`finds` — 番号ごとの、時刻と、そのとき見つけるもの。更新する文が、更新の前に見つけた自分のテーブルの内容も、ここにある
* `stood` — どの文が、どの番号で行われたか
* `fate` — その後 -/
structure Course where
  begins : Nat
  clock : Nat → Nat
  finds : Nat → Store
  stood : Marks
  fate : Fate

/-- 意味: 実行の記録。ノードの名前ごとに、始まっていれば、その記録。 -/
abbrev Record := String → Option Course

/-- 意味: 時刻 `u` までに、ノード `m` が、名前 `x` に `h` を残して、時刻 `e` に終わったこと。 -/
def Record.Left (r : Record) (u : Nat) (x : Key) (m : String) (e : Nat) (h : Option Thing) : Prop := ∃ c l, r m = some c ∧ c.fate = .ended e l ∧ e ≤ u ∧ l x = some h

/-- 意味: 時刻 `u` に、名前 `x` を最後に書いたノードが残したもの。まだ誰も書いていなければ、始まりの内容 `start`。 -/
def Record.Last (r : Record) (start : Store) (u : Nat) (x : Key) (h : Option (Option Thing)) : Prop :=
  (∃ m e t, r.Left u x m e t ∧ (∀ m' e' t', r.Left u x m' e' t' → e' ≤ e) ∧ h = some t) ∨ ((∀ m e t, ¬ r.Left u x m e t) ∧ h = start x)

/-- 意味: 送るものが、どの場合も、テーブルについての文 1 つか、ビューを作る文 1 つか、それより少なく、API では何も消さないこと。このノードは、終わるまで、何も残さない。 -/
def Sending.Single (p : Sending) : Prop := (∀ t, ¬ p.Deletes t) ∧ ∀ js, p.Path js → js = [] ∨ ∃ ls, js = [ls] ∧ (actsOf ls = some [] ∨ (∃ c : Command, actsOf ls = some [.code (.tables [c])]) ∨ ∃ n q, actsOf ls = some [.view n q])

/-- 意味: 決まった形の、テーブルやビューを消す文でないこと。 -/
def Act.more : Act → Bool
  | .drop .. => false
  | .code _ | .view .. => true

/-- 意味: 送るものの働きが、どの場合も、消す文のほかには、`a` 1 つだけであること。API で消すことについては、何も言わない。 -/
def Sending.Only (p : Sending) (a : Act) : Prop := ∀ js, p.Path js → ∃ as, actsOf js.flatten = some as ∧ as.filter Act.more = [a]

/-- 意味: 送るもののどれかに、働き `a` があること。 -/
def Sending.Has (p : Sending) (a : Act) : Prop := ∃ js as, p.Path js ∧ actsOf js.flatten = some as ∧ a ∈ as

/-- 意味: 送るものの働きが、どの場合も、テーブルを消す文のほかには、テーブルについての文 1 つかビューを作る文 1 つだけであること。 -/
def Sending.Once (p : Sending) : Prop := (∃ c : Command, p.Only (.code (.tables [c]))) ∨ ∃ n q, p.Only (.view n q)

/-- 意味: 時刻 `u` に、ノード `m` が途中であること。始まっていて、終わっていない。普通に終わらなかったノードは、いつまでも途中とみなす。 -/
def Course.Open (c : Course) (u : Nat) : Prop := c.begins ≤ u ∧ ∀ e l, c.fate = .ended e l → u < e

/-- 意味: 名前 `x` の内容 `h` が、時刻 `u` には、期限によって消えてよい行のいくつかが消えて、`h'` になっていてよいこと。 -/
def Site.Faded (s : Site) (u : Nat) (x : Key) (h h' : Option (Option Thing)) : Prop :=
  h' = h ∨ ∃ n cs l l', x = .table n ∧ h = some (some (.rows cs l)) ∧ h' = some (some (.rows cs l')) ∧ Thinned (fun r => ∃ j, j ≤ u ∧ s.gone j n r) l l'

/-- **More is permitted than happens.** Which rows are gone is chosen anew for every moment, so a row that was gone at one moment may be there again at a later one. No row comes back in BigQuery; a claim about every such record holds of the real ones among them.

意味: 時刻 `u` に、名前 `x` に在るのが `h` であってよいこと。最後に書いたノードが残したものか、始まりの内容で、期限によって消えてよい行は、消えていてもよい。
どの行が消えているかは、時刻ごとに選ぶ。前に消えていた行が、後の時刻に在る記録も許す。 -/
def Record.Holds (s : Site) (r : Record) (u : Nat) (x : Key) (h : Option (Option Thing)) : Prop := ∃ h0, r.Last s.start u x h0 ∧ s.Faded u x h0 h

/-- 意味: 時刻 `u` に、`k` のほかのノードが途中で、名前 `x` に、その途中の内容を残していてもよいこと。送る文が 1 つのノードは、終わるまで何も残さない。意味を言えない文字列を送るノードは、どの名前にも書きうる。API で消しうる名前には、何も無くなっていてもよい。 -/
def Record.Midway (s : Site) (look : Look) (ns : List Node) (r : Record) (k : String) (u : Nat) (x : Key) : Prop :=
  ∃ n ∈ ns, n.name ≠ k ∧ ∃ c, r n.name = some c ∧ c.Open u ∧ ¬ (n.sends look).Single ∧
    ((∃ t, x = .table t ∧ (n.sends look).Deletes t) ∨ ∃ js, (n.sends look).Path js ∧ ∀ as, actsOf js.flatten = some as → ∀ t, x = .table t → ∃ a ∈ as, ∃ i w, a.writes (s.around n.name c.clock c.finds w) (Seen (s.around n.name c.clock c.finds w) (c.finds i).bodies as) t)

/-- **What a node finds at a moment.**

意味: 時刻 `u` に、ノード `k` が、名前 `x` に見つけてよいもの。最後に終わったノードが残したものか、始まりの内容（`Record.Holds`）。途中のノードが書いている名前では、何でもよい。 -/
def Record.Shown (s : Site) (look : Look) (ns : List Node) (r : Record) (k : String) (u : Nat) (x : Key) (h : Option (Option Thing)) : Prop :=
  r.Holds s u x h ∨ r.Midway s look ns k u x

/-- 意味: ノード `n` の、始まってからの結果。 -/
def Node.Did (s : Site) (look : Look) (n : Node) (c : Course) (o : Option (Store × Nat)) : Prop := Jobs s n.name c.clock c.finds 0 .none 0 (n.sends look) o c.stood

/-- **The record of one node is one the tool and the warehouse can make.**

意味: ノード `n` の記録 `c` が、実行の記録 `r` の中で、ありうること。

* `ready` — 先に終わっているべきノードは、どれも、始まる前に普通に終わっている
* `from`、`forward` — 文の時刻は、始まりより早くなく、番号の順に後戻りしない
* `sees` — どの文も、その時刻に見つけてよいものを見つける
* `did` — 普通に終わったなら、残したものは、ジョブが残したもので、終わりは、最後の文より後である。普通に終わらなかったなら、ジョブにそういう実行がある。どちらでも、`stood` は、その実行のものである -/
structure Course.Of (s : Site) (look : Look) (ns : List Node) (r : Record) (n : Node) (c : Course) : Prop where
  ready : ∀ m ∈ n.after, ∃ c' e l, r m = some c' ∧ c'.fate = .ended e l ∧ e ≤ c.begins
  from_ : c.begins ≤ c.clock 0
  forward : ∀ i j, i ≤ j → c.clock i ≤ c.clock j
  sees : ∀ i x, r.Shown s look ns n.name (c.clock i) x (c.finds i x)
  did : match c.fate with
    | .ended e l => ∃ i, n.Did s look c (some (l, i)) ∧ c.clock i < e
    | .stopped => n.Did s look c none
    | .underway => True

/-- 意味: 記録の中で、ノード `n` が、普通に終わらなかったこと。 -/
def Record.Stopped (r : Record) (n : String) : Prop := ∃ c, r n = some c ∧ c.fate = .stopped

/-- 意味: 記録の中で、ノード `n` が、普通に終わったこと。 -/
def Record.Ended (r : Record) (n : String) : Prop := ∃ c e l, r n = some c ∧ c.fate = .ended e l

/-- **A run of the nodes.** A node that did not begin, or is still under way, is found only in a run that a node stopped: the record then ends where that node stopped. So a claim that no node stopped says that every node ended.

意味: `r` が、ノード `ns` を実行したものの記録であること。見たもの `look` は、始まりの内容と合い、始まったどのノードの記録も、ありうるものである。 -/
structure IsRun (s : Site) (look : Look) (ns : List Node) (r : Record) : Prop where
  named : ∀ k c, r k = some c → ∃ n ∈ ns, n.name = k
  each : ∀ n ∈ ns, ∀ c, r n.name = some c → c.Of s look ns r n
  whole : (∀ n ∈ ns, ¬ r.Stopped n.name) → ∀ n ∈ ns, r.Ended n.name

/-- 意味: どのノードも終わった時刻 `u`。 -/
def Record.Over (r : Record) (u : Nat) : Prop := ∀ k c, r k = some c → ∀ e l, c.fate = .ended e l → e ≤ u

/-- 意味: 時刻 `u` に、対象を読んだときの結果。`h` は、そのときの倉庫。 -/
def Site.Finds (s : Site) (h : Store) (u : Nat) (target : String) : Except Err (List GoogleSql.Tree.Stored) → Prop := Sees (s.outer u) h [] (s.reader u) target

end Flowtract.Whole
