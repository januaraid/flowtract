import Flowtract.GoogleSql.Tree.Script.ReferenceRun

/-!
# Flowtract.Whole.Run — one run of the nodes a tool runs, as it is

What an official tool does with its nodes, said without anything Flowtract computes: the nodes, what each sends, in which order they may run, what each of them finds and leaves, and what a reader finds behind the run.
The meaning of one script is `Tree.Reference.Code`. Nothing here knows how Flowtract plans a pipeline.

**The rule of this file** is that of `Reference`: a run that can happen must be permitted. Where it is not said what happens, every behaviour in question is permitted.

* A run is a **record** (`Record`): for every node that began, when it began, at which moment each of its statements stood, what it found, and how it ended. Names, premises and assumptions speak about this record, also when a node stopped.
* A name has **three states** (`Store`): the run did not touch it and no node has it (its content is that of the surroundings, `Site.outer`), it is absent, it holds something. So a table that is dropped does not come back.
* **What a node finds** (`Shown`) is what the last node that ended before left, or what stood there at the start. A node that is under way at that moment and sends several statements may have left anything in the names it writes; one that
  sends a single statement has left nothing yet.
* A node whose text has no meaning here **stops** (`Node.Sends`). A missing answer of the analyzer makes a claim about all runs fail, and never makes the run disappear.

**Left out**, each with the sentence or the trust text it belongs to: a job that is sent again, somebody else who writes, rows and tables that disappear by age, a run of some of the nodes only, a right that is missing. The departures of
`Whole.Means` name them. Not said by any sentence yet, so open for the breadth: the state a transaction reads (its beginning, and not that of the statement), and materialized views, which `Act` has no form for.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table)
open GoogleSql.Tree (Stmt Meaning Tables State store Command FunDef)
open GoogleSql.Tree.Reference (Code World Outcome Memory Procedure)

/-! ## What stands in the warehouse -/

/-- 意味: 倉庫に置かれるものの名前。テーブルとビューは、1 つの名前空間を持つ。 -/
inductive Key where
  | table (name : String)
  | function (name : String)
  | procedure (name : String)
  deriving DecidableEq

/-- 意味: 倉庫に置かれるもの。テーブルの行、ビューの問い合わせ、関数、手続き。 -/
inductive Thing where
  | rows (l : Table)
  | view (q : Stmt)
  | function (d : FunDef)
  | procedure (p : Procedure)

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
def Store.isTable (s : Store) (n : String) : Prop := ∃ l, s (.table n) = some (some (.rows l))

/-! ## What a node sends -/

/-- **One step of a job.** A statement that makes a view has no form in `Code`, because the state of a script holds rows.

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

/-- 意味: 実行の前に、ツールが見るもの。名前の下にあるものの種類、テーブルの列の名前、全件更新を求められたか。 -/
structure Look where
  object : String → Object
  columns : String → List String
  asked : Bool

/-- 意味: ツールが実行するノード。`after` は、先に終わっているべきノード。`sends` は、ツールの見たものごとの、送るジョブ。`none` は、送る文字列の意味を言えないジョブがあること。 -/
structure Node where
  name : String
  after : List String
  sends : Look → Option (List (List Act))

/-! ## The surroundings of a run -/

/-- **What surrounds a run.**

意味: 実行の周り。時刻は、実行の全体で 1 つの並びの番号で表し、番号の大きい時刻は、小さい時刻より早くない。

* `world` — ノードごとの、関数の意味、時間帯の名前、外の処理、文を断るかどうか、計算した文字列の読み方。前からある内容（`there`、`before`）は使わない。2 つのノードは、同じ時刻でも、別々の乱数を得る
* `reader` — 実行の後に対象を読む者の、時刻ごとの関数の意味
* `outer` — どのノードも作らないテーブルの、時刻ごとの内容
* `start` — 実行の前の倉庫。ノードの名前については、あるか無いかを、必ず述べる -/
structure Site where
  world : String → World
  reader : Nat → Meaning
  outer : Nat → Tables
  start : Store

/-- 意味: 名前 `n` を読んだときの内容。ビューは、いま、いま書いてあるもの `st` の上で評価する。`d` は、ビューがビューを読む深さの上限。無いテーブルを読むと、エラーになる。 -/
def seen (outer : Tables) (s : Store) (st : State) (M : Meaning) : Nat → Tables
  | 0, _, _ => False
  | d + 1, n, r => match s (.table n) with
    | none => outer n r
    | some (some (.rows l)) => r = .ok (l.map store)
    | some (some (.view q)) => ∃ res, Stmt.Ev M (st.tables (seen outer s st M d)) q res ∧ r = res.map (·.map store)
    | some _ => r = .error .argument

/-- 意味: 名前 `n` を読んだときの内容（`seen`）。ビューがビューを読む深さは、いくつでもよい。 -/
def Sees (outer : Tables) (s : Store) (st : State) (M : Meaning) : Tables := fun n r => ∃ d, seen outer s st M d n r

open Classical in
/-- **The world of one node.** A statement of the node bears the number of its own moment, and `clock` says which moment of the run that is. So the number of a statement names what it found, in the record of the run.

意味: ノード `k` の文の周り。文の番号 `i` の時刻は `clock i`、見つけるものは `finds i`、それまでのジョブとその部分が書いたものは `mine`。`Meaning.moment` は、文の番号になる。あるか分からないテーブルについては、`there` は「なし」。 -/
noncomputable def Site.around (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (mine : Store) : World :=
  { s.world k with
    there := fun n =>
      if ∀ i, ∃ t, mine.over (finds i) (.table n) = some (some t) then some true
      else if ∀ i, mine.over (finds i) (.table n) = some none then some false
      else none
    before := fun st M => Sees (s.outer (clock M.moment)) (mine.over (finds M.moment)) st M
    meaning := fun t i z => { (s.world k).meaning (clock t) (clock i) z with moment := i } }

/-! ## The jobs of a node -/

/-- A name with a dataset stays behind the job; a temporary table does not, whether it is written `t` or `_SESSION.t`.

意味: 名前が、ジョブの後に残るものの名前であること。 -/
def lasting (n : String) : Bool := n.toList.contains '.' && !(n.toLower.startsWith "_session.")

/-- 意味: ジョブが書いたテーブルのうち、後に残るもの。 -/
def written (st : State) : Store
  | .table n => if lasting n then (st.lookup n).map (·.map .rows) else none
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

/-- 意味: ジョブの始まりの状態。変数も、一時テーブルも、開いたトランザクションも無い。`f` にある関数と手続きは、どれもその名前で見える。 -/
structure Begins (f : Store) (t : Nat) (m : Memory) : Prop where
  now : m.now = t
  tables : m.tables = []
  vars : m.vars = []
  callers : m.callers = []
  zone : m.zone = none
  saved : m.saved = none
  depth : m.depth = 0
  funs : ∀ n d, m.funs.lookup n = some d ↔ f (.function n) = some (some (.function d))
  procs : ∀ n p, m.procs.lookup n = some p ↔ f (.procedure n) = some (some (.procedure p))

/-- 意味: 文が、名前 `n` のテーブルの行を変えるか、テーブルを作るか、消すこと。`known` は、スクリプトの外で作られた手続きの本体。計算した文字列と、手続きの本体の中の文も数える。 -/
inductive Writes (W : World) (known : String → Code → Prop) : Code → String → Prop
  | tables {cs c n} : c ∈ cs → (n ∈ c.writes ∨ ∃ q, c = .drop n q) → Writes W known (.tables cs) n
  | alter {n b as} : Writes W known (.alter n b as) n
  | outside {x as ts vs n} : n ∈ ts → Writes W known (.outside x as ts vs) n
  | seq₁ {p q n} : Writes W known p n → Writes W known (.seq p q) n
  | seq₂ {p q n} : Writes W known q n → Writes W known (.seq p q) n
  | yes {c p q n} : Writes W known p n → Writes W known (.ifs c p q) n
  | no {c p q n} : Writes W known q n → Writes W known (.ifs c p q) n
  | hold {x e p n} : Writes W known p n → Writes W known (.hold x e p) n
  | block {p n} : Writes W known p n → Writes W known (.block p) n
  | body {p h n} : Writes W known p n → Writes W known (.guarded p h) n
  | handler {p h n} : Writes W known h n → Writes W known (.guarded p h) n
  | whilst {c p n} : Writes W known p n → Writes W known (.whilst c p) n
  | repeats {c p n} : Writes W known p n → Writes W known (.repeats p c) n
  | loop {p n} : Writes W known p n → Writes W known (.loop p) n
  | each {x l p n} : Writes W known p n → Writes W known (.each x l p) n
  | procedure {x mo ps p n} : Writes W known p n → Writes W known (.procedure x mo ps p) n
  | call {x as p n} : known x p → Writes W known p n → Writes W known (.call x as) n
  | execute {e ns us m t p n} : W.read m t = .other p → Writes W known p n → Writes W known (.execute e ns us) n

/-- 意味: 見つけた手続きの本体。 -/
def Store.bodies (f : Store) (x : String) (c : Code) : Prop := ∃ ps, f (.procedure x) = some (some (.procedure ⟨ps, c⟩))

/-- 意味: ジョブの働きが、名前 `n` のテーブルかビューを変えること。 -/
def Act.writes (W : World) (known : String → Code → Prop) : Act → String → Prop
  | .code c, n => Writes W known c n
  | .view x _, n | .drop _ x, n => x = n

/-- **The rest of a job, from a state on.** The second of the result is the moment at which it ended; `none`: the job did not end normally, by an error, a place without a meaning, or because it never ends.

意味: ジョブの残りを、書いたもの `w` と状態 `m` から行った結果。残したものと、最後の文の番号。

* RETURN は、ジョブを普通に終える
* ビューの上に書く文と、テーブルの名前にビューを作る文は、失敗してもよい（`clash`、`kind`）
* ビューについての文は、開いたトランザクションの中では、失敗する -/
inductive Job (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) (f : Store) : Store → Memory → List Act → Option (Store × Nat) → Prop
  | done {w m} : Job s k clock finds f w m [] (some ((written m.settled).over ((routines f m).over w), m.now))
  | next {w m c cs j m' r} : c.Run (s.around k clock finds w) j m (.on m') → Job s k clock finds f w m' cs r → Job s k clock finds f w m (.code c :: cs) r
  | returned {w m c cs j m'} : c.Run (s.around k clock finds w) j m (.returned m') → Job s k clock finds f w m (.code c :: cs) (some ((written m'.settled).over ((routines f m').over w), m'.now))
  | stops {w m c cs j o} : c.Run (s.around k clock finds w) j m o → (∀ m', o ≠ .on m' ∧ o ≠ .returned m') → o ≠ .going → Job s k clock finds f w m (.code c :: cs) none
  | endless {w m c cs} : c.Forever (s.around k clock finds w) m → Job s k clock finds f w m (.code c :: cs) none
  | clash {w m c cs n} : Writes (s.around k clock finds w) f.bodies c n → (w.over (finds m.now)).isView n → Job s k clock finds f w m (.code c :: cs) none
  | view {w m n q cs i r} : m.saved = none → m.now ≤ i →
      Job s k clock finds f (((written m.tables).over w).put (.table n) (some (.view q))) { m with tables := m.tables.filter fun x => !lasting x.1, now := i } cs r →
      Job s k clock finds f w m (.view n q :: cs) r
  | kind {w m n q cs i} : m.now ≤ i → ¬ (((written m.tables).over w).over (finds i)) (.table n) = some none → ¬ (((written m.tables).over w).over (finds i)).isView n → Job s k clock finds f w m (.view n q :: cs) none
  | drop {w m v n cs i r} : m.saved = none → m.now ≤ i → (if v then ¬ (((written m.tables).over w).over (finds i)).isTable n else ¬ (((written m.tables).over w).over (finds i)).isView n) →
      Job s k clock finds f (((written m.tables).over w).put (.table n) none) { m with tables := m.tables.filter fun x => !lasting x.1, now := i } cs r →
      Job s k clock finds f w m (.drop v n :: cs) r
  | other {w m v n cs i} : m.now ≤ i → ¬ (((written m.tables).over w).over (finds i)) (.table n) = some none →
      ¬ (if v then (((written m.tables).over w).over (finds i)).isView n else (((written m.tables).over w).over (finds i)).isTable n) → Job s k clock finds f w m (.drop v n :: cs) none
  | open {w m a cs} : m.saved.isSome = true → (∀ c, a ≠ .code c) → Job s k clock finds f w m (a :: cs) none

/-- 意味: ノードのジョブを、順に行った結果。前のジョブが普通に終わらなければ、後のジョブは送らない。 -/
inductive Jobs (s : Site) (k : String) (clock : Nat → Nat) (finds : Nat → Store) : Store → Nat → List (List Act) → Option (Store × Nat) → Prop
  | nil {w t} : Jobs s k clock finds w t [] (some (w, t))
  | cons {w t m w' t' j js r} : Begins (w.over (finds t)) t m → Job s k clock finds (w.over (finds t)) w m j (some (w', t')) → Jobs s k clock finds w' t' js r → Jobs s k clock finds w t (j :: js) r
  | stops {w t m j js} : Begins (w.over (finds t)) t m → Job s k clock finds (w.over (finds t)) w m j none → Jobs s k clock finds w t (j :: js) none

/-! ## A run -/

/-- 意味: 始まったノードの、その後。`ended` は、普通に終わった時刻と、残したもの。`stopped` は、普通に終わらなかったこと。`underway` は、記録の終わりに、まだ途中だったこと。 -/
inductive Fate where
  | ended (at_ : Nat) (left : Store)
  | stopped
  | underway

/-- 意味: 始まったノード 1 つの記録。始まった時刻、文の番号ごとの時刻、文の番号ごとに見つけたもの、その後。 -/
structure Course where
  begins : Nat
  clock : Nat → Nat
  finds : Nat → Store
  fate : Fate

/-- 意味: 実行の記録。ノードの名前ごとに、始まっていれば、その記録。 -/
abbrev Record := String → Option Course

/-- 意味: 時刻 `u` までに、ノード `m` が、名前 `x` に `h` を残して、時刻 `e` に終わったこと。 -/
def Record.Left (r : Record) (u : Nat) (x : Key) (m : String) (e : Nat) (h : Option Thing) : Prop := ∃ c l, r m = some c ∧ c.fate = .ended e l ∧ e ≤ u ∧ l x = some h

/-- 意味: 時刻 `u` に、名前 `x` を最後に書いたノードが残したもの。まだ誰も書いていなければ、始まりの内容 `start`。 -/
def Record.Last (r : Record) (start : Store) (u : Nat) (x : Key) (h : Option (Option Thing)) : Prop :=
  (∃ m e t, r.Left u x m e t ∧ (∀ m' e' t', r.Left u x m' e' t' → e' ≤ e) ∧ h = some t) ∨ ((∀ m e t, ¬ r.Left u x m e t) ∧ h = start x)

/-- 意味: ノードの送るものが、どの場合も、テーブルについての文 1 つか、それより少ないこと。このノードは、終わるまで、何も残さない。 -/
def Single (js : Option (List (List Act))) : Prop := js = some [] ∨ js = some [[]] ∨ (∃ c : Command, js = some [[.code (.tables [c])]]) ∨ ∃ n q, js = some [[.view n q]]

/-- 意味: 働きの並び `js` の中に、テーブルを消す文のほかには、テーブルについての文 1 つかビューを作る文 1 つしか、無いこと。このノードについては、「その文」と言えば、どの文かが決まる。 -/
def Once (js : List (List Act)) : Prop :=
  (∃ c : Command, js.flatten.filter (fun | .drop .. => false | _ => true) = [.code (.tables [c])]) ∨ ∃ n q, js.flatten.filter (fun | .drop .. => false | _ => true) = [.view n q]

/-- 意味: 時刻 `u` に、ノード `m` が途中であること。始まっていて、終わっていない。普通に終わらなかったノードは、いつまでも途中とみなす。 -/
def Course.Open (c : Course) (u : Nat) : Prop := c.begins ≤ u ∧ ∀ e l, c.fate = .ended e l → u < e

/-- 意味: 時刻 `u` に、`k` のほかのノードが途中で、名前 `x` に、その途中の内容を残していてもよいこと。送る文が 1 つのノードは、終わるまで何も残さない。意味を言えない文字列を送るノードは、どの名前にも書きうる。 -/
def Record.Midway (s : Site) (look : Look) (ns : List Node) (r : Record) (k : String) (u : Nat) (x : Key) : Prop :=
  ∃ n ∈ ns, n.name ≠ k ∧ ∃ c, r n.name = some c ∧ c.Open u ∧ ¬ Single (n.sends look) ∧
    ∀ js, n.sends look = some js → ∀ t, x = .table t → ∃ j ∈ js, ∃ a ∈ j, ∃ i w, a.writes (s.around n.name c.clock c.finds w) (c.finds i).bodies t

/-- **What a node finds at a moment.**

意味: 時刻 `u` に、ノード `k` が、名前 `x` に見つけてよいもの。最後に終わったノードが残したものか、始まりの内容。途中のノードが書いている名前では、何でもよい。 -/
def Record.Shown (s : Site) (look : Look) (ns : List Node) (r : Record) (k : String) (u : Nat) (x : Key) (h : Option (Option Thing)) : Prop :=
  r.Last s.start u x h ∨ r.Midway s look ns k u x

/-- 意味: ノード `k` の、始まってからのジョブの結果。意味を言えないジョブを送るノードは、普通に終わらない。 -/
def Node.Did (s : Site) (look : Look) (n : Node) (c : Course) (o : Option (Store × Nat)) : Prop :=
  match n.sends look with
  | some js => Jobs s n.name c.clock c.finds .none 0 js o
  | none => o = none

/-- **The record of one node is one the tool and the warehouse can make.**

意味: ノード `n` の記録 `c` が、実行の記録 `r` の中で、ありうること。

* `ready` — 先に終わっているべきノードは、どれも、始まる前に普通に終わっている
* `from`、`forward` — 文の時刻は、始まりより早くなく、番号の順に後戻りしない
* `sees` — どの文も、その時刻に見つけてよいものを見つける
* `still` — 消す文のほかには文が 1 つしか無いノード（`Once`）では、どの番号も、その文の時刻と、その文が見つけたものを指す。だから、その文が失敗しても、記録は、いつ、何を読んだかを述べる。その前の消す文が見るのは、自分のテーブルの名前だけで、それを変える者はほかにいない
* `did` — 普通に終わったなら、残したものは、ジョブが残したもので、終わりは、最後の文より早くない。普通に終わらなかったなら、ジョブにそういう実行がある -/
structure Course.Of (s : Site) (look : Look) (ns : List Node) (r : Record) (n : Node) (c : Course) : Prop where
  ready : ∀ m ∈ n.after, ∃ c' e l, r m = some c' ∧ c'.fate = .ended e l ∧ e ≤ c.begins
  from_ : c.begins ≤ c.clock 0
  forward : ∀ i j, i ≤ j → c.clock i ≤ c.clock j
  sees : ∀ i x, r.Shown s look ns n.name (c.clock i) x (c.finds i x)
  still : ∀ js, n.sends look = some js → Once js → ∀ i, c.clock i = c.clock 0 ∧ c.finds i = c.finds 0
  did : match c.fate with
    | .ended e l => ∃ i, n.Did s look c (some (l, i)) ∧ c.clock i ≤ e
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

/-- 意味: ツールが見たもの `look` が、始まりの内容 `s` と合うこと。`ns` の名前について述べる。周りの内容（`s` が何も述べない名前）と、テーブルの列の名前は、ここでは決めない。 -/
def Look.Fits (look : Look) (s : Store) (ns : List Node) : Prop := ∀ n ∈ ns, match s (.table n.name) with
  | some none => look.object n.name = .absent
  | some (some (.rows _)) => look.object n.name = .table
  | some (some (.view _)) => look.object n.name = .view
  | _ => False

/-- 意味: どのノードも終わった時刻 `u`。 -/
def Record.Over (r : Record) (u : Nat) : Prop := ∀ k c, r k = some c → ∀ e l, c.fate = .ended e l → e ≤ u

/-- 意味: 時刻 `u` に、対象を読んだときの結果。`h` は、そのときの倉庫。 -/
def Site.Finds (s : Site) (h : Store) (u : Nat) (target : String) : Except Err (List GoogleSql.Tree.Stored) → Prop := Sees (s.outer u) h [] (s.reader u) target

end Flowtract.Whole
