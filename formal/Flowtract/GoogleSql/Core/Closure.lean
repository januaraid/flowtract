import Flowtract.GoogleSql.Core.Premise
import Flowtract.GoogleSql.Core.Stored

/-!
# Flowtract.GoogleSql.Core.Closure — the run of a pipeline, and what a goal says

A pipeline is a list of nodes in the order of their dependencies.

* A **table** holds the result of its query, evaluated when the node is run, until the table
  is written again. Its rows are stored in some order (`Step.stored`).
  Writing changes a row and may fail: a NULL array becomes empty, a NULL element of an array
  is an error (`Row.write`). Rows that are only read, those of a target that is a view, are not
  changed (`Row.give`).
* A **logical view** holds its query. A query that reads the view is run as one statement with
  the query of the view in the place of the view (`Rel.inline`), as the engine does. So an
  expression of the reader may be evaluated on a row the view drops, exactly as inside one
  statement; and two references to one view are two evaluations.

`Closure.run` computes a run for given choices of the engine, so that the kernel can check a
counterexample. `Closure.Holds` is what an established verification says, `Closure.Goal` the
goal: for every world that conforms to the declared contracts and every content of the input
tables that satisfies the stated premises.

A target that is a view is evaluated when it is referred to, on the inputs of that moment. It
is defined for a closure of views only: with a table upstream there would be two input states,
the one of the run and the one of the reference. Such a target, and one that no node defines,
has only failing runs here, so nothing can be established about it.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: Flowtract が計算したことを確かめるノードの名前の終わり。 -/
def guessMark : String := "#guess"

/-- **A check of Flowtract's own.** Flowtract computes some things from a script (the text of an EXECUTE IMMEDIATE, the number of turns of a loop) and checks
them in nodes of their own. Where such a node fails, the script itself need not fail: the model does not describe the script for this input.

意味: ノード `n` が、作者の SQL ではなく、Flowtract がスクリプトから計算したことを確かめるものであること。 -/
def isGuess (n : String) : Bool := guessMark.toList.isSuffixOf n.toList

example : isGuess "p.d.t@2#guess" = true ∧ isGuess "p.d.t@2#check" = false := by decide +kernel

/-- 意味: 閉包のノード。`result` は、実行のときに問い合わせを評価して、結果の行を持つもの（保存するテーブルか、実行の後に読む問い合わせ）。`view` は、
論理ビュー。`cols` は、結果の列の型。テーブルでは、行をどう渡すか（`Delivery`）も持つ。 -/
inductive Node where
  | result (q : Rel) (cols : Delivery)
  | view (q : Rel) (cols : List SqlType)

/-- 意味: 結果を保存するテーブル。 -/
@[match_pattern] abbrev Node.table (q : Rel) (cols : List SqlType) : Node := .result q ⟨cols, false, none⟩

/-- 意味: 実行の後に読む問い合わせ。行は、保存されず、値を変えずに読まれる。対象が、テーブルの上の論理ビューであるときに使う。 -/
@[match_pattern] abbrev Node.reading (q : Rel) (cols : List SqlType) : Node := .result q ⟨cols, true, none⟩

def Node.isView : Node → Bool
  | .view .. => true
  | .result .. => false

def Node.cols : Node → List SqlType
  | .view _ cols => cols
  | .result _ d => d.types

/-- 意味: ノードの結果を、どう渡すか。論理ビューの行は、読まれるだけである。 -/
def Node.delivery : Node → Delivery
  | .view _ cols => ⟨cols, true, none⟩
  | .result _ d => d

abbrev Closure := List (String × Node)

/-- **What a run of a pipeline does not determine by itself**: the moment at which each node is
run — nodes may be run before and after midnight —, the values of the functions of which only some facts are known, and the
outcome of every external call. A target that is a view over tables is a node too, evaluated when somebody reads it: its moment, its user and
all else that does not follow from the arguments of a function are its own.

意味: パイプラインの実行の環境と、すべての外部呼び出しの結果。時刻はノードごとに異なりうる。作成者の前提はデータベースについてだけ述べるので、
2 つのノードが同じ日に実行されることは、前提にできない。値を定めきっていない組み込み関数の値は、引数のほかに依るもの（`BuiltinFn.rests`）が、前提で固定した既定のタイムゾーンだけなら
（`BuiltinFn.lasting`）、どのノードでも同じ `fns` の値、そうでなければ、ノードごとの `own` の値である。例: SESSION_USER の値は、テーブルを作った利用者と、
ビューを読む利用者とで、違いうる。 -/
structure RunWorld where
  day : String → Clock
  fns : Fns
  ext : Site → Callee → Args → Except Err Table
  own : String → Fns

/-- 意味: ノードの実行の環境。 -/
def RunWorld.env (E : RunWorld) (node : String) : Env := ⟨E.day node, E.fns.mix (E.own node)⟩

def RunWorld.at (E : RunWorld) (node : String) : World := ⟨E.env node, E.ext⟩

/-- 意味: すべてのノードで、外部呼び出しが、宣言された契約に従うこと。 -/
def RunWorld.Conforms (E : RunWorld) (cs : List Contract) : Prop := ∀ n, (E.at n).Conforms cs

/-- 題名: 結果が引数と既定のタイムゾーンだけで決まる関数は、どのノードでも同じ引数に同じ値を返す

**What two nodes share**: the value of a function whose result rests on its arguments and, at most, on the default time zone, which an outside
premise fixes (`BuiltinFn.lasting_iff`).

変数:
* `E` — 実行の世界
* `n`、`m` — 2 つのノードの名前
* `f`、`vs` — 値を定めきっていない関数と、その引数 -/
theorem RunWorld.shared (E : RunWorld) (n m : String) {f : BuiltinFn} {vs : List Value} (h : f.lasting vs = true) :
    (E.env n).fns.value f vs = (E.env m).fns.value f vs := by
  simp only [RunWorld.env, Fns.mix_value, h, ↓reduceIte]

/-- The world `E` with the functions `F` for the node `n`, where the result rests on more than the arguments and the default time zone. -/
def RunWorld.withOwn (E : RunWorld) (n : String) (F : Fns) : RunWorld := { E with own := fun m => if m = n then F else E.own m }

/-- 題名: 引数と既定のタイムゾーンのほかにも依る関数の値は、1 つのノードだけで別のものであってよく、契約には影響しない

**What two nodes do not share.** For every world and every node there is a world that differs in that node only, in which each function whose
result rests on more than its arguments and the default time zone has there any value its facts permit. A goal is about all these worlds, so no proof can use that
such a value is the same in two nodes, unless a contract about the function says so of its values: not `SESSION_USER` of the one who built a table and of the one who reads a view over it.

述べていないこと: 実際の BigQuery で、これらの値がノードの間で違うこと。

変数:
* `E` — 実行の世界
* `cs` — 宣言された契約
* `n` — 値を替えるノード。例: テーブルの後に読む、対象のビュー
* `F` — そのノードでの、関数の値。例: SESSION_USER が別の利用者を返すもの
* `hF` — その値が、組み込み関数の値についての契約に合うこと。そのような契約が無ければ、いつも成り立つ -/
theorem RunWorld.own_free {E : RunWorld} {cs : List Contract} (h : E.Conforms cs) (n : String) (F : Fns)
    (hF : ∀ c ∈ cs, ∀ f, c.knows = some f → ∀ vs, c.Suits vs (F.value f vs)) :
    ∃ E' : RunWorld, E'.Conforms cs ∧ E'.day = E.day ∧ E'.ext = E.ext ∧ (∀ m, m ≠ n → E'.env m = E.env m) ∧
      ∀ f vs, f.lasting vs = false → (E'.env n).fns.value f vs = F.value f vs :=
  ⟨E.withOwn n F, fun m c hc => ⟨(h m c hc).permits, (h m c hc).same, fun f hf vs => by
      by_cases e : m = n
      · have := (h m c hc).known f hf vs
        simp only [RunWorld.at, RunWorld.env, RunWorld.withOwn, Fns.mix_value, e, ↓reduceIte] at this ⊢
        split
        · rename_i hl; simpa only [hl, ↓reduceIte] using this
        · exact hF c hc f hf vs
      · simpa only [RunWorld.at, RunWorld.env, RunWorld.withOwn, e, ↓reduceIte] using (h m c hc).known f hf vs⟩, rfl, rfl,
    fun m hm => by simp only [RunWorld.env, RunWorld.withOwn, hm, ↓reduceIte],
    fun f vs hf => by simp only [RunWorld.env, RunWorld.withOwn, Fns.mix_value, hf, ↓reduceIte, Bool.false_eq_true]⟩

/-- 題名: 実行の後の読み取りでは、契約に従うかぎり、外部の処理が、実行のときと違う結果を返してよい

**A promise about a whole run does not reach a reading after it.** Take the answers of one conforming world outside the node `n` and those of another
one in it: the world made so conforms too, whatever the two answer to equal arguments. A goal about a view over tables has the contracts in this
form, so no proof can use that a call in the reading gives what a call of the run gave.

述べていないこと: 実際の外部の処理が、読むときに違う結果を返すこと。

変数:
* `E` — 実行の世界
* `R` — 読むときの答えを取る、別の世界。例: 実行の後にモデルが更新された世界
* `cs` — 契約の一覧
* `n` — 実行の後の読み取りであるノード。例: テーブルの後に読む、対象のビュー -/
theorem RunWorld.reading_free {E R : RunWorld} {cs : List Contract} {n : String} (hE : E.Conforms (cs.map (·.apart n))) (hR : R.Conforms (cs.map (·.apart n))) :
    ∃ E' : RunWorld, E'.Conforms (cs.map (·.apart n)) ∧ E'.day = E.day ∧ E'.fns = E.fns ∧ E'.own = E.own ∧
      (∀ s, s.node ≠ n → E'.ext s = E.ext s) ∧ ∀ s, s.node = n → E'.ext s = R.ext s := by
  refine ⟨{ E with ext := fun s => if s.node = n then R.ext s else E.ext s }, fun m c hc => ?_, rfl, rfl, rfl, fun s hs => ite_eq_right hs, fun s hs => ite_eq_left hs⟩
  have h1 := hE m c hc
  have h2 := hR m c hc
  refine ⟨fun s a ha => ?_, fun k hk s s' a b t u hs ha hb hab ht hu => ?_, h1.known⟩
  · by_cases e : s.node = n
    · simpa only [RunWorld.at, e, ↓reduceIte] using h2.permits s a ha
    · simpa only [RunWorld.at, e, ↓reduceIte] using h1.permits s a ha
  · have same : s.node = n ↔ s'.node = n := by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨sc, cols⟩ := j
      cases sc with
      | statement => rw [show s.node = s'.node from hs]
      | run => exact hs
      | apart _ => exact hs
    by_cases e : s.node = n
    · have e' := same.1 e
      simp only [RunWorld.at, e, e', ↓reduceIte] at ht hu
      exact h2.same k hk s s' a b t u hs ha hb hab ht hu
    · have e' : ¬ s'.node = n := fun h => e (same.2 h)
      simp only [RunWorld.at, e, e', ↓reduceIte] at ht hu
      exact h1.same k hk s s' a b t u hs ha hb hab ht hu

/-- The query with the queries `v` in the place of the views it reads. -/
def Rel.inline (v : String → Option Rel) : Rel → Rel
  | .scan n => (v n).getD (.scan n)
  | .values ts rows => .values ts rows
  | .filter p q => .filter p (q.inline v)
  | .project es q => .project es (q.inline v)
  | .join k wl wr on l r => .join k wl wr on (l.inline v) (r.inline v)
  | .agg keys aggs q => .agg keys aggs (q.inline v)
  | .window part order f args q => .window part order f args (q.inline v)
  | .unnest e outer q => .unnest e outer (q.inline v)
  | .union l r => .union (l.inline v) (r.inline v)
  | .distinct q => .distinct (q.inline v)
  | .limit order n q => .limit order n (q.inline v)
  | .apply k n sub q => .apply k n (sub.inline v) (q.inline v)
  | .call f consts args q => .call f consts args (q.inline v)
  | .rowwise f consts is n q => .rowwise f consts is n (q.inline v)
  | .table f consts q => .table f consts (q.inline v)
  | .recur d b st => .recur d (b.inline v) (st.inline fun n => if n = workName then none else v n)

/-- The views defined so far, the latest first; each with the views it reads in place. -/
abbrev Views := List (String × Rel)

def Views.plan (vs : Views) (q : Rel) : Rel := q.inline fun n => vs.lookup n

/-- **What a statement leaves that is not run**: the table as it was just before it, or no rows for what the statement only computes on its way.

意味: 文を実行しないときの、ノードの内容を表す問い合わせ。直前の版があれば、その行のまま。無ければ、行が無い。どの式も計算しない。 -/
def Gate.idle (g : Gate) (cols : List SqlType) : Rel := match g.before with
  | some b => .scan b
  | none => .values cols []

/-- 意味: 文を実行すること。条件のテーブルが、TRUE の値 1 つだけの 1 行であるとき、そのときに限る。FALSE と NULL のほか、行が 1 つでないときも、
実行しない。 -/
def Gate.open (g : Gate) (db : Database) : Bool := decide (db g.flag = some [[some (.bool true)]])

/-- **What a node computes.** A node without a condition computes its query, whatever the tables hold.

意味: ノードが実際に計算する問い合わせ。条件が無いか、条件が成り立てば、書かれた問い合わせ `q`。成り立たなければ、`q` のどの部分も計算せず、
文の直前の内容（`Gate.idle`）を渡す。 -/
def Delivery.pick (d : Delivery) (db : Database) (q : Rel) : Rel := match d.gate with
  | none => q
  | some g => if g.open db then q else g.idle d.types

/-- 意味: 条件が読むテーブル。条件の値と、文の直前の版。条件が成り立つかどうかによらない。 -/
@[simp] def Gate.reads (g : Gate) : List String := g.flag :: g.before.toList

/-- 意味: 条件のために、ノードが読むテーブル。条件が無ければ、何も無い。 -/
def Delivery.reads (d : Delivery) : List String := match d.gate with
  | none => []
  | some g => g.reads

/-- **What a statement reads, with its condition**: every list of the names a statement reads is made here, so that none forgets the tables of the
condition. `f` says which names count for a query: the ones it writes, or those with the views opened.

意味: 問い合わせ `q` の読む名前（`f` による）と、条件のために読むもの。条件が成り立つかどうかによらない。 -/
abbrev Delivery.readsBy (d : Delivery) (f : Rel → List String) (q : Rel) : List String := f q ++ d.reads

@[simp] theorem Delivery.pick_none {ts : List SqlType} {b : Bool} {db : Database} {q : Rel} : Delivery.pick ⟨ts, b, none⟩ db q = q := rfl

/-- 題名: 条件の付いたノードが計算するのは、書かれた問い合わせか、文の直前の内容の、どちらかである -/
theorem Delivery.pick_cases (d : Delivery) (db : Database) (q : Rel) :
    d.pick db q = q ∨ ∃ g, d.gate = some g ∧ d.pick db q = g.idle d.types := by
  unfold Delivery.pick
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · rename_i g h _; exact .inr ⟨g, h, rfl⟩

theorem Delivery.picked {P : Rel → Prop} {d : Delivery} {db : Database} {q : Rel} (h : P q) (hg : ∀ g, d.gate = some g → P (g.idle d.types)) :
    P (d.pick db q) := by
  rcases d.pick_cases db q with e | ⟨g, h2, e⟩ <;> rw [e]
  · exact h
  · exact hg g h2

/-- What a statement leaves that is not run measures nothing. -/
theorem Gate.idle_sizes (g : Gate) (cols : List SqlType) : ((g.idle cols).push []).sizes = [] := by
  obtain ⟨f, _ | b⟩ := g <;> rfl

/-- 意味: 1 つのノードの実行でエンジンが選ぶこと。問い合わせの中の選択と、保存される行の順序。 -/
structure Step where
  choice : Choice := .plain
  stored : Shuffle Row := default

/-- 意味: 1 回の実行の結果。`rows` は、対象のテーブルの行。 -/
structure Run where
  rows : Table
  ok : Bool
  errs : List Err

/-- **What a statement delivers**: the rows of its query as they are written or returned
(`Row.give`). If a row cannot be written, the statement fails.

意味: 文の結果。問い合わせの結果の行を、列の型 `cols` に従って書き込んだ（または返した）もの。NULL の要素を持つ配列が
結果の行にあれば、失敗する。 -/
def Rel.answer (cols : Delivery) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : Run :=
  let d := q.run w db ch node
  let bad := d.ok && d.rows.any fun r => (r.give cols).isNone
  ⟨d.rows.filterMap (·.give cols), d.ok && !bad, d.errs ++ if bad then [.nullElement] else []⟩

section
variable {w : World} {db : Database} {ch : Choice} {node : String} {q : Rel} {cols : Delivery}

theorem Rel.answer_errs : (q.answer cols w db ch node).errs = [] ↔
    (q.run w db ch node).errs = [] ∧ ∀ r ∈ (q.run w db ch node).rows, r.give cols ≠ none := by
  have hg : (q.run w db ch node).errs = [] → (q.run w db ch node).ok = true := (q.push []).den_good w db _ _ []
  unfold Rel.answer
  simp only [List.append_eq_nil_iff]
  refine and_congr_right fun he => ?_
  simp only [hg he, Bool.true_and]
  by_cases h : ((q.run w db ch node).rows.any fun r => (r.give cols).isNone) = true
  · simp only [h, ↓reduceIte, List.cons_ne_nil, false_iff]
    simp only [List.any_eq_true, Option.isNone_iff_eq_none] at h
    exact fun hx => let ⟨r, hr, e⟩ := h; hx r hr e
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte, true_iff]
    simp only [List.any_eq_false, Option.isNone_iff_eq_none] at h
    exact h

theorem Rel.answer_good (h : (q.answer cols w db ch node).errs = []) : (q.answer cols w db ch node).ok = true := by
  obtain ⟨h1, h2⟩ := Rel.answer_errs.1 h
  have hok : (q.run w db ch node).ok = true := (q.push []).den_good w db _ _ [] h1
  have : ((q.run w db ch node).rows.any fun r => (r.give cols).isNone) = false := by
    simpa only [List.any_eq_false, Option.isNone_iff_eq_none] using h2
  simp [Rel.answer, hok, this]

/-- Without an array in the columns the rows of the query are delivered as they are. -/
theorem Rel.answer_asIs (h : cols.types.all SqlType.storedAsIs = true) : q.answer cols w db ch node =
    ⟨(q.run w db ch node).rows, (q.run w db ch node).ok, (q.run w db ch node).errs⟩ := by
  have : ((q.run w db ch node).rows.any fun r => (r.give cols).isNone) = false := by
    simp [Row.give_asIs h]
  have h2 : (q.run w db ch node).rows.filterMap (·.give cols) = (q.run w db ch node).rows :=
    (by rw [show (fun r : Row => r.give cols) = some from funext (Row.give_asIs h), List.filterMap_some])
  unfold Rel.answer
  simp only [this, h2, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem Rel.answer_congr {db' : Database} {ch' : Choice} {q' : Rel} (h : q.run w db ch node = q'.run w db' ch' node) :
    q.answer cols w db ch node = q'.answer cols w db' ch' node := by unfold Rel.answer; rw [h]

/-- **A NULL element in a result is a possible error**: it is never delivered.

**結果の行に、NULL の要素を持つ配列があれば、その文は失敗しうる。** -/
theorem Rel.answer_null {r : Row} (hok : (q.run w db ch node).ok = true) (hr : r ∈ (q.run w db ch node).rows)
    (hn : r.give cols = none) : Err.nullElement ∈ (q.answer cols w db ch node).errs ∧
      (q.answer cols w db ch node).ok = false := by
  have : ((q.run w db ch node).rows.any fun r => (r.give cols).isNone) = true :=
    List.any_eq_true.2 ⟨r, hr, by simp [hn]⟩
  simp [Rel.answer, hok, this]

theorem Rel.answer_sized {S : List SizeKind} (h : Sized S (q.run w db ch node).errs) : Sized S (q.answer cols w db ch node).errs := by
  refine h.append ?_
  split
  · exact .single nofun
  · exact .nil

end

namespace Closure

/-- 意味: ノードを順に実行した後の状態。 -/
structure State where
  db : Database
  ok : Bool
  errs : List Err

/-- **Running the nodes in order.** `st i` are the choices at the `i`-th node.

意味: ノードを順に実行する。ビューのノードでは何も評価しない。条件の付いたノードでは、条件が成り立つときだけ、問い合わせを計算する（`Delivery.pick`）。
テーブルのノードが失敗したら、そこで終わる。 -/
def runNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → State
  | _, [], _, db => ⟨db, true, []⟩
  | vs, (n, .view q _) :: rest, st, db => runNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    let d := (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n
    if d.ok then
      let r := runNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
      ⟨r.db, r.ok, d.errs ++ r.errs⟩
    else ⟨db, false, d.errs⟩

/-- 意味: 閉包のビューの定義の一覧。 -/
def views : Views → Closure → Views
  | vs, [] => vs
  | vs, (n, .view q _) :: rest => views ((n, vs.plan q) :: vs) rest
  | vs, (_, .result ..) :: rest => views vs rest

/-- 意味: 名前のノードの、結果の列の型。 -/
def colsOf (nodes : Closure) (target : String) : List SqlType := ((nodes.lookup target).map Node.cols).getD []

/-- 意味: 名前のノードの結果を、どう渡すか。 -/
def deliveryOf (nodes : Closure) (target : String) : Delivery := ((nodes.lookup target).map Node.delivery).getD ⟨[], true, none⟩

theorem deliveryOf_types {nodes : Closure} {target : String} : (nodes.deliveryOf target).types = nodes.colsOf target := by
  unfold deliveryOf colsOf
  cases nodes.lookup target with
  | none => rfl
  | some x => cases x <;> rfl

def hasTable (nodes : Closure) (target : String) : Bool := nodes.any fun x => decide (x.1 = target) && !x.2.isView

/-- A target without a meaning: it never succeeds. -/
def noRun : Run := ⟨[], false, [.unknownTable]⟩

/-- The errors of a run that left no table for the target: those it met. The table is called unknown only where it met
none, which happens for no target of the pipeline (`runNodes_target`).

意味: 対象のテーブルができなかった実行の、起こりうるエラー。実行の中で起こりえたエラーがあれば、それだけである。 -/
def noTable (errs : List Err) : List Err := if errs.isEmpty then [.unknownTable] else errs

theorem subset_noTable (errs : List Err) : errs ⊆ noTable errs := by
  cases errs <;> simp [noTable]

theorem noTable_ne (errs : List Err) : noTable errs ≠ [] := by
  cases errs <;> simp [noTable]

theorem size_mem_noTable {errs : List Err} {k : SizeKind} : Err.size k ∈ noTable errs ↔ Err.size k ∈ errs := by
  cases errs <;> simp [noTable]

/-- **A run of the pipeline, seen at the target.**

意味: パイプラインの 1 回の実行での、対象のテーブルの行と、起こりうるエラー。対象がビューなら（閉包がビューだけの
ときに限り）、参照した時点の入力でビューを評価した結果。 -/
def run (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : Run :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q =>
      let d := q.answer (nodes.deliveryOf target) (E.at target) db (st 0).choice target
      ⟨(st 0).stored.run d.rows, d.ok, d.errs⟩
    | none => noRun
  else if hasTable nodes target then
    let s := runNodes E [] nodes st db
    match s.db target with
    | some t => ⟨t, s.ok, s.errs⟩
    | none => ⟨[], false, noTable s.errs⟩
  else noRun

/-- **What the core knows about the outcomes of a run**: the results it computes, and whether a
failure is permitted. Every success listed here is a permitted one. **The converse holds only
where no failure is permitted**: beside a permitted failure an engine may come to a success that
is not listed (`NULL AND (FALSE AND <error>)` may be FALSE; the core lists NULL). So the list
is complete exactly where a verification can be established, and a violated statement is shown
by one listed success (`refuted`), never by the absence of one.

意味: 実行の結果のうち、中核が挙げるもの。挙げた成功は、どれも許される結果である。失敗が許されないときは、許される
結果のすべてである。**失敗が許されるときは、挙げていない成功もありうる。** -/
def Sem (E : RunWorld) (nodes : Closure) (target : String) (db : Database) : Outcome → Prop
  | .success t => ∃ st, (run E nodes target st db).ok = true ∧ (run E nodes target st db).rows = t
  | .failure => ∃ st, (run E nodes target st db).errs ≠ []

/-- **What an established verification says** about one world and one content of the inputs: a
run succeeds, no run fails, every permitted content of the target satisfies the statement
(`Sem` lists them all, since no run fails).

意味: 成功する実行があり、失敗する実行は無く、対象のテーブルに許されるどの内容も `post` を満たすこと。 -/
structure Holds (E : RunWorld) (nodes : Closure) (target : String) (db : Database) (post : Table → Prop) : Prop where
  succeeds : ∃ t, Sem E nodes target db (.success t)
  noFailure : ¬ Sem E nodes target db .failure
  post : ∀ t, Sem E nodes target db (.success t) → post t

section
variable {E : RunWorld} {nodes rest : Closure} {target n : String} {db : Database} {post : Table → Prop} {vs : Views}
  {q : Rel} {cols : Delivery}

theorem runNodes_good : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    (runNodes E vs nodes st db).errs = [] → (runNodes E vs nodes st db).ok = true
  | [], _, _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, _, h => runNodes_good rest _ _ _ h
  | (n, .result q cols) :: rest, vs, st, db, h => by
    unfold runNodes at h ⊢
    simp only at h ⊢
    split at h
    · rename_i hok
      rw [ite_eq_left hok]
      exact runNodes_good rest _ _ _ (List.append_eq_nil_iff.1 h).2
    · rename_i hok
      exact absurd (Rel.answer_good h) hok

/-- A run that succeeds leaves a table for every table node (and for every table there was). -/
theorem runNodes_target : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    (runNodes E vs nodes st db).ok = true → hasTable nodes target = true ∨ db target ≠ none →
      (runNodes E vs nodes st db).db target ≠ none
  | [], _, _, _, _, h => by simpa [hasTable, runNodes] using h
  | (_, .view ..) :: rest, _, _, _, hk, h => runNodes_target rest _ _ _ hk (by simpa [hasTable, Node.isView] using h)
  | (n, .result q cols) :: rest, vs, st, db, hk, h => by
    unfold runNodes at hk ⊢
    simp only at hk ⊢
    split at hk
    · rename_i hok
      rw [ite_eq_left hok]
      refine runNodes_target rest _ _ _ hk ?_
      by_cases e : target = n
      · exact .inr (by simp [Database.set, e])
      · rcases h with h | h
        · refine .inl ?_
          simpa [hasTable, Node.isView, Ne.symm e] using h
        · exact .inr (by simpa [Database.set, e] using h)
    · cases hk

theorem run_good (st : Nat → Step) (h : (run E nodes target st db).errs = []) : (run E nodes target st db).ok = true := by
  unfold run at h ⊢
  split
  · rename_i h1
    simp only [h1, ↓reduceIte] at h
    split
    · rename_i q hq
      simp only [hq] at h
      exact Rel.answer_good h
    · rename_i hq; simp [hq, noRun] at h
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split
    · rename_i h2
      simp only [h2, ↓reduceIte] at h
      dsimp only
      split
      · rename_i t ht
        simp only [ht] at h
        exact runNodes_good _ _ _ _ h
      · rename_i ht; simp only [ht] at h; exact absurd h (noTable_ne _)
    · rename_i h2; simp [h2, noRun] at h

/-- **How a requirement is proved, without a loss**: for all choices of the engine no error is
possible, and the content of the target satisfies the statement.

**検証の成立は、エンジンのどの選択に対しても、起こりうるエラーが無く、対象の行が要求を満たすことと同じである。** -/
theorem holds_iff : Holds E nodes target db post ↔
    ∀ st, (run E nodes target st db).errs = [] ∧ post (run E nodes target st db).rows := by
  constructor
  · intro h st
    have he : (run E nodes target st db).errs = [] := Classical.byContradiction fun he => h.noFailure ⟨st, he⟩
    exact ⟨he, h.post _ ⟨st, run_good st he, rfl⟩⟩
  · intro h
    refine ⟨⟨_, fun _ => {}, run_good _ (h _).1, rfl⟩, ?_, ?_⟩
    · rintro ⟨st, hc⟩; exact hc (h st).1
    · rintro t ⟨st, -, rfl⟩; exact (h st).2

/-- A counterexample to a statement: the choices of one run. -/
theorem refuted (st : Nat → Step) (hok : (run E nodes target st db).ok = true)
    (hn : ¬ post (run E nodes target st db).rows) : ¬ Holds E nodes target db post :=
  fun h => hn (h.post _ ⟨st, hok, rfl⟩)

/-- A counterexample to normal execution: a run with a possible error. -/
theorem fails (st : Nat → Step) (he : (run E nodes target st db).errs ≠ []) : ¬ Holds E nodes target db post :=
  fun h => h.noFailure ⟨st, he⟩

/-! ## Node by node -/

/-- After running the nodes no error was possible, and the state satisfies `inv`. -/
def Good (E : RunWorld) (vs : Views) (nodes : Closure) (db : Database) (inv : Database → Prop) : Prop :=
  ∀ st, (runNodes E vs nodes st db).errs = [] ∧ inv (runNodes E vs nodes st db).db

open Classical in
/-- Every order of a list is the order of some shuffle. -/
theorem exists_shuffle {α : Type} {l t : List α} (h : l.Perm t) : ∃ sh : Shuffle α, sh.run l = t :=
  ⟨{ run := fun x => if x = l then t else x, perm := fun x => by split <;> simp_all [List.Perm.symm] }, ite_eq_left rfl⟩

theorem good_nil {inv : Database → Prop} : Good E vs [] db inv ↔ inv db :=
  ⟨fun h => (h fun _ => {}).2, fun h _ => ⟨rfl, h⟩⟩

theorem good_view {cols : List SqlType} {inv : Database → Prop} :
    Good E vs ((n, .view q cols) :: rest) db inv ↔ Good E ((n, vs.plan q) :: vs) rest db inv :=
  ⟨fun h st => h fun i => st (i - 1), fun h st => h fun i => st (i + 1)⟩

/-- **One table at a time.** The rows of the node, in any order, are the table the rest of the
nodes reads.

意味: テーブルのノードを 1 つ進める。そのノードにエラーが起こりえず、保存されるどの行の順序に対しても、残りの
ノードがよいこと。 -/
theorem good_table {inv : Database → Prop} : Good E vs ((n, .result q cols) :: rest) db inv ↔
    ∀ ch, ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch n).errs = [] ∧
      ∀ t, ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch n).rows.Perm t → Good E vs rest (db.set n t) inv := by
  constructor
  · intro h ch
    have key : ∀ st : Nat → Step, (st 0).choice = ch → ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch n).errs = [] := by
      intro st hs
      have := (h st).1
      unfold runNodes at this
      rw [hs] at this
      simp only at this
      split at this
      · exact (List.append_eq_nil_iff.1 this).1
      · exact this
    have he := key (fun _ => { choice := ch }) rfl
    have hok : ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch n).ok = true := Rel.answer_good he
    refine ⟨he, fun t ht st => ?_⟩
    obtain ⟨sh, hsh⟩ := exists_shuffle ht
    have := h fun i => match i with
      | 0 => ⟨ch, sh⟩
      | i + 1 => st i
    unfold runNodes at this
    simp only [hok, ↓reduceIte, hsh, List.append_eq_nil_iff] at this
    exact ⟨this.1.2, this.2⟩
  · intro h st
    obtain ⟨he, hr⟩ := h (st 0).choice
    have hok : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).ok = true := Rel.answer_good he
    have := hr _ ((st 0).stored.perm _).symm fun i => st (i + 1)
    unfold runNodes
    simp only [hok, ↓reduceIte, he, List.nil_append]
    exact this

/-- The same for a table without an array. -/
theorem good_plain {inv : Database → Prop} (hc : cols.types.all SqlType.storedAsIs = true) :
    Good E vs ((n, .result q cols) :: rest) db inv ↔ ∀ ch, ((cols.pick db (vs.plan q)).run (E.at n) db ch n).errs = [] ∧
      ∀ t, ((cols.pick db (vs.plan q)).run (E.at n) db ch n).rows.Perm t → Good E vs rest (db.set n t) inv := by
  simp only [good_table, Rel.answer_asIs hc]

/-- The target is a table. -/
theorem holds_table (hv : nodes.all (·.2.isView) = false) (ht : hasTable nodes target = true) :
    Holds E nodes target db post ↔ Good E [] nodes db fun db' => ∃ t, db' target = some t ∧ post t := by
  rw [holds_iff]
  refine forall_congr' fun st => ?_
  unfold run
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht]
  cases (runNodes E [] nodes st db).db target with
  | none => simp [noTable_ne]
  | some t => simp

/-- The target is a view over views. -/
theorem holds_view {plan : Rel} (hv : nodes.all (·.2.isView) = true) (ht : (views [] nodes).lookup target = some plan) :
    Holds E nodes target db post ↔ ∀ ch, (plan.answer (nodes.deliveryOf target) (E.at target) db ch target).errs = [] ∧
      ∀ t, (plan.answer (nodes.deliveryOf target) (E.at target) db ch target).rows.Perm t → post t := by
  rw [holds_iff]
  unfold run
  simp only [hv, ↓reduceIte, ht]
  constructor
  · intro h ch
    refine ⟨(h fun _ => { choice := ch }).1, fun t hp => ?_⟩
    obtain ⟨sh, hsh⟩ := exists_shuffle hp
    have := (h fun _ => ⟨ch, sh⟩).2
    simp only [hsh] at this; exact this
  · exact fun h st => ⟨(h _).1, (h _).2 _ ((st 0).stored.perm _).symm⟩

/-- The same for a view without an array. -/
theorem holds_view_plain {plan : Rel} (hc : (nodes.colsOf target).all SqlType.storedAsIs = true)
    (hv : nodes.all (·.2.isView) = true) (ht : (views [] nodes).lookup target = some plan) :
    Holds E nodes target db post ↔ ∀ ch, (plan.run (E.at target) db ch target).errs = [] ∧
      ∀ t, (plan.run (E.at target) db ch target).rows.Perm t → post t := by
  simp only [holds_view hv ht, Rel.answer_asIs (cols := nodes.deliveryOf target) (deliveryOf_types ▸ hc)]

/-- A pipeline of one table. -/
theorem holds_single {ts : List SqlType} {b : Bool} : Holds E [(n, .result q ⟨ts, b, none⟩)] n db post ↔
    ∀ ch, ((Views.plan [] q).answer ⟨ts, b, none⟩ (E.at n) db ch n).errs = [] ∧
    ∀ t, ((Views.plan [] q).answer ⟨ts, b, none⟩ (E.at n) db ch n).rows.Perm t → post t := by
  rw [holds_table (by simp [Node.isView]) (by simp [hasTable, Node.isView]), good_table]
  simp only [Delivery.pick_none]
  refine forall_congr' fun ch => and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [good_nil]; simp [Database.set]

/-! ## The premises about the environment -/

/-- **The generated premises**: the kinds of sizes that the pipeline measures.

意味: 閉包について Flowtract が生成する、環境についての前提の種類。その種類の大きさを測る処理があるときだけ入る。 -/
def sizes (nodes : Closure) (target : String) : List SizeKind :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => SizeKind.among (q.push []).sizes
    | none => []
  else SizeKind.among (go [] nodes)
where go : Views → Closure → List SizeKind
  | _, [] => []
  | vs, (n, .view q _) :: rest => go ((n, vs.plan q) :: vs) rest
  | vs, (_, .result q _) :: rest => ((vs.plan q).push []).sizes ++ go vs rest

/-- **The premise of one kind, about one run**: no size of this kind exceeds INT64 in it.

意味: 環境についての前提。その実行の中で、その種類の大きさ（行数、行番号、長さ）が INT64 に収まること。 -/
def SizeFits (E : RunWorld) (nodes : Closure) (target : String) (db : Database) (st : Nat → Step) (k : SizeKind) : Prop :=
  Err.size k ∉ (run E nodes target st db).errs

/-- 意味: `runNodes` の途中のどのノードでも、大きさが INT64 を超えないことを、大きさを測る演算だけを計算して確かめる（`Rel.fitsAt`）。 -/
def fitNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → Bool
  | _, [], _, _ => true
  | vs, (n, .view q _) :: rest, st, db => fitNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    ((cols.pick db (vs.plan q)).push []).fitsAt (E.at n) db (st 0).choice (.top n) [] &&
      let d := (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n
      if d.ok then fitNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows)) else true

/-- 意味: 1 回の実行で、大きさが INT64 を超えないことの、速い判定。`false` は、超えることを意味しない。 -/
def fits (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : Bool :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => (q.push []).fitsAt (E.at target) db (st 0).choice (.top target) []
    | none => true
  else fitNodes E [] nodes st db

theorem fitNodes_sized : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), fitNodes E vs nodes st db = true →
    Sized [] (runNodes E vs nodes st db).errs
  | [], _, _, _, _ => .nil
  | (_, .view ..) :: rest, _, _, _, h => fitNodes_sized rest _ _ _ h
  | (n, .result q cols) :: rest, vs, st, db, h => by
    simp only [fitNodes, Bool.and_eq_true] at h
    have h1 : Sized [] ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs := Rel.answer_sized (Rel.fitsAt_sized _ _ _ _ _ _ h.1)
    unfold runNodes
    simp only
    split
    · rename_i hok
      exact h1.append (fitNodes_sized rest _ _ _ (by simpa only [hok, ↓reduceIte] using h.2))
    · exact h1

theorem Sized.noTable {S : List SizeKind} {errs : List Err} (h : Sized S errs) : Sized S (Closure.noTable errs) := by
  unfold Closure.noTable
  split
  · exact .single nofun
  · exact h

theorem fits_sized {st : Nat → Step} (h : fits E nodes target st db = true) : Sized [] (run E nodes target st db).errs := by
  unfold fits at h
  unfold run
  split
  · rename_i hv
    simp only [hv, ↓reduceIte] at h
    split
    · rename_i q hq
      simp only [hq] at h
      exact Rel.answer_sized (Rel.fitsAt_sized _ _ _ _ _ _ h)
    · exact .single nofun
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    split
    · simp only
      split
      · exact fitNodes_sized nodes [] st db h
      · exact Sized.noTable (fitNodes_sized nodes [] st db h)
    · exact .single nofun

/-- Decided by what is measured alone where that suffices (`fits`), otherwise by all errors of the run: these grow with every join, and computing them in the Lean
kernel took gigabytes for a MERGE. -/
instance {st : Nat → Step} {k : SizeKind} : Decidable (SizeFits E nodes target db st k) :=
  if h : fits E nodes target st db = true then .isTrue fun hk => nomatch fits_sized h k hk
  else inferInstanceAs (Decidable (Err.size k ∉ (run E nodes target st db).errs))

theorem runNodes_sized : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    Sized (sizes.go vs nodes) (runNodes E vs nodes st db).errs
  | [], _, _, _ => .nil
  | (_, .view ..) :: rest, _, _, _ => runNodes_sized rest _ _ _
  | (n, .result q cols) :: rest, vs, st, db => by
    have h1 : Sized (((vs.plan q).push []).sizes ++ sizes.go vs rest) ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs :=
      Delivery.picked (P := fun p => Sized _ (p.answer cols (E.at n) db (st 0).choice n).errs)
        ((Rel.answer_sized (cols := cols) (((vs.plan q).push []).size_errs (E.at n) db (st 0).choice (.top n) [])).mono fun k hk =>
          List.mem_append_left (sizes.go vs rest) hk)
        fun g _ => (Rel.answer_sized (cols := cols) (((g.idle cols.types).push []).size_errs (E.at n) db (st 0).choice (.top n) [])).mono fun k hk => by
          rw [Gate.idle_sizes] at hk; cases hk
    unfold runNodes sizes.go
    simp only
    split
    · exact h1.append ((runNodes_sized rest _ _ _).mono fun k hk => List.mem_append_right _ hk)
    · exact h1

theorem run_sized (st : Nat → Step) : Sized (sizes nodes target) (run E nodes target st db).errs := by
  unfold run sizes
  split
  · split
    · rename_i q _
      exact (Rel.answer_sized ((q.push []).size_errs (E.at target) db _ _ [])).mono fun k hk => by simpa using hk
    · exact .single nofun
  · split
    · simp only
      split
      · exact (runNodes_sized nodes [] st db).mono fun k hk => by simpa using hk
      · exact Sized.noTable (((runNodes_sized nodes [] st db)).mono fun k hk => by simpa using hk)
    · exact .single nofun

/-- 題名: 生成した前提は、大きさのエラーがまったく起こらないことと同じである

**The generated premises are what is needed, and no more**: with the premises of the kinds
in `sizes` no size at all is exceeded; a premise of another kind would say nothing.

**生成する前提は、必要なものだけである。** 挙げた種類の前提があれば、大きさのエラーはまったく起こらない。挙げて
いない種類の前提は、いつも成り立つので、要らない。 -/
theorem sizes_enough {st : Nat → Step} : (∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) ↔
    NoSize (run E nodes target st db).errs :=
  ⟨fun h k hk => h k (run_sized st k hk) hk, fun h k _ hk => h k hk⟩

/-- 題名: 生成の対象に挙がらない種類の大きさは、いつも INT64 に収まる -/
theorem sizeFits_of_not_mem {st : Nat → Step} {k : SizeKind} (h : k ∉ sizes nodes target) : SizeFits E nodes target db st k :=
  fun hk => h (run_sized st k hk)

end

/-! ## Goals -/

/-- The columns of an input table that are declared REQUIRED have no NULL. -/
def Required (required : String → List Nat) (db : Database) : Prop :=
  ∀ n t, db n = some t → ∀ i ∈ required n, ∀ r ∈ t, r[i]? ≠ some none

/-- **The goal of a requirement**: in every world that conforms to the declared contracts, for
every content of the input tables with the declared schemas, under the stated premises, every
run — whatever the engine chooses — in which the generated premises about the environment hold
has no possible error, and its target satisfies the statement (`Goal.holds`).

The premises about the environment speak about the run in question and not about all runs: they
exclude no more than that run, and a counterexample is one run that a computation checks.

意味: 1 つの要求の証明の対象。前提は 4 つの出どころに分かれる。契約（`Conforms`）、入力のスキーマ（`Fits` と
`Required`）、作成者（`assume`）、環境（`SizeFits`）。

変数:
* `D` — 宣言されたスキーマと契約。例: 表 `customers` の列の型と、`ML.PREDICT` の契約
* `required` — 表ごとの、REQUIRED と宣言された列の位置。例: `customers` の 0 番目
* `nodes` — パイプラインの閉包。例: `scores` を作る 1 つのノード
* `target` — 対象の名前。例: `scores`
* `assume` — 作成者が書いた前提。例: 顧客 ID は重複しない
* `post` — 要求。例: どの顧客も 1 回ずつ現れる -/
def Goal (D : Decls) (required : String → List Nat) (nodes : Closure) (target : String)
    (assume : RunWorld → Database → Prop) (post : RunWorld → Database → Table → Prop) : Prop :=
  ∀ (E : RunWorld) (db : Database), E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
    ∀ st, (∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) →
      (run E nodes target st db).errs = [] ∧ post E db (run E nodes target st db).rows

section
variable {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
  {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}

/-- **What a proved goal says about the permitted outcomes**: a successful run exists, no
failure is permitted, and every permitted result satisfies the statement.

**証明された要求について言えること。成功する実行があり、失敗する実行は許されず、許されるどの結果も要求を満たす。** -/
theorem Goal.holds (h : Goal D required nodes target assume post) {E : RunWorld} {db : Database} (hE : E.Conforms D.contracts)
    (hf : D.Fits db) (hr : Required required db) (ha : assume E db)
    (hs : ∀ st, ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k) : Holds E nodes target db (post E db) :=
  holds_iff.2 fun st => h E db hE hf hr ha st (hs st)

/-- **A counterexample refutes a goal**: one world that conforms, one content of the tables that
meets the premises, one run in which the sizes fit and an error is possible, or which **succeeds**
and violates the statement. All but the first is a finite computation. The rows of a run that
does not succeed are no result, so they show nothing about the statement.

**反例は 1 回の実行である。前提を満たす入力と、契約に従う世界と、エンジンの選択を挙げ、エラーが起こりうるか、成功した
結果が要求を満たさないことを、計算で確かめる。** 成功しなかった実行の行は結果ではないので、要求の反例にならない。 -/
theorem Goal.refuted (E : RunWorld) (db : Database) (st : Nat → Step) (hE : E.Conforms D.contracts)
    (hf : D.Fits db) (hr : Required required db) (ha : assume E db) (hs : ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k)
    (bad : (run E nodes target st db).errs ≠ [] ∨
      (run E nodes target st db).ok = true ∧ ¬ post E db (run E nodes target st db).rows) :
    ¬ Goal D required nodes target assume post := fun h =>
  let g := h E db hE hf hr ha st hs
  bad.elim (fun b => b g.1) fun b => b.2 g.2

end

/-- **A weaker contract only makes a goal harder.** Proved under contracts that promise less, a
requirement holds under contracts that promise more.

**弱い契約のもとで証明できた要求は、強い契約のもとでも成り立つ。** -/
theorem Goal.strengthen {D D' : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : Goal D' required nodes target assume post) (ht : D'.tables = D.tables)
    (hw : ∀ c' ∈ D'.contracts, ∃ c ∈ D.contracts, c'.Weaker c) : Goal D required nodes target assume post :=
  fun E db hE hf => h E db (fun n => (hE n).weaken hw) (by unfold Decls.Fits at *; rw [ht]; exact hf)

end Closure

end Flowtract.GoogleSql.Core
