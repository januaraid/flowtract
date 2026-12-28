import Flowtract.Translate.Lines
import Flowtract.Translate.BranchesRun
import Flowtract.Translate.Rollback
import Flowtract.Translate.Fullness
import Flowtract.Translate.NamesColumns

/-!
# Flowtract.Translate.StepBranches — the branches of the scripts of a delivered translation

`step_branches_run`: for every node of a delivered translation, in every case of a run, the nodes that the goal is made of permit what the scripts of the node do along their branches.
What `turned_lines` asks about the tables before a script is shown here from the checks of `step` and from what every goal assumes of the tables before the run.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree (Part Scope State Tables Item Helpers)

/-- **Where rows can be gone between the statements of a script**: the tables, and the places of the statements in the list that is verified. Which rows, `Lapsing` says.

意味: `L` が、行が期限で消えうるテーブルで、`ks` が、読んだ文 `cmds` のそれぞれの、検証の対象にした並び `all` の中の番号であること。
* `rises`、`inside`、`each` — 番号は、`cmds` の文ごとに 1 つあり、順に増える
* どの番号が、どの文のものかは、この述語だけでは決まらない。読んだ文の番号が `ks` の中にあり、順に増え、その番号の意味で `KeepsLines` が成り立つことは、`step_lines_run` が述べる
* `tables` — `known` なら、`cmds` の書くテーブルで、ノードの設定、文、宣言のどれかが期限を与えるもの（`Lapses`）は、どれも `L` に入る。`known` は、スクリプトがテーブルの写しで働かないと分かっていること
* `reads` — `known` なら、期限つきで宣言された依存先 `deps` のどれもが、読むたびに行が欠けていてよいもの `Out` に入る
* `sole`、`own` — 最初の文の前に在り、その行が消えうる、スクリプト自身のテーブル `Own` は、対象のテーブルだけである。`known` なら、`L` に入り、最初の文の前に在ると分かっている対象のテーブルは、`Own` に入る -/
structure LossPlaces (ages : List Schema.Table) (raw : RawNode) (fades : List String) (update : Bool) (cmds all : List GoogleSql.Tree.Command) (known : Prop) (deps : List Schema.Table) (before : Scope) (start : GoogleSql.Tree.Names)
    (L Own : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (ks : List Nat) : Prop where
  rises : ks.Pairwise (· < ·)
  inside : ∀ k ∈ ks, k < all.length
  each : ks.length = cmds.length
  tables : known → ∀ m, Lapses ages raw fades update cmds m → L m
  reads : known → ∀ f ∈ expiring deps, Out f
  sole : ∀ m, Own m → m = before.target
  own : known → ∀ m, Lapses ages raw fades update cmds m → start.has.lookup m = some true → Own m

/-- **The rows that can be gone before a statement**: any row that is old enough at the moment when the list that is verified lets it go, behind the statement before.

意味: 文の意味ごとの、その文の始まる前に消えていてよい行 `G` と、最後の文の後に消えていてよい行 `last` が、期限によるものであること。`G` は、変数の値を持つテーブルの行を含まない。番号 `ks` の指す、読んだ文 `cmds` のそれぞれの後、次の文までに
消えていてよい行（`GoogleSql.Tree.gapsOf`）は、`L` のテーブルのもので、`G` は、文ではなく文の意味で引くので、同じ意味を持つ 2 つの文には、同じ行の集まりが付く。2 つの文の間に、`all` が、そのテーブルの消えうる行を消す所があれば、
その時点の世界 `W` で、期限を過ぎていると言える（`GoogleSql.Tree.MayGo`、`GoogleSql.Tree.Fading.May`）。`names` は、`all` の文のそれぞれの名前、`M` は、その名前のノードの意味。 -/
def Lapsing (L : String → Prop) (ks : List Nat) (names : List String) (all cmds : List GoogleSql.Tree.Command) (W : String → GoogleSql.Core.World) (M : String → Meaning) (G : Meaning → GoogleSql.Tree.Perish)
    (last : GoogleSql.Tree.Perish) : Prop :=
  (∀ N m r, G N m r → GoogleSql.Tree.ofVariable m = false) ∧ GoogleSql.Tree.MayGo L W names all ks (GoogleSql.Tree.gapsOf G last (((GoogleSql.Tree.picksOf names ks).map M).zip cmds)) ∧
    GoogleSql.Tree.MayOpen W names all ks (GoogleSql.Tree.goneBefore G last (((GoogleSql.Tree.picksOf names ks).map M).zip cmds))

/-- Without a row that is gone nothing is asked. -/
theorem Lapsing.none {L : String → Prop} {ks : List Nat} {names : List String} {all cmds : List GoogleSql.Tree.Command} {W : String → GoogleSql.Core.World} {M : String → Meaning} :
    Lapsing L ks names all cmds W M GoogleSql.Tree.noLoss fun _ _ => False :=
  ⟨fun _ _ _ h => h.elim, fun _ _ hi _ _ hr => (GoogleSql.Tree.gapsOf_none (List.mem_of_getElem? hi) hr).elim, fun _ _ hr => (GoogleSql.Tree.goneBefore_none hr).elim⟩

/-- **The nodes made of a script permit what the script does along its branches.** What a statement finds outside belongs to its moment.

意味: ノード `n` の文のノードの並び `ns` が、ジョブの文字列 `texts` の書いたスクリプトが分岐に沿ってすることを許すこと。`T i` は、時点 `i` の、パイプラインの外のテーブルの内容、`its` は、前のノードが残した内容、`start` は、
スクリプトの前に分かっていること、`outs` は、残すテーブルの、スクリプトでの名前と、後のノードが読む名前の組、`M` は、文が使う関数の意味、`ρ` は、文のノードごとの、テーブルを見つける時点の番号。
`S` は、文の意味ごとの、スクリプトの外に見つける内容、`st0` は、最初の文の前の、スクリプトの持つテーブルの状態である（`Elapsed`、`Opened`）。どの文も、その時点の内容を見つけるので、読むだけのテーブルの内容は、文と文の間に変わってよい。`G` は、文と条件の意味ごとの、その文や条件の始まる前に、スクリプトの持つテーブルから消えていてよい行、`last` は、最後の文の後に消えていてよい行。

* ジョブの文字列は、読んだ文 `js` に分けてあり、分岐のあるスクリプト `ps` は、その文字列から来る（`FromTexts`）。`rs` は、`ps` の文と条件を、読んだものに置き換えたものである（`JobsRead`）。
* 分岐に沿って成功して終わりうるなら、`ns` も成功して終わりえて、残すテーブルの行は同じである。
* 分岐に沿って失敗することは無い。 -/
def KeepsBranches (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names) (outs : List (String × String)) (S : Meaning → Tables) (st0 : State) (T : Nat → Tables) (M : String → Meaning) (ρ : String → Nat)
    (G : Meaning → GoogleSql.Tree.Perish) (last : GoogleSql.Tree.Perish) (its : List (String × Item)) (ns : List GoogleSql.Tree.Node) : Prop :=
  ∀ M0 : Meaning, ∃ js ps rs, ∃ ms : List Meaning, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ ms.length = (GoogleSql.Tree.stmtsOf js).length ∧ (∀ N ∈ ms, ∃ n, N = (M n).on (ρ n)) ∧
    GoogleSql.Tree.JobsRead M0 ms ps js rs ∧
    (∀ st new, AlongBranches (start.has.lookup ·) S G last st0 rs (.on st) → GoogleSql.Tree.Left st outs new →
      ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => T (ρ n)) M its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs st its') ∧
    ∀ st, ¬ AlongBranches (start.has.lookup ·) S G last st0 rs (.fail st)

/-- **As `KeepsBranches`, with the node of every statement.**

意味: `KeepsBranches` と同じことが、読んだ文の `k` 番目（先頭が 0）に、`names` の `is[k]` 番目のノードの意味を付けて成り立つこと。 -/
def KeepsLines (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names) (outs : List (String × String)) (S : Meaning → Tables) (st0 : State) (T : Nat → Tables) (M : String → Meaning) (ρ : String → Nat)
    (G : Meaning → GoogleSql.Tree.Perish) (last : GoogleSql.Tree.Perish) (its : List (String × Item)) (ns : List GoogleSql.Tree.Node) : Prop :=
  ∀ M0 : Meaning, ∃ js ps rs, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ is.length = (GoogleSql.Tree.stmtsOf js).length ∧
    GoogleSql.Tree.JobsRead M0 (is.map fun i => (M (names.getD i "")).on (ρ (names.getD i ""))) ps js rs ∧
    (∀ st new, AlongBranches (start.has.lookup ·) S G last st0 rs (.on st) → GoogleSql.Tree.Left st outs new →
      ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => T (ρ n)) M its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs st its') ∧
    ∀ st, ¬ AlongBranches (start.has.lookup ·) S G last st0 rs (.fail st)

theorem KeepsLines.branches {is : List Nat} {names : List String} {t : Desk} {before : Scope} {texts : List String} {start : GoogleSql.Tree.Names} {outs : List (String × String)} {S : Meaning → Tables} {st0 : State} {T : Nat → Tables}
    {M : String → Meaning} {ρ : String → Nat} {its : List (String × Item)} {ns : List GoogleSql.Tree.Node} {G : Meaning → GoogleSql.Tree.Perish} {last : GoogleSql.Tree.Perish} (h : KeepsLines is names t before texts start outs S st0 T M ρ G last its ns) :
    KeepsBranches t before texts start outs S st0 T M ρ G last its ns :=
  fun M0 => by
    obtain ⟨js, ps, rs, h1, h2, h3, h4⟩ := h M0
    exact ⟨js, ps, rs, _, h1, h2, by simpa using h3, fun N hN => (by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN; exact ⟨_, rfl⟩), h4⟩

theorem stored_laid {U : Type} {F : FullTables U} {t : Schema.Table} (hF : F.Fits [t]) (hc : ∀ c ∈ t.columns, (columnType? c).isSome = true) :
    Laid F.stored t.table (modelColumns t).length := by
  obtain ⟨rows, h1, h2⟩ := hF t List.mem_cons_self
  refine ⟨rows.map FullRow.kept, fun r => ?_, fun r hr => ?_⟩
  · have e : (rows.map FullRow.kept).map GoogleSql.Tree.store = rows.map FullRow.stored := by
      rw [List.map_map]
      exact List.map_congr_left fun r hr => (stored_kept (h2 r hr) hc).symm
    rw [e]
    constructor
    · rintro ⟨l, h3, rfl⟩
      have h3 : (F t.table).map (·.map FullRow.stored) = some l := h3
      rw [h1] at h3
      cases h3; rfl
    · rintro rfl
      exact ⟨_, show (F t.table).map (·.map FullRow.stored) = _ by rw [h1]; rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact kept_length (h2 x hx)

theorem sql_length : ∀ l : List (Schema.Column × GoogleSql.Core.SqlType),
    ((l.map fun c => (c.1.name, GoogleSql.Tree.plainTy c.2)).filterMap (·.2.sql?)).length = l.length
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, List.filterMap_cons, GoogleSql.Tree.plainTy_sql, List.length_cons, List.length_cons, sql_length l]

/-- The tables that the statements of a node may write have the rows of their declaration. -/
theorem beside_laid {U : Type} {F : FullTables U} {raw : RawNode} {tables : List Schema.Table} (hF : F.Fits (tables.filter (raw.beside.contains ·.table))) {x : GoogleSql.Tree.ScopeTable}
    (hx : x ∈ besideTables raw tables) : Laid F.stored x.name (x.cols.filterMap (·.2.sql?)).length := by
  obtain ⟨u, hu, h⟩ := List.mem_filterMap.1 hx
  unfold writable? at h
  split at h
  · rename_i hall
    cases h
    rw [sql_length]
    refine stored_laid (fun t ht => (by cases List.mem_singleton.1 ht; exact hF u hu)) fun c hc => ?_
    have := List.all_eq_true.1 hall c hc
    simp only [Bool.and_eq_true] at this
    cases e : columnType? c with
    | none => rw [e] at this; cases this.2
    | some => rfl
  · cases h

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem step_laid (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) {n : CoreNode} (hn : n ∈ d.nodes)
    (hu : n.source.isUpdate = true) {p : String → GoogleSql.Core.Branch} (hp : (p n.name).present = true) {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) :
    Laid F.stored n.name (n.columns.map (·.2)).length := by
  obtain ⟨t, ht, e, -, h2, h3⟩ := step_state h hc hn hu hp
  have := stored_laid (F := F) (t := t) (fun t' ht' => (by cases List.mem_singleton.1 ht'; exact hF _ ht)) h3
  rw [← h2, ← e]
  simpa [layout, modelColumns] using this

/-- **Wherever the external processing keeps to its contracts, its answers can be taken as rows with the declared columns**, without a change to an answer to arguments of the declared types. -/
theorem Delivered.Sound.regular {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch) {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld}
    (hE : E.Conforms (d.declsAt all p).contracts) : ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧ ∀ n, GoogleSql.Tree.Regular (d.caseDecls cs p) (E'.at n) := by
  have hn := d.contractsOf_nodup h.distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht, fun n => ⟨h.known p, ?_⟩⟩
  intro c hk s a t he r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  obtain ⟨c, h4, -, h5, h6⟩ := d.goal_contract ha hy
  have := GoogleSql.Tree.fitted_widths (w := E.at n) c h4 s a t (by rw [h5]; exact he) r hr
  rw [this, h6]; rfl

/-- **What the statements of one node may find outside**, moment by moment.

意味: 時点の番号ごとの、パイプラインの外のテーブルの内容 `T` が、ノード `raw` の文の見つけうるものであること。`H` は、パイプラインの文ごとの、見つける内容である。

* `fits`、`kept`、`beside` — どの時点の内容も、宣言のとおりである
* `vars` — スクリプトの変数を指す名前のテーブルは無い
* `alone` — ノードの前後の文が書くほかのテーブル（記録のためのテーブルなど）の内容は、そのノードの文の間、ほかの者に変えられない。`d.steady` のテーブルについては、`same` に含まれ、答えの前提に載る
* `same` — 文ごとに違いうる入力（`varies`）のほかのテーブルの内容は、どの時点にも、どの文にも同じである -/
structure Delivered.Moments (d : Delivered) (con : List GoogleSql.Core.Contract) (p : String → GoogleSql.Core.Branch) (raw : RawNode) (tables : List Schema.Table) {U : Type} (H : String → FullTables U) (T : Nat → FullTables U) :
    Prop where
  fits : ∀ i, (T i).Fits (d.inputs ++ d.present p)
  kept : ∀ i, (d.declsAt con p).Fits (T i).kept
  beside : ∀ i, (T i).Fits (tables.filter (raw.beside.contains ·.table))
  vars : ∀ i m, isScriptVar m = true → T i m = none
  alone : ∀ i j, ∀ m ∈ besideOf raw tables, T i m = T j m
  same : ∀ i k m, varies d.steady (d.inputs.map (·.table)) m = false → T i m = H k m

/-- 意味: ノードの並び `ns` のどのノードも、パイプラインの文として見つける内容 `H` として、番号 `ρ` の時点の内容を見つけ、1 つの SQL の文から作ったノードは、同じ内容を見つけること。 -/
def Finding {U : Type} (H : String → FullTables U) (T : Nat → FullTables U) (ρ : String → Nat) (ns : List GoogleSql.Tree.Node) : Prop :=
  (∀ y ∈ ns, H y.name = T (ρ y.name)) ∧ ∀ x ∈ ns, ∀ y ∈ ns, GoogleSql.Tree.statementOf x.name = GoogleSql.Tree.statementOf y.name → T (ρ x.name) = T (ρ y.name)

/-- The names of the nodes tell the statements of a script apart: this is checked where the nodes are made. -/
theorem _root_.Flowtract.GoogleSql.Tree.Turned.together {T : Tables} {names : List String} {ns : List GoogleSql.Tree.Node} {start : GoogleSql.Tree.Names} {outs : List (String × String)}
    {cs : List GoogleSql.Tree.Command} {ms : List String} (h : GoogleSql.Tree.Turned T names ns (.script start outs cs ms)) : GoogleSql.Tree.Script.together cs ms = true := by
  cases h with
  | script h1 _ => exact GoogleSql.Tree.nodes_together h1
  | tables h1 _ _ => exact GoogleSql.Tree.tables_together h1

/-- The name of a variable of a script is no name of the closure and none of its inputs: `step` has checked it. -/
theorem variable_apart {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) {n : String}
    (hn : GoogleSql.Tree.ofVariable n = true) : n ∉ d.trees.names ∧ n ∉ d.inputs.map (·.table) := by
  have := List.all_eq_true.1 (step_checked h).named n
  simpa only [hn, Bool.not_true, Bool.false_eq_true, imp_false, List.mem_append, not_or] using this

/-- **The tables that the script starts from are those the node may write**: what is seen before the first statement is read under the name of the node's own table before the run, or of a table beside it. -/
theorem settles_from {raw : RawNode} {tables : List Schema.Table} {its : List (String × Item)} {before : Scope} {start : GoogleSql.Tree.Names} {own : Bool} {name : String} {ts : List GoogleSql.Core.SqlType}
    (h : ∀ T, Around.Held T its raw tables → (own = true → GoogleSql.Tree.Fits ts (T name) ∧ Laid T name ts.length) → Starts T its before start)
    {T : Tables} (hT : Around.Held T its raw tables) (ho : own = true → GoogleSql.Tree.Fits ts (T name) ∧ Laid T name ts.length) {m : String} {x : GoogleSql.Tree.ScopeTable} (hm : before.table? m = some x) :
    start.now m ∈ besideOf raw tables ∨ (own = true ∧ start.now m = name) := by
  by_cases h1 : start.now m ∈ besideOf raw tables
  · exact .inl h1
  by_cases h2 : own = true ∧ start.now m = name
  · exact .inr h2
  -- the same tables without that one are as good a start, and there the table is not found
  let T' : Tables := fun n r => n ≠ start.now m ∧ T n r
  have same : ∀ {n}, n ≠ start.now m → T' n = T n := fun hn => funext fun r => propext ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
  have := h T' ⟨fun y hy => ?_, fun n hn => ⟨(hT.vars n hn).1, fun r hr => (hT.vars n hn).2 r hr.2⟩⟩ fun hown => ?_
  · obtain ⟨-, -, -, K, a, -⟩ := this.there m x hm
    exact absurd rfl ((a _).2 rfl).1
  · have hn : y.name ≠ start.now m := fun e => h1 (e ▸ List.mem_map_of_mem hy)
    exact ⟨(hT.beside y hy).1, by unfold Laid; rw [same hn]; exact (hT.beside y hy).2⟩
  · have hn : name ≠ start.now m := fun e => h2 ⟨hown, e.symm⟩
    unfold Laid; rw [same hn]; exact ho hown

/-- **The nodes of a delivered translation permit what the scripts do along their branches, with the node of every statement.** The nodes are known before the run: `is` is chosen for the translation, and every world, every input
and every meaning come after it. So a run of the script in which every statement has a time and a meaning of its own can be given to the nodes.

題名: 渡された変換のどのノードのスクリプトについても、読んだ文のそれぞれに、その意味を持つノードが、実行の前に決まっていて、その意味で、分岐に沿って許される終わり方は、検証の対象にした文の並びでも許される

ノードの番号は、文の順に後戻りしない。スクリプトの変数を指す名前のテーブルは、スクリプトの前には無い。ほかは、`step_branches_run` のとおりである。

検証の対象にした文の並び `all` は、読んだ文 `cmds` のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える文だけを含む（`GoogleSql.Tree.Extended`、`GoogleSql.Tree.Adds`）。加える理由は、このノードと、
このノードの文から見えるテーブルの宣言する期限とキーだけである（`dueOf`）。変換の警告（`addedWarning`）が名前を挙げないノードでは、加わるのは、最初の文の前と最後の文の後の、キーを確かめる ASSERT だけである（`GoogleSql.Tree.Asserted`）。結論は、そのような並びについてのものである。`k` は、前に加わった文の数。ただし、`cmds` には、書かれた文の 1 つを
読んで作った文のすべてが入る。文が変えたテーブルのキーを確かめる ASSERT と、ROLLBACK のために行を控える文も、`cmds` の側にある。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_lines_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ViewsClear l p cmds ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) → ∃ (is ks : List Nat) (L Own : String → Prop) (Out : GoogleSql.Tree.Fading → Prop),
        LossPlaces i.ages raw fades n.source.isUpdate cmds all (copyWarning n.name ∉ d.warnings) tables before start L Own Out ks ∧ (∀ k ∈ is, ∃ (a : Nat) (c : GoogleSql.Tree.Command), ks[a]? = some k ∧ cmds[a]? = some c ∧ c.isBeside = false) ∧ is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        (∀ k ∈ is, ∃ a, all[k]? = some a ∧ a.isBeside = false) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T →
            (names.length = all.length ∧ names.Nodup ∧ (∀ m ∈ names, m ∉ (l.flatMap fun m => m.source.nodes m.name (p m.name)).map (·.name)) ∧ (∀ y ∈ n.source.nodes n.name (p n.name), y.name ∉ (l.flatMap fun m => m.source.nodes m.name (p m.name)).map (·.name)) ∧ GoogleSql.Tree.Script.together all names = true) ∧
            (∀ j M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before (T j).stored its start M n r) ∧
            ∀ ρ : String → Nat, Finding H T ρ (n.source.nodes n.name (p n.name)) → (∀ e, ¬ d.EvAt cs p E H (.error e)) → ∀ G last, Lapsing L ks names all cmds (fun m => E.at m) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m).on (ρ m)) G last →
              ∀ S st0, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m).on (ρ m)) (fun m => E.at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S →
              Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) st0 →
              KeepsLines is names t before texts start outs S st0 (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) ρ G last its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, cs', hrep, hds, hc', facts⟩ := node_read h
  cases hc'.symm.trans hc
  have hn : n ∈ d.nodes := hl ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨raw, a1, a2, snap, sql, tables, moved, fades, a4, a5, quiet, a6, clear, uncopied⟩ := facts n hn
  refine ⟨rep, ds, hrep, hds, raw, a1, a2, sql, snap, tables, moved, fades, a4, a5, ?_⟩
  rcases node_scripts h (desk := deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (fun _ => rfl) hn a2 a5 a6 (p n.name) with
    ⟨⟨_, rfl, h1⟩, h2⟩ | ⟨t, before, texts, cmds, start, outs, all, names, h1, ⟨hq, hkind⟩, h2, h3, h4, hsp, ⟨h6, h7⟩, wears, plain, h5⟩
  · exact .inl ⟨h1, h2⟩
  refine .inr ⟨t, before, texts, cmds, start, outs, all, names, h1, h3, h4, h6, fun hw => h7 (quiet hw), views_clear h hl a2 h1 hkind (clear hq), fun hall => ?_⟩
  obtain ⟨s, hjobs⟩ := h1.jobs
  obtain ⟨is, vs, i1, i2', i3, i4, i5⟩ := hjobs.placed (case_helpers d cs p ⟨fun _ => ⟨0, by decide⟩, .plain, fun _ _ _ => .ok [], fun _ => .plain⟩ "")
  have i2 : ∀ i ∈ is, i < cmds.length := fun i hi => (i2' i hi).elim fun _ h => (List.getElem?_eq_some_iff.1 h.1).1
  -- the numbers of the statements that were read, in the list that is verified, and what is asked of the contents
  obtain ⟨ts, there, js0, L0, tb, hts, hcar, htie, hcv⟩ : ∃ (ts : List GoogleSql.Tree.Fading) (there : String → Option GoogleSql.Tree.Target) (js0 : List Nat) (L : String → Prop) (tb : List Schema.Table),
      (ts = [] ∨ (∀ f ∈ ts, f ∈ expiring tables) ∧ moved = movedBefore (d.trees.before raw.name) ∧ wearsKnown d.inputs (d.trees.before raw.name) raw tables = true) ∧ Carrier tb before start cmds ts there L ∧
        (copyWarning n.name ∉ d.warnings → (∀ m, Lapses i.ages raw fades n.source.isUpdate cmds m → L m) ∧ ∀ f ∈ expiring tables, f ∈ ts) ∧ GoogleSql.Tree.Conveys start cmds all names L (GoogleSql.Tree.Presented ts there L names all cmds js0) js0 := by
    by_cases hw : copyWarning n.name ∉ d.warnings
    · obtain ⟨u1, u2, u3, u4⟩ := uncopied hq hw
      obtain ⟨ts, there, L0, js0, c0, c1, c3⟩ := wears u1 (h1.untouched hkind u2)
      exact ⟨ts, there, js0, L0, _, .inr ⟨fun f => (c1.every f).1, u3, u4⟩, c1, fun _ => ⟨c0, fun f => (c1.every f).2⟩, c3⟩
    · obtain ⟨k, hk⟩ := hall.resolve_left hw
      obtain ⟨ts, there, L0, js0, -, c1, c3⟩ := plain k hk
      exact ⟨ts, there, js0, L0, _, .inl (List.eq_nil_iff_forall_not_mem.2 fun f hf => nomatch (c1.every f).1 hf), c1, fun h => absurd h hw, c3⟩
  let at_ (i : Nat) : Nat := js0.getD i 0
  have at_mem : ∀ i, i < cmds.length → at_ i ∈ js0 := fun i hi => by
    have hi : i < js0.length := hcv.each ▸ hi
    simp only [at_, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have at_at : ∀ i, i < cmds.length → js0[i]? = some (at_ i) := fun i hi => by
    have hi : i < js0.length := hcv.each ▸ hi
    simp only [at_, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have at_lt : ∀ i, i < cmds.length → at_ i < all.length := fun i hi => hcv.inside _ (at_mem i hi)
  have at_rises : ∀ i j, i < j → j < cmds.length → at_ i < at_ j := fun i j hij hj => by
    have hj : j < js0.length := hcv.each ▸ hj
    simp only [at_, List.getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (Nat.lt_trans hij hj), Option.getD_some]
    exact List.pairwise_iff_getElem.1 hcv.rises i j _ _ hij
  refine ⟨is.map at_, js0, L0, fun n => there n ≠ none ∧ L0 n, (· ∈ ts), ⟨hcv.rises, hcv.inside, hcv.each, fun h => (htie h).1, fun h => (htie h).2, fun m hm => hcar.sole m hm.1, fun h m hm he => ⟨hcar.held m ((htie h).1 m hm) he, (htie h).1 m hm⟩⟩, fun k hk => (by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk; obtain ⟨c, h1, h2⟩ := i2' j hj; exact ⟨j, c, at_at j (i2 j hj), h1, h2⟩), List.pairwise_map.2 (i1.imp_of_mem fun _ hb h => at_rises _ _ h (i2 _ hb)), fun i hi => ?_, fun k hk => ?_, fun con E U H hH hHk hE its hits T hT => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact at_lt j (i2 j hj)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    obtain ⟨c, g1, g2⟩ := i2' j hj
    obtain ⟨k', a, g3, g4, g5⟩ := hcv.whole j c g1
    cases (at_at j (i2 j hj)).symm.trans g3
    exact ⟨a, g4, g5.trans g2⟩
  -- the names of the nodes before this one
  have hnd := step_owns h
  rw [Delivered.trees, GoogleSql.Tree.Stages.names, List.flatMap_map] at hnd
  have made : ∀ {m : CoreNode}, ∀ x ∈ (m.source.nodes m.name (p m.name)).map (·.name), x ∈ m.source.names m.name := fun x hx =>
    GoogleSql.Tree.Stage.made_names _ _ _ (GoogleSql.Tree.Stage.nodes_made _ _ _ x hx)
  have old : ∀ x, (∀ m ∈ l, x ∉ m.source.names m.name) → its.lookup x = none := fun x hx => by
    refine (GoogleSql.Tree.nodesAt_lookup hits rfl x fun hm => ?_).trans rfl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨m, hm, hy⟩ := List.mem_flatMap.1 hy
    exact hx m hm (made _ (List.mem_map_of_mem hy))
  have within : ∀ {m x}, m ∈ d.nodes → x ∈ m.source.names m.name → x ∈ d.trees.names := fun {m x} hm hx =>
    List.mem_flatMap.2 ⟨(m.name, m.source), List.mem_map_of_mem hm, hx⟩
  have before' : ∀ {m}, m ∈ l → m ∈ d.nodes := fun hm => hl ▸ List.mem_append_left _ hm
  have own : ∀ m ∈ n.source.names n.name, its.lookup m = none := fun m hm => old m fun k hk hk' => by
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 m (List.mem_flatMap.2 ⟨k, hk, hk'⟩) m (List.mem_append_left _ hm) rfl
  have besides : ∀ m ∈ besideOf raw tables, its.lookup m = none := fun m hm => old m fun k hk hk' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact a6 _ (besideTables_stored hx).2 (within (before' hk) hk')
  have novars := (Bool.and_eq_true_iff.1 (step_separate h hc).noVariables).2
  have held : ∀ j, Around.Held (T j).stored its raw tables := fun j => by
    refine ⟨fun x hx => ⟨besides _ (List.mem_map_of_mem hx), beside_laid (hT.beside j) hx⟩, fun m hm => ⟨old m fun k hk hk' => ?_, ?_⟩⟩
    · have := List.all_eq_true.1 novars m (within (before' hk) hk')
      rw [hm] at this; cases this
    · rintro r ⟨rows, h6, -⟩
      have h6 : (T j m).map (·.map FullRow.stored) = some rows := h6
      rw [hT.vars j m hm] at h6
      cases h6
  have state : ∀ j, n.source.isUpdate = true → (p n.name).present = true → GoogleSql.Tree.Fits (n.columns.map (·.2)) ((T j).stored n.name) ∧ Laid (T j).stored n.name (n.columns.map (·.2)).length :=
    fun j hu hp => ⟨step_fits h hc hn hu hp (hT.fits j) (hT.kept j), step_laid h hc hn hu hp (hT.fits j)⟩
  have standing := fun j => h5 (T j).stored its (held j) own (state j)
  have settled : ∀ i j m x, before.table? m = some x → T i (start.now m) = T j (start.now m) := fun i j m x hm => by
    have := settles_from (its := its) (start := start) (own := n.source.isUpdate && (p n.name).present) (name := n.name) (ts := n.columns.map (·.2))
      (fun T hT ho => (h5 T its hT own fun hu hp => ho (by rw [hu, hp]; rfl)).starts) (held i) (fun ho => state i (Bool.and_eq_true_iff.1 ho).1 (Bool.and_eq_true_iff.1 ho).2) hm
    rcases this with h1 | ⟨-, e⟩
    · exact hT.alone i j _ h1
    · have hv : varies d.steady (d.inputs.map (·.table)) (start.now m) = false := by
        have : start.now m ∉ d.inputs.map (·.table) := fun hx => by
          obtain ⟨t, ht, e'⟩ := List.mem_map.1 hx
          exact (step_apart h).2 t ht (by rw [e', e]; exact List.mem_map_of_mem hn)
        simp [varies, this]
      exact (hT.same i "" _ hv).trans (hT.same j "" _ hv).symm
  -- the nodes of the pipeline, cut at a place inside this node
  have cut : ∀ a b, n.source.nodes n.name (p n.name) = a ++ b →
      d.trees.nodes p = ((l.flatMap fun m => m.source.nodes m.name (p m.name)) ++ a) ++ (b ++ r.flatMap fun m => m.source.nodes m.name (p m.name)) := by
    intro a b e
    rw [Delivered.trees, GoogleSql.Tree.Stages.nodes, List.flatMap_map, hl, List.flatMap_append, List.flatMap_cons]
    show _ ++ (n.source.nodes n.name (p n.name) ++ _) = _
    rw [e]; simp only [List.append_assoc]
  have goes : ∀ j a b i1, n.source.nodes n.name (p n.name) = a ++ b → GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its a (.ok i1) →
      ∃ res, GoogleSql.Tree.Nodes.Ev (T j).stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) i1 b res := by
    intro j a b i1 e hev
    have sound := step_sound h hc
    have conv := sound.converts p
    rw [cut a b e] at conv
    obtain ⟨res, h6⟩ := GoogleSql.Tree.Pipeline.run_after_at conv hE (fun k => FullTables.run (hH k) cs) (FullTables.run (hT.fits j) cs) (GoogleSql.Tree.nodesAt_append hits hev)
    rcases GoogleSql.Tree.nodes_append.1 h6 with ⟨i2, h7, -⟩ | ⟨e, h7, -⟩
    · exact ⟨_, h7⟩
    · exact ⟨_, h7⟩
  have free : ∀ m ∈ n.source.names n.name ++ besideOf raw tables, its.lookup m = none := fun m hm => (List.mem_append.1 hm).elim (own m) (besides m)
  obtain ⟨_, _, _, _, _, hsteps, -, -⟩ := (standing 0).turned.steps free
  have len := GoogleSql.Tree.steps_names hsteps
  -- no name of the script is the name of a node before this one
  have apart : ∀ m ∈ names, m ∉ (l.flatMap fun m => m.source.nodes m.name (p m.name)).map (·.name) := fun m hm hm' => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
    have hy := made _ (List.mem_map_of_mem hy)
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    have once : ∀ {x}, x ∈ k.source.names k.name → x ∉ n.source.names n.name := fun h1 h2 =>
      (List.nodup_append.1 hnd).2.2 _ (List.mem_flatMap.2 ⟨k, hk, h1⟩) _ (List.mem_append_left _ h2) rfl
    rcases hsp _ hm with h1 | ⟨t, h1⟩
    · exact once hy (made _ h1)
    · have hx : (n.name, n.source) ∈ d.trees := List.mem_map_of_mem hn
      have hk' : (k.name, k.source) ∈ d.trees := List.mem_map_of_mem (before' hk)
      have e := GoogleSql.Tree.Stages.signed_own (step_checked h).signed hx hk' h1 hy
      cases step_owner h hn (before' hk) e
      exact once hy hy
  refine ⟨⟨len, (standing 0).turned.nodup, apart, fun y hy hm' => ?_, (standing 0).turned.together⟩, fun j M m r hm hr => ((standing j).starts.own m hm).2 r ((seen_old ((standing j).starts.own m hm).1).1 hr), fun ρ hρ normal G last hG S' st0 hS' ho M0 => ?_⟩
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 hm'
    obtain ⟨k, hk, hz⟩ := List.mem_flatMap.1 hz
    have a := made _ (List.mem_map_of_mem hz)
    rw [e] at a
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_flatMap.2 ⟨k, hk, a⟩) _ (List.mem_append_left _ (made _ (List.mem_map_of_mem hy))) rfl
  -- an error of this node is one of the pipeline
  have safe : ∀ e, ¬ GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its (n.source.nodes n.name (p n.name)) (.error e) := by
    intro e he
    refine normal e (.fail ?_)
    rw [cut _ [] (List.append_nil _).symm]
    exact GoogleSql.Tree.nodesAt_fail (GoogleSql.Tree.nodesAt_append hits he)
  let M : String → GoogleSql.Tree.Meaning := fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m
  let N : String → GoogleSql.Tree.Meaning := fun m => (M m).on (ρ m)
  have same : ∀ {ns : List GoogleSql.Tree.Node} {i1 res}, (∀ y ∈ ns, y ∈ n.source.nodes n.name (p n.name)) →
      GoogleSql.Tree.Nodes.EvAt (fun m => (T (N m).moment).stored) N i1 ns res → GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) M i1 ns res := fun hy h1 =>
    GoogleSql.Tree.nodesAt_as h1 fun y h2 => ⟨congrArg FullTables.stored (hρ.1 y (hy y h2)), ρ y.name, .inr rfl⟩
  let μ : Nat → GoogleSql.Tree.Meaning := fun i => N (names.getD (at_ i) "")
  have hN : ∀ m, GoogleSql.Tree.Helpers (N m) := fun m => { case_helpers d cs p E m with whole := ⟨(case_helpers d cs p E m).whole.inside⟩ }
  have e1 : (GoogleSql.Tree.placedAt μ is vs).map (·.1) = (is.map at_).map fun i => N (names.getD i "") := by
    rw [List.map_map]; exact List.map_fst_zip (by simp [i3])
  have e2 : (GoogleSql.Tree.placedAt μ is vs).map (·.2) = vs := List.map_snd_zip (by simp [i3])
  have e3 : ((GoogleSql.Tree.picksOf names js0).map N).zip cmds = GoogleSql.Tree.placedAt μ (List.range cmds.length) cmds := by
    have e : (GoogleSql.Tree.picksOf names js0).map N = (List.range cmds.length).map μ := by
      refine List.ext_getElem (by simp [GoogleSql.Tree.picksOf, hcv.each]) fun i h1 h2 => ?_
      simp only [GoogleSql.Tree.picksOf, List.length_map] at h1
      simp [μ, at_, GoogleSql.Tree.picksOf, List.getD, List.getElem?_eq_getElem h1]
    rw [e]; rfl
  have settles : Settles (fun N : GoogleSql.Tree.Meaning => (T N.moment).stored) before start := fun m x hx N N' r => by simp only [FullTables.stored, GoogleSql.Tree.Tables.stored, settled N.moment N'.moment m x hx]
  have starting := fun N : GoogleSql.Tree.Meaning => (standing N.moment).starts
  have full : GoogleSql.Tree.Fullness ts (fun m => GoogleSql.Tree.before (T (N m).moment).stored its start (N m)) := by
    refine fun j f hf => ?_
    · rcases hts with rfl | ⟨c1, rfl, c3⟩
      · cases hf
      have trees : ∀ {x}, x ∈ d.trees.before raw.name → ∃ k ∈ l, x = (k.name, k.source) := fun {x} hx => by
        rw [a2, Delivered.trees, hl] at hx
        have hnl : ∀ k ∈ l, k.name ≠ n.name := fun k hk e => by
          have := (step_apart h).1
          rw [hl, List.map_append, List.map_cons] at this
          exact (List.nodup_append.1 this).2.2 _ (List.mem_map_of_mem hk) _ List.mem_cons_self e
        rw [GoogleSql.Tree.Stages.before, List.map_append, List.map_cons, List.takeWhile_append_of_pos (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          simpa using hnl k hk), List.takeWhile_cons] at hx
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact ⟨k, hk, rfl⟩
      have back : ∀ k ∈ l, (k.name, k.source) ∈ d.trees.before raw.name := fun k hk => by
        rw [a2, Delivered.trees, hl, GoogleSql.Tree.Stages.before, List.map_append, List.takeWhile_append_of_pos (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          have := (step_apart h).1
          rw [hl, List.map_append, List.map_cons] at this
          simpa using (List.nodup_append.1 this).2.2 _ (List.mem_map_of_mem hk) _ List.mem_cons_self)]
        exact List.mem_append_left _ (List.mem_map_of_mem hk)
      refine wears_full c3 (fun m hm => h1.reads_as hm) (hT.beside _) (fun t ht => hT.fits _ t (List.mem_append_left _ ht)) (fun w hw => old w fun k hk hk' => a6 w hw (within (before' hk) hk'))
        (fun m hm => old m fun k hk => hm _ (back k hk)) (fun x hx m hm => ?_) (fun m z hz => ?_) f (c1 f hf)
      · obtain ⟨k, hk, rfl⟩ := trees hx
        obtain ⟨y, hy, e⟩ := step_left h k (before' hk) p m hm
        exact nodesAt_made hits rfl m (.inl (e ▸ List.mem_map_of_mem (List.mem_flatMap.2 ⟨k, hk, hy⟩)))
      · rcases nodesAt_wide hits rfl m z hz with h | ⟨y, hy, e, hw⟩
        · cases h
        · obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
          exact ⟨_, back k hk, y, GoogleSql.Tree.Stage.nodes_every _ _ _ y hy, e, hw⟩
  obtain ⟨js, ps, rs, b1, b2, b3, b4, b5, b6⟩ := turned_lines (Z := fun N => (T N.moment).stored) h2 h3 hN (fun m => { truths_declared (D := d.caseDecls cs p) (cs := cs) (w := E.at m) (n := m) rfl with }) M0
    (fun N => (standing N.moment).turned) free starting settles
    (fun x hx y hy e => congrArg FullTables.stored (hρ.2 x hx y hy e))
    (fun c hcm ns hns m hm => by
      have hx : start.now m ∈ (GoogleSql.Tree.Work.script start outs all names).variables := List.mem_map_of_mem (List.mem_flatMap.2 ⟨c, hcm, by rw [hns]; exact hm⟩)
      obtain ⟨a, b⟩ := variable_apart h ((standing 0).turned.variables _ hx)
      refine GoogleSql.Tree.Steady.outside (fun hx => ?_) fun j j' r => ?_
      · rcases GoogleSql.Tree.nodesAt_names hits rfl _ hx with hx | hx
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
          obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
          exact a (e ▸ within (before' hk) (made _ (List.mem_map_of_mem hy)))
        · cases hx
      · have hv : varies d.steady (d.inputs.map (·.table)) (start.now m) = false := by simp [varies, b]
        have e := (hT.same (N j).moment "" _ hv).trans (hT.same (N j').moment "" _ hv).symm
        simp only [FullTables.stored, GoogleSql.Tree.Tables.stored, e])
    (fun j a b i1 e hev => let ⟨res, h1⟩ := goes (N j).moment a b i1 e (same (fun y hy => e ▸ List.mem_append_left _ hy) hev)
      ⟨res, GoogleSql.Tree.Nodes.evAt_const.1 (GoogleSql.Tree.nodesAt_as (GoogleSql.Tree.Nodes.evAt_const.2 h1) fun y _ => ⟨rfl, ρ y.name, .inl rfl⟩)⟩)
    (fun e he => safe e (same (fun _ h => h) he))
    hcar hcv full (D := d.caseDecls cs p) (ages_free rfl) (W := fun m => E.at m) (fun m => ⟨ρ m, rfl⟩)
    (ws := GoogleSql.Tree.placedAt μ is vs) (e2.symm ▸ i4)
    (fun x hx => by
      have := List.mem_map_of_mem (f := (·.1)) hx
      rw [e1, List.map_map] at this
      obtain ⟨i, hi, e⟩ := List.mem_map.1 this
      have h3 : at_ i < names.length := by have := at_lt i (i2 i hi); omega
      rw [← e]
      simp only [Function.comp_def, List.getD, List.getElem?_eq_getElem h3, Option.getD_some]
      exact List.mem_map_of_mem (List.getElem_mem h3))
    (e3 ▸ i5 μ fun i => hN _) hG.1 (hjobs.sets (by intro v hv; rw [h2] at hv; cases hv)) hG.2.1 hG.2.2 hS' ho
  rw [e1] at b3 b4
  refine ⟨js, ps, rs, b1, b2, by simpa using b3, b4, fun st new hst hleft => ?_, b6⟩
  obtain ⟨its', c1, c2⟩ := b5 st new hst hleft
  exact ⟨its', GoogleSql.Tree.nodesAt_as c1 fun y _ => ⟨rfl, ρ y.name, .inr rfl⟩, c2⟩

/-- **The nodes of a delivered translation permit what the scripts do along their branches.**

題名: 渡された変換のどのノードのスクリプトについても、分岐に沿って許される終わり方は、検証の対象にした文の並びでも許される

検証の対象にした文の並びは、条件を変数に入れて、分岐を無くしたものである。スクリプトが分岐に沿って成功して終わりうるなら、並びも、同じ行を残して成功しうる。並びが失敗しえないなら、スクリプトも
失敗しえない。条件が変数を読むだけのスクリプトも含む。

仮定のうち、スクリプトについてのものは、変換の警告（`copyWarning`）に載らないこと、または、加わった文が前と後のキーの確認だけであること（`GoogleSql.Tree.Asserted`）だけである。期限で消える行のために文が加わるノードも含み、分岐に沿った実行の、文と文の間に、期限を過ぎた行が、スクリプトの書いたテーブルと、前から在る対象のテーブルから消えてよい（`G`、`Lapsing`、`Opened`）。読むだけのテーブルの行は、前のノードの書いたものも、入力も、文や条件のそれぞれが読む時点で期限を過ぎていれば、欠けていてよい（`Elapsed`）。含まないのは、テーブルの写しで働きうるスクリプトである。パイプラインが失敗しえないことは、
検証が成立したときに成り立つ（`Verify.verified_branches`）。ほかの仮定は、実行の前のテーブルと、外部の処理についてのものである。

どの場合にも、`tables`（文から見えるテーブル）と `moved`（名前を後の内容へ替えたノード）は、渡されたノードを作ったときのものである（`Origin`）。スクリプトの無いノードは、
送るものが 1 つの問い合わせだけである（`OneQuery`）。

述べていないこと: スクリプトが、どの文にも結果のある実行を持つこと。分岐に沿った実行に、結果の無い文があれば、その実行については何も述べない。同じ意味を持つ 2 つの文の前に、違う行が消えること（`G` は、意味で引く）。前の内容を持ち越す操作では、
消えうると分かるテーブルとして、そのノードのテーブルだけを挙げる（`Lapses`）。

この定理が成り立たなくなるのは、`Lapses` の挙げるテーブルから、期限を過ぎた行が 2 つの文の間に消える実行の結果を、ノードが許さないときである。`L` と `ks` は、`LossPlaces` が、読んだ文と宣言に結び付けているので、行の消えない場合だけを選んで満たすことはできない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_branches_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ (T : Nat → FullTables U) (ρ : String → Nat), d.Moments con p raw tables H T → Finding H T ρ (n.source.nodes n.name (p n.name)) →
            (copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) →
            (∀ e, ¬ d.EvAt cs p E H (.error e)) → ∃ (ks : List Nat) (L Own : String → Prop) (Out : GoogleSql.Tree.Fading → Prop), LossPlaces i.ages raw fades n.source.isUpdate cmds all (copyWarning n.name ∉ d.warnings) tables before start L Own Out ks ∧
            ∀ G last, Lapsing L ks names all cmds (fun m => E.at m) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m).on (ρ m)) G last →
            ∀ S st0, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m).on (ρ m)) (fun m => E.at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S →
            Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) st0 →
            KeepsBranches t before texts start outs S st0 (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) ρ G last its (n.source.nodes n.name (p n.name))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_lines_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, -, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, fun con E U H g1 g2 g3 its hits T ρ g4 g5 hall normal => ?_⟩
  obtain ⟨is, ks, L, Own, Out, k8, -, -, -, -, k5⟩ := k4 hall
  exact ⟨ks, L, Own, Out, k8, fun G last hG S st0 hS ho => ((k5 con E U H g1 g2 g3 its hits T g4).2.2 ρ g5 normal G last hG S st0 hS ho).branches⟩

end

end Flowtract.Translate
