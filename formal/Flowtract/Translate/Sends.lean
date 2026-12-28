import Flowtract.GoogleSql.Tree.GroupingMean
import Flowtract.GoogleSql.Tree.KeyedSet
import Flowtract.Translate.Faithful
import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Tree.Script.Listed

/-!
# Flowtract.Translate.Sends — the nodes of a translation permit what the statements permit

`step_preserved` speaks about the resolved trees of the delivered nodes. Where a node is a script or an update, these trees are not
those of its statements: the statements were turned into queries (`Tree.Script.nodes`). `step_statements` closes the gap for the whole
pipeline: in every case the delivered trees permit exactly the rows that the statements themselves permit, run one after the other,
and an error exactly where the statements permit one. `Tree.script_nodes` is the comparison for one script with one table,
`Tree.script_tables` that for an operation, which may leave several tables or none; their hypotheses are discharged here from the
checks of the conversion.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (RunWorld Table)
open Flowtract.GoogleSql.Tree (Work NodeWork Helpers)
open Flowtract.Adapter (RawNode)

/-! ## What a node sends in a case -/

/-- 意味: 場合 `b` にノード `n` が実行するスクリプト `w`。`tables` は、宣言された依存先、`moved` は、更新した後の内容を読むノード。
どの場合になるかは、送る文の並びの実行が、前の実行の残した行を見つけうるかどうか（`FindsOld`）で決まり、変換が決めたことによらない。
* `table` — 実行の前の状態に応じて変わらないノード。前の実行の行を見つけうるもの（`KeepsOwn`）は、入らない。操作は、ここに入らない。自分のテーブルの前の内容を持ち越さない操作の並びは、`Sends.operation` が述べ、どちらもまとめて `Ran` が述べる。
* `create` — テーブルが無いとき。全件更新を求められて、宣言が許すときを除く。
* `update` — テーブルが在るとき。`own` は、作成のスクリプトが残すテーブル。全件更新を求められて、宣言が許すときを除く。
* `refresh` — 全件更新を求められて、宣言が許すとき。テーブルが在るかどうかを知らずに読んだもの。前の実行の行を見つけうるもの（`MakesFirst`）は、入らない。
* `fresh`、`rebuild` — 全件更新を求められて、宣言が許し、前の実行の行を見つけうるとき（`MakesFirst`）の、テーブルが無いときと、在るとき。どちらも、同じ文字列を送る。
* `first`、`again` — 毎回同じ SQL を送り、自分のテーブルの前の実行の行を見つけうるノード（`KeepsOwn`。操作か、毎回作り直すテーブル）の、テーブルが無いときと、在るとき。全件更新を
  求められても変わらない。`own` は、テーブルが無いときの文が残すテーブル。`fading` は、文が分割の期限を設定したテーブルを含む（`fadingNode`）。 -/
inductive Chosen (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (b : GoogleSql.Core.Branch) : Script → Prop
  | table {texts} : n.incremental = none → n.kind ≠ .operation → jobsOf n [] .create = .ok texts → ¬ KeepsOwn desk tables n texts → Chosen desk tables moved n b (tableScript n (startOf n moved tables) texts)
  | create {inc texts} : n.incremental = some inc → ¬(b.refresh = true ∧ inc.fullRefresh = .allowed) → b.present = false → jobsOf n [] .create = .ok texts →
      Chosen desk tables moved n b (createScript n (startOf n moved tables) texts)
  | update {inc creation c s own texts} : n.incremental = some inc → ¬(b.refresh = true ∧ inc.fullRefresh = .allowed) → b.present = true →
      jobsOf n [] .create = .ok creation → (createScript n (startOf n moved tables) creation).Ends desk c s → s.table? n.name = some own →
      jobsOf n (own.cols.map (·.1)) .incremental = .ok texts → Chosen desk tables moved n b (updateScript n (startOf n moved tables) own texts)
  | refresh {inc creation c s own texts} : n.incremental = some inc → b.refresh = true → inc.fullRefresh = .allowed →
      jobsOf n [] .create = .ok creation → (createScript n (startOf n moved tables) creation).Ends desk c s → s.table? n.name = some own →
      jobsOf n (own.cols.map (·.1)) .refresh = .ok texts → ¬ MakesFirst desk (startOf n moved tables).there n creation texts → Chosen desk tables moved n b (refreshScript n (startOf n moved tables) own creation texts)
  | fresh {inc creation c s own texts} : n.incremental = some inc → b.refresh = true → b.present = false → inc.fullRefresh = .allowed →
      jobsOf n [] .create = .ok creation → (createScript n (startOf n moved tables) creation).Ends desk c s → s.table? n.name = some own →
      jobsOf n (own.cols.map (·.1)) .refresh = .ok texts → MakesFirst desk (startOf n moved tables).there n creation texts → Chosen desk tables moved n b (freshScript n (startOf n moved tables) own creation texts)
  | rebuild {inc creation c s own texts} : n.incremental = some inc → b.refresh = true → b.present = true → inc.fullRefresh = .allowed →
      jobsOf n [] .create = .ok creation → (createScript n (startOf n moved tables) creation).Ends desk c s → s.table? n.name = some own →
      jobsOf n (own.cols.map (·.1)) .refresh = .ok texts → MakesFirst desk (startOf n moved tables).there n creation texts → Chosen desk tables moved n b (rebuildScript n (startOf n moved tables) own texts)
  | first {texts fading c s} : n.kind.computed = false → n.incremental = none → b.present = false → jobsOf n [] .create = .ok texts →
      (createScript (fadingNode fading n) (startOf n moved tables) texts).Ends desk c s → (∀ t ∈ s.fading, t ∈ fading) → KeepsOwn desk tables n texts →
      Chosen desk tables moved n b (createScript (fadingNode fading n) (startOf n moved tables) texts)
  | again {texts fading c s own u s'} : n.kind.computed = false → n.incremental = none → b.present = true → jobsOf n [] .create = .ok texts → KeepsOwn desk tables n texts →
      (createScript (fadingNode fading n) (startOf n moved tables) texts).Ends desk c s → s.table? n.name = some own →
      (updateScript (fadingNode fading n) (startOf n moved tables) own texts).Ends desk u s' → (∀ t ∈ s'.fading, t ∈ fading) →
      Chosen desk tables moved n b (updateScript (fadingNode fading n) (startOf n moved tables) own texts)

/-- 意味: 場合 `b` にノード `n` が実行するもの。
* `query` — 1 つの問い合わせ。これは、渡された木 `source` そのものである。
* `cached` — マテリアライズドビュー。同じ問い合わせを、作成と更新の計算としてと、読む文に見えるものとして、順に置く。
* `script` — スクリプト `w` の文の並び `cs`。どの文も、送るジョブの文字列から切り出した文への答えを読んだものである（`Jobs`）。古い分割の行が期限で消えるテーブルを
  読むか作るときは、それを書き加える（`Script.commands`。無ければ `cs` のまま）。`ms` は、文ごとの、
  使う関数の意味を決める名前で、並びは、それらの名前で、渡された木 `source` のノードに直る。書かれた 1 つの文の名前は、`#` の前が同じで、違う文では違う（`GoogleSql.Tree.Script.together`）ので、文ごとの読み取り
  （`GoogleSql.Tree.Stages.sameStatement`）は、SQL の文に従う。写しの名前を、ほかのどれも使わない（`Script.copiesApart`）。書き加えたことは、足りている（`Script.placed`）。
* `operation` — 操作の文の並び `cs`。`ws` は、自分の名前のほかに書くテーブル。残るのは `source` の挙げるもので、宣言した自分のテーブルと `ws` のうち、
  文が書いた最後の版が残っているもの（`GoogleSql.Tree.Names.kept`）である。期限で行が消えることは、ここでも書き加える（`operationCommands`）。
  ほかの要素が、そのテーブルに宣言するキーの確認（`Scope.lastChecks`）が、終わりに続く。 -/
inductive Sends (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (source : GoogleSql.Tree.Stage) (b : GoogleSql.Core.Branch) : Work → Prop
  | query {v s} : (queryOnly n = true ∨ n.kind.computed = true) → source = .single v s → Sends desk ages tables moved n source b (.query [⟨n.name, v, s, none⟩])
  | cached {s} : source = .cached s → Sends desk ages tables moved n source b (.query [⟨GoogleSql.Core.refreshOf n.name, false, s.saved, none⟩, ⟨n.name, true, s, none⟩])
  | script {w cs ms s} : Chosen desk tables moved n b w → Jobs (desk w.path) 0 w.before w.texts cs s → ms.length = (w.commands (desk w.path) s cs).length →
      GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (source.nodes n.name b, ms) →
      GoogleSql.Tree.Script.together (w.commands (desk w.path) s cs) ms = true → w.copiesApart (desk w.path) (w.all s cs) = true → w.placed (desk w.path) (w.all s cs) = true →
      Sends desk ages tables moved n source b (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms)
  | operation {texts cs s ws ns ms t} : n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s →
      GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) (startOf n moved tables).names n.name (operationCommands ages n tables s.fading (operationAll n (startOf n moved tables) ws s cs)) = .ok (ns, ms, t) →
      operationPlaced ages n tables s.fading ((startOf n moved tables).names.has.lookup ·) (operationAll n (startOf n moved tables) ws s cs) = true →
      source = .script ns (t.kept (operationOuts n ws)) → ¬ MeetsOld n cs →
      Sends desk ages tables moved n source b (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) (operationCommands ages n tables s.fading (operationAll n (startOf n moved tables) ws s cs)) ms)

/-- **Every script that a node runs, with the list that is delivered of it.** What is said of the checks of a node is said of `Ran`, and `Sends.ran` ties it to the delivery: a new way to run statements does not build without an answer here.

意味: ノード `n` の、場合 `b` に実行するスクリプト `w` と、渡された変換がそれについて送るとした文の並び `all`。
* `script` — スクリプトとして実行するもの（`Chosen`）。並びは `Script.commands`
* `operation` — 自分のテーブルの前の内容を持ち越さない操作（`operationScript`）。並びは `operationCommands` -/
inductive Ran (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (b : GoogleSql.Core.Branch) : Script → List GoogleSql.Tree.Command → Prop
  | script {w cs s} : Chosen desk tables moved n b w → Jobs (desk w.path) 0 w.before w.texts cs s → Ran desk ages tables moved n b w (w.commands (desk w.path) s cs)
  | operation {texts cs s ws} : n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts → Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s → ¬ MeetsOld n cs →
      Ran desk ages tables moved n b (operationScript n (startOf n moved tables) ws texts cs) (operationCommands ages n tables s.fading ((operationScript n (startOf n moved tables) ws texts cs).all s cs))

/-- 題名: ノードが送るとした文の並びは、どれも、そのノードの実行するスクリプトのものである -/
theorem Sends.ran {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {source : GoogleSql.Tree.Stage} {b : GoogleSql.Core.Branch} {start outs all ms}
    (h : Sends desk ages tables moved n source b (.script start outs all ms)) : ∃ w, Ran desk ages tables moved n b w all := by
  cases h with
  | script h1 h2 => exact ⟨_, .script h1 h2⟩
  | operation h1 h2 h3 h4 _ _ _ h5 => exact ⟨_, .operation h1 h2 h3 h4 h5⟩

/-- 意味: スクリプト `w` を、ノード `n` が、どれかの場合に実行すること。何を送るかは `Ran` が、渡された変換の送る並びであることは `Sends.ran` が述べる。 -/
def Runs (desk : String → Desk) (tables : List Schema.Table) (n : RawNode) (w : Script) : Prop := ∃ ages moved b all, Ran desk ages tables moved n b w all

/-! ## The premises of the comparison -/

theorem scriptNodes_length {helpers : List String} {start : GoogleSql.Tree.Names} {target final : String} {cs : List GoogleSql.Tree.Command}
    {ns : List GoogleSql.Tree.Node} {ms : List String} (h : GoogleSql.Tree.Script.nodes helpers start target final cs = .ok (ns, ms)) : ms.length = cs.length := by
  unfold GoogleSql.Tree.Script.nodes at h
  simp only [bind, Except.bind, GoogleSql.Tree.noScript, GoogleSql.Tree.refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h2 _ _ _
  cases h
  exact GoogleSql.Tree.steps_names h2

/-- 題名: 外部の処理の契約は、GENERATE_ARRAY と配列の書き方の名前を持てないので、FOR の問い合わせのそれらは、いつも GoogleSQL の意味を持つ

変数:
* `d` — 渡された変換
* `cs` — 宣言された契約
* `p` — 既存のテーブルごとの場合
* `E` — 実行の環境
* `n` — ノードの名前 -/
theorem case_generates (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) (n : String) :
    GoogleSql.Tree.Generates (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) :=
  GoogleSql.Tree.generates_meaning fun e he => by
    constructor <;> intro h
    · have h1 := (externs_not_builtin cs e he "generate_array" h).2
      rw [h] at h1
      exact absurd h1 (by decide +kernel)
    · have h1 := (externs_not_builtin cs e he "$make_array" h).2
      rw [h] at h1
      exact absurd h1 (by decide +kernel)

/-- What the conversion writes into its queries are functions of GoogleSQL that have a semantics: no contract of the project has their names. -/
theorem case_helpers (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) (n : String) :
    Helpers (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) := by
  refine GoogleSql.Tree.helpers_meaning fun e he hm => ?_
  have he : e ∈ externs cs := he
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  simp only [GoogleSql.Tree.helperNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h
  · exact key "row_number" (by decide +kernel) h
  · exact key "$is_null" (by decide +kernel) h
  · exact key "$greater" (by decide +kernel) h
  · exact key "length" (by decide +kernel) h
  · exact key "if" (by decide +kernel) h
  · exact key "$case_with_value" (by decide +kernel) h
  · exact key "error" (by decide +kernel) h
  · exact key "rand" (by decide +kernel) h
  · exact key "$less" (by decide +kernel) h

/-- 題名: 総計の行があるかどうかの判定に使う関数は、変換のどの場合にも、外部の処理として宣言されていない

What the row of a grand total is asked with are functions of GoogleSQL that have a semantics, too: `GoogleSql.Tree.openTotal_iff` holds in every case of a translation.

変数:
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合 -/
theorem case_totals (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) : (d.caseDecls cs p).TotalsOwn := by
  intro e he hm
  have he : e ∈ externs cs := he
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  simp only [GoogleSql.Tree.totalNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h
  · exact key "min" (by decide +kernel) h
  · exact key "$greater" (by decide +kernel) h
  · exact key "rand" (by decide +kernel) h
  · exact key "$less" (by decide +kernel) h

/-- 題名: 組を表す文字列でまとめる書き方に使う関数は、変換のどの場合にも、外部の処理として宣言されていない

The two functions the reader adds for a grouping of equal values that differ have a semantics, and no contract answers a function that has one (`known_no_contract`).

変数:
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合 -/
theorem case_keys (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) : (d.caseDecls cs p).KeysOwn := by
  intro n hn
  refine (known_no_contract [] cs (f := GoogleSql.Tree.addedFn n) ?_ :)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> decide +kernel

/-- 題名: INTERSECT と EXCEPT の DISTINCT の書き方に使う関数は、変換のどの場合にも、外部の処理として宣言されていない

変数:
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合 -/
theorem case_flags (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) : (d.caseDecls cs p).FlagsOwn := by
  intro kind
  refine List.all_eq_true.2 fun e he => decide_eq_true fun h => ?_
  have he : e ∈ externs cs := he
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  unfold GoogleSql.Tree.sourceFn at h
  split at h
  · exact key "logical_or" (by decide +kernel) h
  · exact key "logical_and" (by decide +kernel) h

/-- 題名: PIVOT の集約の書き方に使う比較の関数は、変換のどの場合にも、外部の処理として宣言されていない

変数:
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合 -/
theorem case_marks (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) :
    GoogleSql.Tree.Extern.leaves (d.caseDecls cs p).externs (GoogleSql.Tree.builtin "$is_not_distinct_from") = true := by
  refine List.all_eq_true.2 fun e he => decide_eq_true fun h => ?_
  exact absurd (h ▸ (externs_not_builtin cs e he "$is_not_distinct_from" h).2) (by decide +kernel)

theorem startNames_types (moved deps : List String) : (startNames moved deps).types = [] := rfl

/-- The rows of a table that is there before the run are as they were stored. -/
theorem fits_state {U : Type} {F : FullTables U} {n : String} {t : Table} {ts : List GoogleSql.Core.SqlType} (h : F.kept n = some t) (hs : ∀ r ∈ t, r.Stored ts)
    (hf : ∀ rows, F n = some rows → ∀ r ∈ rows, r.stored = GoogleSql.Tree.store r.kept) : GoogleSql.Tree.Fits ts (F.stored n) := by
  obtain ⟨rows, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have key := GoogleSql.Tree.fits_stored (ts := ts) (rows := rows.map FullRow.kept) fun r hr => ⟨(hs r hr).typed.length, (hs r hr).asIs⟩
  intro l hl
  obtain ⟨_, h2, e⟩ := hl
  cases e
  obtain ⟨rows', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  cases h1.symm.trans h3
  refine key _ ?_
  rw [List.map_map]
  exact congrArg _ (List.map_congr_left fun r hr => hf rows h1 r hr)

/-- A row of a table all of whose columns are in the model is its model. -/
theorem stored_kept {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U}, r.Fits cs → (∀ c ∈ cs, (columnType? c).isSome = true) → r.stored = GoogleSql.Tree.store r.kept
  | [], [], _, _ => by funext i; simp [FullRow.stored, FullRow.kept, GoogleSql.Tree.store]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | c :: cs, x :: r, ⟨h1, h2⟩, h3 => by
    replace h1 : (columnType? c).isSome = x.isLeft := h1
    rw [h3 c List.mem_cons_self] at h1
    have ih := stored_kept h2 fun c hc => h3 c (List.mem_cons_of_mem _ hc)
    cases x with
    | inr => cases h1
    | inl v =>
      funext i
      cases i with
      | zero => simp [FullRow.stored, FullRow.kept, GoogleSql.Tree.store]
      | succ i => simpa [FullRow.stored, FullRow.kept, GoogleSql.Tree.store] using congrFun ih i

theorem types_of : ∀ {l : List (String × GoogleSql.Tree.Col)} {ts : List GoogleSql.Core.SqlType}, l.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok ts →
    l.filterMap (·.2.type.sql?) = ts
  | [], _, h => by cases h; rfl
  | c :: l, ts, h => by
    simp only [List.mapM_cons, GoogleSql.Tree.bind_ok] at h
    obtain ⟨t, h1, us, h2, h3⟩ := h
    cases h3
    rw [List.filterMap_cons, GoogleSql.Tree.sqlType_ok h1, types_of h2]

theorem owner_unique {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b m}, a ∈ l → b ∈ l → m ∈ f a → m ∈ f b → a = b
  | x :: l, h, a, b, m, ha, hb, h1, h2 => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, h3, h4⟩ := List.nodup_append.1 h
    rcases List.mem_cons.1 ha with e1 | ha <;> rcases List.mem_cons.1 hb with e2 | hb
    · rw [e1, e2]
    · exact absurd rfl (h4 m (e1 ▸ h1) m (List.mem_flatMap.2 ⟨b, hb, h2⟩))
    · exact absurd rfl (h4 m (e2 ▸ h2) m (List.mem_flatMap.2 ⟨a, ha, h1⟩))
    · exact owner_unique h3 ha hb h1 h2

theorem all_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.filterMap f).length = l.length → ∀ a ∈ l, (f a).isSome = true
  | x :: l, h, a, ha => by
    have := List.length_filterMap_le f l
    rw [List.filterMap_cons] at h
    cases e : f x with
    | none => rw [e] at h; simp only [List.length_cons] at h; omega
    | some y =>
      rw [e] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [e]; rfl
      · exact all_some (by simpa using h) a ha

theorem each_imp {α β : Type} {P Q : α → β → Prop} (h : ∀ {a b}, P a b → Q a b) : ∀ {l : List α} {l' : List β}, GoogleSql.Core.Each P l l' → GoogleSql.Core.Each Q l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h h1, each_imp h h2⟩

theorem length_typed : ∀ l : List Schema.Column, (l.filterMap fun c => (columnType? c).map (c, ·)).length = (l.filterMap columnType?).length
  | [] => rfl
  | c :: l => by cases h : columnType? c <;> simp [h, length_typed l]

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- The names of the nodes of a delivered translation, those inside their scripts included, are apart. -/
theorem step_owns (h : step sha i = .done format toFile d) : d.trees.names.Nodup := by
  obtain ⟨cs, hc, -⟩ := run_contracts (step_done h)
  obtain ⟨L, hconv, -, -⟩ := step_stages h hc
  exact (GoogleSql.Tree.Stages.conv_ok hconv).1

/-- A name belongs to one node. -/
theorem step_owner (h : step sha i = .done format toFile d) {n m : CoreNode} (hn : n ∈ d.nodes) (hm : m ∈ d.nodes) (e : m.name = n.name) : m = n := by
  obtain ⟨f, _, _, hf, -, -, -, -, -, h3, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  exact GoogleSql.Tree.unique_of_nodup (f := CoreNode.name) (by rw [h3]; exact (Adapter.targetClosure_sound _ _ _ hcl).1) hm hn e

/-- What a node leaves is made by its own statements, in every case. -/
theorem step_left (h : step sha i = .done format toFile d) : ∀ n ∈ d.nodes, ∀ p : String → GoogleSql.Core.Branch, ∀ m ∈ n.source.left n.name,
    ∃ y ∈ n.source.nodes n.name (p n.name), y.name = m := by
  intro n hn p m hm
  obtain ⟨cs, hc, -⟩ := run_contracts (step_done h)
  obtain ⟨L, hconv, -, -⟩ := step_stages h hc
  obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  cases hs : n.source with
  | single v s => rw [hs] at hm; exact ⟨_, List.mem_singleton_self _, (List.mem_singleton.1 hm).symm⟩
  | cached s => rw [hs] at hm; exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (List.mem_singleton.1 hm).symm⟩
  | script ns outs => rw [hs] at hm; exact GoogleSql.Tree.stagesConv_left hsc (n.name, n.source) (List.mem_map_of_mem hn) ns outs hs m hm
  | update c u r w =>
    obtain ⟨y, hy, h1, h2, -⟩ := step_made h n hn (by rw [hs]; exact nofun) p
    rw [hs] at hm hy h2
    exact ⟨y, hy, (h1.trans h2).trans (List.mem_singleton.1 hm).symm⟩

theorem step_state (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) {n : CoreNode} (hn : n ∈ d.nodes)
    (hu : n.source.isUpdate = true) {p : String → GoogleSql.Core.Branch} (hp : (p n.name).present = true) :
    ∃ t ∈ d.inputs ++ d.present p, t.table = n.name ∧ (d.caseDecls cs p).tables n.name = some (layout t) ∧ (layout t).types = n.columns.map (·.2) ∧
      ∀ c ∈ t.columns, (columnType? c).isSome = true := by
  obtain ⟨L, hconv, -, hcase⟩ := step_stages h hc
  obtain ⟨hnd, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  obtain ⟨f, _, _, hf, _, _, _, _, _, _, _, ⟨L', hconv', hL⟩, _⟩ := run_facts (step_done h)
  cases hf.contracts.symm.trans hc
  cases hconv.symm.trans hconv'
  -- the converted node of that name
  have hs : n.name ∈ (L.filter (·.hasState)).map (·.name) := by
    rw [GoogleSql.Tree.stagesConv_states hsc]
    exact List.mem_map.2 ⟨(n.name, n.source), List.mem_filter.2 ⟨List.mem_map_of_mem hn, hu⟩, rfl⟩
  cases hfind : L.find? fun x => x.name = n.name ∧ x.hasState with
  | none =>
    obtain ⟨x, hx, hx1⟩ := List.mem_map.1 hs
    obtain ⟨hx, hx2⟩ := List.mem_filter.1 hx
    have := List.find?_eq_none.1 hfind x hx
    simp [hx1, hx2] at this
  | some x =>
    have hx := List.find?_some hfind
    simp only [decide_eq_true_eq] at hx
    have hm := List.mem_of_find?_eq_some hfind
    have hcols : x.cols = n.columns := by
      have : (x.name, x.cols, x.stage) ∈ d.nodes.map fun n => (n.name, n.columns, n.stage) := by rw [hL]; exact List.mem_map_of_mem hm
      obtain ⟨m, hm', e⟩ := List.mem_map.1 this
      simp only [Prod.mk.injEq] at e
      rw [← step_owner h hn hm' (e.1.trans hx.1)]
      exact e.2.1.symm
    have ht : (d.caseDecls f.contracts p).tables n.name = some (GoogleSql.Tree.layoutOf x.cols) := by
      rw [← hcase p]
      simp only [GoogleSql.Tree.caseDecls, hfind, hp, ↓reduceIte]
      rfl
    have ht' := ht
    simp only [Delivered.caseDecls, treeDecls] at ht'
    obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 ht'
    refine ⟨t, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, h2 ▸ ht, by rw [h2, hcols]; rfl, all_some ?_⟩
    have a := congrArg (·.names.length) h2
    have b := congrArg (·.types.length) h2
    simp only [layout, GoogleSql.Tree.layoutOf, List.length_map, modelColumns] at a b
    have := length_typed t.columns
    omega

/-- The rows of the table of an update, before a run in which it is there, are as they were stored. -/
theorem step_fits (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) {n : CoreNode} (hn : n ∈ d.nodes)
    (hu : n.source.isUpdate = true) {p : String → GoogleSql.Core.Branch} (hp : (p n.name).present = true) {all : List GoogleSql.Core.Contract}
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) (hf : (d.declsAt all p).Fits F.kept) :
    GoogleSql.Tree.Fits (n.columns.map (·.2)) (F.stored n.name) := by
  obtain ⟨t, ht, e, h1, h2, h3⟩ := step_state h hc hn hu hp
  obtain ⟨u, h4, h5⟩ := treeDecls_fits hf cs n.name _ (show (d.caseDecls cs p).core.tables n.name = some (layout t).types by
    simp only [GoogleSql.Tree.Decls.core, h1, Option.map_some])
  obtain ⟨rows, h6, h7⟩ := hF t ht
  refine fits_state h4 (fun r hr => h2 ▸ h5 r hr) fun rows' h8 r hr => stored_kept (h7 r ?_) h3
  rw [e, h8] at h6
  cases h6; exact hr

/-! ## The comparison -/

/-- 意味: ノード `raw` の文が書くほかのテーブルのうち、前からあるものの名前。 -/
def besideOf (raw : RawNode) (tables : List Schema.Table) : List String := (besideTables raw tables).map (·.name)

/-- 意味: スクリプトの前に分かっている名前が、依存先のもののほかは、文が書いてよい、前からあるテーブルのものだけで、その列に配列が無いこと。 -/
theorem besideTables_stored {raw : RawNode} {tables : List Schema.Table} {t : GoogleSql.Tree.ScopeTable} (ht : t ∈ besideTables raw tables) :
    (t.cols.filterMap (·.2.sql?)).all GoogleSql.Core.SqlType.storedAsIs = true ∧ t.name ∈ raw.beside := by
  obtain ⟨u, hu, h⟩ := List.mem_filterMap.1 ht
  unfold writable? at h
  split at h
  · rename_i hall
    cases h
    refine ⟨List.all_eq_true.2 fun ty hty => ?_, by simpa using (List.mem_filter.1 hu).2⟩
    obtain ⟨c, hc, h1⟩ := List.mem_filterMap.1 hty
    obtain ⟨⟨c', ty'⟩, hc', rfl⟩ := List.mem_map.1 hc
    cases (GoogleSql.Tree.plainTy_sql ty').symm.trans h1
    obtain ⟨c0, hc0, h2⟩ := List.mem_filterMap.1 hc'
    obtain ⟨ty0, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    cases h4
    have := List.all_eq_true.1 hall _ hc0
    simp only [Bool.and_eq_true, h3, Option.any_some] at this
    exact this.2
  · cases h

theorem lookup_there {β : Type} {f : GoogleSql.Tree.ScopeTable → β} {m : String} : ∀ {l : List GoogleSql.Tree.ScopeTable} {rest : List (String × β)} {b : β},
    ((l.map fun t => (t.name, f t)) ++ rest).lookup m = some b → (∃ t ∈ l, t.name = m ∧ f t = b) ∨ rest.lookup m = some b
  | [], _, _, h => .inr h
  | t :: l, rest, b, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons] at h
    split at h
    · rename_i e
      cases h; exact .inl ⟨t, List.mem_cons_self, (beq_iff_eq.1 e).symm, rfl⟩
    · exact (lookup_there h).imp_left fun ⟨u, hu, h⟩ => ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem lookup_self {m : String} {rest : List (String × String)} : ∀ {l : List GoogleSql.Tree.ScopeTable}, (∃ t ∈ l, t.name = m) →
    ((l.map fun t => (t.name, t.name)) ++ rest).lookup m = some m
  | [], h => absurd h (by simp)
  | t :: l, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    split
    · rename_i e; rw [beq_iff_eq.1 e]
    · rename_i e
      obtain ⟨u, hu, h⟩ := h
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [h, beq_self_eq_true] at e; cases e
      · exact lookup_self ⟨u, hu, h⟩

/-- A script that knows no table of its own yet starts well: the tables it may change have no array column. -/
theorem right_beside {raw : RawNode} {moved : List String} {tables : List Schema.Table} {T : GoogleSql.Tree.Tables} {its} {start : GoogleSql.Tree.Names}
    (ht : start.types = (startOf raw moved tables).names.types) (hc : start.cur = (startOf raw moved tables).names.cur)
    (hits : ∀ m ∈ besideOf raw tables, its.lookup m = none) : start.Right T its := by
  refine GoogleSql.Tree.right_start (n := raw.name) fun m ts h => .inr ?_
  rw [ht] at h
  rcases lookup_there h with ⟨t, h1, rfl, rfl⟩ | h
  · refine ⟨?_, hits _ (List.mem_map_of_mem h1), (besideTables_stored h1).1⟩
    rw [hc]; exact lookup_self ⟨t, h1, rfl⟩
  · cases h

/-- An update starts well: its own table has the rows that were stored, and the others have no array column. -/
theorem right_update {raw n0 : RawNode} {moved : List String} {tables : List Schema.Table} {T : GoogleSql.Tree.Tables} {its} {own : GoogleSql.Tree.ScopeTable} {texts : List String}
    (hn : n0.name = raw.name) (hf : GoogleSql.Tree.Fits (own.cols.filterMap (·.2.sql?)) (T raw.name)) (hown : its.lookup raw.name = none)
    (hits : ∀ m ∈ besideOf raw tables, its.lookup m = none) : (updateScript n0 (startOf raw moved tables) own texts).start.Right T its := by
  have hc : (updateScript n0 (startOf raw moved tables) own texts).start.cur = (raw.name, raw.name) :: (startOf raw moved tables).names.cur := by
    simp [updateScript, hn, GoogleSql.Tree.Scope.names, GoogleSql.Tree.Scope.start, GoogleSql.Tree.Scope.table?]
  have ht : (updateScript n0 (startOf raw moved tables) own texts).start.types = (raw.name, own.cols.filterMap (·.2.sql?)) :: (startOf raw moved tables).names.types := by
    simp [updateScript, hn, GoogleSql.Tree.Scope.names, GoogleSql.Tree.Scope.start, GoogleSql.Tree.Scope.table?]
  refine GoogleSql.Tree.right_start (n := raw.name) fun m ts h => ?_
  rw [hc]
  rw [ht, List.lookup_cons] at h
  split at h
  · rename_i e
    cases h; cases beq_iff_eq.1 e
    exact .inl ⟨rfl, by simp, hown, hf⟩
  · rename_i e
    rcases lookup_there h with ⟨t, h1, rfl, rfl⟩ | h
    · refine .inr ⟨?_, hits _ (List.mem_map_of_mem h1), (besideTables_stored h1).1⟩
      rw [List.lookup_cons, e]; exact lookup_self ⟨t, h1, rfl⟩
    · cases h

/-- What a node sends in a case, and the nodes it was turned into. -/
theorem node_piece (h : step sha i = .done format toFile d) {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {sql : String}
    {snap : Bool} {n : CoreNode} (hn : n ∈ d.nodes) (hname : raw.name = n.name) (ho : Origin snap desk ages tables moved raw sql n.source) (b : GoogleSql.Core.Branch) :
    ∃ w, Sends desk ages tables moved raw n.source b w ∧ (∀ outs, w.outs? = some outs → outs.map (·.2) = n.source.left n.name) ∧
      ∀ T, (n.source.isUpdate = true → b.present = true → GoogleSql.Tree.Fits (n.columns.map (·.2)) (T n.name)) →
        GoogleSql.Tree.Turned T (n.source.names n.name ++ besideOf raw tables) (n.source.nodes n.name b) w := by
  have made := fun hne => step_made h n hn hne fun _ => ⟨false, false⟩
  rw [← hname] at made ⊢
  cases hs : n.source with
  | single v s =>
    rw [hs] at ho
    generalize hS : GoogleSql.Tree.Stage.single v s = S at ho
    obtain ⟨_, ho⟩ := ho
    cases ho with
    | only hq hk hi hj hg hp hm =>
      obtain ⟨rfl, rfl⟩ := GoogleSql.Tree.Stage.single.inj hS
      obtain ⟨s, cs, ms, h1, h2, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hg
      exact ⟨_, .script (.table hi hp hj hm) h1 (scriptNodes_length h2) h2 (GoogleSql.Tree.nodes_together h2) hap hpl, fun _ e => (by cases e; rfl), fun T _ => .script h2 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)⟩
    | query hq => rw [← hS]; exact ⟨_, .query (.inl hq) rfl, fun _ e => (by cases e), fun T _ => .query⟩
    | view _ hk => rw [← hS]; exact ⟨_, .query (.inr hk) rfl, fun _ e => (by cases e), fun T _ => .query⟩
    | script | update | operation | keeps => cases hS
  | cached s => exact ⟨_, .cached rfl, fun _ e => (by cases e), fun T _ => .query⟩
  | script ns outs =>
    rw [hs] at ho
    generalize hS : GoogleSql.Tree.Stage.script ns outs = S at ho
    obtain ⟨_, ho⟩ := ho
    cases ho with
    | query | view => rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> cases hS.trans e
    | only | update | keeps => cases hS
    | script hq hk hi hj hg hp hm =>
      obtain ⟨rfl, -⟩ := GoogleSql.Tree.Stage.script.inj hS.symm
      obtain ⟨s, cs, ms, h1, h2, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hg
      exact ⟨_, .script (.table hi hp hj hm) h1 (scriptNodes_length h2) h2 (GoogleSql.Tree.nodes_together h2) hap hpl, fun _ e => (by cases e; rfl), fun T _ => .script h2 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)⟩
    | operation hq hk hi hj hjobs ht hpl hown _ _ hm =>
      refine ⟨_, .operation hk hi hj hjobs ht hpl rfl hm, fun _ e => (by cases e; rfl), fun T _ => ?_⟩
      refine .tables ht (fun o ho => ?_) fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ho
      refine List.mem_filter.2 ⟨?_, h2⟩
      rcases List.mem_append.1 h1 with h1 | h1
      · unfold ownName? at h1
        split at h1
        · cases h1
        · exact List.mem_cons.2 (.inl (List.mem_singleton.1 h1))
      · exact List.mem_cons_of_mem _ h1
  | update c u rf rw' =>
    rw [hs] at ho made
    generalize hS : GoogleSql.Tree.Stage.update c u rf rw' = S at ho
    obtain ⟨_, ho⟩ := ho
    cases ho with
    | query | view => rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> cases hS.trans e
    | script | only | operation => cases hS
    | @update inc creation c s own columns texts u rf rw' hi hj hcr ho hm ht hu hcols hr hall _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := GoogleSql.Tree.Stage.update.inj hS.symm
      subst hcols
      -- the columns that the update reads its table with are those of the node
      have htypes : own.cols.filterMap (·.2.sql?) = n.columns.map (·.2) := by
        obtain ⟨y, hy, h1, h2, -, h3⟩ := made nofun
        have h2 : d.trees.final raw.name = GoogleSql.Core.after raw.name := h2
        have := List.all_eq_true.1 hm y hy
        rw [h1, h2] at this
        simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
        rw [← this]; exact types_of h3
      by_cases hrf : b.refresh = true ∧ inc.fullRefresh = .allowed
      · obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 (hall hrf.2)
        obtain ⟨-, ts, h1, hg⟩ := hr r rfl
        cases rw' with
        | none =>
          have hnodes : (GoogleSql.Tree.Stage.update c u (some r) none).nodes raw.name b = r := by simp [GoogleSql.Tree.Stage.nodes, hrf.1]
          obtain ⟨⟨s3, cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩, hf⟩ := hg
          rw [hnodes]
          exact ⟨_, .script (.refresh hi hrf.1 hrf.2 hj hcr ho h1 hf) h2 (scriptNodes_length h3) (by rw [hnodes]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T _ =>
            .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)⟩
        | some w =>
          obtain ⟨⟨s3, cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩, ⟨s4, cs', ms', h4, h5, -, -, -, -, -, -, -, -, hap', hpl', -⟩, hf⟩ := hg
          cases hb : b.present with
          | false =>
            have hnodes : (GoogleSql.Tree.Stage.update c u (some r) (some w)).nodes raw.name b = r := by simp [GoogleSql.Tree.Stage.nodes, hrf.1, hb]
            rw [hnodes]
            exact ⟨_, .script (.fresh hi hrf.1 hb hrf.2 hj hcr ho h1 hf) h2 (scriptNodes_length h3) (by rw [hnodes]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T _ =>
              .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)⟩
          | true =>
            have hnodes : (GoogleSql.Tree.Stage.update c u (some r) (some w)).nodes raw.name b = w := by simp [GoogleSql.Tree.Stage.nodes, hrf.1, hb]
            rw [hnodes]
            exact ⟨_, .script (.rebuild hi hrf.1 hb hrf.2 hj hcr ho h1 hf) h4 (scriptNodes_length h5) (by rw [hnodes]; exact h5) (GoogleSql.Tree.nodes_together h5) hap' hpl', fun _ e => (by cases e; rfl), fun T hT =>
              .script h5 fun its hits => right_update (texts := ts) rfl (htypes ▸ hT rfl rfl) (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm)⟩
      · have hnodes : (GoogleSql.Tree.Stage.update c u rf rw').nodes raw.name b = if b.present then u else c := by
          simp only [GoogleSql.Tree.Stage.nodes]
          split
          · rename_i hb
            cases rf with
            | none => rfl
            | some r => exact absurd ⟨hb, (hr r rfl).1⟩ hrf
          · rfl
        rw [hnodes]
        cases hb : b.present with
        | true =>
          obtain ⟨s2, cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hu
          refine ⟨_, .script (.update hi hrf hb hj hcr ho ht) h2 (scriptNodes_length h3) (by rw [hnodes, ite_eq_left hb]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T hT => ?_⟩
          simp only [↓reduceIte]
          refine .script h3 fun its hits => right_update rfl (htypes ▸ hT rfl rfl) (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm)
        | false =>
          obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hcr
          refine ⟨_, .script (.create hi hrf hb hj) h2 (scriptNodes_length h3) (by rw [hnodes, ite_eq_right (by simp [hb])]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T _ => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)
    | @keeps texts fading c s own u s2 hq hk _ hi hj hcr ho hm hu hf hw =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := GoogleSql.Tree.Stage.update.inj hS.symm
      -- the columns that the update reads its table with are those of the node
      have htypes : own.cols.filterMap (·.2.sql?) = n.columns.map (·.2) := by
        obtain ⟨y, hy, h1, h2, -, h3⟩ := made nofun
        have h2 : d.trees.final raw.name = GoogleSql.Core.after raw.name := h2
        have := List.all_eq_true.1 hm y hy
        rw [h1, h2] at this
        simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
        rw [← this]; exact types_of h3
      have hnodes : (GoogleSql.Tree.Stage.update c u none none).nodes raw.name b = if b.present then u else c := by
        simp only [GoogleSql.Tree.Stage.nodes]
        split <;> rfl
      rw [hnodes]
      cases hb : b.present with
      | true =>
        have hu' := hu
        obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hu
        refine ⟨_, .script (.again hk hi hb hj hw hcr ho hu' fun t ht => hf t (List.mem_append_right _ ht)) h2 (scriptNodes_length h3) (by rw [hnodes, ite_eq_left hb]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T hT => ?_⟩
        simp only [↓reduceIte]
        refine .script h3 fun its hits => right_update rfl (htypes ▸ hT rfl rfl) (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm)
      | false =>
        have hc' := hcr
        obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := hcr
        refine ⟨_, .script (.first hk hi hb hj hc' (fun t ht => hf t (List.mem_append_left _ ht)) hw) h2 (scriptNodes_length h3) (by rw [hnodes, ite_eq_right (by simp [hb])]; exact h3) (GoogleSql.Tree.nodes_together h3) hap hpl, fun _ e => (by cases e; rfl), fun T _ => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)

/-- **What is known of the tables a node is given**: those it reads are among them, none is its own, and each has the expiration of its declaration.

意味: ノード `n`（成果物では `raw`）の読み取りに渡した、依存先のテーブル `tables` について言えること。
* `aging` — 期限つきで宣言されたテーブルと同じ名前のものは、その期限か、どの行も消えうるという期限を持つ
* `read` — ノードの処理が読むテーブルは、どれも `tables` にある
* `named` — どれも、成果物の宣言する依存先で、ノード自身ではない
* `sole` — 1 つのテーブルについての宣言は、`tables` に 1 通りしか無い
* `shown` — どの表の列も、渡されたスキーマの宣言か、それより前のノードの処理が作る列である
* `loose` — 文と文の間で内容が変わりうるテーブルは、実行の間に書いたノードのほかに誰も変えないとするもの（`Delivered.steady`）ではない -/
structure Given (i : StepInput) (d : Delivered) (raw : RawNode) (n : CoreNode) (tables : List Schema.Table) : Prop where
  aging : Aging i tables
  sole : Sole tables
  shown : ShownTables i (d.trees.before n.name) tables
  read : ∀ t ∈ n.reads, t ∈ tables.map (·.table)
  named : ∀ t ∈ tables.map (·.table), t ∈ raw.declaredDeps ∧ t ≠ raw.name
  loose : ∀ w ∈ raw.shared, w ∉ d.steady

/-- 意味: 渡された変換のノード `n` が、場合 `b` に実行するものが `w` であること。成果物にあるそのノードの SQL と、枠組みが送るジョブの文字列から来る（`Origin`、`Sends`）。渡したテーブルについては、`Given` が言える。 -/
def FromArtifact (i : StepInput) (d : Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List ContractDecl) (n : CoreNode) (b : GoogleSql.Core.Branch) (w : Work) : Prop :=
  ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql tables snap, queryOf cs raw = .ok sql ∧ Given i d raw n tables ∧
    Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source ∧
    Sends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw n.source b w

/-- **What the nodes send, piece by piece**, before anything is said about the tables that are there.

意味: 渡された変換の、場合 `p` のノードごとの、実行するものと、それを直したノード `xs` があること。`xs` は、変換が渡した木をちょうど成し、どの入力についても、比べる前提（`NodeWork.Apart`）を満たす。 -/
theorem step_pieces (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) :
    ∃ rep ds ws, ∃ xs : List NodeWork, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      GoogleSql.Core.Each (fun n w => FromArtifact i d rep ds cs n (p n.name) w) d.nodes ws ∧ xs.map (·.work) = ws ∧ xs.flatMap (·.nodes) = d.trees.nodes p ∧
      xs.flatMap (·.names) = d.trees.names ∧ (∀ x ∈ xs, ∀ m ∈ x.beside, m ∉ d.trees.names) ∧ (∀ x ∈ xs, ∃ n ∈ d.nodes, x.nodes = n.source.nodes n.name (p n.name)) ∧
      ∀ (all : List GoogleSql.Core.Contract) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt all p).Fits F.kept → ∀ x ∈ xs, x.Apart F.stored d.trees.hides := by
  obtain ⟨rep, ds, cs', -, hrep, hds, hc', hn⟩ := node_facts h
  cases hc'.symm.trans hc
  -- one node after the other
  have pick : ∀ l : List CoreNode, (∀ n ∈ l, n ∈ d.nodes) → ∃ ws, GoogleSql.Core.Each (fun n w => FromArtifact i d rep ds cs n (p n.name) w ∧
      (∀ outs, w.outs? = some outs → outs.map (·.2) = n.source.left n.name) ∧ ∃ bs : List String, (∀ m ∈ bs, m ∉ d.trees.names) ∧ ∀ T, (n.source.isUpdate = true → (p n.name).present = true → GoogleSql.Tree.Fits (n.columns.map (·.2)) (T n.name)) →
        GoogleSql.Tree.Turned T (n.source.names n.name ++ bs) (n.source.nodes n.name (p n.name)) w) l ws := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], trivial⟩
    | cons n l ih =>
      intro hl
      obtain ⟨ws, h1⟩ := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
      have hnd := hl n List.mem_cons_self
      obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, a4, ⟨aw, a5⟩, -, a7, a8, a9, -, -, -, -, a6, a10, a11⟩ := hn n hnd
      obtain ⟨w, b1, b2, b3⟩ := node_piece h hnd a2 a5 (p n.name)
      exact ⟨w :: ws, ⟨⟨raw, a1, a2, sql, tables, snap, a4, ⟨a9.1, a9.2, aw, a11.1, fun t ht => ⟨a7 t ht, a2 ▸ (a8 t (a7 t ht)).1⟩, a10⟩, a5, b1⟩, b2, besideOf raw tables, fun m hm => (by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
        exact (a6 _ (besideTables_stored ht).2).1), b3⟩, h1⟩
  obtain ⟨ws, hws⟩ := pick d.nodes fun _ h => h
  obtain ⟨hwork, hap⟩ := Bool.and_eq_true_iff.1 (step_checked h).apart
  -- the pieces
  have key : ∀ (l : List CoreNode) (ws : List Work), (∀ n ∈ l, n ∈ d.nodes) → GoogleSql.Core.Each (fun n w => FromArtifact i d rep ds cs n (p n.name) w ∧
      (∀ outs, w.outs? = some outs → outs.map (·.2) = n.source.left n.name) ∧ ∃ bs : List String, (∀ m ∈ bs, m ∉ d.trees.names) ∧ ∀ T, (n.source.isUpdate = true → (p n.name).present = true → GoogleSql.Tree.Fits (n.columns.map (·.2)) (T n.name)) →
        GoogleSql.Tree.Turned T (n.source.names n.name ++ bs) (n.source.nodes n.name (p n.name)) w) l ws →
      ∃ xs : List NodeWork, xs.map (·.work) = ws ∧ xs.flatMap (·.nodes) = l.flatMap (fun n => n.source.nodes n.name (p n.name)) ∧
        xs.flatMap (·.names) = l.flatMap (fun n => n.source.names n.name) ∧ (∀ x ∈ xs, ∀ m ∈ x.beside, m ∉ d.trees.names) ∧ (∀ x ∈ xs, ∃ n ∈ d.nodes, x.nodes = n.source.nodes n.name (p n.name)) ∧
        ∀ (all : List GoogleSql.Core.Contract) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt all p).Fits F.kept → ∀ x ∈ xs, x.Apart F.stored d.trees.hides := by
    intro l
    induction l with
    | nil => intro ws _ he; cases ws with
      | nil => exact ⟨[], rfl, rfl, rfl, nofun, nofun, fun _ _ _ _ _ => nofun⟩
      | cons => exact he.elim
    | cons n l ih =>
      intro ws hl he
      cases ws with
      | nil => exact he.elim
      | cons w ws =>
        obtain ⟨⟨-, hfin, bs, hbs, hT⟩, he⟩ := he
        obtain ⟨xs, e1, e2, e3, e5, e6, e4⟩ := ih ws (fun m hm => hl m (List.mem_cons_of_mem _ hm)) he
        have hn := hl n List.mem_cons_self
        refine ⟨⟨n.source.names n.name, bs, n.source.nodes n.name (p n.name), w⟩ :: xs, by rw [List.map_cons, e1], by rw [List.flatMap_cons, List.flatMap_cons, e2],
          by rw [List.flatMap_cons, List.flatMap_cons, e3], fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hbs) (e5 x), fun x hx => (List.mem_cons.1 hx).elim (fun h => ⟨n, hn, h ▸ rfl⟩) (e6 x), fun all U F hF hf x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · have made := fun (y : GoogleSql.Tree.Node) (hy : y ∈ n.source.nodes n.name (p n.name)) => GoogleSql.Tree.Stage.nodes_made n.name (p n.name) n.source y.name (List.mem_map_of_mem hy)
          refine ⟨hT _ fun hu hp => step_fits h hc hn hu hp hF hf, fun y hy => GoogleSql.Tree.Stage.made_names _ _ _ (made y hy), fun o e m hm => ?_, fun o e y hy hne => ?_, fun y hy => ?_⟩
          · rw [hfin o e] at hm
            obtain ⟨y, hy, rfl⟩ := step_left h n hn p m hm
            exact GoogleSql.Tree.Stage.made_names _ _ _ (made y hy)
          · rw [hfin o e] at hne
            refine List.any_eq_true.2 ⟨(n.name, n.source), List.mem_map_of_mem hn, ?_⟩
            simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true]
            exact ⟨made y hy, hne⟩
          · exact List.all_eq_true.1 (List.all_eq_true.1 hap (n.name, n.source) (List.mem_map_of_mem hn)) y (GoogleSql.Tree.Stage.nodes_every _ _ _ y hy)
        · exact e4 all U F hF hf x hx
  obtain ⟨xs, e1, e2, e3, e5, e6, e4⟩ := key d.nodes ws (fun _ h => h) hws
  exact ⟨rep, ds, ws, xs, hrep, hds, each_imp (fun h => h.1) hws, e1, by rw [e2, Delivered.trees, GoogleSql.Tree.Stages.nodes, List.flatMap_map],
    by rw [e3, Delivered.trees, GoogleSql.Tree.Stages.names, List.flatMap_map], e5, e6, e4⟩

/-- The target is no name inside a script. -/
theorem step_target_shown (h : step sha i = .done format toFile d) : d.trees.hides (d.trees.final d.target) = false := by
  obtain ⟨rep, ds, cs', -, hrep, hds, hc', facts⟩ := node_facts h
  have hnd := step_owns h
  obtain ⟨n, hn, hnt⟩ := List.mem_map.1 (step_checked h).target
  rw [← hnt]
  refine Bool.eq_false_iff.2 fun hh => ?_
  obtain ⟨x, hx, hx1⟩ := List.any_eq_true.1 hh
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true] at hx1
  have hne := step_target_own h n hn hnt
  obtain ⟨y, hy, hy1, hy2, -⟩ := step_made h n hn hne fun _ => ⟨false, false⟩
  have h1 := GoogleSql.Tree.Stage.made_names _ _ _ (GoogleSql.Tree.Stage.nodes_made n.name _ n.source _ (List.mem_map_of_mem hy))
  rw [hy1] at h1
  have : m = n := by
    rw [Delivered.trees, GoogleSql.Tree.Stages.names, List.flatMap_map] at hnd
    exact owner_unique hnd hm hn (GoogleSql.Tree.Stage.made_names _ _ _ hx1.1) h1
  subst this
  refine hx1.2 ?_
  rw [hy2]
  cases hs : m.source with
  | single | cached => exact List.mem_singleton_self _
  | update => exact List.mem_singleton_self _
  | script ns outs =>
    rw [hs] at hne
    cases hl : outs.lookup m.name with
    | none => exact absurd hl hne
    | some v =>
      obtain ⟨raw, -, _, -, a2, -, -, -, -, _, _, -, ⟨-, a5⟩, -⟩ := facts m hn
      have e : v = m.name := by
        rw [hs] at a5
        exact (a5.own (by rw [a2]; exact hl)).trans a2
      exact e ▸ List.mem_map.2 ⟨_, GoogleSql.Tree.pair_of_lookup hl, rfl⟩

/-- **The delivered trees permit what the statements of this run permit.**

題名: 渡された変換のどのノードも、枠組みが送る文が許す結果を、ちょうど許す

どの場合にも、閉包のノードを順に、文のまま実行したとき（`Works.Leaves`）に許される対象の行と、渡された変換の木が許す対象の行（`Delivered.Ev`）は、
同じである。エラーが許されるのも、同じときである。文のままの実行では、スクリプトは文を 1 つずつ実行し、後のノードが読むのは、スクリプトが
残したテーブルの内容だけである。操作は、いくつものテーブルを残すことも、何も残さないこともある。`step_preserved` と合わせると、形式モデルで成り立つことは、送る文の許すどの実行でも成り立つ。

送る文とは、古い分割の行が期限で消えるテーブルを、ノードが読むか作るときは、行が消えることを書き加えた文である（`losing`、`Script.commands`）。
プロジェクトのほかの要素も書くテーブルの行を変える文は、その時点の行の写しを作る文と、写しを変える文に替えてある（`Tree.onCopies`）。

書き加える前の、読んだとおりの文の並びとの関係は、`step_meanwhile` が述べる（行がどこで消え、ほかの者がテーブルを変えても、読んだ並びの結果が、書き加えた並びに許される向き）。

述べていないこと: 書き加えた並びの許す結果が、どれも、読んだ並びの結果であること。起きるエラーの種類。解析木の意味が GoogleSQL の意味であること。枠組みが、実際にその文字列を送ること。行も列も変えないために
読み飛ばした文が成功すること。変数と、SQL で定義した関数を、文を読むときに本体に置き換えることが、意味を変えないこと。文の並びは、制御文、`EXECUTE IMMEDIATE`、
手続きの呼び出し、`ROLLBACK`、宣言された外部の処理を書き直した後のものである。その書き直しについては、分岐を `Control.flat_permits` が、繰り返しを
`Control.loops_ok` が、`ROLLBACK` を `WrittenItems.rollback` が述べる。条件と `INTO` のために書いた文は、形を確かめる（`item_aimed`、`item_into`）。ほかと、これらをつなぐことは信頼する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `ws` — ノードごとに実行するもの
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `U` — 値の意味を持たない列の値
* `F` — すべての列を持つ、実行の前のテーブル -/
theorem step_statements (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) :
    ∃ rep ds ws, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      GoogleSql.Core.Each (fun n w => FromArtifact i d rep ds cs n (p n.name) w) d.nodes ws ∧
      ∀ (all : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt all p).Fits F.kept →
        (∀ t, d.Ev cs p E F (.ok t) ↔ GoogleSql.Tree.Works.Leaves F.stored (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) ws (d.trees.final d.target) (.ok t)) ∧
        ((∃ e, d.Ev cs p E F (.error e)) ↔ ∃ e, GoogleSql.Tree.Works.Leaves F.stored (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) ws (d.trees.final d.target) (.error e)) := by
  obtain ⟨rep, ds, ws, xs, hrep, hds, hws, e1, hnodes, e3, e5, -, e4⟩ := step_pieces h hc p
  refine ⟨rep, ds, ws, hrep, hds, hws, fun all E U F hF hf => ?_⟩
  have := GoogleSql.Tree.works_nodes (M := fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (fun n => case_helpers d cs p E n) (e4 all U F hF hf) (e3 ▸ step_owns h)
    (fun x hx m hm => by rw [e3]; exact e5 x hx m hm) (step_target_shown h) (by simpa using (Bool.and_eq_true_iff.1 (step_checked h).apart).1)
  rw [hnodes, e1] at this
  exact this

end

end Flowtract.Translate
