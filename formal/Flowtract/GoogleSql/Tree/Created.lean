import Flowtract.GoogleSql.Tree.Read
/-!
# Flowtract.GoogleSql.Tree.Created — the statement a tool writes around a query

A tool sends the query of a node inside a statement that it writes from the settings: `CREATE OR REPLACE TABLE … PARTITION BY … OPTIONS (…) AS query`. The whole
statement is given to the analyzer, so that a setting that is no valid SQL is refused like any other statement. The meaning of the node is that of the query; what the settings
mean is read from the settings (`Adapter.RawNode`), which have rules of their own for the values.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto

/-- 意味: 答えの中で、CREATE TABLE … AS の文がある場所。 -/
def createdPath : List String :=
  ["resolved_statement", "resolved_create_statement_node", "resolved_create_table_stmt_base_node", "resolved_create_table_as_select_stmt_base_node",
    "resolved_create_table_as_select_stmt_node", "parent"]

/-- 意味: 答え `m` の、項目の並び `path` をたどった先のメッセージを、`f` で替えたもの。その先に、ただ 1 つのメッセージが無ければ、答えのまま。 -/
def mapAt (f : Msg → Msg) : List String → Msg → Msg
  | [], m => f m
  | p :: ps, .mk t fs => .mk t (fs.map fun x => if x.1 = p then (x.1, match x.2 with | [.msg y] => [.msg (mapAt f ps y)] | vs => vs) else x)

/-- `default_rounding_mode` stays, because it says what the statement does with the values.

意味: ツールが設定から書いた CREATE TABLE … AS の文の答えから、`OPTIONS` の設定を除いたもの。既定の丸め方は残す。ほかの設定の値と意味は、設定そのものから読む。 -/
def undecorated (m : Msg) : Msg :=
  mapAt (fun | .mk t fs => .mk t (fs.filterMap fun x =>
    if x.1 = "option_list" then
      match x.2.filter fun | .msg o => o.get? "name" == some [.str "default_rounding_mode"] | _ => true with
      | [] => none
      | vs => some (x.1, vs)
    else some x)) (createdPath ++ ["parent"]) m

/-- 意味: 答えが CREATE TABLE … AS の文のものなら、その `OPTIONS` の設定の並び。ほかの答えでは空。 -/
def createOptions (m : Msg) : List Msg := (createdPath ++ ["parent", "option_list"]).foldl (fun ms p => ms.flatMap (msgsOf p)) [m]

/-- 意味: 解析した文に、設定 `name` が書かれていること。 -/
def hasOption (name : String) (m : Msg) : Bool := (createOptions m).any (·.get? "name" == some [.str name])

/-- The query of a table or a view under a contract stands twice in the analysed statement, once in the option `dbt_query` (`Adapter.contractOptions`).

意味: 答え `m` が、契約と比べるための設定 `dbt_query` を持つ文のものなら、`OPTIONS` を除いたもの。ほかは `m` のまま。 -/
def uncompared (m : Msg) : Msg := if hasOption "dbt_query" m then undecorated m else m

/-- 意味: CREATE TABLE … AS の文のうち、問い合わせのほかの部分。どれも、ツールが設定から書くもの。 -/
def createdParts : List String := ["parent", "partition_by_list", "cluster_by_list"]

/-- 意味: 問い合わせ文の答えにある項目。 -/
def queryParts : List String := ["output_column_list", "is_value_table", "query"]

/-- 意味: 答え `m` の、項目の並び `path` をたどった先のメッセージ。どの段でも、その項目がただ 1 つのメッセージで、ほかの項目がテーブルを名前で挙げないときに限る。 -/
def alone : List String → Msg → Option Msg
  | [], m => some m
  | p :: ps, .mk t fs =>
    if namesTable (.mk t fs) then none
    else if (tablesOfF (fs.filter (·.1 != p))).isEmpty then
      match fs.filter (·.1 == p) with
      | [(_, [.msg x])] => alone ps x
      | _ => none
    else none

/-- An answer of any other shape stays as it is, and the reading of a query refuses it.

意味: 答え `whole` が CREATE TABLE … AS の文のもので、知らない部分が無く、問い合わせのほかの部分がテーブルを読まなければ、その問い合わせだけの、問い合わせ文としての答え。
構文木は、そのまま添えておく。ほかの答えは、そのまま。どちらも、契約と比べるための設定を除いてから言う（`uncompared`）。 -/
def createdQuery (whole : Msg) : Msg :=
  let m := uncompared whole
  match alone createdPath m with
  | some (.mk t fs) =>
    if fs.all (fun f => createdParts.contains f.1 || queryParts.contains f.1) && !namesTable (.mk t fs) && (tablesOfF (fs.filter fun f => !queryParts.contains f.1)).isEmpty then
      .mk m.type (("resolved_statement", [.msg (.mk "googlesql.AnyResolvedStatementProto" [("resolved_query_stmt_node",
        [.msg (.mk "googlesql.ResolvedQueryStmtProto" (fs.filter fun f => queryParts.contains f.1))])])]) :: (m.get? syntaxField).toList.map (syntaxField, ·))
    else m
  | none => m

theorem tablesOfF_mem {c : Msg} : ∀ {fs : List (String × List Val)}, c ∈ tablesOfF fs ↔ ∃ f ∈ fs, c ∈ tablesOfV f.2
  | [] => by simp [tablesOfF]
  | (k, vs) :: rest => by simp [tablesOfF, tablesOfF_mem (fs := rest)]

theorem tablesOfF_split {c : Msg} {fs : List (String × List Val)} (p : String × List Val → Bool) (h : c ∈ tablesOfF fs)
    (hn : tablesOfF (fs.filter fun f => !p f) = []) : c ∈ tablesOfF (fs.filter p) := by
  obtain ⟨f, hf, hc⟩ := tablesOfF_mem.1 h
  cases hp : p f with
  | true => exact tablesOfF_mem.2 ⟨f, List.mem_filter.2 ⟨hf, hp⟩, hc⟩
  | false =>
    have : c ∈ tablesOfF (fs.filter fun f => !p f) := tablesOfF_mem.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hp]⟩, hc⟩
    rw [hn] at this; cases this

theorem alone_tables {c : Msg} : ∀ {ps : List String} {m b : Msg}, alone ps m = some b → c ∈ tablesOf m → c ∈ tablesOf b
  | [], m, b, h, hc => by cases h; exact hc
  | p :: ps, .mk t fs, b, h, hc => by
    unfold alone at h
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i he
        split at h
        · rename_i k x hx
          refine alone_tables h ?_
          rw [tablesOf, ite_eq_right hn, List.nil_append] at hc
          have := tablesOfF_split (fun f => f.1 == p) hc (by simpa [bne] using List.isEmpty_iff.1 he)
          rw [hx] at this
          simpa [tablesOfF, tablesOfV] using this
        · cases h
      · cases h

/-- 題名: テーブルを作る文の答えから取り出した問い合わせは、文の挙げるテーブルをすべて含む

契約と比べるための設定 `dbt_query` を持つ文では、それを除いた文について言う。除いた所のテーブルは、`dbtReasons` が確かめる。

変数:
* `m` — 解析器の答え
* `c` — その中の、テーブルを名前で挙げる所 -/
theorem createdQuery_tables {m : Msg} : ∀ c ∈ tablesOf (uncompared m), c ∈ tablesOf (createdQuery m) := by
  intro c hc
  unfold createdQuery
  dsimp only
  split
  · rename_i t fs h
    split
    · rename_i hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hf
      have := alone_tables h hc
      rw [tablesOf, ite_eq_right (by simp [hf.1.2]), List.nil_append] at this
      have := tablesOfF_split (fun f => queryParts.contains f.1) this hf.2
      simp only [tablesOf, tablesOfF, tablesOfV, List.mem_append, List.append_nil]
      exact .inr (.inl (.inr (.inr this)))
    · exact hc
  · exact hc

theorem lookup_mapped {α : Type} {k : String} {g : String × α → String × α} (hg : ∀ x, (g x).1 = x.1) (hk : ∀ v, g (k, v) = (k, v)) : ∀ fs : List (String × α), (fs.map g).lookup k = fs.lookup k
  | [] => rfl
  | (j, v) :: rest => by
    by_cases h : j = k
    · subst h; simp [hk, List.lookup]
    · have h1 : (k == j) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      have h2 : (k == (g (j, v)).1) = false := by rw [hg]; exact h1
      rw [List.map_cons, List.lookup, h2, List.lookup, h1]
      exact lookup_mapped hg hk rest

theorem syntaxOf_eq {m m' : Msg} (h : m.get? syntaxField = m'.get? syntaxField) : syntaxOf m = syntaxOf m' := by unfold syntaxOf oneMsg; rw [h]

theorem mapAt_syntax {f : Msg → Msg} {p : String} {ps : List String} (hp : p ≠ syntaxField) : ∀ m : Msg, syntaxOf (mapAt f (p :: ps) m) = syntaxOf m
  | .mk t fs => by
    refine syntaxOf_eq (lookup_mapped (fun x => ?_) (fun v => ?_) fs)
    · split <;> rfl
    · exact ite_eq_right fun e => hp e.symm

theorem attached_syntax (t : String) (v : List Val) (o : Option (List Val)) : (Msg.mk t (("resolved_statement", v) :: o.toList.map (syntaxField, ·))).get? syntaxField = o := by
  have hk : (syntaxField == "resolved_statement") = false := by decide
  cases o <;> simp [Msg.get?, Msg.fields, List.lookup, hk]

theorem undecorated_syntax (m : Msg) : syntaxOf (undecorated m) = syntaxOf m := mapAt_syntax (by decide) m

/-- 題名: テーブルを作る文の答えから取り出した問い合わせにも、同じ構文木が添えてある

変数:
* `m` — 解析器の答え -/
theorem createdQuery_syntax (m : Msg) : syntaxOf (createdQuery m) = syntaxOf m := by
  have hu : syntaxOf (uncompared m) = syntaxOf m := by
    unfold uncompared; split
    · exact undecorated_syntax m
    · rfl
  rw [← hu]
  unfold createdQuery
  generalize uncompared m = m
  extract_lets
  split
  · split
    · exact syntaxOf_eq (attached_syntax _ _ _)
    · rfl
  · rfl

/-- The syntax tree is all that the check of a name takes from the answer as a whole. -/
theorem TableNamed.moved {sql : String} {m m' c : Msg} (h : TableNamed sql m c) (e : syntaxOf m = syntaxOf m') : TableNamed sql m' c := by
  have hm : marks m = marks m' := by unfold marks; rw [e]
  have : tableCandidates sql m c = tableCandidates sql m' c := by unfold tableCandidates writtenTables writtenLikes; rw [hm]
  unfold TableNamed at h ⊢
  rwa [← this]

theorem lookup_filter {α : Type} {k : String} {p : String × α → Bool} (hp : ∀ v, p (k, v) = true) : ∀ fs : List (String × α), (fs.filter p).lookup k = fs.lookup k
  | [] => rfl
  | (j, v) :: rest => by
    by_cases h : j = k
    · subst h; simp [hp, List.lookup]
    · have hk : (k == j) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      cases hj : p (j, v) <;> simp [hj, List.lookup, hk, lookup_filter hp rest]

/-- 題名: テーブルを作る文の答えから取り出した問い合わせは、文の出力の列と問い合わせを、そのまま持つ

取り出せない答えは、契約と比べるための設定 `dbt_query` を除くほかは、変わらない。取り出すときに落とすのは、文のほかの部分、つまり、テーブルの名前、分割とクラスタ化、OPTIONS、列の宣言とキーである。それらを断る理由は、ここには残らない。

変数:
* `m` — 解析器の答え -/
theorem createdQuery_keeps (m : Msg) : createdQuery m = uncompared m ∨
    ∃ s a q, alone createdPath (uncompared m) = some s ∧ (createdQuery m).get? "resolved_statement" = some [.msg a] ∧ a.get? "resolved_query_stmt_node" = some [.msg q] ∧
      ∀ k ∈ queryParts, q.get? k = s.get? k := by
  unfold createdQuery
  dsimp only
  split
  · rename_i t fs h
    split
    · exact .inr ⟨_, _, _, h, rfl, rfl, fun k hk => lookup_filter (p := fun f => queryParts.contains f.1) (fun _ => List.contains_iff_mem.2 hk) fs⟩
    · exact .inl rfl
  · exact .inl rfl

/-! ## The columns of an enforced contract of dbt

dbt-bigquery 1.12.5 (`assert_columns_equivalent`, `get_column_schema_from_query`, `BigQueryColumn.flatten`, `BigQueryColumn.data_type`) compares what BigQuery answers about two queries: the number
of the columns, their names, upper and lower case included, and their types. The order does not count. A column of type STRUCT is replaced by its fields, and whether it was repeated is lost
there. A length, a precision and the elements of a RANGE are not compared. Both lists come from the analyzer (`Adapter.contractOptions`). -/

/-- 意味: 名前 `path`、型 `t` の列を、dbt が契約と比べるときの、列の名前と型の並びにしたもの。STRUCT の列は、そのフィールドの並びにし、STRUCT の配列も同じに扱う。

例: `s` の `STRUCT<a INT64, b STRING>` は、`s.a` の INT64 と `s.b` の STRING。 -/
def dbtLeaves (path : String) : Ty → List (String × Ty)
  | .struct fs => fields path fs
  | .array (.struct fs) => fields path fs
  | .range _ => [(path, .simple "RANGE")]
  | .array (.range _) => [(path, .array (.simple "RANGE"))]
  | t => [(path, t)]
where
  fields (path : String) : List (String × Ty) → List (String × Ty)
    | [] => []
    | (n, t) :: rest => dbtLeaves (path ++ "." ++ n) t ++ fields path rest

/-- 意味: 解析した文の設定 `name` の値が STRUCT なら、そのフィールドの名前と型。 -/
def optionFields? (name : String) (m : Msg) : Option (List (String × Ty)) := do
  let o ← (createOptions m).find? (·.get? "name" == some [.str name])
  let x ← (← oneMsg o "value").fields.findSome? fun | (_, [.msg x]) => some x | _ => none
  match (ty.parse (← oneMsg (← oneMsg x "parent") "type")).toOption with
  | some (.struct fs) => some fs
  | _ => none

/-- 意味: クエリの列 `query` と契約の列 `contract` の違いを述べた文。dbt がするように比べ、違いが無ければ空。 -/
def dbtDifferences (query contract : List (String × Ty)) : List String :=
  let q := query.flatMap fun x => dbtLeaves x.1 x.2
  let c := contract.flatMap fun x => dbtLeaves x.1 x.2
  let missing (a b : List (String × Ty)) := (a.map (·.1)).filter fun n => (b.lookup n).isNone
  let shown (t : Ty) := (t.sql?.map (·.text)).getD t.show
  let list (what : String) (ns : List String) := if ns.isEmpty then "" else "; " ++ what ++ ": " ++ ", ".intercalate ns
  if q.length != c.length then
    ["the query has " ++ toString q.length ++ " columns and the enforced contract " ++ toString c.length ++
      (if q.length == query.length && c.length == contract.length then "" else " (each field of a STRUCT counted)") ++
      list "not in the contract" (missing q c) ++ list "not in the query" (missing c q)]
  else
    (missing c q).map (fun n => "the query has no column with the name " ++ n ++ " of the enforced contract (upper and lower case count)") ++
    (if (missing c q).isEmpty then (missing q c).map fun n => "the enforced contract has no column with the name " ++ n ++ " of the query (upper and lower case count)" else []) ++
    q.filterMap fun x => match c.lookup x.1 with
      | some t => if t == x.2 then none else some ("the column " ++ x.1 ++ " has the type " ++ shown x.2 ++ " in the query and " ++ shown t ++ " in the enforced contract")
      | none => none

/-- Where one of the two lists cannot be read, nothing is known of the comparison, and the statement is refused.

意味: 解析した文に契約の列（設定 `dbt_contract`）があるとき、クエリの列との違いのために断る理由。クエリの列は、設定 `dbt_query` のフィールド。 -/
def contractReasons (m : Msg) : List ReadRefusal :=
  if !hasOption "dbt_contract" m then [] else
  match optionFields? "dbt_contract" m, optionFields? "dbt_query" m with
  | some c, some q => (dbtDifferences q c).map .enforced
  | _, _ => [.enforced "Flowtract cannot read the columns of the query or of the enforced contract from the analyzer's answer, so that it is not known whether they agree"]

/-- 意味: 契約と比べるために文に書き足した設定（`Adapter.contractOptions`）のために、文 `sql` を断る理由。答え `m` の、書き足した所にあるテーブルの名前の書き方と、契約との違い。 -/
def dbtReasons (sql : String) (m : Msg) : List ReadRefusal :=
  (if hasOption "dbt_query" m then tableReasons sql m else []) ++ contractReasons m

/-- 題名: 契約のために断る理由が無ければ、解析した文のどのテーブルの名前も、契約と比べるための設定の中のものも含めて、問い合わせの中にあるか、書かれたとおりである

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、テーブルを名前で挙げる所 -/
theorem dbtReasons_tables {sql : String} {m c : Msg} (h : dbtReasons sql m = []) (hc : c ∈ tablesOf m) : c ∈ tablesOf (createdQuery m) ∨ TableNamed sql m c := by
  have h1 := (List.append_eq_nil_iff.1 h).1
  split at h1
  · exact .inr (tables_ok h1 c hc)
  · rename_i hn
    exact .inl (createdQuery_tables c (by unfold uncompared; rwa [ite_eq_right hn]))

end Flowtract.GoogleSql.Tree
