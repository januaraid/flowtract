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

意味: 答え `m` が CREATE TABLE … AS の文のもので、知らない部分が無く、問い合わせのほかの部分がテーブルを読まなければ、その問い合わせだけの、問い合わせ文としての答え。
ほかの答えは、そのまま。 -/
def createdQuery (m : Msg) : Msg :=
  match alone createdPath m with
  | some (.mk t fs) =>
    if fs.all (fun f => createdParts.contains f.1 || queryParts.contains f.1) && !namesTable (.mk t fs) && (tablesOfF (fs.filter fun f => !queryParts.contains f.1)).isEmpty then
      .mk m.type [("resolved_statement", [.msg (.mk "googlesql.AnyResolvedStatementProto" [("resolved_query_stmt_node",
        [.msg (.mk "googlesql.ResolvedQueryStmtProto" (fs.filter fun f => queryParts.contains f.1))])])])]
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

変数:
* `m` — 解析器の答え
* `c` — その中の、テーブルを名前で挙げる所 -/
theorem createdQuery_tables {m : Msg} : ∀ c ∈ tablesOf m, c ∈ tablesOf (createdQuery m) := by
  intro c hc
  unfold createdQuery
  split
  · rename_i t fs h
    split
    · rename_i hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hf
      have := alone_tables h hc
      rw [tablesOf, ite_eq_right (by simp [hf.1.2]), List.nil_append] at this
      have := tablesOfF_split (fun f => queryParts.contains f.1) this hf.2
      simp only [tablesOf, tablesOfF, tablesOfV, List.mem_append, List.append_nil]
      exact .inr (.inr (.inr this))
    · exact hc
  · exact hc

theorem lookup_filter {α : Type} {k : String} {p : String × α → Bool} (hp : ∀ v, p (k, v) = true) : ∀ fs : List (String × α), (fs.filter p).lookup k = fs.lookup k
  | [] => rfl
  | (j, v) :: rest => by
    by_cases h : j = k
    · subst h; simp [hp, List.lookup]
    · have hk : (k == j) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      cases hj : p (j, v) <;> simp [hj, List.lookup, hk, lookup_filter hp rest]

/-- 題名: テーブルを作る文の答えから取り出した問い合わせは、文の出力の列と問い合わせを、そのまま持つ

取り出せない答えは、変わらない。取り出すときに落とすのは、文のほかの部分、つまり、テーブルの名前、分割とクラスタ化、OPTIONS、列の宣言とキーである。それらを断る理由は、ここには残らない。

変数:
* `m` — 解析器の答え -/
theorem createdQuery_keeps (m : Msg) : createdQuery m = m ∨
    ∃ s a q, alone createdPath m = some s ∧ (createdQuery m).get? "resolved_statement" = some [.msg a] ∧ a.get? "resolved_query_stmt_node" = some [.msg q] ∧
      ∀ k ∈ queryParts, q.get? k = s.get? k := by
  unfold createdQuery
  split
  · rename_i t fs h
    split
    · exact .inr ⟨_, _, _, h, rfl, rfl, fun k hk => lookup_filter (p := fun f => queryParts.contains f.1) (fun _ => List.contains_iff_mem.2 hk) fs⟩
    · exact .inl rfl
  · exact .inl rfl

/-- `default_rounding_mode` stays, because it says what the statement does with the values.

意味: ツールが設定から書いた CREATE TABLE … AS の文の答えから、`OPTIONS` の設定を除いたもの。既定の丸め方は残す。ほかの設定の値と意味は、設定そのものから読む。 -/
def undecorated (m : Msg) : Msg :=
  mapAt (fun | .mk t fs => .mk t (fs.filterMap fun x =>
    if x.1 = "option_list" then
      match x.2.filter fun | .msg o => o.get? "name" == some [.str "default_rounding_mode"] | _ => true with
      | [] => none
      | vs => some (x.1, vs)
    else some x)) (createdPath ++ ["parent"]) m

end Flowtract.GoogleSql.Tree
