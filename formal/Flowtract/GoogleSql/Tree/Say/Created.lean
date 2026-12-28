import Flowtract.GoogleSql.Tree.Created
import Flowtract.GoogleSql.Tree.Say.Read

/-!
# Flowtract.GoogleSql.Tree.Say.Created — the query inside the answer about a statement that creates a table

The answer about `CREATE OR REPLACE TABLE T AS …` holds the query in three fields of the node of the statement. `Tree.createdQuery` takes them out and
writes them as the answer about a query. Here it is said, in the official names and without that function, what this has to do with the answer: `AsksFor`.

The official page "Resolved AST" (ResolvedCreateTableAsSelectStmt): "This statement: CREATE [TEMP] TABLE <name> [CLUSTER BY expr, ...] [OPTIONS (...)] AS SELECT ..."; "The
output_column_list matches 1:1 with the column_definition_list in ResolvedCreateTableStmtBase, and output_column_list identifies the name and type of each column
output from the query".
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: メッセージ `m` の項目 `path` を順にたどった先が `c` であること。どの段でも、その名前の項目は 1 つで、メッセージを 1 つ持ち、ほかの項目はテーブルを読まない。 -/
inductive Under : List String → Msg → Msg → Prop where
  | here (m : Msg) : Under [] m m
  | field {p : String} {ps : List String} {t : String} {fs : List (String × List Val)} {x c : Msg} :
      fs.filter (fun f => f.1 = p) = [(p, [.msg x])] → (∀ f ∈ fs, f.1 ≠ p → tablesOfV f.2 = []) → Under ps x c → Under (p :: ps) (.mk t fs) c

/-- 意味: テーブルを作る文のうち、問い合わせを言わない項目と、それを比べない理由。

* `parent` — テーブルの名前、`OR REPLACE`、列の宣言、`OPTIONS`。解析に渡した文字列の、問い合わせの前に、ツールの書き方で書かれている
* `partition_by_list`、`cluster_by_list` — 行の置き場所。作られるテーブルの行を変えず、どのテーブルも読まない -/
def besideQuery : List String := ["parent", "partition_by_list", "cluster_by_list"]

/-- 意味: 文の答え `whole` の問い合わせが、問い合わせ文の答え `y` であること。`whole` が問い合わせ文の答えなら、そのものである。CREATE TABLE … AS の文の答えなら、その文のノードの
3 つの項目（出力の列、値の並びの表かどうか、問い合わせ）が、そのまま `y` の問い合わせ文の項目であり、文のほかの項目は `besideQuery` に挙げたものだけである。`y` が答えに添えた印
（`syntaxField`）は、比べない。 -/
def AsksFor (whole y : Msg) : Prop :=
  y = whole ∨ y.type = whole.type ∧ ∃ t fs, Under ["resolved_statement", "resolved_create_statement_node", "resolved_create_table_stmt_base_node", "resolved_create_table_as_select_stmt_base_node",
      "resolved_create_table_as_select_stmt_node", "parent"] whole (.mk t fs) ∧
    (∀ f ∈ fs, f.1 ∈ besideQuery ∨ f.1 ∈ ["output_column_list", "is_value_table", "query"]) ∧
    (∀ f ∈ fs, f.1 = "partition_by_list" ∨ f.1 = "cluster_by_list" → tablesOfV f.2 = []) ∧
    y.fields.filter (fun f => f.1 ≠ syntaxField) = Say.one "resolved_statement" (Say.any "AnyResolvedStatementProto" "resolved_query_stmt_node"
      (Say.node "ResolvedQueryStmtProto" (fs.filter fun f => f.1 ∈ ["output_column_list", "is_value_table", "query"])))

/-! ## `createdQuery` keeps to it -/

theorem tablesOfF_nil {fs : List (String × List Val)} (h : (tablesOfF fs).isEmpty = true) : ∀ f ∈ fs, tablesOfV f.2 = [] := fun f hf =>
  List.eq_nil_iff_forall_not_mem.2 fun _ hc => by rw [List.isEmpty_iff] at h; have := tablesOfF_mem.2 ⟨f, hf, hc⟩; rw [h] at this; cases this

theorem filter_name {fs : List (String × List Val)} {p : String} {l} (h : fs.filter (·.1 == p) = l) : fs.filter (fun f => f.1 = p) = l := by
  rw [← h]; exact List.filter_congr fun _ _ => rfl

theorem alone_under : ∀ {ps : List String} {m c : Msg}, alone ps m = some c → Under ps m c
  | [], _, _, h => by cases h; exact .here _
  | p :: ps, .mk t fs, c, h => by
    unfold alone at h
    split at h
    · cases h
    split at h
    · rename_i ht
      split at h
      · rename_i q x hf
        have hf := filter_name hf
        have : q = p := by
          have : (q, [Val.msg x]) ∈ fs.filter (fun f => f.1 = p) := by rw [hf]; exact .head _
          simpa using (List.mem_filter.1 this).2
        subst this
        exact .field hf (fun f hm hn => tablesOfF_nil ht f (List.mem_filter.2 ⟨hm, by simpa using hn⟩)) (alone_under h)
      · cases h
    · cases h

/-- The same, where something below was changed before. -/
theorem alone_mapAt {g : Msg → Msg} {qs : List String} : ∀ {ps : List String} {m c : Msg}, alone ps (mapAt g (ps ++ qs) m) = some c → ∃ c', Under ps m c' ∧ c = mapAt g qs c'
  | [], _, _, h => by cases h; exact ⟨_, .here _, rfl⟩
  | p :: ps, .mk t fs, c, h => by
    rw [List.cons_append, mapAt] at h
    unfold alone at h
    split at h
    · cases h
    split at h
    · rename_i ht
      split at h
      · rename_i q x hf
        have hf := filter_name hf
        rw [List.filter_map] at hf
        obtain ⟨f, l, hl, hx, hl'⟩ := List.map_eq_cons_iff.1 hf
        rw [List.map_eq_nil_iff] at hl'
        subst hl'
        have hfl : fs.filter (fun f => f.1 = p) = [f] := by
          rw [← hl]; exact List.filter_congr fun a _ => by dsimp only [Function.comp]; split <;> rfl
        have hp : f.1 = p := by
          have : f ∈ fs.filter (fun f => f.1 = p) := by rw [hfl]; exact .head _
          simpa using (List.mem_filter.1 this).2
        obtain ⟨n, vs⟩ := f
        dsimp only at hp
        subst hp
        rw [ite_eq_left rfl] at hx
        have rest : ∀ f ∈ fs, f.1 ≠ n → tablesOfV f.2 = [] := fun f hm hn =>
          tablesOfF_nil ht f (List.mem_filter.2 ⟨List.mem_map.2 ⟨f, hm, ite_eq_right hn⟩, by simpa using hn⟩)
        dsimp only at hx
        split at hx
        · cases hx
          obtain ⟨c', hc, e⟩ := alone_mapAt h
          exact ⟨c', .field hfl rest hc, e⟩
        · rename_i hv
          cases hx
          exact absurd rfl (hv x)
      · cases h
    · cases h

end Flowtract.GoogleSql.Tree
