import Flowtract.Whole.SentDbtCreation

/-!
# Flowtract.Whole.SentDbtExample — the hypotheses of the theorems about creation can hold together

`node_created`, `node_refreshed` and `node_rebuilt` have hypotheses about an entry. Two invented entries satisfy those that can be computed; the check is an evaluation (`#guard`), not a proof. What a theorem needs beside them and
cannot be computed is that the Jinja of the hooks has the value Flowtract determines (`Renders`): `renders_some` gives such a value for every entry.
-/

namespace Flowtract.Whole.Dbt.Example

open Flowtract.Whole Flowtract.Whole.Dbt
open Adapter (Json)

/-- 題名: どのモデルの記録にも、フックの Jinja の値を Flowtract の決めるとおりに与える評価がある

変数:
* `ctx`、`e` — 読み取りの文脈と、モデルの記録 -/
theorem renders_some (ctx : Adapter.Dbt.Context) (e : Json) : Renders ctx e fun raw => (Adapter.hookText (Adapter.Dbt.hookNames ctx e) raw).getD raw := by
  intro raw x h; simp only [h, Option.getD_some]

/-- 意味: 作った例の、モデルの記録。クラスタ化、ラベル、日本語の説明、`sql_header`、両端に空白のあるフック、改行の無い注釈で終わるフックがある。 -/
def entry (materialized : String) : Json :=
  .obj [("resource_type", .str "model"), ("unique_id", .str "model.shop.orders"), ("name", .str "orders"), ("alias", .str "orders"), ("database", .str "p"), ("schema", .str "d"), ("language", .str "sql"),
    ("relation_name", .str "`p`.`d`.`orders`"), ("compiled_code", .str "select 1 as id -- one"), ("description", .str "受注の一覧"), ("depends_on", .obj [("nodes", .arr []), ("macros", .arr [])]), ("columns", .obj []),
    ("config", .obj [("materialized", .str materialized), ("unique_key", .str "id"), ("incremental_strategy", .str "merge"), ("cluster_by", .arr [.str "id"]), ("labels", .obj [("team", .str "sales")]), ("persist_docs", .obj [("relation", .bool true)]),
      ("pre-hook", .arr [.obj [("sql", .str " select 2\n"), ("transaction", .bool true), ("index", .null)]]), ("post-hook", .arr [.obj [("sql", .str "select 3 -- end"), ("transaction", .bool true), ("index", .null)]]),
      ("sql_header", .str "create temp function f() as (1);")])]

deriving instance Inhabited for Adapter.Dbt.Context

/-- 意味: 例の、読み取りの文脈。一覧はどれも空である。 -/
def context : Adapter.Dbt.Context := default

/-- 意味: 計算できる仮定が、記録 `e` について、どれも成り立つこと。 -/
def hypotheses (e : Json) : Bool :=
  let ctx := context
  let other := some (Json.obj [("nodes", .obj [("model.shop.orders", e)])])
  let closed (x : String) : Bool := GoogleSql.Lex.isSealed (GoogleSql.Lex.lex x.toList)
  let q := "select 1 as id -- one"
  match Settings.ofEntry e fun raw => (Adapter.hookText (Adapter.Dbt.hookNames ctx e) raw).getD raw with
  | .error _ => false
  | .ok s =>
    let o := writtenOptions e q
    let w := (Adapter.Dbt.modelNode ctx other other e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q)
    [ -- `Accepted`
      Adapter.Dbt.kindOf e == .table || Adapter.Dbt.kindOf e == .incremental, (Adapter.Dbt.modelNode ctx other other e).unsupported.isEmpty, s.strategy != .microbatch,
      !Adapter.Dbt.enforced e, decide (((fieldsOf e "labels").map (·.1)).Nodup) && decide (((fieldsOf e "meta").map (·.1)).Nodup),
      -- `ClosedTexts`
      closed ("create or replace table " ++ s.this ++ Adapter.contractColumns (Adapter.Dbt.contractOf e) (Adapter.Dbt.keysOf e)), s.partition.all (closed ·.clause), closed ("cluster by " ++ ", ".intercalate s.cluster),
      closed (optionsBody o),
      -- `ClosedJob`
      (declared s q).all (closed ·.text), !GoogleSql.Lex.isOpen (GoogleSql.Lex.lex w.toList) && !Adapter.blankText w, closed (creation s (Adapter.optionsText o) s.this q)].all id

#guard hypotheses (entry "incremental") && hypotheses (entry "table")

end Flowtract.Whole.Dbt.Example
