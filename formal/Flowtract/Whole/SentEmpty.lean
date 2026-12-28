import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.Whole.SentEmpty — making the empty table that shows the columns

Before an update that compares the columns, Dataform runs `CREATE OR REPLACE TABLE … AS (SELECT * FROM (q) AS insertions LIMIT 0)` with the query `q` of the update (`Cli.probing`). `emptied_fails`: the query of this statement fails only where `q` can fail in the same surroundings, with the same error.
`emptied_rows`: it gives no row, so nothing is stored that BigQuery could refuse to store.

**Open**: the tool evaluates `q` in two statements, at two moments. That the goals of the update exclude an error of `q` in the later statement does not yet say it of the earlier one: a function of the time, a function whose value is new at every evaluation, or an external contract can answer
differently there. `emptied_fails` speaks of one meaning of the functions and one state of the tables. To close it, the goal of normal execution has to hold for the empty statement at its own moment.

**Trusted**: that the analyzer answers the text by `emptied` or by the same tree without the empty projection.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Err)
open GoogleSql.Tree

/-- 意味: 問い合わせ `q` の列をそのまま取り、行を 1 つも残さない問い合わせ（`SELECT * FROM (q) LIMIT 0`）。`h` と `h'` は、段ごとの列の見出し。 -/
def emptied (h h' : Head) (ty : Ty) (q : Stmt) : Stmt := { q with scan := .limit h (.project h' [] q.scan) (some (.lit ty (.int 0) false 0)) none }

theorem plain_project {M : Meaning} {x : Ctx} {o : Asn} {h : Head} {i : Scan} {e : Err} (he : Scan.Ev M x o (.project h [] i) (.error e)) : Scan.Ev M x o i (.error e) := by
  cases he with
  | projectErr _ hc =>
    exfalso
    have : ∀ {l r}, Computed.Ev M x o [] l r → ∀ e, r ≠ .error e := by
      intro l r hc
      cases hc with
      | nil | cons => exact fun _ => nofun
      | err _ h => cases h <;> rename_i h _ <;> cases h
    exact this hc _ rfl
  | input hi h => cases List.mem_singleton.1 hi; exact h

/-- 題名: 列を知るための空のテーブルを作る問い合わせが失敗するのは、更新の問い合わせが、同じ関数の意味と、同じテーブルの上で、同じエラーで失敗しうるときだけである

変数:
* `M` — 関数の意味
* `T` — 読めるテーブル
* `h`、`h'` — 段ごとの列の見出し
* `ty` — `LIMIT` の数の型
* `q` — 更新の問い合わせ
* `e` — エラー -/
theorem emptied_fails {M : Meaning} {T : Tables} {h h' : Head} {ty : Ty} {q : Stmt} {e : Err} (he : Stmt.Ev M T (emptied h h' ty q) (.error e)) : Stmt.Ev M T q (.error e) := by
  cases he with
  | err he => cases he with
    | input hi h => cases List.mem_singleton.1 hi; exact .err (plain_project h)

/-- 題名: 列を知るための空のテーブルを作る問い合わせは、行を 1 つも返さない

変数:
* `M` — 関数の意味
* `T` — 読めるテーブル
* `h`、`h'` — 段ごとの列の見出し
* `ty` — `LIMIT` の数の型
* `q` — 更新の問い合わせ
* `rows` — 結果の行 -/
theorem emptied_rows {M : Meaning} {T : Tables} {h h' : Head} {ty : Ty} {q : Stmt} {rows} (hr : Stmt.Ev M T (emptied h h' ty q) (.ok rows)) : rows = [] := by
  cases hr with
  | rows hs hv hp => cases hs with
    | limit _ hc _ hd =>
      obtain ⟨-, rfl⟩ := hc
      have : ∀ {l' : List Asn}, Delivered h [] l' → l' = [] := fun hd => by unfold Delivered at hd; split at hd <;> simpa using hd
      have := this (by simpa using hd)
      subst this
      simp at hv; subst hv
      simpa using hp

end Flowtract.Whole
