import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Tree.Zone

/-!
# Flowtract.GoogleSql.Tree.Past — a table at an earlier point in time

`FROM t FOR SYSTEM_TIME AS OF e` reads the rows `t` held at the time `e` ("FOR SYSTEM_TIME AS OF", query-syntax). `e` is a constant expression: no
column, no subquery. The reader takes such a version for an input table of its own, under a name made of the name of `t`:

* `t@past:<n>` where `e` is a text or a constant of type TIMESTAMP, `n` microseconds after 1970-01-01 00:00:00 UTC. What a table held at a fixed moment that has passed
  does not change, so every statement that reads it reads the same rows;
* `t@past` otherwise (`CURRENT_TIMESTAMP()` minus an interval, or a text in a time zone without known rules at that time). The moment depends on when the statement runs, so at most one statement of a
  run may read it (`Translate.pastFault?`).

In this clause a text without a time zone is a time of America/Los_Angeles, although the default for TIMESTAMP constants is UTC (query-syntax, "FOR SYSTEM_TIME
AS OF"), unless `SET @@time_zone` stands before it. The analyzer reads it in UTC, so the value it computes would name another moment. Before the rules read the answer,
the constant is therefore replaced by a call with the text and this zone (`stated`, `pastExpr`), and the model computes the moment. A constant that could not be
replaced has to be written with its zone (`timeReasons`, `times_ok`); the value of any other expression is not used.

The name of a BigQuery table has no `@`, so no table has such a name. The project declares the version like any input table, and nothing
relates its rows to those of `t`: a proof that needs a property of them states it.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 過去の版の名前の印 `@past`。BigQuery のテーブルの名前に `@` は使えない。 -/
def pastMark : List Char := ['@', 'p', 'a', 's', 't']

/-- 意味: 文字の並びの、最初の印 `@past` より前の部分。印が無ければ全体。 -/
def beforeMark : List Char → List Char
  | [] => []
  | c :: cs => if pastMark.isPrefixOf (c :: cs) then [] else c :: beforeMark cs

/-- 意味: 過去の版の名前から求めた、もとのテーブルの名前。過去の版の名前でなければ、その名前のまま。

例: `p.raw.orders@past` からは `p.raw.orders`。 -/
def current (n : String) : String := String.ofList (beforeMark n.toList)

/-- 意味: 式が、文字列をあるタイムゾーンで TIMESTAMP として読む呼び出し（`zonedText`）で、モデルが値を定めているときと、型を書いた TIMESTAMP の定数のときの、
1970-01-01 00:00:00 UTC からのマイクロ秒。定数にタイムゾーンが書かれていることは、`timeReasons` が確かめる。 -/
def momentOf : Expr → Option Int
  | .lit _ (.encoded e) true _ => match e.datum? with
    | some (.timestamp us) => some us
    | _ => none
  | .call f _ [.lit _ (.string s) _ _, .lit _ (.string z) _ _] =>
    if f.name = zonedText then match Core.TimeFact.known .timestampIn [some (.str s), some (.str z)] with
      | some (.ok (some (.timestamp us))) => some us
      | _ => none
    else none
  | _ => none

/-- 意味: テーブル `n` の、式 `e` の表す時点の版の名前。時点が、文字列か TIMESTAMP の定数で、値が決まるなら、時点が名前に入る。

例: `p.raw.orders@past`、`p.raw.orders@past:1704067200000000`。 -/
def versionName (n : String) (e : Expr) : String := match momentOf e with
  | some us => n ++ String.ofList (pastMark ++ [':']) ++ toString us
  | none => n ++ String.ofList pastMark

mutual
/-- 意味: 式が、列も副問い合わせも含まないこと。定数と、それらについての呼び出し、型の変換、STRUCT だけからなる。 -/
def Expr.rowless : Expr → Bool
  | .lit .. => true
  | .call _ _ as => Expr.rowlessAll as
  | .cast _ a _ => a.rowless
  | .makeStruct _ fs => Expr.rowlessAll fs
  | .getField _ a _ => a.rowless
  | _ => false
def Expr.rowlessAll : List Expr → Bool
  | [] => true
  | e :: es => e.rowless && Expr.rowlessAll es
end

theorem beforeMark_append (r : List Char) : ∀ l : List Char, '@' ∉ l → beforeMark (l ++ (pastMark ++ r)) = l
  | [], _ => by simp [beforeMark, pastMark, List.isPrefixOf]
  | c :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have hc : ('@' == c) = false := by simpa using h.1
    simp only [List.cons_append, beforeMark, pastMark, List.isPrefixOf, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (c :: ·) (beforeMark_append r l h.2)

/-- 題名: 過去の版の名前からは、もとのテーブルの名前が求まる

したがって、違うテーブルの版が、同じ名前になることは無い。

変数:
* `n` — テーブルの名前。`@` を含まない。例: `p.raw.orders`
* `e` — 時点の式。例: `CURRENT_TIMESTAMP()` の 1 日前 -/
theorem current_version (n : String) (e : Expr) (h : '@' ∉ n.toList) : current (versionName n e) = n := by
  unfold current versionName
  split
  · rw [String.toList_append, String.toList_append, String.toList_ofList, List.append_assoc, List.append_assoc, beforeMark_append _ _ h, String.ofList_toList]
  · rw [String.toList_append, String.toList_ofList, ← List.append_nil pastMark, beforeMark_append _ _ h, String.ofList_toList]

/-- 意味: 過去の版を読む走査の、SQL に書かれた時点の式を残した形。テーブルの名前は、版の名前にする。現在の内容を読む文と数えないためで、SQL に書かれた名前は `current` で求まる。値は計算しない。 -/
def writtenVersion (h : Head) (n a : String) (is : List Nat) (e : Expr) : Scan :=
  .keyed h (.table h (versionName n e) a is) (.project ⟨[], false, []⟩ [(⟨0, "", "", e.type⟩, e)] (.singleRow ⟨[], false, []⟩))

/-- 意味: `COPY` と `CLONE` の元の読み取りに付ける別名。解析器の答えの中のこの別名は断る（`timed`）ので、この別名の読み取りは、これらの文のものだけである。 -/
def copyAlias : String := "the source of COPY or CLONE"

/-- The name of a table is written in the SQL by its author, so the names of versions have to be kept out of it here. Other names with `@` come here too: the tables that hold the variables of a script.

意味: テーブルの走査。SQL に書かれた名前が、過去の版の名前なら断る。BigQuery に、そのような名前のテーブルは無い。時点の指定があれば、過去の版の名前のテーブルの走査を、SQL に書かれた形とともに返す。列や副問い合わせを含む時点は断る。 -/
def timed : Head × String × Option Expr × List Nat × String × Unit × Unit → V Scan
  | (h, n, none, is, a, _, _) =>
    if current n ≠ n then refuse (.value "ResolvedTableScanProto" "table" (n ++ ", a name with @past, which no table of BigQuery has") "the name of a table (its earlier version is read with FOR SYSTEM_TIME AS OF)")
    else if a = copyAlias then refuse (.value "ResolvedTableScanProto" "alias" a "another alias")
    else .ok (.table h n a is)
  | (h, n, some e, is, a, _, _) =>
    if current (versionName n e) ≠ n then refuse (.value "ResolvedTableScanProto" "table" "FOR SYSTEM_TIME AS OF on a table whose name contains @past" "a name without it")
    else if e.rowless then .ok (.keyed h (writtenVersion h n a is e) (.table h (versionName n e) a is))
    else refuse (.value "ResolvedTableScanProto" "for_system_time_expr" "an expression over columns, a script variable or a subquery" "a constant expression")

/-- The parts `timed` made the scan of. -/
def timed? : Scan → Option (Head × String × Option Expr × List Nat × String × Unit × Unit)
  | .table h n a is => some (h, n, none, is, a, (), ())
  | .keyed _ (.keyed h (.table _ n a is) (.project _ [(_, e)] _)) _ => some (h, current n, some e, is, a, (), ())
  | _ => none

theorem timed_back : ∀ c b, timed c = .ok b → timed? b = some c := by
  rintro ⟨h, n, t, is, a, _, _⟩ b hb
  cases t with
  | none =>
    unfold timed at hb
    dsimp only at hb
    split at hb
    · cases hb
    split at hb
    · cases hb
    · cases hb; rfl
  | some e =>
    unfold timed at hb
    dsimp only at hb
    split at hb
    · cases hb
    rename_i hn
    split at hb
    · cases hb
      simp only [timed?, writtenVersion, Classical.not_not.1 hn]
    · cases hb

/-- 意味: 宣言の無いテーブルを読む走査を断る理由。過去の版なら、宣言に足す名前を示す。 -/
def undeclared (n : String) : ReadRefusal :=
  if current n = n then .inconsistent "ResolvedTableScan" s!"table {n} is not declared"
  else .value "ResolvedTableScan" "for_system_time_expr" "a table at an earlier point in time"
    s!"a version that the project declares among its input tables, under the name {n} and with the columns of {current n},"

/-- 意味: 走査の列の名前が、宣言の同じ位置の列の名前と違うことを述べる理由。過去の版なら、宣言の列がもとのテーブルの列と違うので、`undeclared` と同じ理由になる。 -/
def misnamed (n : String) : ReadRefusal :=
  if current n = n then .inconsistent "ResolvedTableScan" s!"a column of {n} has another name than the declared column at its position"
  else undeclared n

/-! ## A moment that goes into a name is written with its time zone -/

mutual
/-- 意味: 答えの中の、テーブルの時点（`for_system_time_expr`）として直接書かれた、型を書いた定数のすべて。 -/
def fixedTimes : Msg → List Msg
  | .mk t fs =>
    (if t = "googlesql.ResolvedTableScanProto" then
      ((oneMsg (.mk t fs) "for_system_time_expr").bind (oneMsg · "resolved_literal_node")).toList.filter fun l =>
        decide (l.get? "has_explicit_type" = some [.bool true])
    else []) ++ fixedTimesF fs
def fixedTimesF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => fixedTimesV vs ++ fixedTimesF rest
def fixedTimesV : List Val → List Msg
  | [] => []
  | .msg m :: vs => fixedTimes m ++ fixedTimesV vs
  | _ :: vs => fixedTimesV vs
end

/-- 意味: 時点の定数 `l` を断る理由。タイムゾーンの書かれていないもの、型の変換で書かれたもの、書かれた場所の分からないもの。 -/
def timeReason (sql : String) (l : Msg) : List ReadRefusal :=
  let refusal : ReadRefusal := .value "ResolvedTableScanProto" "for_system_time_expr" "a TIMESTAMP constant whose time zone cannot be read from the SQL"
    "a constant that ends in its time zone, as TIMESTAMP '2024-01-01 00:00:00+00' does,"
  match (placeOf l).bind (textAt sql) with
  | some t => if textDepends true t then [refusal] else []
  | none => [refusal]

/-- 意味: 答えの中の、時点の定数を断る理由のすべて。 -/
def timeReasons (sql : String) (m : Msg) : List ReadRefusal := (fixedTimes m).flatMap (timeReason sql)

/-- 題名: 断る理由が無ければ、時点として定数のまま残ったものは、どれも、SQL にタイムゾーンとともに書かれている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `l` — 時点として直接書かれた定数。例: `TIMESTAMP '2024-01-01 00:00:00+00'` -/
theorem times_ok {sql : String} {m : Msg} (h : timeReasons sql m = []) :
    ∀ l ∈ fixedTimes m, ∃ t, (placeOf l).bind (textAt sql) = some t ∧ textDepends true t = false := by
  intro l hl
  have h := List.flatMap_eq_nil_iff.1 h l hl
  unfold timeReason at h
  dsimp only at h
  split at h
  · rename_i t ht
    split at h
    · cases h
    · rename_i h1; exact ⟨t, ht, by simpa using h1⟩
  · cases h

end Flowtract.GoogleSql.Tree
