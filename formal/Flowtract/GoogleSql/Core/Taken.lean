import Flowtract.GoogleSql.Core.Written

/-!
# Flowtract.GoogleSql.Core.Taken — the statements of a branch that is not taken

A statement of a branch of IF or CASE in a script becomes a query that is computed in every run; a filter on a variable, the flag, lets the rows of
its source through only where the branch is taken (`Tree.Scan.under`). So the model permits a failure of the source also where the branch is not taken,
and BigQuery does not run the statement there: this is the order of the statements of a script, not one an engine may choose. For a proof of normal
execution the difference is on the safe side. A counterexample must not rest on it.

Where the rows of that source come from, there is such a filter too (`Tree.Flag.shut`), so nothing above it has a row. What is left is what an engine may
compute early, on the rows the filter drops.

`Closure.taken` is the pipeline in which the source of such a statement has no rows and is not computed. A failure is confirmed only if it is one of
that pipeline too (`Verify.Counterexample.Presents.taken`). The flags are known by their names, which no table of a user has: a script that contains such a
name is refused.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列のバイトの値の並び。 -/
def nameBytes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

/-- 意味: 並び `l` が、並び `p` で始まるなら、その残り。 -/
def afterBytes? : List Nat → List Nat → Option (List Nat)
  | [], l => some l
  | a :: p, b :: l => if a = b then afterBytes? p l else none
  | _ :: _, [] => none

/-- 意味: 並び `l` が、数字のバイト 1 つ以上で始まるなら、数字が終わった後の残り。 -/
def afterDigits? (l : List Nat) : Option (List Nat) :=
  let rest := l.dropWhile fun b => 48 ≤ b && b ≤ 57
  if rest.length < l.length then some rest else none

/-- **The name of the table of a flag**: `…/@` and the number of the job, `:flowtract_if_` and the number of the condition, and nothing after it.

意味: スクリプトの IF や CASE の分岐を実行するかどうかを持つ変数の、テーブルの名前であること。Flowtract が作る名前で、利用者のテーブルの名前とは重ならない。後ろから
順に、番号、`:flowtract_if_`、番号、`/@` と読む。

例: `mart.sales@2/@0:flowtract_if_0`。`mart.sales@2/@0:a:flowtract_if_0` は違う。 -/
def isBranchFlag (n : String) : Bool :=
  ((afterDigits? (nameBytes n).reverse).bind fun l => (afterBytes? (nameBytes ":flowtract_if_").reverse l).bind fun l => (afterDigits? l).bind
    (afterBytes? (nameBytes "/@").reverse)).isSome

/-- 意味: 変数の値を 1 行 1 列で読む問い合わせ `sub` なら、その変数のテーブルの名前。分岐の変数でなければ「なし」。 -/
def flagRead? : Rel → Option String
  | .scan m | .project [.col 0] (.scan m) => if isBranchFlag m then some m else none
  | _ => none

/-- 意味: 分岐の変数の値が TRUE のときだけ `q` の行を通す条件 `p` なら、その変数のテーブルの名前。そうでなければ「なし」。 -/
def branchFlag? (p : Expr) (q : Rel) : Option String :=
  match p, q with
  | .col k, .project es (.apply .scalar n sub _) => match es[k]? with
    | some (.col i) => if i = n then flagRead? sub else none
    | _ => none
  | .col k, .apply .scalar n sub _ => if k = n then flagRead? sub else none
  | _, _ => none

/-- 意味: 問い合わせの中に、分岐の変数が TRUE のときだけ行を通す所があること。 -/
def Rel.branched : Rel → Bool
  | .scan _ | .values .. => false
  | .filter p q => (branchFlag? p q).isSome || q.branched
  | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q | .call _ _ _ q
  | .rowwise _ _ _ _ q | .table _ _ q => q.branched
  | .join _ _ _ _ l r | .union l r | .recur _ l r | .apply _ _ l r => l.branched || r.branched

/-- 意味: 分岐の変数の値が TRUE でないこと。変数のテーブルは、1 行 1 列である。 -/
def branchClosed (db : Database) (n : String) : Bool :=
  match db n with
  | some [[v]] => !v.isTrue
  | _ => false

/-- 意味: 実行しない分岐の文が読むソースを、計算しない空の表に置き換えた問い合わせ。`db` は、変数のテーブルを持つデータベース。 -/
def Rel.taken (db : Database) : Rel → Rel
  | .scan n => .scan n
  | .values ts rows => .values ts rows
  | .filter p q => if (branchFlag? p q).any (branchClosed db) then .values [] [] else .filter p (q.taken db)
  | .project es q => .project es (q.taken db)
  | .join k wl wr on l r => .join k wl wr on (l.taken db) (r.taken db)
  | .agg keys aggs q => .agg keys aggs (q.taken db)
  | .window part order f args q => .window part order f args (q.taken db)
  | .unnest e o q => .unnest e o (q.taken db)
  | .union l r => .union (l.taken db) (r.taken db)
  | .distinct q => .distinct (q.taken db)
  | .limit order n q => .limit order n (q.taken db)
  | .apply k n sub q => .apply k n (sub.taken db) (q.taken db)
  | .call f cs args q => .call f cs args (q.taken db)
  | .rowwise f cs is n q => .rowwise f cs is n (q.taken db)
  | .table f cs q => .table f cs (q.taken db)
  | .recur d b s => .recur d (b.taken db) (s.taken db)

/-- 題名: 分岐の変数を読まない問い合わせでは、実行しない分岐を除いても、何も変わらない -/
theorem Rel.taken_plain (db : Database) : ∀ q : Rel, q.branched = false → q.taken db = q
  | .scan _, _ | .values .., _ => rfl
  | .filter p q, h => by
    simp only [Rel.branched, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [Rel.taken, h.1, Rel.taken_plain db q h.2]
  | .project _ q, h | .agg _ _ q, h | .window _ _ _ _ q, h | .unnest _ _ q, h | .distinct q, h | .limit _ _ q, h | .call _ _ _ q, h
  | .rowwise _ _ _ _ q, h | .table _ _ q, h => by
    simp only [Rel.taken, Rel.taken_plain db q (by simpa only [Rel.branched] using h)]
  | .join _ _ _ _ l r, h | .union l r, h | .recur _ l r, h | .apply _ _ l r, h => by
    simp only [Rel.branched, Bool.or_eq_false_iff] at h
    simp only [Rel.taken, Rel.taken_plain db l h.1, Rel.taken_plain db r h.2]

namespace Closure

/-- 意味: パイプラインのどれかのテーブルの問い合わせに、分岐の変数が TRUE のときだけ行を通す所があること。 -/
def branched (nodes : Closure) : Bool := nodes.any fun n => match n.2 with | .result q _ => q.branched | .view .. => false

/-- 意味: 実行の順に、実行しない分岐の文が読むソースを、計算しない空の表に置き換えたパイプライン。変数の値は、その文までの実行の結果で決まる。 -/
def takenNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → Closure
  | _, [], _, _ => []
  | vs, (n, .view q cols) :: rest, st, db => (n, .view q cols) :: takenNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    let q' := q.taken db
    let d := (vs.plan q').answer cols (E.at n) db (st 0).choice n
    (n, .result q' cols) ::
      if d.ok then takenNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows)) else rest

/-- **The pipeline without the statements that are not run.**

意味: 1 回の実行で、実行しない分岐の文が読むソースを計算しないパイプライン。BigQuery は、実行しない分岐の文を実行しないので、そのソースの失敗は
起こらない。 -/
def taken (E : RunWorld) (nodes : Closure) (st : Nat → Step) (db : Database) : Closure := takenNodes E [] nodes st db

end Closure

end Flowtract.GoogleSql.Core
