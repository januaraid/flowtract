import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.GoogleSql.Core.Carried — the tables the statements of one run read

`Closure.sources` lists what the statements of a pipeline read by their text, also a statement in a branch of a script. `Closure.carried` lists what they
read in one run: a statement whose condition does not hold reads nothing but the condition, and after a failed statement no other one runs. A
counterexample may give the plain name of an input only the rows of a reading in this list (`Verify.Counterexample.NamesHappen`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 1 回の実行で、文が読むテーブルの名前の並び。`vs` と `ms` は、前のビューの定義と、もとのテーブルの名前。`db` は、その文までの実行の結果。
条件が成り立たない文は、条件と直前の版だけを読む（`Delivery.pick`）。失敗した文より後の文は、何も読まない。

例: `IF n > 0 THEN INSERT … SELECT … FROM raw.t; END IF` の `raw.t` は、`n` が 0 の実行では挙がらない。 -/
def Closure.carried (E : RunWorld) (target : String) : Views → ViewBases → Closure → (Nat → Step) → Database → List String
  | _, ms, [], _, _ => (ms.lookup target).getD []
  | vs, ms, (n, .view q _) :: rest, st, db => carried E target ((n, vs.plan q) :: vs) ((n, q.bases ms) :: ms) rest (fun i => st (i + 1)) db
  | vs, ms, (n, .result q cols) :: rest, st, db =>
    let d := (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n
    (cols.pick db q).bases ms ++ cols.reads ++
      if d.ok then carried E target vs ms rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows)) else []

end Flowtract.GoogleSql.Core
