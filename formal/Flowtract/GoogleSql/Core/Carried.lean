import Flowtract.GoogleSql.Core.Taken
import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.GoogleSql.Core.Carried — the tables the statements of one run read

`Closure.sources` lists what the statements of a pipeline read by their text, also a statement in a branch of a script. `Closure.carried` lists what they
read in one run: a statement of a branch the run does not take reads nothing. A counterexample may give the plain name of an input only the rows of a
reading that is certain here (`Verify.Counterexample.NamesHappen`).

This is the one place that knows how a condition is kept in the model.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 1 回の実行で、文が読むテーブルの名前の並び。どの名前にも、その文を実行することが確かかどうかが付く。`vs` と `ms` は、前のビューの定義と、もとのテーブルの
名前。`db` は、その文までの実行の結果。

* 実行しない分岐の文が読むものは、挙げない。
* 実行しない分岐の変数を、行を通す条件とは違う形で読む文（分岐の中の `SET` など）が読むものは、確かでない。
* 失敗した文より後の文が読むものは、確かでない。

例: `IF n > 0 THEN INSERT … SELECT … FROM raw.t; END IF` の `raw.t` は、`n` が 0 の実行では挙がらない。 -/
def Closure.carried (E : RunWorld) (target : String) : Views → ViewBases → Closure → (Nat → Step) → Database → List (String × Bool)
  | _, ms, [], _, _ => ((ms.lookup target).getD []).map (·, true)
  | vs, ms, (n, .view q _) :: rest, st, db => carried E target ((n, vs.plan q) :: vs) ((n, q.bases ms) :: ms) rest (fun i => st (i + 1)) db
  | vs, ms, (n, .result q cols) :: rest, st, db =>
    let reads := (q.taken db).bases ms
    let sure := reads.all fun m => !(isBranchFlag m && branchClosed db m)
    let d := (vs.plan q).answer cols (E.at n) db (st 0).choice n
    reads.map (·, sure) ++
      if d.ok then carried E target vs ms rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
      else (Closure.sources target ms rest).map (·, false)

end Flowtract.GoogleSql.Core
