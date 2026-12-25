import Flowtract.GoogleSql.Tree.Script.Nodes
import Flowtract.GoogleSql.Tree.PlainSample

/-!
# Flowtract.GoogleSql.Tree.Script.Lossy — tables that lose rows by age

BigQuery deletes the rows of a partition when it is older than the expiration of the table. When exactly is not known, and no statement of a
script says it. So the model allows the loss of **any** rows at **any** time after a write:

* `Scan.lossy` writes into a query that each scan of such a table delivers any part of its rows, each scan another part. The form is
  that of `TABLESAMPLE` (`Scan.Ev.sample`), which the conversion has already. The table of the node itself is among them where a statement of its
  script reads it: two places of one statement can then find different rows.
* `withLoss` writes into the script of the node that makes such a table, after each statement, a DELETE that removes any rows
  (`Target.loseRows`). Two statements that only read the table can meet different rows as well, so the DELETE stands between them too. The last
  statement that writes the table is then such a DELETE: the table a run leaves can lack any rows.

This allows more than BigQuery does (the partitions, their age and the number of days are not looked at), never less. **Trusted**: that an
expiration removes rows and changes nothing else, and that a statement that changes rows (UPDATE, DELETE, MERGE) still finds in its target every row
that a query inside it reads there. The target of such a statement is not a scan, and it is not rewritten: the rows it lacks are those the DELETE
before it removed, and a query inside the statement finds some of the rest, never a row that the target lacks.

Not proved here: that a run in which every scan of an expiring table delivers part of the rows is a run of the statement `Scan.lossy` writes
(a theorem in the way of `Scan.Ev.rename`). What is proved is the meaning of the parts: `Scan.loseRows_ok`, `Scan.lossy_table`, `Target.lose_any`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)
open Build

/-- **Any part of the rows of a scan.**

意味: 走査の行のうち、どの行が欠けていてもよいもの。1 行も欠けないことも、すべて欠けることもある。方法と大きさは、意味に関わらない。 -/
def Scan.loseRows (s : Scan) : Scan := .sample ⟨s.head.all, false, []⟩ s "BERNOULLI" (.lit intT (.int 50) false 0) "PERCENT"

section
variable (es : List String)

mutual
/-- 意味: 式の中の副問い合わせで、`es` のテーブルを読む走査のそれぞれを、どの行が欠けていてもよいもの（`Scan.loseRows`）に替えたもの。 -/
def Expr.lossy : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col c k => .col c k
  | .call f t as => .call f t (Expr.lossyAll as)
  | .cast t a s => .cast t a.lossy s
  | .makeStruct t as => .makeStruct t (Expr.lossyAll as)
  | .getField t a i => .getField t a.lossy i
  | .withExpr t vs a b => .withExpr t (Expr.lossyColumns vs) a.lossy b.lossy
  | .subquery t k ps none s => .subquery t k ps none s.lossy
  | .subquery t k ps (some a) s => .subquery t k ps (some a.lossy) s.lossy
def Expr.lossyAll : List Expr → List Expr
  | [] => []
  | a :: as => a.lossy :: Expr.lossyAll as
/-- The limit of an aggregate has a meaning only as a constant; it is left as it is. -/
def Agg.lossy : Agg → Agg
  | .mk f t as d n hv is l => .mk f t (Expr.lossyAll as) d n hv is l
def Win.lossy : Win → Win
  | .mk f t as d n fr => .mk f t (Expr.lossyAll as) d n fr
def WinGroup.lossy : WinGroup → WinGroup
  | .mk p is fs => .mk p is (WinGroup.lossyWins fs)
def WinGroup.lossyWins : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, w) :: ws => (c, w.lossy) :: WinGroup.lossyWins ws
def WinGroup.lossyAll : List WinGroup → List WinGroup
  | [] => []
  | g :: gs => g.lossy :: WinGroup.lossyAll gs
def Agg.lossyAll : List Agg → List Agg
  | [] => []
  | a :: as => a.lossy :: Agg.lossyAll as
def TvfArg.lossyAll : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar e.lossy :: TvfArg.lossyAll as
  | .relation s cs :: as => .relation s.lossy cs :: TvfArg.lossyAll as
  | .model n i :: as => .model n i :: TvfArg.lossyAll as
/-- 意味: `es` のテーブルを読む走査のそれぞれを、どの行が欠けていてもよいもの（`Scan.loseRows`）に替えたもの。同じテーブルを 2 か所で読めば、
欠ける行はそれぞれで違ってよい。WITH で付けた名前は、テーブルではないので替えない。 -/
def Scan.lossy : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => if es.contains n then (Scan.table h n a is).loseRows else .table h n a is
  | .filter h i p => .filter h i.lossy p.lossy
  | .project h cs i => .project h (Expr.lossyColumns cs) i.lossy
  | .join h k l r none u => .join h k l.lossy r.lossy none u
  | .join h k l r (some p) u => .join h k l.lossy r.lossy (some p.lossy) u
  | .aggregate h i ks as => .aggregate h i.lossy (Expr.lossyColumns ks) (Agg.lossyColumns as)
  | .grouping h i ks as gs cs b => .grouping h i.lossy (Expr.lossyColumns ks) (Agg.lossyColumns as) gs cs b.lossy
  | .keyed h s b => .keyed h s.lossy b.lossy
  | .analytic h i gs => .analytic h i.lossy (WinGroup.lossyAll gs)
  | .setOp h k is => .setOp h k (Scan.lossySides is)
  | .array h none as es off none out => .array h none (Expr.lossyAll as) es off none out
  | .array h none as es off (some p) out => .array h none (Expr.lossyAll as) es off (some p.lossy) out
  | .array h (some i) as es off none out => .array h (some i.lossy) (Expr.lossyAll as) es off none out
  | .array h (some i) as es off (some p) out => .array h (some i.lossy) (Expr.lossyAll as) es off (some p.lossy) out
  | .withs h es q => .withs h (Scan.lossyEntries es) q.lossy
  | .withRef h n => .withRef h n
  | .recursive h b st => .recursive h (Scan.lossySides b) (Scan.lossySides st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArg.lossyAll as) is sig
  | .orderBy h i is => .orderBy h i.lossy is
  | .limit h i c d => .limit h i.lossy c d
  | .pivot h i ks as t vs cs => .pivot h i.lossy (Expr.lossyColumns ks) (Agg.lossyAll as) t.lossy (Expr.lossyAll vs) cs
  | .unpivot h i vs c ls as ps n => .unpivot h i.lossy vs c (Expr.lossyAll ls) as (Expr.lossyColumns ps) n
  | .sample h i m z u => .sample h i.lossy m z.lossy u
def Expr.lossyColumns : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, e) :: cs => (c, e.lossy) :: Expr.lossyColumns cs
def Agg.lossyColumns : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, a) :: cs => (c, a.lossy) :: Agg.lossyColumns cs
def Scan.lossySides : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.lossy, cs) :: Scan.lossySides is
def Scan.lossyEntries : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.lossy) :: Scan.lossyEntries es
end

/-- 意味: 問い合わせ文の中の、`es` のテーブルを読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの。`es` が空なら、同じ文。 -/
def Stmt.lossy (s : Stmt) : Stmt := if es = [] then s else ⟨s.output, s.scan.lossy es⟩

/-- 意味: `Stmt.lossy` を、MERGE の句の式に行ったもの。 -/
def Clause.lossy (c : Clause) : Clause := ⟨c.side, c.cond.lossy es, c.act.map (Expr.lossyAll es)⟩

/-- 意味: `Stmt.lossy` を、行を変える文の式と走査に行ったもの。 -/
def Dml.lossy : Dml → Dml
  | .insert src => .insert (src.map fun s => (s.1.lossy es, Expr.lossyAll es s.2))
  | .update c sets => .update (c.lossy es) (sets.map (·.map (Expr.lossy es)))
  | .delete c => .delete (c.lossy es)
  | .truncate => .truncate
  | .merge s on cs => .merge (s.lossy es) (on.lossy es) (cs.map (·.lossy es))

/-- 意味: `Stmt.lossy` を、スクリプトの文に行ったもの。文が書くテーブルと、行を変える文の対象は、替えない。 -/
def Command.lossy : Command → Command
  | .dml t d => .dml t (d.lossy es)
  | .create n m p q => .create n m p (q.lossy es)
  | .set ns q => .set ns (q.lossy es)
  | .assert q => .assert (q.lossy es)
  | .query q => .query (q.lossy es)
  | .empty n m p cs => .empty n m p cs
  | .drop n q => .drop n q
end

/-- 意味: 問い合わせ文の結果から、どの行が欠けていてもよいもの。出力の列は変わらない。 -/
def Stmt.loseRows (s : Stmt) : Stmt := ⟨s.output, s.scan.loseRows⟩

/-- 意味: テーブルから、どの行を消してもよい DELETE の文。 -/
def Target.loseRows (t : Target) : Command := .dml t (.delete coin)

/-- No case for the rest: a new kind of statement has to say here what it leaves, and in `Command.lossy` what it reads.

意味: 文の後の、テーブル `n` とその列。無ければ「なし」。`before` は、文の前のもの。IF NOT EXISTS の付いた CREATE TABLE は、前からあるテーブルを
変えない。 -/
def Command.leaves (n : String) (before : Option Target) : Command → Option Target
  | .dml t _ => if t.name = n then some t else before
  | .create m mode _ q =>
    if m = n then (if mode = .keep && before.isSome then before else some ⟨n, fresh 1 (q.output.map fun c => { c.2 with name := c.1 }), []⟩) else before
  | .empty m mode _ cs => if m = n then (if mode = .keep && before.isSome then before else some ⟨n, fresh 1 cs, []⟩) else before
  | .drop m _ => if m = n then none else before
  | .set .. | .assert _ | .query _ => before

/-- 意味: 文の並びの、テーブル `n` が在る文のそれぞれの後に、`n` からどの行を消してもよい DELETE を挟んだもの。`now` は、最初の文の前の `n`。 -/
def withLoss (n : String) (now : Option Target) : List Command → List Command
  | [] => []
  | c :: cs =>
    let t := c.leaves n now
    c :: (t.toList.map Target.loseRows ++ withLoss n t cs)

/-! ## What the parts mean -/

/-- 題名: 期限で行が消えるテーブルが無ければ、問い合わせ文は変わらない

変数:
* `s` — 問い合わせ文 -/
theorem Stmt.lossy_nil (s : Stmt) : s.lossy [] = s := ite_eq_left rfl

/-- 題名: 期限で行が消えるテーブルを読む走査だけが、どの行が欠けていてもよい走査に替わる

変数:
* `es` — 期限で行が消えるテーブルの名前。例: `p.stg.events`
* `h` — 走査が渡す列
* `n` — 走査が読むテーブルの名前。例: `p.stg.events`
* `a` — 走査に書かれた別名
* `is` — テーブルでの列の位置 -/
theorem Scan.lossy_table (es : List String) (h : Head) (n a : String) (is : List Nat) :
    (Scan.table h n a is).lossy es = if es.contains n then (Scan.table h n a is).loseRows else .table h n a is := by
  simp only [Scan.lossy]

section
variable {M : Meaning} {x : Ctx} {o : Asn}

/-- 題名: どの行が欠けていてもよい走査に許される行は、もとの走査に許される行のどれかから、いくつかの行を除いたもののすべてである

除いた行の数に決まりは無い。順序にも意味は無い。

変数:
* `M` — 関数の意味
* `x` — 読めるテーブル
* `o` — 外側の問い合わせの行
* `s` — もとの走査。例: `p.stg.events` を読む走査
* `rows` — 行の並び
* `all` — もとの走査に許される行の並び
* `kept` — そのうち残った行 -/
theorem Scan.loseRows_ok {s : Scan} {rows : List Asn} :
    Scan.Ev M x o s.loseRows (.ok rows) ↔
      ∃ all kept, Scan.Ev M x o s (.ok all) ∧ kept.Sublist all ∧ Delivered ⟨s.head.all, false, []⟩ kept rows := by
  unfold Scan.loseRows
  constructor
  · intro h
    cases h with
    | sample h1 h2 h3 => exact ⟨_, _, h1, h2, h3⟩
  · rintro ⟨_, _, h1, h2, h3⟩
    exact .sample h1 h2 h3

/-- 題名: どの行が欠けていてもよい走査は、もとの走査が起こすエラーを起こしうる

変数:
* `s` — もとの走査
* `e` — エラー -/
theorem Scan.loseRows_error {s : Scan} {e : Err} (h : Scan.Ev M x o s (.error e)) : Scan.Ev M x o s.loseRows (.error e) := .sampleErr h
end

section
variable {D : Decls} {w : World} {node : String} {x : Ctx}

/-- Any part of the rows is what the condition `coin` can leave. -/
theorem coin_drops (h1 : Extern.leaves D.externs (builtin "$less") = true) (h2 : Extern.leaves D.externs (builtin "rand") = true) {ts ks : List Asn} (hs : ks.Sublist ts) :
    ∃ vs, Each (fun r v => Expr.Ev (meaning D w node) x .empty r coin (.ok v)) ts vs ∧
      ((ts.zip vs).filter (·.2 ≠ some (.bool true))).map (·.1) = ks := by
  induction hs with
  | slnil => exact ⟨[], trivial, rfl⟩
  | cons r _ ih =>
    obtain ⟨vs, e1, e2⟩ := ih
    exact ⟨some (.bool true) :: vs, ⟨(coin_ev h1 h2).2 (.inl rfl), e1⟩, by simpa using e2⟩
  | cons_cons r _ ih =>
    obtain ⟨vs, e1, e2⟩ := ih
    exact ⟨some (.bool false) :: vs, ⟨(coin_ev h1 h2).2 (.inr rfl), e1⟩, by simpa using e2⟩

/-- 題名: スクリプトの文の間に挟む DELETE は、テーブルのどの行を消した結果も許す

`$less` と `rand` は、比較の < と関数 RAND の、解析木での名前。プロジェクトがその名前の外部の処理を宣言していないことを仮定する。宣言していれば、変換が断る。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.events`
* `x` — 読めるテーブル
* `t` — 期限で行が消えるテーブル。例: `p.mart.events`
* `ts` — 文の前の行
* `ks` — 消えずに残る行
* `kept` — その行の、列の値の並び
* `rows` — 文の後の行 -/
theorem Target.lose_any (h1 : Extern.leaves D.externs (builtin "$less") = true) (h2 : Extern.leaves D.externs (builtin "rand") = true) {t : Target}
    {ts ks : List Asn} {kept rows : List (List Value)} (hr : Scan.Ev (meaning D w node) x .empty t.scan (.ok ts)) (hs : ks.Sublist ts)
    (hk : Each (fun r v => r.vals t.ids = some v) ks kept) (hp : rows.Perm kept) :
    Dml.Ev (meaning D w node) x t (.delete coin) (.ok rows) := by
  obtain ⟨vs, e1, e2⟩ := coin_drops (w := w) (node := node) (x := x) h1 h2 hs
  exact .delete hr e1 (e2 ▸ hk) hp
end

end Flowtract.GoogleSql.Tree
