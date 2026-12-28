import Flowtract.Translate.CopiesRead
import Flowtract.Translate.BranchesRun

/-!
# Flowtract.Translate.CopiesSame — the statements for copy jobs are among those the theorems about scripts speak of

`step_copies_read` speaks of one job of an update with `copy_partitions`; `step_branches_run` and `step_live_run` speak of a whole script (`OfJobs`). Both take a node from where
its trees come from (`OriginWith`). `OfJobs.copies` joins them: whatever script `OfJobs` names for the update of such a node, its statements hold those in place of the copy jobs.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (copyForm? ReplacesParts Command)

/-- The statements of the first `m` jobs, and those of the others. -/
theorem Jobs.split {t : Desk} {j : Nat} {s : GoogleSql.Tree.Scope} {xs cs s'} (h : Jobs t j s xs cs s') :
    ∀ m, ∃ a s1 b, cs = a ++ b ∧ Jobs t j s (xs.take m) a s1 ∧ Jobs t (j + m) s1 (xs.drop m) b s' := by
  induction h with
  | nil => intro m; exact ⟨[], _, [], rfl, by simpa using .nil, by simpa using .nil⟩
  | @cons j s text texts r x its cs s' cs' s'' h1 h2 h3 h4 h5 ih =>
    intro m
    cases m with
    | zero => exact ⟨[], s, _, rfl, .nil, .cons h1 h2 h3 h4 h5⟩
    | succ m =>
      obtain ⟨a, s1, b, e, k1, k2⟩ := ih m
      exact ⟨cs ++ a, s1, b, by rw [e, List.append_assoc], .cons h1 h2 h3 h4 k1, by rw [show j + (m + 1) = j + 1 + m by omega]; exact k2⟩

/-- **The script of an update with `copy_partitions` holds the statements in place of the copy jobs.** The hypotheses are what `step_branches_run` and `step_live_run` say of the node.

題名: `copy_partitions` の更新で実行するスクリプトの文の並びは、複製の代わりの文を、中間テーブルを作る文の後に含む

ノードの木 `.update c u rf rw'` が成果物のノード `n` から来て、場合 `b` でテーブルが在り、全件更新でないとき、そこで実行するスクリプトから読んだ文の並び `cmds` は、複製の代わりの文 `copies` を、
中間テーブルを作る文の後に含む。`copies` は、対象のテーブルの分割で、中間テーブルの行の分割だけを、丸ごと置き換える。

述べていないこと: 期限で消える行や写しのために加わった文が、`copies` の間に入ったときの結果。`cmds` は、読んだ文の並びである。

変数:
* `snap` — ビューを、読んだ時点の結果を写し取ったテーブルとして載せること
* `desk` — 送る道ごとの、読み取りの材料
* `ages`、`tables` — 期限の宣言と、解析のときに宣言した表
* `moved`、`fades` — 名前を後の内容へ替えたノードと、文が分割の期限を設定したテーブル
* `n` — 成果物から読み取ったノード
* `b` — 場合。例: テーブルが在り、全件更新は求められていない
* `sql` — ノードの SQL
* `c`、`u`、`rf`、`rw'` — 作成、更新、全件更新、テーブルが在るときの別の全件更新の文の並び
* `t` — 更新の道の、読み取りの材料
* `before` — 最初の文の前に見えるもの
* `texts` — 更新で送るジョブの文字列
* `cmds` — 読んだ文の並び
* `w` — 実行するスクリプト
* `inc` — 増分更新の宣言
* `k` — 中間テーブルを作るジョブより前に送るジョブの数
* `source` — 複製の元の中間テーブルの名前
* `D` — 宣言
* `pre`、`copies`、`post` — 複製の代わりの文と、その前と後の文
* `key` — 行の分割の決まり方
* `first`、`seen` — 中間テーブルを作るジョブまでの文と、その後に見えるもの
* `x` — 複製の代わりの文を始める前に見える、対象のテーブル -/
theorem OfJobs.copies {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved fades : List String} {n : Adapter.RawNode} {b : GoogleSql.Core.Branch} {sql : String}
    {c u rf rw' t before texts cmds w inc k source} {D : GoogleSql.Tree.Decls} (hs : OriginWith snap desk ages tables moved n sql fades (.update c u rf rw'))
    (hj : OfJobs desk ages tables moved n b t before texts cmds w) (hi : n.incremental = some inc) (hp : b.present = true) (hr : ¬(b.refresh = true ∧ inc.fullRefresh = .allowed))
    (hk : n.asked .incremental = some k) (hc : n.copySource = some source) (hd : (desk "incremental").env = D.env) :
    ∃ pre copies post key, cmds = pre ++ copies ++ post ∧ copyForm? D.env n.name source copies = some key ∧ ReplacesParts D n.name source copies key ∧
      ∃ first seen x, Jobs t 0 before (texts.take (k + 1)) first seen ∧ pre = first ∧ seen.table? n.name = some x ∧ key.divides x = true := by
  generalize hu : GoogleSql.Tree.Stage.update c u rf rw' = src at hs
  cases hs with
  | query | view => rcases stageOf_forms snap n.kind _ with e | e | e | e <;> rw [e] at hu <;> cases hu
  | script | only | operation => cases hu
  | keeps _ _ _ h => cases hi.symm.trans h
  | @update _ creation _ s1 own _ texts1 _ _ _ h1 h2 h3 h4 _ h6 h7 h8 _ _ _ =>
    cases hu
    subst h8
    obtain ⟨_, h7⟩ := h7
    obtain ⟨first, seen, copies, after, key, j1, j2, f, r, x, hx, hv⟩ := h7.replaces hk hc hd
    cases hj with
    | operation _ h => cases hi.symm.trans h
    | script ch hj =>
      cases ch with
      | table h | first _ h | again _ h => cases hi.symm.trans h
      | create _ _ h => cases hp.symm.trans h
      | refresh h hb ha | fresh h hb _ ha | rebuild h hb _ ha => cases hi.symm.trans h; exact absurd ⟨hb, ha⟩ hr
      | @update _ creation' _ s2 own' texts2 g1 _ _ g4 g5 g6 g7 =>
        cases h2.symm.trans g4
        obtain ⟨_, _, a1, -⟩ := h3
        obtain ⟨_, _, a2, -⟩ := g5
        obtain ⟨-, e⟩ := a1.unique a2
        subst e
        cases h4.symm.trans g6
        cases h6.symm.trans g7
        obtain ⟨p, s3, q, e1, q1, q2⟩ := hj.split (k + 1)
        obtain ⟨e2, e3⟩ := j1.unique q1
        subst e2 e3
        obtain ⟨p2, s4, q', e4, q3, -⟩ := q2.split 1
        rw [Nat.zero_add] at q3
        obtain ⟨e5, -⟩ := j2.unique q3
        subst e5
        exact ⟨first, copies, q', key, by rw [e1, e4, List.append_assoc], f, r, first, seen, x, j1, rfl, hx, hv⟩

end Flowtract.Translate
