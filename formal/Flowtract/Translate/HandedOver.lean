import Flowtract.Translate.StandIn
import Flowtract.GoogleSql.Tree.Handed
import Flowtract.GoogleSql.Tree.Mean

/-!
# Flowtract.Translate.HandedOver — the rows of the dependencies reach the contract

`standIn` writes the query that stands for a table a program makes. Whether the resolved statement of that query says what was meant is not left to the analyzer and to
the way the text was written: `handsOver` reads it from the statement, and `queryStep` goes on only if it does. `handedOver` says what that establishes.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Fed HandedRows Passing Stmt Tables)
open Flowtract.GoogleSql.Core (Value RunWorld)

/-- 意味: 宣言された列の中での、列 `c` の位置。大文字と小文字を区別しない。同じ名前の列が 2 つあれば「なし」。 -/
def columnPlace (t : Schema.Table) (c : String) : Option Nat :=
  match t.columns.zipIdx.filter fun x => Schema.nameKey x.1.name = Schema.nameKey c with
  | [(_, i)] => some i
  | _ => none

/-- **The value of an input column.** BigQuery converts implicitly where the type of the contract is wider than that of the column (INT64 to FLOAT64, for example); then the program gets the
converted value, and the model says so.

意味: 契約の入力の列 `c` が、宣言された依存先 `t` の列から受け取る値の出どころ。2 つの型が同じなら、列の値そのもの。違えば、列の型から契約の型に変換した値。 -/
def takenFrom (t : Schema.Table) (c : InputColumn) : Option Fed :=
  (columnPlace t c.column).map fun i => match (t.columns[i]?).bind columnType? with
    | some a => if a = c.type then .at i else .cast (GoogleSql.Tree.plainTy a) (GoogleSql.Tree.plainTy c.type) (.at i)
    | none => .at i

/-- 意味: 契約の入力の列 `cols` の、依存先 `t` の行についての値の出どころ。初めの列は、依存先の名前。その依存先の列でないものは NULL。 -/
def fedOf (cols : List InputColumn) (t : Schema.Table) : Option (List Fed) :=
  (cols.mapM fun c => if c.table = t.table then takenFrom t c else some (.val none)).map (.val (some (.str t.table)) :: ·)

/-- 意味: プログラムが作るテーブルの契約 `c` に渡すべき行。宣言された依存先 `deps` のそれぞれの、すべての行を、契約の入力の列にそろえたもの。`name` は、依存先の今の内容の名前。 -/
def handedParts (name : String → String) (c : ContractDecl) (deps : List String) (tables : List Schema.Table) : Option (List (String × List Fed)) :=
  match c.form with
  | .table input _ =>
    match (c.inputs.zip input).drop 1 |>.mapM (inputColumn deps.eraseDups) with
    | .ok cols => deps.eraseDups.mapM fun d => (tables.find? (·.table = d)).bind fun t => (fedOf cols t).map (name d, ·)
    | .error _ => none
  | _ => none

/-- 意味: 文 `s` が、契約の相手 `node:<n>` に、`parts` の行をちょうど渡し、その結果をそのまま返すこと。 -/
def HandsTo (cs : List ContractDecl) (n : String) (parts : List (String × List Fed)) (s : Stmt) : Prop :=
  ∃ y c, s.handed? = some y ∧ y.parts = parts ∧ (treeDecls [] cs).tvf? y.fn y.sig none y.resolved [] = some c ∧ c.callee = nodeCallee n ∧ ∃ i o, c.form = .table i o

/-- 意味: `HandsTo` を確かめる計算。 -/
def hands (cs : List ContractDecl) (n : String) (parts : Option (List (String × List Fed))) (s : Stmt) : Bool :=
  match s.handed?, parts with
  | some y, some ps => decide (y.parts = ps) && match (treeDecls [] cs).tvf? y.fn y.sig none y.resolved [] with
    | some c => decide (c.callee = nodeCallee n) && match c.form with | .table .. => true | _ => false
    | none => false
  | _, _ => false

theorem hands_ok {cs : List ContractDecl} {n : String} {parts : Option (List (String × List Fed))} {s : Stmt} (h : hands cs n parts s = true) :
    ∃ ps, parts = some ps ∧ HandsTo cs n ps s := by
  unfold hands at h
  split at h
  · rename_i y ps hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨h3, h4⟩ := h2
      split at h4
      · rename_i i o hf; exact ⟨ps, rfl, y, c, hy, h1, hc, h3, i, o, hf⟩
      · cases h4
    · cases h2
  · cases h

/-- 意味: プログラムが作るノード `n` について、解析した文 `s` が、宣言された依存先の行をちょうど契約に渡すこと。検証の対象になる、依存先の今の内容を読む文 `r` についても同じ。期限で行が消えるテーブルを読むか作るとき
（`fades`）は、`r` に、消えうる行を書き加えるので、書き加える前の `s` だけを確かめる。プログラムが作るのでないノードでは、いつでも成り立つ。 -/
def handsOver (cs : List ContractDecl) (n : RawNode) (tables : List Schema.Table) (name : String → String) (fades : Bool) (s r : Stmt) : Bool :=
  n.external.isNone || (cs.find? fun c => c.callee = nodeCallee n.name).any fun c =>
    hands cs n.name (handedParts id c n.declaredDeps tables) s && (fades || hands cs n.name (handedParts name c n.declaredDeps tables) r)

theorem handsOver_ok {cs : List ContractDecl} {n : RawNode} {tables : List Schema.Table} {name : String → String} {fades : Bool} {s r : Stmt}
    (h : handsOver cs n tables name fades s r = true) (hn : n.external.isSome = true) : ∃ c ∈ cs, c.callee = nodeCallee n.name ∧
      (∃ ps, handedParts id c n.declaredDeps tables = some ps ∧ HandsTo cs n.name ps s) ∧
      (fades = false → ∃ ps, handedParts name c n.declaredDeps tables = some ps ∧ HandsTo cs n.name ps r) := by
  unfold handsOver at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Option.isNone_iff_eq_none.1 h] at hn; cases hn
  · obtain ⟨c, h1, h2⟩ := (Option.any_eq_true _ _).1 h
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
    refine ⟨c, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, hands_ok h3, fun hf => ?_⟩
    rw [hf, Bool.false_or] at h4
    exact hands_ok h4

/-- 題名: 契約から書いた問い合わせの、許されるどの結果も、依存先のすべての行を、契約の述べる入力の列にそろえて同じ数だけ渡されたプログラムの契約の、答えの行そのものである

渡る値は、依存先の列の値である。契約の型が列の型と違うときは、それを CAST の意味で変換した値である（`takenFrom`）。
渡る行の順序は決まらない。

変数:
* `cs` — 宣言された契約
* `n` — プログラムが作るテーブルの名前。例: `p.mart.py_order_counts`
* `ps` — 渡すべき行の、依存先ごとの出どころ
* `s` — 契約から書いた問い合わせの、解析木
* `D` — 変換が使う宣言
* `E` — 実行の環境。外部の処理の答えを含む
* `node` — 問い合わせを実行するノード
* `T` — 読むテーブルの内容
* `t` — 問い合わせの結果の行 -/
theorem handedOver {cs : List ContractDecl} {n : String} {ps : List (String × List Fed)} {s : Stmt} (h : HandsTo cs n ps s) {D : GoogleSql.Tree.Decls} (hD : D.externs = externs cs)
    {E : RunWorld} {node : String} {T : Tables} {t : List (List Value)} (ht : GoogleSql.Tree.Stmt.Ev (GoogleSql.Tree.meaning D (E.at node) node) T s (.ok t)) :
    ∃ rows given site u, HandedRows (GoogleSql.Tree.meaning D (E.at node) node) T ps rows ∧ given.Perm rows ∧ E.ext site (nodeCallee n) ⟨[], given⟩ = .ok u ∧ t.Perm u := by
  obtain ⟨y, c, h1, rfl, h2, h3, i, o, h4⟩ := h
  obtain ⟨rows, rows₀, u, h5, h6, h7, h8⟩ := GoogleSql.Tree.handed_rows h1 ht
  obtain ⟨site, c', consts, tables, rows', -, h9, h10, ⟨united, h11, h12⟩, h13⟩ := h7
  have hg : consts = [] ∧ c'.callee.model = none ∧ tables = [rows] := by
    simp only [GoogleSql.Tree.meaning.Given, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h10
    exact ⟨h10.1.symm, h10.2.1.symm, h10.2.2.symm⟩
  obtain ⟨rfl, hm, rfl⟩ := hg
  have : c' = c := by
    unfold GoogleSql.Tree.Decls.tvf? at h2 h9
    rw [hD, hm] at h9
    exact Option.some.inj (h9.symm.trans h2)
  subst this
  rw [h4] at h11 h13
  simp only [GoogleSql.Core.Form.handed, Option.some.injEq] at h11
  subst h11
  obtain ⟨-, h13⟩ := h13
  rw [h3] at h13
  refine ⟨rows₀, rows', site, u, h5, h12.trans h6, ?_, h8⟩
  cases e : (E.at node).ext site (nodeCallee n) ⟨GoogleSql.Tree.givenOf [], rows'⟩ with
  | error => rw [e] at h13; cases h13
  | ok v => rw [e] at h13; cases h13; exact e

end Flowtract.Translate
