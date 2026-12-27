import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Tree.Script.Inline

/-!
# Flowtract.GoogleSql.Tree.Script.Blind — columns the analyzer knows and the model does not

`TIMESTAMP(12)` is TIMESTAMP to the analyzer, so its answer does not tell such a column from one whose values the model has. A scan lists every column of its
table, also those the statement does not read; read as a TIMESTAMP, the column would have to be there. So before the rules read an answer, the columns of a table that
have no value in the model (`Layout.blind`) get a type of their own (`fineKind`) wherever the answer names them, and also where a query of WITH or
a set operation passes them on under a new number (`links`). From there on such a column is like one of any other type without values: a scan leaves it out, and
an expression that reads it, or an output that has it, is refused.

Nothing rests on finding every such column: one that is overlooked stays a TIMESTAMP without a place in its table, and the conversion refuses the scan.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-- BigQuery has the precisions 6 and 12 (REST reference, `timestampPrecision`); 6 is the plain TIMESTAMP.

意味: マイクロ秒より細かい TIMESTAMP の、型の名前。解析器の型には無く、値の意味も無い。 -/
def fineKind : String := "TIMESTAMP(12)"

/-- 意味: 宣言された列のうち、値の意味を持たないものの、宣言での位置。 -/
def Layout.blind (l : Layout) : List Nat := (List.range l.pos.length).filter fun i => (l.pos[i]?).any Option.isNone

/-- 意味: 宣言されたテーブル `n` の、値の意味を持たない列の位置。知らない名前では空。 -/
def Decls.blind (D : Decls) (n : String) : List Nat := ((D.tables n).map Layout.blind).getD []

mutual
/-- 意味: メッセージの中のメッセージを、中のものから順に `f` で置き換えたもの。`skip` に当てはまるものは、中も含めてそのまま残す。 -/
def mapUnless (skip : Msg → Bool) (f : Msg → Msg) : Msg → Msg
  | .mk t fs => if skip (.mk t fs) then .mk t fs else f (.mk t (mapUnlessF skip f fs))
def mapUnlessF (skip : Msg → Bool) (f : Msg → Msg) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (g, vs) :: rest => (g, mapUnlessV skip f vs) :: mapUnlessF skip f rest
def mapUnlessV (skip : Msg → Bool) (f : Msg → Msg) : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (mapUnless skip f m) :: mapUnlessV skip f vs
  | v :: vs => v :: mapUnlessV skip f vs
end

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、種類が `kinds` のどれかであるメッセージ。 -/
def ofKinds (kinds : List String) : Msg → List Msg
  | .mk t fs => (if kinds.contains t then [.mk t fs] else []) ++ ofKindsF kinds fs
def ofKindsF (kinds : List String) : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => ofKindsV kinds vs ++ ofKindsF kinds rest
def ofKindsV (kinds : List String) : List Val → List Msg
  | [] => []
  | .msg m :: vs => ofKinds kinds m ++ ofKindsV kinds vs
  | _ :: vs => ofKindsV kinds vs
end

/-- 意味: 列（`ResolvedColumnProto`）の番号。 -/
def columnId (c : Msg) : Option Int := match c.get? "column_id" with
  | some [.int i] => some i
  | _ => none

/-- 意味: 走査 `s` が上に渡す列の番号。どの種類の走査でも、`parent` をたどった先の `ResolvedScanProto` が述べる。 -/
def passedIds : (fuel : Nat) → (s : Msg) → List (Option Int)
  | 0, _ => []
  | n + 1, s =>
    if s.type = "googlesql.ResolvedScanProto" then (msgsOf "column_list" s).map columnId
    else match s with
      | .mk "googlesql.AnyResolvedScanProto" [(_, [.msg x])] => passedIds n x
      | _ => ((oneMsg s "parent").map (passedIds n)).getD []

/-- 意味: 列の番号の並び `xs` の列を、`ys` の同じ位置の列に渡すこと。 -/
def linked (xs ys : List (Option Int)) : List (Int × Int) := (xs.zip ys).filterMap fun p => p.1.bind fun x => p.2.map (x, ·)

/-- Every other scan passes a column on under its number, or computes a new one with an expression, which reads it.

意味: 答え `m` の中で、列が別の番号の列に、値のまま渡る所。`WITH` の問い合わせを読む走査と、集合演算か再帰の入力である。渡す列と、渡された列の番号の組。 -/
def links (m : Msg) : List (Int × Int) :=
  let entries := ofKinds ["googlesql.ResolvedWithEntryProto"] m
  let refs := ofKinds ["googlesql.ResolvedWithRefScanProto"] m
  let sets := ofKinds ["googlesql.ResolvedSetOperationScanProto", "googlesql.ResolvedRecursiveScanProto"] m
  (refs.flatMap fun r => (entries.filter fun e => e.get? "with_query_name" == r.get? "with_query_name").flatMap fun e =>
    linked (((oneMsg e "with_subquery").map (passedIds 16)).getD []) (passedIds 16 r)) ++
  sets.flatMap fun s => (msgsOf "input_item_list" s ++ msgsOf "non_recursive_term" s ++ msgsOf "recursive_term" s).flatMap fun i =>
    linked ((msgsOf "output_column_list" i).map columnId) (passedIds 16 s)

/-- 意味: 列の番号 `known` に、`ls` をたどって値が渡る列の番号を加えたもの。 -/
def reached (ls : List (Int × Int)) : (fuel : Nat) → (known : List Int) → List Int
  | 0, known => known
  | n + 1, known =>
    match (ls.filter fun l => known.contains l.1 && !known.contains l.2).map (·.2) with
    | [] => known
    | new => reached ls n (new.eraseDups ++ known)

/-- 意味: テーブルの走査 `c` の列のうち、値の意味を持たないものの番号。 -/
def blindOf (blind : String → List Nat) (c : Msg) : List Int :=
  match (tableNamed c).map blind, c.get? "column_index_list" with
  | some (b :: bs), some is => ((passedIds 16 c).zip is).filterMap fun
    | (some id, .int i) => if (b :: bs).contains i.toNat then some id else none
    | _ => none
  | _, _ => []

mutual
/-- 意味: 型 `m` の中の TIMESTAMP を、`fineKind` にしたもの。配列の要素の型も含む。 -/
def finer : Msg → Msg
  | .mk t fs => .mk t (finerF fs)
def finerF : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => (f, finerV vs) :: finerF rest
def finerV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (finer m) :: finerV vs
  | .enum "TYPE_TIMESTAMP" :: vs => .enum ("TYPE_" ++ fineKind) :: finerV vs
  | v :: vs => v :: finerV vs
end

/-- 意味: 番号が `ids` にある列の、型を `finer` にしたもの。ほかのメッセージは、そのまま。 -/
def blindColumn (ids : List Int) (m : Msg) : Msg :=
  match m with
  | .mk "googlesql.ResolvedColumnProto" fs =>
    if (columnId m).any ids.contains then .mk "googlesql.ResolvedColumnProto" (fs.map fun f => if f.1 = "type" then (f.1, finerV f.2) else f) else m
  | _ => m

/-- 意味: 答え `m` の中の、値の意味を持たない列の型を、`fineKind` にしたもの。`blind` は、テーブルの、そのような列の位置。そのような列が無ければ、`m` のまま。 -/
def blinded (blind : String → List Nat) (m : Msg) : Msg :=
  match (tablesOf m).flatMap (blindOf blind) with
  | [] => m
  | ids => let ls := links m; mapUnless (fun _ => false) (blindColumn (reached ls ls.length ids)) m

/-- 意味: 答え `m` が名前で挙げるテーブルの名前。 -/
def scannedNames (m : Msg) : List String := (tablesOf m).filterMap tableNamed

theorem blinded_congr {T T' : String → List Nat} {m : Msg} (h : ∀ n ∈ scannedNames m, T n = T' n) : blinded T m = blinded T' m := by
  have : (tablesOf m).flatMap (blindOf T) = (tablesOf m).flatMap (blindOf T') := by
    rw [List.flatMap, List.flatMap, List.map_congr_left fun c hc => ?_]
    unfold blindOf
    cases hn : tableNamed c with
    | none => rfl
    | some n => simp only [Option.map_some, h n (List.mem_filterMap.2 ⟨c, hc, hn⟩)]
  unfold blinded
  rw [this]

/-- 題名: 答えの挙げるどのテーブルの列にも値の意味があれば、列の型は解析器の答えのままである

変数:
* `T` — テーブルの、値の意味を持たない列の位置
* `m` — 解析器の答え -/
theorem blinded_same {T : String → List Nat} {m : Msg} (h : ∀ n ∈ scannedNames m, T n = []) : blinded T m = m := by
  have : (tablesOf m).flatMap (blindOf T) = [] := List.flatMap_eq_nil_iff.2 fun c hc => by
    unfold blindOf
    cases hn : tableNamed c with
    | none => rfl
    | some n => simp only [Option.map_some, h n (List.mem_filterMap.2 ⟨c, hc, hn⟩)]
  unfold blinded
  rw [this]

end Flowtract.GoogleSql.Tree
