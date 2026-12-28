import Flowtract.GoogleSql.Tree.ByName
import Flowtract.Schema.Earlier

/-!
# Flowtract.GoogleSql.Tree.Named — a call names exactly the function and the model that were declared

The analyzer finds functions and models without regard to letter case and answers with the declared
name. BigQuery tells `p.d.score` and `p.d.Score` apart. So a statement that writes one of them could be
given the contract of the other. The answer does not say how the name was written; the statement does,
at the place of the call.

`nameReasons` compares the two: before the opening parenthesis stands the declared name and nothing
else but quotes and white space; if a model is handed over, `MODEL` and its declared name are the first
argument. Anything else (a comment in between, an escape in a quoted name) is refused. The names of
the functions in a namespace (`ML.PREDICT`) have no letter case in BigQuery, so there it is ignored.

The same holds for the tables a statement reads or writes: `tableReasons` compares the name at the place of every table scan with the
table that the answer names there. The source of CREATE TABLE LIKE has no place of its own in an answer; it is looked for behind the
name of the new table.

A call whose contract leaves the order of the output columns open is accepted only in a statement that reads the
result by the names of its columns (`orderReasons`, `Tree.ByName`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 宣言した外部の関数の、文での名前。`cased` は、大文字と小文字を区別するか。`placed` は、結果の列の順序が決まっているか。決まっていなければ、
文は結果の列を名前で読まなければならない。 -/
structure Spelling where
  name : String
  cased : Bool
  placed : Bool := true
  deriving DecidableEq, Repr

/-- 意味: 答えの中の名前と番号から、宣言した名前を得る対応。関数についてと、モデルについて。`several` は、関数の、0 から数えたその位置の引数に、間で変換がありうる別々の型を、契約が書いていること。最後の引数は、渡す値が、型の書かれていない NULL でありうるか。そのような関数は、
引数の型を 1 つには宣言していない。 -/
structure Spellings where
  fn : String → Int → Option Spelling := fun _ _ => none
  model : String → Int → Option String := fun _ _ => none
  several : String → Nat → Bool → Bool := fun _ _ _ => false

/-- The group, in the catalog, of the functions that a script makes. It is part of the name in the answer, so no other function has such a name. -/
def scriptGroup : String := "FlowtractScript"

/-- 意味: 答えの中の関数の名前 `n` が、スクリプトが作った関数のものなら、その文での名前。BigQuery は、利用者の作った関数の名前の大文字と小文字を区別する。 -/
def scriptSpelling (n : String) : Option Spelling :=
  if (scriptGroup ++ ":").toList.isPrefixOf n.toList then some ⟨String.ofList (n.toList.drop (scriptGroup.length + 1)), true, true⟩ else none

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、すべての関数と表関数の呼び出し。 -/
def callsOf : Msg → List Msg
  | .mk t fs => (if t = "googlesql.ResolvedFunctionCallBaseProto" ∨ t = "googlesql.ResolvedTVFScanProto" then [.mk t fs] else []) ++ callsOfF fs
def callsOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => callsOfV vs ++ callsOfF rest
def callsOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => callsOf m ++ callsOfV vs
  | _ :: vs => callsOfV vs
end

/-- 意味: 答えが述べる、呼び出された関数の名前と、シグネチャの番号。 -/
def calledName (c : Msg) : Option (String × Int) := do
  let (f, s) := if c.type = "googlesql.ResolvedTVFScanProto" then ("tvf", "function_call_signature") else ("function", "signature")
  match (← oneMsg c f).get? "name", (← oneMsg c s).get? "context_id" with
  | some [.str n], some [.int k] => some (n, k)
  | _, _ => none

/-- 意味: 呼び出しの引数の中のモデルの、宣言した名前。宣言に無いモデルは、空の名前になり、どの書き方とも合わない。 -/
def modelsOf (spelling : Spellings) (c : Msg) : List String := ((c.get? "argument_list").getD []).filterMap fun
  | .msg a => (oneMsg a "model").map fun x => ((oneMsg x "model").bind fun m => match m.get? "name", m.get? "serialization_id" with
    | some [.str n], some [.int i] => spelling.model n i
    | _, _ => none).getD ""
  | _ => none

/-- Without quotes and white space. -/
def bareChars (cs : List Char) : List Char := cs.filter fun c => c ≠ '`' && !c.isWhitespace

/-- 意味: 呼び出しの文字列 `t` が、書かれるべき名前で始まり、開き括弧が続くこと。モデルがあれば、最初の引数が
`MODEL` とその名前であること。 -/
def writtenAs (s : Spelling) (models : List String) (t : String) : Bool :=
  let head := bareChars (t.toList.takeWhile (· ≠ '('))
  let rest := (t.toList.dropWhile (· ≠ '(')).drop 1 |>.dropWhile (·.isWhitespace)
  let arg := (rest.drop 5).takeWhile fun c => c ≠ ',' && c ≠ ')'
  (if s.cased then head = s.name.toList else head.map (·.toLower) = s.name.toList.map (·.toLower)) &&
  match models with
  | [] => true
  | [m] => (rest.take 5).map (·.toLower) = "model".toList && (arg.head?.any fun c => c = '`' || c.isWhitespace) && bareChars arg = m.toList
  | _ => false

/-- 意味: 1 つの呼び出しの名前の書き方が、宣言した名前と合っていること。宣言した関数でなければ、確かめることは無い。 -/
def Named (spelling : Spellings) (sql : String) (c : Msg) : Prop :=
  ∀ n k s, calledName c = some (n, k) → spelling.fn n k = some s →
    ∃ p t, placeOf c = some p ∧ textAt sql p = some t ∧ writtenAs s (modelsOf spelling c) t = true

/-- 意味: 1 つの呼び出しを、名前の書き方のために断る理由。 -/
def nameReason (spelling : Spellings) (sql : String) (c : Msg) : List ReadRefusal :=
  match (calledName c).bind fun x => spelling.fn x.1 x.2 with
  | none => []
  | some s => match (placeOf c).bind (textAt sql) with
    | some t => if writtenAs s (modelsOf spelling c) t then [] else [.spelled s.name (modelsOf spelling c)]
    | none => [.spelled s.name (modelsOf spelling c)]

/-- 意味: 文の、結果の列の順序が決まっていない呼び出しと、その関数の名前。 -/
def unplacedCalls (spelling : Spellings) (m : Msg) : List (String × Msg) := (callsOf m).filterMap fun c =>
  match (calledName c).bind fun x => spelling.fn x.1 x.2 with
  | some s => if s.placed then none else some (s.name, c)
  | none => none

/-- 意味: 結果の列の順序が決まっていない呼び出しを、文がその順序に依りうるために断る理由（`Tree.ByName`）。 -/
def orderReasons (spelling : Spellings) (sql : String) (m : Msg) : List ReadRefusal :=
  let cs := unplacedCalls spelling m
  if byName (cs.map (·.1)) cs.length sql && !cs.any (fun c => wholeRow m c.2) || cs.isEmpty then [] else (cs.map (·.1)).eraseDups.map .ordered

/-- **An argument the analyzer did not convert.** To the type of a contract the analyzer converts an argument by a cast around it, by writing a constant with the other type, or
inside a `STRUCT(…)`. A constant of type INT64, STRING or BOOL is always written as one; every other constant may have been converted. A cast of the author looks like one of the analyzer.

意味: 呼び出しの引数 `a` が、書かれたままの型で渡されると、答えから分かること。型の変換、`STRUCT(…)`、解析のときのパラメーター、INT64 と STRING と BOOL のほかの定数、NULL では、分からない。 -/
def passedAsWritten (a : Msg) : Bool := match a.fields with
  | [(arm, [.msg x])] =>
    if arm = "resolved_literal_node" then
      !nullLiteral x && (match ((oneMsg x "value").bind (oneMsg · "type")).bind (·.get? "type_kind") with
        | some [.enum k] => decide (k ∈ ["TYPE_INT64", "TYPE_STRING", "TYPE_BOOL"])
        | _ => false)
    else decide (arm ∉ ["resolved_cast_node", "resolved_make_struct_node", "resolved_parameter_node"])
  | _ => false

/-- 意味: 呼び出しの引数が、定数の NULL か、定数の NULL の型を変えたものであること。型の書かれていない NULL は、どの型にも変換される。 -/
def givesNull : Val → Bool
  | .msg a =>
    let null : Msg → Bool := fun e => match e.fields with
      | [("resolved_literal_node", [.msg x])] => nullLiteral x
      | _ => false
    null a || match a.fields with
      | [("resolved_cast_node", [.msg x])] => (oneMsg x "expr").any null
      | _ => false
  | _ => false

/-- 意味: 呼び出し `c` の、契約によって型の違う位置の引数のうち、書かれたままの型で渡されると分からないものの位置。 -/
def convertedAt (spelling : Spellings) (c : Msg) : List Nat := match calledName c with
  | none => []
  | some (n, _) => (((c.get? "argument_list").getD []).zipIdx.filter fun x => spelling.several n x.2 (givesNull x.1) && !(match x.1 with | .msg a => passedAsWritten a | _ => false)).map (·.2)

/-- 意味: 文を、型の違う契約が 2 つ以上ある関数に、変換したかもしれない引数を渡すために断る理由。そのような関数は、変換する前の値を受け取る。 -/
def convertedReasons (spelling : Spellings) (m : Msg) : List ReadRefusal := (callsOf m).flatMap fun c =>
  (convertedAt spelling c).map fun i => .arguments (((calledName c).bind fun x => (spelling.fn x.1 x.2).map (·.name)).getD "") <|
    "the contracts of this function give different types for argument " ++ toString (i + 1) ++ ", so the function declares none, and BigQuery passes the value with the type the SQL gives it. " ++
    "Here the analyzer may have converted the value to the type of a contract. Add a contract for the type the call passes; if there is one, or the SQL itself writes the conversion, give the value " ++
    "a column of its own in a subquery and pass that column"

def nameReasons (spelling : Spellings) (sql : String) (m : Msg) : List ReadRefusal :=
  (callsOf m).flatMap (nameReason spelling sql) ++ (orderReasons spelling sql m ++ convertedReasons spelling m)

/-- 題名: 断る理由が無ければ、宣言した関数のどの呼び出しも、宣言したとおりの名前で書かれている

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある呼び出し -/
theorem names_ok {spelling : Spellings} {sql : String} {m : Msg} (h : nameReasons spelling sql m = []) :
    ∀ c ∈ callsOf m, Named spelling sql c := by
  intro c hc n k s h1 h2
  have h := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1 c hc
  unfold nameReason at h
  rw [h1, Option.bind_some, h2] at h
  cases hp : placeOf c with
  | none => simp [hp] at h
  | some p =>
    cases ht : textAt sql p with
    | none => simp [hp, ht] at h
    | some t => exact ⟨p, t, rfl, ht, by simpa [hp, ht] using h⟩

/-- 題名: 断る理由が無ければ、列の順序の決まっていないどの呼び出しの結果も、文は列の名前だけで読み、1 行の全体を値にすることも無い

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — 列の順序の決まっていない関数の名前と、その呼び出し -/
theorem order_ok {spelling : Spellings} {sql : String} {m : Msg} (h : nameReasons spelling sql m = []) :
    ∀ c ∈ unplacedCalls spelling m,
      byName ((unplacedCalls spelling m).map (·.1)) (unplacedCalls spelling m).length sql = true ∧ wholeRow m c.2 = false := by
  intro c hc
  have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2).1
  unfold orderReasons at h
  have hn : (unplacedCalls spelling m).isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.2 ⟨c, hc⟩
  simp only [hn, Bool.or_false] at h
  split at h
  · next hb =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hb
    exact ⟨hb.1, hb.2 c hc⟩
  · have h1 := List.map_eq_nil_iff.1 h
    have h2 : (c.1 : String) ∈ ((unplacedCalls spelling m).map (·.1)).eraseDups := List.mem_eraseDups.2 (List.mem_map_of_mem hc)
    rw [h1] at h2; cases h2

/-- 題名: 断る理由が無ければ、契約によって型の違う位置の引数は、どの呼び出しでも、書かれたままの型で渡されている

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応と、契約によって型の違う位置
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある呼び出し
* `n` — 呼び出された関数の名前
* `k` — シグネチャの番号
* `i` — 引数の位置
* `v` — その引数 -/
theorem unconverted_ok {spelling : Spellings} {sql : String} {m : Msg} (h : nameReasons spelling sql m = []) {c : Msg} (hc : c ∈ callsOf m)
    {n : String} {k : Int} (hn : calledName c = some (n, k)) {i : Nat} {v : Val} (hs : spelling.several n i (givesNull v) = true) (hv : ((c.get? "argument_list").getD [])[i]? = some v) :
    ∃ a, v = .msg a ∧ passedAsWritten a = true := by
  have h := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2).2 c hc
  have h := List.map_eq_nil_iff.1 h
  unfold convertedAt at h
  simp only [hn] at h
  have h := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) (v, i) (List.mk_mem_zipIdx_iff_getElem?.2 hv)
  cases v with
  | msg a => exact ⟨a, rfl, by simpa [hs] using h⟩
  | _ => simp [hs] at h

/-! ## Tables -/

/-- 意味: メッセージが、テーブルの走査か、CREATE TABLE LIKE の元のテーブルを挙げる文であること。 -/
def namesTable (m : Msg) : Bool :=
  m.type == "googlesql.ResolvedTableScanProto" ||
    (m.type == "googlesql.ResolvedCreateTableStmtBaseProto" && ((oneMsg m "like_table").bind (·.get? "name")).isSome)

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、テーブルを名前で挙げるすべての所（`namesTable`）。読むテーブルも、行を変える文が書くテーブルも含む。 -/
def tablesOf : Msg → List Msg
  | .mk t fs => (if namesTable (.mk t fs) then [.mk t fs] else []) ++ tablesOfF fs
def tablesOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => tablesOfV vs ++ tablesOfF rest
def tablesOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => tablesOf m ++ tablesOfV vs
  | _ :: vs => tablesOfV vs
end

/-- 意味: `tablesOf` の挙げる所 `c` について、答えが述べるテーブルの名前。カタログに載せた名前である。 -/
def tableNamed (c : Msg) : Option String :=
  match (oneMsg c (if c.type = "googlesql.ResolvedTableScanProto" then "table" else "like_table")).bind (·.get? "name") with
  | some [.str n] => some n
  | _ => none

/-- 意味: 書かれたテーブルの名前。引用符と、引用符の外の空白は除く。引用符の中の空白は名前の一部なので残す。引用符の外で `stop` に当たる文字があれば、そこで終わる。`inside` は、
引用符の中にいるか。例: `` `p.raw`. `sales 2024` `` では `p.raw.sales 2024`。 -/
def pathChars (stop : Char → Bool) : (inside : Bool) → List Char → List Char
  | _, [] => []
  | inside, c :: cs =>
    if c = '`' then pathChars stop (!inside) cs
    else if inside then c :: pathChars stop inside cs
    else if stop c then []
    else if c.isWhitespace then pathChars stop inside cs
    else c :: pathChars stop inside cs

/-- 意味: 新しいテーブルの名前の後に書かれた文字列 `t` から読んだ、LIKE の元のテーブルの名前。引用符は除く。`LIKE` がすぐに続かなければ「なし」。 -/
def likeSource (t : String) : Option String :=
  let rest := t.toList.dropWhile (·.isWhitespace)
  if (rest.take 4).map (·.toLower) = "like".toList && ((rest.drop 4).head?.any fun c => c = '`' || c.isWhitespace) then
    some (String.ofList (pathChars (fun c => c.isWhitespace || c = ';' || c = '(') false ((rest.drop 4).dropWhile (·.isWhitespace))))
  else none

/-- 意味: `tablesOf` の挙げる所 `c` で、文 `sql` に書かれているテーブルの名前（`pathChars`）。場所が分からなければ「なし」。 -/
def tableWritten (sql : String) (c : Msg) : Option String :=
  if c.type = "googlesql.ResolvedTableScanProto" then ((placeOf c).bind (textAt sql)).map fun t => String.ofList (pathChars (fun _ => false) false t.toList)
  else (((oneMsg c "parent").bind placeOf).bind fun p => textAt sql (p.2, sql.toUTF8.size)).bind likeSource

/-- **The table is written as it is named.**

意味: 答えが述べるテーブルの名前と、文 `sql` のその所に書かれている名前が、大文字と小文字の区別も含めて同じであること。答えの名前が、前までの実行が残した内容の名前
（例: `p.d.t (before)`）なら、書かれているのは、もとのテーブルの名前（`p.d.t`）でよい。解析器がこの名前で答えるのは、その内容を読むノードの文だけである。 -/
def TableNamed (sql : String) (c : Msg) : Prop :=
  ∃ n, tableNamed c = some n ∧ (tableWritten sql c = some n ∨ tableWritten sql c = some (Adapter.pastTable n))

/-- 意味: 文を、テーブルの名前の書き方のために断る理由。 -/
def tableReasons (sql : String) (m : Msg) : List ReadRefusal := (tablesOf m).flatMap fun c =>
  match tableNamed c with
  | none => [.written (tableWritten sql c) ""]
  | some n => if tableWritten sql c = some n ∨ tableWritten sql c = some (Adapter.pastTable n) then [] else [.written (tableWritten sql c) n]

/-- 題名: 断る理由が無ければ、文が読むか書くどのテーブルの名前も、解析器がその所で見つけたテーブルの名前（前までの実行が残した内容では、もとのテーブルの名前）と、大文字と小文字まで同じに書かれている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある、テーブルを名前で挙げる所 -/
theorem tables_ok {sql : String} {m : Msg} (h : tableReasons sql m = []) : ∀ c ∈ tablesOf m, TableNamed sql c := by
  intro c hc
  have h := List.flatMap_eq_nil_iff.1 h c hc
  split at h
  · cases h
  · rename_i n hn
    split at h
    · rename_i hw; exact ⟨n, hn, hw⟩
    · cases h

/-! ## Cases -/

/-- 意味: 名前を `.` で区切った部分。 -/
def nameParts (s : String) : List String := (s.toList.splitOn '.').map String.ofList

/-- 意味: 2 つの名前の、`.` で区切った部分のうち、初めて違うものが、大文字と小文字だけの違いなら、その 2 つの部分。 -/
def onlyCase? (a b : String) : Option (String × String) :=
  match ((nameParts a).zip (nameParts b)).find? fun x => x.1 ≠ x.2 with
  | some (x, y) => if x.toLower = y.toLower then some (x, y) else none
  | none => none

/-- 意味: 名前の並びの中の、`onlyCase?` に当てはまる最初の組。 -/
def firstOnlyCase? : List String → Option (String × String)
  | [] => none
  | a :: l => (l.findSome? (onlyCase? a)).or (firstOnlyCase? l)

private theorem toLower_dot (c : Char) : (c.toLower == '.') = (c == '.') := by
  unfold Char.toLower
  split
  · rename_i h
    have h1 : (c == '.') = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide
    rw [h1, beq_eq_false_iff_ne]
    intro e
    have e : c.val + 32 = 46 := congrArg Char.val e
    have h3 : 65 ≤ c.val := h.1
    have h4 : c.val ≤ 90 := h.2
    have e := congrArg UInt32.toNat e
    have h3 := UInt32.le_iff_toNat_le.1 h3
    have h4 := UInt32.le_iff_toNat_le.1 h4
    rw [UInt32.toNat_add] at e
    simp at e h3 h4
    omega
  · rfl

private theorem splitOn_lower : ∀ l : List Char, (l.map Char.toLower).splitOn '.' = (l.splitOn '.').map (·.map Char.toLower)
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, List.splitOn_cons_eq_ite_modifyHead, List.splitOn_cons_eq_ite_modifyHead, toLower_dot, splitOn_lower l]
    split
    · rfl
    · cases l.splitOn '.' <;> rfl

private theorem nameParts_inj {a b : String} (h : nameParts a = nameParts b) : a = b := by
  have h := congrArg (List.map String.toList) h
  simp only [nameParts, List.map_map, Function.comp_def, String.toList_ofList, List.map_id'] at h
  have h := congrArg (List.intercalate ['.']) h
  rw [List.intercalate_splitOn, List.intercalate_splitOn] at h
  exact String.toList_inj.1 h

/-- 題名: `onlyCase?` に当てはまらない 2 つの名前は、大文字と小文字だけが違うことは無い

変数:
* `a`、`b` — 2 つの名前 -/
theorem onlyCase?_none {a b : String} (h : onlyCase? a b = none) (hl : a.toLower = b.toLower) : a = b := by
  have hp : (nameParts a).map String.toLower = (nameParts b).map String.toLower := by
    have h1 : a.toList.map Char.toLower = b.toList.map Char.toLower := by
      simpa [String.toLower, String.toList_map] using congrArg String.toList hl
    have h2 : ∀ s : String, (nameParts s).map String.toLower = ((s.toList.map Char.toLower).splitOn '.').map String.ofList := by
      intro s
      rw [splitOn_lower, nameParts, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => String.toList_inj.1 ?_
      simp [String.toLower, String.toList_map]
    rw [h2, h2, h1]
  refine nameParts_inj ?_
  unfold onlyCase? at h
  generalize nameParts a = x at h hp
  generalize nameParts b = y at h hp
  have hk : ∀ (x y : List String), x.map String.toLower = y.map String.toLower → ((x.zip y).find? fun p => decide (p.1 ≠ p.2)) = none ∨
      ∃ u v, ((x.zip y).find? fun p => decide (p.1 ≠ p.2)) = some (u, v) ∧ u.toLower = v.toLower := by
    intro x y e
    cases hf : (x.zip y).find? fun p => decide (p.1 ≠ p.2) with
    | none => exact .inl rfl
    | some p =>
      refine .inr ⟨p.1, p.2, rfl, ?_⟩
      have hm := List.mem_of_find?_eq_some hf
      clear hf h
      induction x generalizing y with
      | nil => cases hm
      | cons u x ih => cases y with
        | nil => cases hm
        | cons v y =>
          simp only [List.map_cons, List.cons.injEq] at e
          rcases List.mem_cons.1 hm with rfl | hm
          · exact e.1
          · exact ih y e.2 hm
  rcases hk x y hp with hn | ⟨u, v, hs, hu⟩
  · clear h hk
    induction x generalizing y with
    | nil => cases y with
      | nil => rfl
      | cons => cases hp
    | cons u x ih => cases y with
      | nil => cases hp
      | cons v y =>
        simp only [List.map_cons, List.cons.injEq] at hp
        rw [List.zip_cons_cons, List.find?_cons] at hn
        split at hn
        · cases hn
        · rename_i hd
          have hd : u = v := by simpa using hd
          rw [hd, ih y hp.2 hn]
  · rw [hs] at h
    simp [hu] at h

/-- 題名: `firstOnlyCase?` に当てはまらない名前の並びには、大文字と小文字だけが違う 2 つの名前は無い

変数:
* `l` — 名前の並び
* `a`、`b` — そのうちの 2 つ -/
theorem firstOnlyCase?_none : ∀ {l : List String}, firstOnlyCase? l = none → ∀ a ∈ l, ∀ b ∈ l, a.toLower = b.toLower → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | c :: l, h, a, ha, b, hb, e => by
    obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 h
    have h1 : ∀ x ∈ l, onlyCase? c x = none := List.findSome?_eq_none_iff.1 h1
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact ha.trans hb.symm
    · rw [ha] at e ⊢; exact onlyCase?_none (h1 b hb) e
    · rw [hb] at e ⊢; exact (onlyCase?_none (h1 a ha) e.symm).symm
    · exact firstOnlyCase?_none h2 a ha b hb e

example : likeSource " LIKE `p.d.t`;" = some "p.d.t" ∧ likeSource "\nlike p.`d`.t OPTIONS (x = 1)" = some "p.d.t" ∧ likeSource " AS SELECT 1" = none ∧
    likeSource " LIKE `p.d.t 1` OPTIONS ()" = some "p.d.t 1" ∧ String.ofList (pathChars (fun _ => false) false "`p.d` . `t 1`".toList) = "p.d.t 1" := by
  decide +kernel

example : writtenAs ⟨"p.d.f", true, true⟩ [] "`p.d.f`(x)" = true := by decide +kernel
example : writtenAs ⟨"p.d.f", true, true⟩ [] "p.`d`.f (x)" = true := by decide +kernel
example : writtenAs ⟨"p.d.f", true, true⟩ [] "`p.d.F`(x)" = false := by decide +kernel
example : writtenAs ⟨"p.d.f", true, true⟩ [] "p.d /* f( */ .F(x)" = false := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false, true⟩ ["p.d.m"] "ml.predict(MODEL `p.d.m`, TABLE t)" = true := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false, true⟩ ["p.d.m"] "ML.PREDICT(MODEL `p.d.M`, TABLE t)" = false := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false, true⟩ ["p.d.m"] "ML.PREDICT(MODEL `p.d.M` /* `p.d.m`, */, TABLE t)" = false := by decide +kernel

end Flowtract.GoogleSql.Tree
