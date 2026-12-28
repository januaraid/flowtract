import Flowtract.GoogleSql.Tree.ByName
import Flowtract.Schema.Earlier

/-!
# Flowtract.GoogleSql.Tree.Named — a call names exactly the function and the model that were declared

The analyzer finds functions and models without regard to letter case and answers with the declared
name. BigQuery tells `p.d.score` and `p.d.Score` apart. So a statement that writes one of them could be
given the contract of the other. The answer does not say how the name was written; the syntax tree of the statement does (`Tree.Marks`).

`nameReasons` compares the two: among the calls written in the place that the answer gives for a call, the outermost ones with its name, letter case aside, are written exactly as declared and
are given exactly the declared models. The names of the functions in a namespace (`ML.PREDICT`) have no letter case in BigQuery, so there it is ignored.

The same holds for the tables a statement reads or writes (`tableReasons`). The place that the answer gives for a table scan can be wider than the name (`FROM t |> DROP x` as a whole), so every name of a table in it
counts: one is the name of the table, and none differs from it by letter case only. The source of CREATE TABLE LIKE has no place in an answer; the tree says which name it is.
Where the tree has a node of an unknown kind in the place, nothing is accepted: a name could stand there.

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

/-- 意味: 残る関数を、パスの形（`p.d.f`）で引ける場所に登録するときのグループ名の始まり。 -/
def routinePrefix : String := "FlowtractRoutine:"

/-- 意味: 残る関数を、パスの形（`p.d.f`）で引ける場所に登録するときのグループ名。 -/
def routineGroup (project dataset : String) : String := routinePrefix ++ project ++ "." ++ dataset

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

mutual
/-- 意味: 答えの中の、関数を作る文（CREATE FUNCTION）のすべて。 -/
def creationsOf : Msg → List Msg
  | .mk t fs => (if t = "googlesql.ResolvedCreateFunctionStmtProto" then [.mk t fs] else []) ++ creationsOfF fs
def creationsOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => creationsOfV vs ++ creationsOfF rest
def creationsOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => creationsOf m ++ creationsOfV vs
  | _ :: vs => creationsOfV vs
end

/-- 意味: 関数を作る文 `c` が、前から在っても、その名前で必ず作る関数の名前。`IF NOT EXISTS` のあるものは、前のものを残しうるので「なし」。 -/
def createdName? (c : Msg) : Option String := do
  let p ← oneMsg c "parent"
  match p.get? "create_mode" with
  | some [.enum "CREATE_OR_REPLACE"] | some [.enum "CREATE_DEFAULT"] => some (".".intercalate (((p.get? "name_path").getD []).filterMap fun | .str s => some s | _ => none))
  | _ => none

/-- 意味: 答えが述べる、呼び出された関数の名前と、シグネチャの番号。 -/
def calledName (c : Msg) : Option (String × Int) := do
  let (f, s) := if c.type = "googlesql.ResolvedTVFScanProto" then ("tvf", "function_call_signature") else ("function", "signature")
  match (← oneMsg c f).get? "name", (← oneMsg c s).get? "context_id" with
  | some [.str n], some [.int k] => some (n, k)
  | _, _ => none

/-- 意味: モデルを名前で挙げる所 `x` の、宣言した名前。宣言に無いモデルでは、空の名前。 -/
def modelNamed (spelling : Spellings) (x : Msg) : String := ((oneMsg x "model").bind fun m => match m.get? "name", m.get? "serialization_id" with
  | some [.str n], some [.int i] => spelling.model n i
  | _, _ => none).getD ""

/-- 意味: 呼び出しの引数の中のモデルの、宣言した名前。宣言に無いモデルは、空の名前になり、どの書き方とも合わない。 -/
def modelsOf (spelling : Spellings) (c : Msg) : List String := ((c.get? "argument_list").getD [] ++ (c.get? "generic_argument_list").getD []).filterMap fun
  | .msg a => (oneMsg a "model").map (modelNamed spelling)
  | _ => none

/-- A name that the analyzer can have taken for another one: it does not look at letter case, and it takes `SAFE.` off.

意味: 書かれた名前 `x` を、解析器が、名前 `n` と読みうること。 -/
def mayBeRead (n x : String) : Bool := x.toLower = n.toLower || x.toLower = "safe." ++ n.toLower

/-- 意味: 呼び出しの一覧 `cs` のうち、`n` と読みうる名前（`mayBeRead`）か、読めない名前のもの。 -/
def mayBeCalls (n : String) (cs : List WrittenCall) : List WrittenCall := cs.filter fun w => w.name.all (mayBeRead n)

/-- 意味: 呼び出しの一覧のうち、ほかの呼び出しの中に書かれていないもの。 -/
def outermost (cs : List WrittenCall) : List WrittenCall := cs.filter fun w => !cs.any fun v => match w.place, v.place with
  | some q, some p => insideOf q p && decide (p ≠ q)
  | _, _ => false

/-- 意味: 書かれた呼び出し `w` が、宣言した名前の書き方をしていて、宣言したモデルを渡していること。 -/
def CalledAs (s : Spelling) (models : List String) (w : WrittenCall) : Prop :=
  (∃ x, w.name = some x ∧ (x = s.name ∨ s.cased = false ∧ x.toLower = s.name.toLower)) ∧ w.models = models.map some

instance (s : Spelling) (models : List String) (w : WrittenCall) : Decidable (CalledAs s models w) :=
  match h : w.name with
  | none => .isFalse fun e => by obtain ⟨⟨x, h1, _⟩, _⟩ := e; rw [h] at h1; cases h1
  | some x => decidable_of_iff ((x = s.name ∨ s.cased = false ∧ x.toLower = s.name.toLower) ∧ w.models = models.map some)
      (and_congr_left fun _ => ⟨fun e => ⟨x, h, e⟩, fun ⟨_, h1, h2⟩ => Option.some.inj (h.symm.trans h1) ▸ h2⟩)

/-- 意味: 知らない種類の節の一覧 `us` と呼び出しの一覧 `cs` を持つ答えの、構文木の、場所 `p` に、知らない種類の節が無く、`n` と読みうる呼び出しがあって、そのうちほかの呼び出しの中に書かれていないどれもが、宣言したとおりの書き方であること。 -/
def CallAmong (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (p : Nat × Nat) (s : Spelling) (models : List String) : Prop :=
  let ws := outermost (mayBeCalls s.name (cs.filter fun w => mayStandIn p w.place))
  unknownIn us p = [] ∧ ws ≠ [] ∧ ∀ w ∈ ws, CalledAs s models w

instance (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (p : Nat × Nat) (s : Spelling) (models : List String) : Decidable (CallAmong cs us p s models) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A call without a place.** For a table function that gives the whole result of a query in pipe syntax (`FROM f(…)` alone) the analyzer states no place. Then every call of the statement that can be this one is asked for.

意味: 知らない種類の節の一覧 `us` と呼び出しの一覧 `cs` を持つ答えの、文のどこにも、知らない種類の節が無く、`s` の名前と読みうる呼び出しがあって、そのどれもが、宣言したとおりの書き方であること。 -/
def AllCalls (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (s : Spelling) (models : List String) : Prop :=
  us = [] ∧ mayBeCalls s.name cs ≠ [] ∧ ∀ w ∈ mayBeCalls s.name cs, CalledAs s models w

instance (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (s : Spelling) (models : List String) : Decidable (AllCalls cs us s models) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- 意味: 知らない種類の節の一覧 `us` と呼び出しの一覧 `cs` を持つ、文 `sql` の答えの呼び出し `c` が、宣言した名前とモデルで書かれていること。解析器が場所を述べる呼び出しは、その場所で、述べない呼び出しは、文の全体で見る。 -/
def WrittenAs (sql : String) (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (c : Msg) (s : Spelling) (models : List String) : Prop :=
  match placeOf c with
  | some p => p.2 ≤ sql.utf8ByteSize ∧ CallAmong cs us p s models
  | none => AllCalls cs us s models

instance (sql : String) (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (c : Msg) (s : Spelling) (models : List String) : Decidable (WrittenAs sql cs us c s models) := by
  unfold WrittenAs; split <;> infer_instance

/-- 意味: 1 つの呼び出しの名前の書き方が、宣言した名前と合っていること。宣言した関数でなければ、確かめることは無い。 -/
def Named (spelling : Spellings) (sql : String) (m c : Msg) : Prop :=
  ∀ n k s, calledName c = some (n, k) → spelling.fn n k = some s → WrittenAs sql (writtenCalls m) (marks m).unknown c s (modelsOf spelling c)

/-- 意味: 1 つの呼び出しを、名前の書き方のために断る理由。 -/
def nameReason (spelling : Spellings) (sql : String) (cs : List WrittenCall) (us : List (String × Option (Nat × Nat))) (c : Msg) : List ReadRefusal :=
  match (calledName c).bind fun x => spelling.fn x.1 x.2 with
  | none => []
  | some s => if WrittenAs sql cs us c s (modelsOf spelling c) then [] else [.spelled s.name (modelsOf spelling c)]

theorem nameReason_nil {spelling : Spellings} {sql : String} {m c : Msg} : nameReason spelling sql (writtenCalls m) (marks m).unknown c = [] ↔ Named spelling sql m c := by
  unfold nameReason Named
  cases h1 : calledName c with
  | none => simp
  | some x =>
    obtain ⟨n, k⟩ := x
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
    cases h2 : spelling.fn n k with
    | none => constructor
              · rintro - _ _ _ ⟨rfl, rfl⟩ h; rw [h2] at h; cases h
              · intro; rfl
    | some s =>
      constructor
      · rintro h _ _ _ ⟨rfl, rfl⟩ h3
        rw [h2] at h3; cases h3
        simpa using h
      · intro h
        exact ite_eq_left (h n k s ⟨rfl, rfl⟩ h2)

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
  let k := marks m
  (callsOf m).flatMap (nameReason spelling sql k.calls k.unknown) ++ (orderReasons spelling sql m ++ convertedReasons spelling m)

/-- 題名: 断る理由が無ければ、宣言した関数のどの呼び出しも、宣言したとおりの名前で書かれている

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある呼び出し -/
theorem names_ok {spelling : Spellings} {sql : String} {m : Msg} (h : nameReasons spelling sql m = []) :
    ∀ c ∈ callsOf m, Named spelling sql m c :=
  fun c hc => nameReason_nil.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1 c hc)

/-- 題名: 断る理由が無ければ、列の順序の決まっていないどの呼び出しの結果も、文は列の名前だけで読み、その 2 つ以上の列を要素に持つ構造体を作ることも無い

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

/-- 意味: 書かれた名前 `w` が、`n` そのものか、`n` と大文字と小文字だけの違いではない、読める名前であること。 -/
def NotConfused (n : String) (w : WrittenName) : Prop := ∃ x, w.name = some x ∧ (x.toLower = n.toLower → x = n)

/-- 意味: `NotConfused` の検査。 -/
def notConfused (n : String) (w : WrittenName) : Bool := match w.name with
  | some x => x.toLower ≠ n.toLower || x = n
  | none => false

theorem notConfused_iff {n : String} {w : WrittenName} : notConfused n w = true ↔ NotConfused n w := by
  unfold notConfused NotConfused
  cases h : w.name with
  | none => simp
  | some x => simp [Decidable.or_iff_not_imp_left]

/-- 意味: テーブルの名前の一覧 `ts`、LIKE の元の一覧 `ls`、知らない種類の節の一覧 `us` を持つ答えの構文木で、`tablesOf` の挙げる所 `c` の名前でありうるもの。テーブルを読むか変える所では、答えが述べる場所の中の名前で、場所が文 `sql` の外に出ているか分からなければ「なし」。LIKE の元では、
そこに書かれた名前。2 つ目は、同じ所にありうる、知らない種類の節。 -/
def candidatesAmong (ts ls : List WrittenName) (us : List (String × Option (Nat × Nat))) (sql : String) (c : Msg) : Option (List WrittenName × List String) :=
  if c.type = "googlesql.ResolvedTableScanProto" then match placeOf c with
    | some p => if p.2 ≤ sql.utf8ByteSize then some (ts.filter fun w => mayStandIn p w.place, unknownIn us p) else none
    | none => none
  else some (ls, unknownIn us (0, sql.utf8ByteSize))

/-- 意味: 答え `m` の構文木で、`tablesOf` の挙げる所 `c` の名前でありうるもの。テーブルを読むか変える所では、答えが述べる場所の中の名前で、場所が文 `sql` の外に出ているか分からなければ「なし」。LIKE の元では、
そこに書かれた名前。2 つ目は、同じ所にありうる、知らない種類の節。 -/
def tableCandidates (sql : String) (m c : Msg) : Option (List WrittenName × List String) :=
  candidatesAmong (writtenTables m) (writtenLikes m) (marks m).unknown sql c

/-- **The table is written as it is named.**

意味: 答えが述べるテーブルの名前 `n` か、`n` が、前までの実行が残した内容か、順序の決まっていない読み取りが見る内容の名前（例: `p.d.t (before)`）なら、もとのテーブルの名前（`p.d.t`）が、大文字と小文字の区別も含めて同じに、
文 `sql` のその所（`tableCandidates`）に書かれていて、その所のほかの名前は、どれも、それと大文字と小文字だけの違いではないこと。その所に、知らない種類の節は無い。解析器がそのような名前で答えるのは、その内容を読むノードの文だけである。 -/
def TableNamed (sql : String) (m c : Msg) : Prop :=
  ∃ n ws, tableNamed c = some n ∧ tableCandidates sql m c = some (ws, []) ∧ ∃ s, (s = n ∨ s = Adapter.pastTable n) ∧ (∃ w ∈ ws, w.name = some s) ∧ ∀ w ∈ ws, NotConfused s w

/-- 意味: 書かれた名前の一覧 `ws` に、名前 `s` があり、ほかのどれも `s` と大文字と小文字だけの違いではないこと。 -/
def writtenAs (ws : List WrittenName) (s : String) : Bool := (ws.any fun w => w.name = some s) && ws.all (notConfused s)

/-- 意味: 1 つのテーブルを、名前の書き方のために断る理由。 -/
def tableReason (found : Option (List WrittenName × List String)) (c : Msg) : List ReadRefusal := match tableNamed c with
  | none => [.written none ""]
  | some n => match found with
    | some (ws, []) => if writtenAs ws n || writtenAs ws (Adapter.pastTable n) then [] else [.written ((ws.find? (!notConfused (Adapter.pastTable n) ·)).bind (·.name)) n]
    | _ => [.written none n]

/-- 意味: 文を、テーブルの名前の書き方のために断る理由。 -/
def tableReasons (sql : String) (m : Msg) : List ReadRefusal :=
  let k := marks m
  (tablesOf m).flatMap fun c => tableReason (candidatesAmong k.tables k.likes k.unknown sql c) c

theorem tableReason_nil {sql : String} {m c : Msg} : tableReason (tableCandidates sql m c) c = [] ↔ TableNamed sql m c := by
  have hb {n : String} {ws : List WrittenName} : writtenAs ws n = true ↔ (∃ w ∈ ws, w.name = some n) ∧ ∀ w ∈ ws, NotConfused n w := by
    simp only [writtenAs, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, notConfused_iff]
  unfold tableReason TableNamed
  constructor
  · intro h
    split at h
    · cases h
    · rename_i n hn
      split at h
      · rename_i ws hw
        split at h
        · rename_i hc
          rcases Bool.or_eq_true_iff.1 hc with hc | hc
          · exact ⟨n, ws, hn, hw, n, .inl rfl, hb.1 hc⟩
          · exact ⟨n, ws, hn, hw, _, .inr rfl, hb.1 hc⟩
        · cases h
      · cases h
  · rintro ⟨n, ws, hn, hw, s, hs, h⟩
    simp only [hn, hw]
    refine ite_eq_left (Bool.or_eq_true_iff.2 ?_)
    rcases hs with rfl | rfl
    · exact .inl (hb.2 h)
    · exact .inr (hb.2 h)

/-- 題名: 名前の検査が断らないのは、文が読むか書くどのテーブルの名前も、解析器がその所で見つけたテーブルの名前のとおりに書かれているとき、そのときに限る

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem tables_iff {sql : String} {m : Msg} : tableReasons sql m = [] ↔ ∀ c ∈ tablesOf m, TableNamed sql m c := by
  rw [tableReasons, List.flatMap_eq_nil_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => tableReason_nil

/-- 題名: 断る理由が無ければ、文が読むか書くどのテーブルの名前も、解析器がその所で見つけたテーブルの名前（前までの実行が残した内容では、もとのテーブルの名前）と、大文字と小文字まで同じに書かれている

変数:
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある、テーブルを名前で挙げる所 -/
theorem tables_ok {sql : String} {m : Msg} (h : tableReasons sql m = []) : ∀ c ∈ tablesOf m, TableNamed sql m c := tables_iff.1 h

/-! ## What a statement uses

The one list of what a statement names, for the question who made it before (`Scope.met`). It is taken from the answer and not from the text, so that it does not depend on the form in which a call is written. -/

/-- 意味: 文が使うもの 1 つ。

* `script` — スクリプトの作った関数。1 つの部分だけの名前なら、一時的な関数
* `outside` — ほかの、組み込みでない関数か表関数、または、契約の述べる効果で置き換えた処理。契約が宣言した名前
* `model` — モデル
* `table` — 読むか変えるテーブルか、ビュー
* `body` — 関数を作る文の、答えが解析していない本体の文字列。その中に書かれた名前のどれもを、使いうる -/
inductive Needed where
  | script (name : String)
  | outside (name : String)
  | model (name : String)
  | table (name : String)
  | body (code : String)
  deriving DecidableEq, Repr

/-- 意味: 名前を答えから読めないことを表す名前。引用符の中にも書けない文字なので、どの名前とも比べられず、どれでもありうるとされる（`GoogleSql.hidden`）。 -/
def unknownName : String := "\\"

/-- 意味: 答えの中の関数の名前 `n` が、スクリプトの作った関数のものなら、その文での名前。残る関数には、パスの形で呼ぶときの名前（`routineGroup`）もある。 -/
def scriptMade? (n : String) : Option String :=
  ((scriptSpelling n).map (·.name)).or <|
    if routinePrefix.toList.isPrefixOf n.toList then some (String.ofList ((n.toList.drop routinePrefix.length).map fun c => if c = ':' then '.' else c)) else none

/-- 題名: スクリプトの作った関数の、答えの中の名前からは、1 つの引用符で囲んだ形でも、パスの形でも、作ったときの名前が分かる

変数:
* `n` — 関数の名前。パスの形では、最後の部分
* `p` — プロジェクト
* `d` — データセット -/
theorem scriptMade_name (n : String) : scriptMade? (scriptGroup ++ ":" ++ n) = some n ∧
    ∀ p d : String, ':' ∉ p.toList → ':' ∉ d.toList → ':' ∉ n.toList → scriptMade? (routineGroup p d ++ ":" ++ n) = some (p ++ "." ++ d ++ "." ++ n) := by
  constructor
  · have h : "FlowtractScript".length = 15 := by decide +kernel
    simp [scriptMade?, scriptSpelling, scriptGroup, String.toList_append, h]
  · intro p d hp hd hn
    have keep : ∀ l : List Char, ':' ∉ l → l.map (fun c => if c = ':' then '.' else c) = l := fun l h =>
      (List.map_congr_left fun c hc => ite_eq_right (show ¬c = ':' from fun e => h (e ▸ hc))).trans (List.map_id' l)
    have h : "FlowtractRoutine:".length = 17 := by decide +kernel
    have hs : scriptSpelling (routineGroup p d ++ ":" ++ n) = none := by simp [scriptSpelling, scriptGroup, routineGroup, routinePrefix, String.toList_append]
    simp only [scriptMade?, hs, Option.map_none, Option.none_or]
    simp [routineGroup, routinePrefix, String.toList_append, h, keep _ hp, keep _ hd, keep _ hn, String.ofList_append, String.ofList_cons, String.append_assoc]

/-- 意味: 呼び出し `c` の相手。組み込みの関数では、無い。 -/
def calleeOf (spelling : Spellings) (c : Msg) : List Needed :=
  match (oneMsg c (if c.type = "googlesql.ResolvedTVFScanProto" then "tvf" else "function")).bind (·.get? "name") with
  | some [.str n] => if "GoogleSQL:".toList.isPrefixOf n.toList then [] else match (calledName c).bind fun x => spelling.fn x.1 x.2 with
    | some s => [.outside s.name]
    | none => [match scriptMade? n with | some f => .script f | none => .outside (if ':' ∈ n.toList then unknownName else n)]
  | _ => [.outside unknownName]

/-- 意味: 関数を作る文 `c` の本体を答えが解析していなければ（`ANY TYPE` の引数、SQL でない言語）、その文字列。 -/
def unreadBody (c : Msg) : List Needed :=
  if (oneMsg c "function_expression").isSome then [] else match c.get? "code" with
    | some [.str code] => [.body code]
    | _ => []

/-- 意味: 組み込みの関数の呼び出しであること。答えの名前が、GoogleSQL の関数のグループで始まる。 -/
def OfGoogleSql (c : Msg) : Prop := ∃ n, (oneMsg c (if c.type = "googlesql.ResolvedTVFScanProto" then "tvf" else "function")).bind (·.get? "name") = some [.str n] ∧ "GoogleSQL:".toList.isPrefixOf n.toList = true

/-- 意味: 答えの 1 つの所 `x` が、名前で使うもの。関数の呼び出し、表関数、モデル、テーブルを挙げる所と、関数を作る文である。モデルは、どの項目に置かれていても数える。 -/
def neededAt (spelling : Spellings) (x : Msg) : List Needed :=
  (if x.type = "googlesql.ResolvedFunctionCallBaseProto" ∨ x.type = "googlesql.ResolvedTVFScanProto" then calleeOf spelling x else []) ++
  (if x.type = "googlesql.ResolvedModelProto" then [.model (if modelNamed spelling x = "" then unknownName else modelNamed spelling x)] else []) ++
  (if namesTable x then [.table ((tableNamed x).getD unknownName)] else []) ++
  if x.type = "googlesql.ResolvedCreateFunctionStmtProto" then unreadBody x else []

/-- 意味: 文の答え `m` が、どの深さかで使うもののすべて。関数、表関数、モデル、テーブルと、解析していない本体。 -/
def neededOf (spelling : Spellings) (m : Msg) : List Needed := (subs m).flatMap (neededAt spelling)

/-- **Nothing that the answer names is left out.** The check and `Translate.step_made_first` take the uses of a statement from the same list, so a gap in it would be seen by neither.

題名: 答えのどの深さにある、関数と表関数の呼び出し、モデル、テーブルも、組み込みの関数の呼び出しを除いて、文の使うものの一覧に入る。答えが本体を解析していない関数では、本体の文字列が入る

手続きの呼び出し（CALL）は、答えには現れない。手続きは、本体の文で置き換えて読むか、契約の効果として読み、契約を引いた名前を `Script.Item.uses` が加える。ほかの CALL は、読み取りが断る。

変数:
* `spelling` — 答えの中の名前から、宣言した名前を得る対応
* `m` — 文への答え
* `x` — 答えの中の 1 つの所。例: `f(a)` の呼び出し
* `u` — 文の使うもの
* `code` — 関数の本体の文字列 -/
theorem needed_all (spelling : Spellings) {m x : Msg} (h : Within x m) :
    (x.type = "googlesql.ResolvedFunctionCallBaseProto" ∨ x.type = "googlesql.ResolvedTVFScanProto" → OfGoogleSql x ∨ ∃ u, calleeOf spelling x = [u] ∧ u ∈ neededOf spelling m) ∧
    (x.type = "googlesql.ResolvedModelProto" → .model (if modelNamed spelling x = "" then unknownName else modelNamed spelling x) ∈ neededOf spelling m) ∧
    (namesTable x = true → .table ((tableNamed x).getD unknownName) ∈ neededOf spelling m) ∧
    ∀ code, x.type = "googlesql.ResolvedCreateFunctionStmtProto" → oneMsg x "function_expression" = none → x.get? "code" = some [.str code] → .body code ∈ neededOf spelling m := by
  have key : ∀ {u}, u ∈ neededAt spelling x → u ∈ neededOf spelling m := fun hu => List.mem_flatMap.2 ⟨x, subs_all h, hu⟩
  refine ⟨fun ht => ?_, fun ht => key ?_, fun ht => key ?_, fun code ht he hc => key ?_⟩
  · have : OfGoogleSql x ∨ ∃ u, calleeOf spelling x = [u] := by
      unfold calleeOf OfGoogleSql
      generalize (oneMsg x (if x.type = "googlesql.ResolvedTVFScanProto" then "tvf" else "function")).bind (·.get? "name") = o
      split
      · rename_i n
        by_cases hg : "GoogleSQL:".toList.isPrefixOf n.toList = true
        · exact .inl ⟨n, rfl, hg⟩
        · rw [ite_eq_right hg]
          split <;> exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    refine this.imp id fun ⟨u, hu⟩ => ⟨u, hu, key ?_⟩
    simp only [neededAt, ite_eq_left ht, hu]
    simp
  · simp [neededAt, ht]
  · simp [neededAt, ht]
  · simp [neededAt, ht, unreadBody, he, hc]

/-! ## What is written right is not refused

What it is to be written right is said here of the nodes of the syntax tree (`Within`) and of the places the answer states, not of what the check takes out of the tree (`marksOf`). -/

/-- 意味: 構文木 `s` の、知っている種類の節の、テーブルの名前の所に、項目の値 `v` が書かれていること。どの項目がテーブルの名前の所かは、`settledFields` が決める。 -/
def TableSpot (s : Msg) (v : Val) : Prop := ∃ x f, Within x s ∧ nodeKind x ≠ .unknown ∧ fieldUse (fieldKey x.type) f = some .table ∧ v ∈ (x.get? f).getD []

/-- 意味: 構文木 `s` の、`CREATE TABLE … LIKE` の元のテーブルの名前の所に、項目の値 `v` が書かれていること。 -/
def LikeSpot (s : Msg) (v : Val) : Prop := ∃ x, Within x s ∧ nodeKind x ≠ .unknown ∧ x.type = "googlesql.ASTCreateTableStmtBaseProto" ∧ v ∈ (x.get? "like_table_name").getD []

/-- 意味: 構文木 `s` のどこかの呼び出しの節に、`w` が書かれていること。 -/
def CallSpot (s : Msg) (w : WrittenCall) : Prop := ∃ x, Within x s ∧ nodeKind x = .call ∧ w = callNode x

private theorem settled_table {k f : String} : fieldUse k f = some .table ↔ (k, f) ∈ tablePlaces := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
    have hf : (x.2.any fun y => y.1 == k && y.2.contains f) = true := List.find?_some (p := fun x : FieldUse × List (String × List String) => x.2.any fun y => y.1 == k && y.2.contains f) hx
    obtain ⟨y, hy, hc⟩ := List.any_eq_true.1 hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    exact List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hx, by simp [he]⟩, List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨f, hc.2, by rw [hc.1]⟩⟩⟩
  · have h : ∀ p ∈ tablePlaces, fieldUse p.1 p.2 = some .table := by decide +kernel
    exact h (k, f)

private theorem table_kind {x : Msg} (hu : nodeKind x ≠ .unknown) {f : String} (h : fieldUse (fieldKey x.type) f = some .table) :
    nodeKind x = .table ∧ Analyzer.bare? "googlesql.AST" x.type = some (fieldKey x.type) := by
  have hp := settled_table.1 h
  have h1 : Analyzer.pinnedKinds.all (fun x => tablePlaces.all fun p => p.1 != x.1) = true := by decide +kernel
  have h2 : ∀ p ∈ tablePlaces, typedOnly.lookup p.1 = none := by decide +kernel
  cases hc : contentFields? x.type with
  | none => exact absurd (by simp [nodeKind, kindFacts, hc]) hu
  | some fs =>
    have hb : Analyzer.bare? "googlesql.AST" x.type = some (fieldKey x.type) := by
      unfold fieldKey at hp ⊢
      cases hb : Analyzer.bare? "googlesql.AST" x.type with
      | some k => rfl
      | none =>
        rw [hb, Option.getD_none] at hp
        unfold contentFields? at hc
        split at hc
        · cases hc
        · rename_i l hn
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hn
          obtain ⟨hy, he⟩ := List.mem_filter.1 hy
          have := List.all_eq_true.1 (List.all_eq_true.1 h1 y hy) _ hp
          simp [beq_iff_eq.1 he] at this
    refine ⟨?_, hb⟩
    have ht := h2 _ hp
    have ha : tablePlaces.any (·.1 = fieldKey x.type) = true := List.any_eq_true.2 ⟨_, hp, by simp⟩
    unfold nodeKind at hu ⊢
    dsimp only at hu ⊢
    split at hu
    · exact absurd rfl hu
    · rename_i ho
      rw [ite_eq_right ho]
      simp only [kindFacts, hc, hb, Option.isNone_some, Option.isSome_some, ht, ha, ite_true]
      simp

/-- 題名: 検査は、構文木のテーブルの名前の所に書かれた名前を、残らず取り出し、ほかの名前を加えない

知らない種類の節の中の名前は、数えない。そのような節は、知らないものとして別に挙がる（`unknown_all`）。

変数:
* `s` — 構文木
* `w` — 名前 -/
theorem tables_found {s : Msg} {w : WrittenName} : w ∈ (marksOf s).tables ↔ ∃ v, TableSpot s v ∧ nameIn v = w := by
  constructor
  · intro h
    obtain ⟨⟨k, x⟩, hx, hw⟩ := List.mem_flatMap.1 h
    obtain ⟨rfl, hs⟩ := nodes_within hx
    split at hw
    · rename_i hk
      obtain ⟨p, hp, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨hp, hb⟩ := List.mem_filter.1 hp
      obtain ⟨v, hv, he⟩ := List.mem_map.1 hw
      refine ⟨v, ⟨x, p.2, hs, by rw [show nodeKind x = .table from hk]; decide, settled_table.2 ?_, hv⟩, he⟩
      rw [fieldKey, of_decide_eq_true hb, Option.getD_some]; exact hp
    · cases hw
  · rintro ⟨v, ⟨x, f, hs, hu, hf, hv⟩, rfl⟩
    obtain ⟨hk, hb⟩ := table_kind hu hf
    refine List.mem_flatMap.2 ⟨(nodeKind x, x), (nodes_all hs).resolve_right (by simp [hk]), ?_⟩
    rw [ite_eq_left hk]
    exact List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨settled_table.1 hf, by simp [hb]⟩, List.mem_map.2 ⟨v, hv, rfl⟩⟩

theorem likes_found {s : Msg} {w : WrittenName} : w ∈ (marksOf s).likes ↔ ∃ v, LikeSpot s v ∧ nameIn v = w := by
  constructor
  · intro h
    obtain ⟨⟨k, x⟩, hx, hw⟩ := List.mem_flatMap.1 h
    obtain ⟨rfl, hs⟩ := nodes_within hx
    split at hw
    · rename_i hc
      obtain ⟨v, hv, he⟩ := List.mem_map.1 hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨v, ⟨x, hs, by rw [show nodeKind x = .table from hc.1]; decide, hc.2, hv⟩, he⟩
    · cases hw
  · rintro ⟨v, ⟨x, hs, hu, ht, hv⟩, rfl⟩
    have hk : nodeKind x = .table := (table_kind hu (f := "like_table_name") (by rw [ht]; decide +kernel)).1
    refine List.mem_flatMap.2 ⟨(nodeKind x, x), (nodes_all hs).resolve_right (by simp [hk]), ?_⟩
    rw [ite_eq_left (by simp [hk, ht])]
    exact List.mem_map.2 ⟨v, hv, rfl⟩

theorem calls_found {s : Msg} {w : WrittenCall} : w ∈ (marksOf s).calls ↔ CallSpot s w := by
  constructor
  · intro h
    obtain ⟨⟨k, x⟩, hx, hw⟩ := List.mem_filterMap.1 h
    obtain ⟨rfl, hs⟩ := nodes_within hx
    split at hw
    · cases hw; exact ⟨x, hs, ‹_›, rfl⟩
    · cases hw
  · rintro ⟨x, hs, hk, rfl⟩
    exact List.mem_filterMap.2 ⟨(nodeKind x, x), (nodes_all hs).resolve_right (by simp [hk]), by simp [hk]⟩

/-- 意味: 答えがテーブルを挙げる所 `c` の名前を探す、文 `sql` の中の範囲。読むか変えるテーブルでは、答えの述べる場所。LIKE の元では、文の全体。 -/
def scanRange (sql : String) (c : Msg) : Option (Nat × Nat) :=
  if c.type = "googlesql.ResolvedTableScanProto" then placeOf c else some (0, sql.utf8ByteSize)

/-- 意味: 答えがテーブルを挙げる所 `c` の、範囲 `p` の中に、構文木 `s` で、テーブルの名前として、項目の値 `v` が書かれていること。LIKE の元では、その名前の所に書かれていること。場所の分からない名前は、範囲の中にありうるとみる。 -/
def SpotIn (s c : Msg) (p : Nat × Nat) (v : Val) : Prop :=
  if c.type = "googlesql.ResolvedTableScanProto" then TableSpot s v ∧ mayStandIn p (nameIn v).place = true else LikeSpot s v

/-- 意味: 構文木 `s` の範囲 `p` の中に、知らない種類の節が無いこと。場所の分からない節は、範囲の中にありうるとみる。 -/
def KnownIn (s : Msg) (p : Nat × Nat) : Prop := ∀ x, Within x s → nodeKind x = .unknown → mayStandIn p (nodePlace x) = false

/-- 意味: 構文木 `s` を持つ文 `sql` の、答えがテーブル `n` を挙げる所 `c` に、名前が正しく書かれていること。その範囲（`scanRange`）に、知らない種類の節が無く、`n` が書かれていて、そこにテーブルの名前として書かれた
どの名前も、`n` と大文字と小文字だけの違いではない。範囲の外については、何も求めない。 -/
def NameStands (sql : String) (s c : Msg) (n : String) : Prop :=
  ∃ p, scanRange sql c = some p ∧ p.2 ≤ sql.utf8ByteSize ∧ KnownIn s p ∧ (∃ v, SpotIn s c p v ∧ (nameIn v).name = some n) ∧ ∀ v, SpotIn s c p v → NotConfused n (nameIn v)

/-- 意味: 構文木 `s` を持つ文 `sql` の答え `m` で、テーブルの名前が正しく書かれていること。答えが挙げるどのテーブルも、挙げた所に、答えの述べる名前で書かれている（`NameStands`）。 -/
def NamesWritten (sql : String) (s m : Msg) : Prop := ∀ c ∈ tablesOf m, ∃ n, tableNamed c = some n ∧ NameStands sql s c n

theorem unknownIn_known {s : Msg} {p : Nat × Nat} (h : KnownIn s p) : unknownIn (marksOf s).unknown p = [] := by
  refine List.filterMap_eq_nil_iff.2 fun u hu => ?_
  obtain ⟨⟨k, x⟩, hx, he⟩ := List.mem_filterMap.1 hu
  obtain ⟨rfl, hw⟩ := nodes_within hx
  split at he
  · rename_i hk
    cases he
    simp [h x hw hk]
  · cases he

/-- 意味: 構文木 `t` を持つ文 `sql` に、答えの呼び出し `c` が、宣言した名前 `s` とモデル `models` で書かれていること。解析器が場所を述べるなら、その場所に、知らない種類の節は無く、この呼び出しが 1 つあり、同じ名前と読みうるほかの呼び出しは、
その場所の外か、その呼び出しの引数の中にある。場所を述べないなら、文のどこにも、知らない種類の節は無く、同じ名前と読みうる呼び出しは、どれもこの書き方である。 -/
def CallStands (sql : String) (t c : Msg) (s : Spelling) (models : List String) : Prop := match placeOf c with
  | some p => p.2 ≤ sql.utf8ByteSize ∧ KnownIn t p ∧ ∃ w q, CallSpot t w ∧ w.place = some q ∧ insideOf q p = true ∧ CalledAs s models w ∧
      ∀ v, CallSpot t v → v.name.all (mayBeRead s.name) = true → v = w ∨ ∃ r, v.place = some r ∧ (insideOf r p = false ∨ insideOf r q = true ∧ r ≠ q)
  | none => (∀ x, Within x t → nodeKind x ≠ .unknown) ∧ (∃ w, CallSpot t w ∧ CalledAs s models w) ∧ ∀ v, CallSpot t v → v.name.all (mayBeRead s.name) = true → CalledAs s models v

theorem CalledAs.mayBe {s : Spelling} {models : List String} {w : WrittenCall} (h : CalledAs s models w) : w.name.all (mayBeRead s.name) = true := by
  obtain ⟨⟨x, hx, h⟩, _⟩ := h
  have : x.toLower = s.name.toLower := h.elim (congrArg _) (·.2)
  simp [hx, mayBeRead, this]

theorem insideOf_antisymm {p q : Nat × Nat} (h1 : insideOf p q = true) (h2 : insideOf q p = true) : p = q := by
  simp only [insideOf, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- 題名: 宣言したとおりに書かれた、契約の相手の呼び出しは、書き方のために断らない

契約の相手のどの呼び出しも、宣言した名前とモデルで書かれているなら（`CallStands`）、残る理由は、結果の列の順序と、引数の型についてのものだけである。`FROM f(…)` だけの文のように、解析器が場所を述べない呼び出しでも同じである。

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応
* `sql` — 解析した文
* `m` — 解析器の答え
* `t` — それに添えた、文の構文木 -/
theorem names_complete {spelling : Spellings} {sql : String} {m t : Msg} (hm : marks m = marksOf t)
    (h : ∀ c ∈ callsOf m, ∀ n k s, calledName c = some (n, k) → spelling.fn n k = some s → CallStands sql t c s (modelsOf spelling c)) :
    nameReasons spelling sql m = orderReasons spelling sql m ++ convertedReasons spelling m := by
  have hc {w : WrittenCall} : w ∈ writtenCalls m ↔ CallSpot t w := by rw [writtenCalls, hm]; exact calls_found
  have e : (callsOf m).flatMap (nameReason spelling sql (writtenCalls m) (marks m).unknown) = [] := by
    refine List.flatMap_eq_nil_iff.2 fun c hc' => nameReason_nil.2 fun n k s h1 h2 => ?_
    have h := h c hc' n k s h1 h2
    unfold CallStands at h
    unfold WrittenAs
    split at h
    · rename_i p hp
      obtain ⟨hs, hz, w, q, hw, hq, hi, ha, hv⟩ := h
      have hw := hc.2 hw
      refine ⟨hs, by rw [hm]; exact unknownIn_known hz, ?_⟩
      have hm : w ∈ mayBeCalls s.name ((writtenCalls m).filter fun w => mayStandIn p w.place) :=
        List.mem_filter.2 ⟨List.mem_filter.2 ⟨hw, by simp [mayStandIn, hq, hi]⟩, ha.mayBe⟩
      have inner : ∀ v ∈ mayBeCalls s.name ((writtenCalls m).filter fun w => mayStandIn p w.place), v = w ∨ ∃ r, v.place = some r ∧ insideOf r q = true ∧ r ≠ q := by
        intro v hm
        obtain ⟨hm, hn⟩ := List.mem_filter.1 hm
        obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
        rcases hv v (hc.1 hm) hn with h | ⟨r, hr, h | h⟩
        · exact .inl h
        · simp [mayStandIn, hr, h] at hs
        · exact .inr ⟨r, hr, h⟩
      constructor
      · refine List.ne_nil_of_mem (a := w) (List.mem_filter.2 ⟨hm, ?_⟩)
        rw [Bool.not_eq_true', List.any_eq_false]
        intro v hm
        rcases inner v hm with rfl | ⟨r, hr, h1, h2⟩
        · simp [hq]
        · simp only [hq, hr, Bool.and_eq_true, decide_eq_true_eq, not_and]
          exact fun h3 => absurd (insideOf_antisymm h1 h3) h2
      · intro v hm'
        obtain ⟨hm', ho⟩ := List.mem_filter.1 hm'
        rcases inner v hm' with rfl | ⟨r, hr, h1, h2⟩
        · exact ha
        · rw [Bool.not_eq_true', List.any_eq_false] at ho
          have := ho w hm
          simp [hq, hr, h1, Ne.symm h2] at this
    · obtain ⟨hz, ⟨w, hw, ha⟩, hv⟩ := h
      exact ⟨by rw [hm]; exact unknown_nil hz, List.ne_nil_of_mem (List.mem_filter.2 ⟨hc.2 hw, ha.mayBe⟩), fun v hm => hv v (hc.1 (List.mem_filter.1 hm).1) (List.mem_filter.1 hm).2⟩
  unfold nameReasons
  exact (congrArg (· ++ _) e).trans (List.nil_append _)

/-- 題名: 正しく書かれたテーブルの名前は、断らない

「正しく書かれた」とは、解析器がテーブルを挙げる所のそれぞれで、その範囲に、知らない種類の節が無く、解析器の述べる名前がテーブルの名前として書かれていて、そこのほかのテーブルの名前が、それと大文字と小文字だけの違いではないことである（`NamesWritten`）。文のほかの所に何が書かれていても、妨げにならない。`FROM` だけの文、別名、パイプの `DROP`、`RENAME`、`AS`、`TABLE t`、`INSERT … FROM t` の
どの書き方でも同じである。

変数:
* `sql` — 解析した文
* `s` — その構文木
* `m` — 解析器の答え。構文木が添えてある -/
theorem tables_complete {sql : String} {s m : Msg} (hm : marks m = marksOf s) (h : NamesWritten sql s m) : tableReasons sql m = [] := by
  refine tables_iff.2 fun c hc => ?_
  obtain ⟨n, hn, p, hp, hs, hz, ⟨v, hv, he⟩, ha⟩ := h c hc
  have hz : unknownIn (marks m).unknown p = [] := by rw [hm]; exact unknownIn_known hz
  have ht {w : WrittenName} : w ∈ writtenTables m ↔ ∃ v, TableSpot s v ∧ nameIn v = w := by rw [writtenTables, hm]; exact tables_found
  have hl {w : WrittenName} : w ∈ writtenLikes m ↔ ∃ v, LikeSpot s v ∧ nameIn v = w := by rw [writtenLikes, hm]; exact likes_found
  unfold scanRange at hp
  unfold SpotIn at hv ha
  split at hp
  · rename_i ho
    simp only [ho, ite_true] at hv ha
    refine ⟨n, _, hn, by unfold tableCandidates candidatesAmong; rw [ite_eq_left ho, hp]; dsimp only; rw [ite_eq_left hs, hz], n, .inl rfl, ⟨nameIn v, List.mem_filter.2 ⟨ht.2 ⟨v, hv.1, rfl⟩, hv.2⟩, he⟩, fun w hw => ?_⟩
    obtain ⟨hw, hi⟩ := List.mem_filter.1 hw
    obtain ⟨u, hu, rfl⟩ := ht.1 hw
    exact ha u ⟨hu, hi⟩
  · rename_i ho
    simp only [ho, ite_false] at hv ha
    cases hp
    refine ⟨n, _, hn, by unfold tableCandidates candidatesAmong; rw [ite_eq_right ho, hz], n, .inl rfl, ⟨nameIn v, hl.2 ⟨v, hv, rfl⟩, he⟩, fun w hw => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hl.1 hw
    exact ha u hu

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

section
private def place (a b : Nat) : String × List Val := ("parse_location_range", [.msg (.mk "googlesql.ParseLocationRangeProto" [("start", [.int a]), ("end", [.int b])])])
private def path (a b : Nat) (names : List String) : Msg := .mk "googlesql.ASTPathExpressionProto"
  [("parent", [.msg (.mk "googlesql.ASTNodeProto" [place a b])]), ("names", names.map fun n => .msg (.mk "googlesql.ASTIdentifierProto" [("id_string", [.str n])]))]
private def scan (a b : Nat) (table : String) : Msg := .mk "googlesql.ResolvedTableScanProto"
  [("parent", [.msg (.mk "googlesql.ResolvedScanProto" [("parent", [.msg (.mk "googlesql.ResolvedNodeProto" [place a b])])])]), ("table", [.msg (.mk "googlesql.TableRefProto" [("name", [.str table])])])]
private def answer (scans nodes : List Msg) : Msg := withSyntax (.mk "googlesql.local_service.AnalyzeResponse" [("resolved_statement", scans.map .msg)])
  (.mk "googlesql.local_service.ParseResponse" [("parsed_script", nodes.map .msg)])
private def read (a b : Nat) (names : List String) : Msg := .mk "googlesql.ASTTablePathExpressionProto" [("path_expr", [.msg (path a b names)])]
private def called (a b : Nat) (names : List String) (more : List (String × List Val) := []) : Msg := .mk "googlesql.ASTFunctionCallProto"
  ([("parent", [.msg (.mk "googlesql.ASTNodeProto" [place a b])]), ("function", [.msg (path a a names)])] ++ more)

/-- ``FROM `p.d`.t |> DROP x``: the place of the scan is the whole query. -/
example : tableReasons "FROM `p.d`.t |> DROP x" (answer [scan 0 22 "p.d.t"] [read 5 12 ["p.d", "t"]]) = [] ∧
    tableReasons "FROM `p.d`.T |> DROP x" (answer [scan 0 22 "p.d.t"] [read 5 12 ["p.d", "T"]]) = [.written (some "p.d.T") "p.d.t"] ∧
    tableReasons "FROM `p.d`.t |> DROP x" (answer [scan 0 22 "p.d.t"] [read 5 12 ["p.d", "t"], .mk "googlesql.ASTNewThingProto" []]) = [.written none "p.d.t"] ∧
    tableReasons "FROM `p.d`.t" (.mk "googlesql.local_service.AnalyzeResponse" [("resolved_statement", [.msg (scan 0 12 "p.d.t")])]) = [.written none "p.d.t"] := by
  decide +kernel

private abbrev CallAt (m : Msg) (p : Nat × Nat) (s : Spelling) (models : List String) : Prop := CallAmong (writtenCalls m) (marks m).unknown p s models

/-- `SAFE.f(f(x))`: the call inside is no witness for the one outside. One statement each: together they need more memory than a module may have. -/
private def f : Spelling := ⟨"p.d.f", true, true⟩
example : CallAt (answer [] [called 0 10 ["p", "d", "f"]]) (0, 10) f [] := by decide +kernel
example : ¬ CallAt (answer [] [called 0 10 ["p", "d", "F"]]) (0, 10) f [] := by decide +kernel
example : CallAt (answer [] [called 0 20 ["p", "d", "f"], called 8 15 ["p", "d", "F"]]) (0, 20) f [] := by decide +kernel
example : ¬ CallAt (answer [] [called 0 20 ["SAFE", "p", "d", "f"], called 8 15 ["p", "d", "f"]]) (0, 20) f [] := by decide +kernel
example : ¬ CallAt (answer [] [called 0 10 ["p", "d", "f"]]) (0, 10) f ["p.d.m"] := by decide +kernel

/-- A call without a place: every call of the statement that can be it has to be right. -/
private def all (m : Msg) : Prop := AllCalls (writtenCalls m) (marks m).unknown f []
private instance (m : Msg) : Decidable (all m) := by unfold all; infer_instance
example : all (answer [] [called 0 10 ["p", "d", "f"]]) := by decide +kernel
example : ¬ all (answer [] [called 0 10 ["p", "d", "f"], called 20 30 ["p", "d", "F"]]) := by decide +kernel
example : ¬ all (answer [] [called 0 10 ["p", "d", "g"]]) := by decide +kernel
end

end Flowtract.GoogleSql.Tree
