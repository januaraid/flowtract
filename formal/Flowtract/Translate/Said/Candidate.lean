import Flowtract.GoogleSql.Tree.Script.Said.Follow
import Flowtract.GoogleSql.Tree.Script.Said.Reader
import Flowtract.Translate.Said.Kinds
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.Translate.Said.Candidate — the written script, put together from what was read

`candidate` puts a `Reference.Code` together from the syntax tree of a script (`Prog Part`) and the statements that were read for its places. Nothing is proved of it and nothing rests on it: `Reference.follow` compares what it makes with the syntax tree and with
what was read, and `Reference.follow_ok` says what follows from that. Where `candidate` puts something else together, the comparison fails.

The names of variables, the type and the limits of a DECLARE and the kind of a statement with its table are not taken from the statements that were read: they stand at the places (`partKind`), and come from the syntax tree alone.

What the made script leaves open, because no statement was read for it: what stands in a part that always ends with RAISE, and the body of a FOR without rounds. A RETURN is a place that does nothing: what stood behind it is already in the branches that reach it
(`Reference.Code.trail`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree
open Flowtract.GoogleSql.Tree.Reference (Code Rows Argument Param orElse oneOf need own putsOf laysB picksB shutB notNullB toldB usedB writtenOf Effects)
open Flowtract.GoogleSql.Tree.Control (Flow Prog Loop)

deriving instance DecidableEq for Cell, ProcParam, ProcCall, Execute, Shape, Part

/-- 意味: 場所のために読んだ文だけからは分からないこと。

* `query` — FOR の問い合わせ
* `made` — CREATE FUNCTION が作る関数の、名前と定義
* `altered` — テーブルの列を変える ALTER TABLE であること。読んだ文は、Flowtract が書き直したもので、書かれた文ではない
* `unread` — 書かれた文が何の文かを、もう一度読んで確かめられなかったこと -/
inductive Fact where
  | altered
  | unread
  | query (q : Stmt)
  | made (n : String) (d : FunDef)

/-- 意味: 名前 `n` のテーブルか関数が、ジョブの後にも残ること。名前の部分が 3 つあるものである。例: `shop.mart.orders`。関数の名前は、`functionOwn` の付いた形でもよい。 -/
def staysAfter (n : String) : Bool :=
  let own := (functionOwn "").toList
  (lastingParts? (if own.isPrefixOf n.toList then String.ofList (n.toList.drop own.length) else n)).isSome

/-- 意味: 組み立ての途中の部分。

* `code` — 書かれた部分
* `declared` — 変数を宣言する文
* `subject` — `CASE x` の `x` の計算
* `calls` — スクリプトが作った手続き `n` の CALL の始まり。`args` は、引数
* `begins` — トランザクションの始まり -/
inductive Piece where
  | code (c : Code)
  | declared (ns : List String) (c : Code)
  | subject (n : String) (e : Expr)
  | calls (n : String) (args : List Argument)
  | begins

/-- 意味: 部分を、後のものから並べたものを、順に続けたもの。 -/
def joinPieces : List Piece → Code := fun ps => go (ps.reverse.map fun
  | .code c | .declared _ c => c
  | .subject .. | .calls .. | .begins => .skip)
where
  go : List Code → Code
    | [] => .skip
    | [c] => c
    | c :: cs => .seq c (go cs)

/-- 意味: 変数 `ns` の終わりで、宣言からここまでを 1 つのブロックにしたもの。宣言がここに無ければ、そのまま。`body` は、宣言より後の部分。 -/
def closePieces : List String → List Piece → List Piece → Option (List Piece)
  | [], body, ps => some (.code (.block (joinPieces body)) :: ps)
  | _, _, [] => none
  | ns, body, p :: ps => match p with
    | .subject .. => none
    | .declared ms _ => closePieces (ns.filter (!ms.contains ·)) (body ++ [p]) ps
    | .code _ => closePieces ns (body ++ [p]) ps
    | .calls .. | .begins => none

/-- 意味: 分岐を加えたもの。`CASE x` の `x` のすぐ後の分岐は、その `CASE` のものである。 -/
def branchPiece (c : Code) : List Piece → List Piece
  | .subject n e :: ps => .code (.hold n e c) :: ps
  | ps => .code c :: ps

/-- 意味: トランザクションの始まりからここまでを、1 つの部分にしたもの。 -/
def commitPieces : List Piece → List Piece → Option (List Piece)
  | _, [] => none
  | body, .begins :: ps => some (.code (.seq .start (.seq (joinPieces body) .commit)) :: ps)
  | body, p :: ps => commitPieces (body ++ [p]) ps

/-- 意味: CALL の始まりからここまでを、本体としたもの。返すのは、手続きの名前、引数、本体と、CALL より前の部分。 -/
def bodyPieces : List Piece → List Piece → Option (String × List Argument × Code × List Piece)
  | _, [] => none
  | body, .calls n args :: ps => some (n, args, joinPieces body, ps)
  | body, p :: ps => bodyPieces (body ++ [p]) ps

/-- 意味: 式が、型の長さか桁数の制限を値に当てはめるものなら、その制限と、制限の前の値の式。 -/
def limitOf : Expr → Option (GoogleSql.Core.Conv × Expr)
  | .call f t (.cast _ e false :: ns) =>
    let sizes := ns.filterMap fun | .lit _ (.int i) _ _ => some i.toNat | _ => none
    let conv : Option GoogleSql.Core.Conv := match sizes with
      | [n] => if f.name = typeLengthName then (match t.sql? with
          | some .string => some (.limited .chars false n 0)
          | some .bytes => some (.limited .octets false n 0)
          | _ => none) else if f.name = typeDigitsName then digits t n 0 else none
      | [n, s] => if f.name = typeDigitsName then digits t n s else none
      | _ => none
    conv.map (·, e)
  | _ => none
where
  digits (t : Ty) (n s : Nat) : Option GoogleSql.Core.Conv :=
    [false, true].findSome? fun b => if t.sql? = some (GoogleSql.Core.TypeLimit.digits b).type then some (.limited (.digits b) false n s) else none

/-- 意味: 契約の述べる効果 `E` のある処理を、その場所のために読んだ文 `xs` から組み立てたもの。`EXECUTE IMMEDIATE` では、最初の文が、文字列の式が NULL でないことを確かめている。その後に、引数の値を取っておく文が並ぶ。 -/
def outsideOf (E : Effects) (xs : List (Reading Part)) : Except String Code := do
  let text ← match E.computed, xs with
    | false, _ => .ok none
    | true, x :: _ => match x.stmt with
      | .other c => (orElse "EXECUTE IMMEDIATE: what was read does not check the text" (((Original.other c).value?).bind fun y => notNullB y.2)).map some
      | _ => .error "EXECUTE IMMEDIATE: no check of the text was read"
    | true, [] => .error "EXECUTE IMMEDIATE: nothing was read"
  let args ← orElse "an argument for processing outside the script has no value in what was read" ((((if E.computed then xs.drop 1 else xs).take E.args).mapM fun x => (putsOf x.stmt).map (·.2.2)))
  .ok (.outside E.process text args (E.writes.map (·.2)) (E.gets.map (·.2)))

/-- 意味: 計算した文字列の `EXECUTE IMMEDIATE` を、その場所のために読んだ文 `xs` から組み立てたもの。最初の文が、文字列の式を確かめ、その後に、USING の値 `values` 個を取っておく文が並ぶ。`into` は、INTO の変数。 -/
def textOf (P : String → Bool) (values : Nat) (into : List String) (xs : List (Reading Part)) : Except String Code := do
  let (e, _) ← orElse "EXECUTE IMMEDIATE: what was read does not check the text" (xs.head?.bind toldB)
  let us ← orElse "EXECUTE IMMEDIATE: what was read gives a value of USING to no variable" (((xs.drop 1).take values).mapM (usedB P))
  .ok (.execute e into us)

/-- 意味: CALL の引数を、その場所のために読んだ文 `xs` から組み立てたもの。値を返す引数では、書かれた変数。ほかの引数では、読んだ文が変数に入れる式。 -/
def argumentsOf (table : String → String) (c : ProcCall) (xs : List (Reading Part)) : Except String (List Argument) :=
  ((c.params.zip c.given).zip xs).mapM fun (x : (ProcParam × Option String) × Reading Part) =>
    if x.1.1.mode = .given then orElse "CALL: what was read gives a parameter no value" ((putsOf x.2.stmt).map fun y => .value y.2.2)
    else orElse "CALL: no variable is written for an OUT or INOUT parameter" (x.1.2.map fun v => .variable (table v))

/-- 意味: 組み立ての途中で覚えておくこと。作った手続きの名前と、その後の最初の CALL で読んだ本体。後のものから並べる。まだ呼び出していなければ、本体は「なし」。失敗することがある。 -/
abbrev Building := StateT (List (String × Option Code)) (Except String)

/-- 意味: 最後に作った手続き `n` に、本体がまだ無ければ、`body` を本体とすること。 -/
def bodyFor (n : String) (body : Code) : List (String × Option Code) → List (String × Option Code)
  | [] => []
  | (m, b) :: ds => if m = n then (m, b.or (some body)) :: ds else (m, b) :: bodyFor n body ds

/-- 意味: 手続きを作る文に、読んだ本体を入れたもの。一度も呼び出さない手続きは、行も列も変えない文とする。どちらの並びも、後のものから並ぶ。 -/
def filledIn : List Piece → List (String × Option Code) → List Piece
  | .code (.procedure n m ps _) :: more, (_, b) :: ds => .code (match b with | some b => .procedure n m ps b | none => .passed "CREATE PROCEDURE" n) :: filledIn more ds
  | p :: more, ds => p :: filledIn more ds
  | [], _ => []

/-- 意味: 組み立てられない理由。 -/
def fails {β : Type} (why : String) : Building β := fun _ => .error why

/-- 意味: FOR の場所の問い合わせ。 -/
def queryAt (qs : Part → Option Fact) (a : Part) : Except String Stmt := match qs a with
  | some (.query q) => .ok q
  | _ => .error "FOR: the query is not known"

/-- 意味: 書かれたスクリプト `p` と、その場所ごとに読んだものから、書かれた部分を組み立てたもの。`ps` は、ここまでの部分を、後のものから並べたもの。`table` は、変数のテーブルの名前、`qs` は、FOR の場所の問い合わせと、作られる関数。 -/
def pieces (table : String → String) (es : Part → Option Effects) (qs : Part → Option Fact) : Prog Part → List Piece → Flow (Reading Part) → Building (List Piece × Flow (Reading Part))
  | .done, ps, r => pure (ps, r)
  | .raise _ p, ps, r => match r with
    | .raise _ r => pieces table es qs p (.code (.raise none) :: ps) r
    | _ => fails "no RAISE was read where one is written"
  | .ifs _ _ _ yes no p, ps, r => match r with
    | .ifs x _ _ u v r => do
      let c ← if shutB u then pure (.raise none) else (fun y => joinPieces y.1) <$> pieces table es qs yes [] u
      let d ← if shutB v then pure (.raise none) else (fun y => joinPieces y.1) <$> pieces table es qs no [] v
      pieces table es qs p (branchPiece (.ifs x.cond c d) ps) r
    | _ => fails "no branch was read where one is written"
  | .guarded b _ _ p, ps, r => match r with
    | .guarded u _ _ r => do
      let c ← (fun y => joinPieces y.1) <$> pieces table es qs b [] u
      pieces table es qs p (.code (.guarded c (.raise none)) :: ps) r
    | _ => fails "no handler was read where one is written"
  | .each rows b p, ps, r => do
    let round (_ : Part) (r : Flow (Reading Part)) : Building (Code × Flow (Reading Part)) := do
      let (_, r) ← oneOf r
      let y ← pieces table es qs b [] r
      pure (joinPieces y.1, y.2)
    match rows with
    | [] => fails "a FOR without a row"
    | a :: more => do
      let (c, r) ← round a r
      let r ← more.foldlM (fun r a => (·.2) <$> round a r) r
      let q ← queryAt qs a
      let name := match a.shape with | .row n .. => table n | _ => ""
      pieces table es qs p (.code (.each name (.query q (q.scan matches .orderBy ..)) c) :: ps) r
  | .loop k d a b p, ps, r => do
    let (c, r) ← pieces table es qs a [] r
    match r with
    | .ifs x _ _ u v r => do
      let e ← if k = 0 then pure .skip else (fun y => joinPieces y.1) <$> pieces table es qs b [] (if d.want then v else u)
      let code : Code := if !d.want then .whilst x.cond e
        else if d.out.shape matches .leave then .loop (.seq (joinPieces c) (.seq (.ifs x.cond .leave .skip) e))
        else .repeats (joinPieces c) x.cond
      pieces table es qs p (.code code :: ps) r
    | _ => fails "no condition was read where a loop is written"
  | .stmt a p, ps, r => do
    let one : Except String (Reading Part × Flow (Reading Part)) := oneOf r
    let on (c : Piece) (r : Flow (Reading Part)) := pieces table es qs p (c :: ps) r
    match a.shape with
    | .leave | .region => on (.code .skip) r
    | .close ns => match (if ns.isEmpty then none else closePieces (ns.map table) [] ps) with
      | some ps' => pieces table es qs p (match ps' with | c :: ps'' => .code .skip :: c :: ps'' | [] => []) r
      | none => on (.code .skip) r
    | .declare names _ value => do
      let ns := names.map table
      let (x, _) ← one
      let (_, _, e) ← orElse "DECLARE: what was read gives a variable no value" (putsOf x.stmt)
      let τ : Option (Ty × GoogleSql.Core.Conv) := match a.kind with | .declares τ => τ | _ => none
      let l := (τ.map (·.2)).getD .keep
      let e := match limitOf e with | some (_, e) => e | none => e
      let r ← ns.foldlM (fun r _ => (oneOf r).map (·.2)) r
      on (.declared ns (.declare ns (τ.map (·.1)) l (value.map fun _ => e))) r
    | .set name _ => do
      let (x, r) ← one
      let (_, _, e) ← orElse "SET: what was read gives a variable no value" (putsOf x.stmt)
      on (.code (.set (table name) (match limitOf e with | some (_, e) => e | none => e))) r
    | .fields names _ => do
      let ns := names.map table
      let (x, r) ← one
      match x.stmt with
      | .set z => match laysB z, picksB z with
        | some ls, _ => on (.code (.fields ns (.makeStruct (.struct []) (ls.map (·.written))))) r
        | none, some (e, _, _) => on (.code (.fields ns e)) r
        | none, none => fails "SET of several variables, in a form that is not covered"
      | _ => fails "SET of several variables: no assignment was read"
    | .subject v => do
      let (x, r) ← one
      let (_, _, e) ← orElse "CASE x: what was read gives a variable no value" (putsOf x.stmt)
      on (.subject (table (caseName v.1)) e) r
    | .statement _ | .change => do
      let xs := (own a r).1
      let r := (own a r).2
      let cs : List Command := xs.filterMap fun x => match x.stmt with | .other c => some c | _ => none
      if qs a matches some .altered then fails "ALTER TABLE that changes columns"
      else if qs a matches some .unread then fails "a statement whose kind could not be read once more"
      else if cs.isEmpty then on (.code (.passed "statement" (toString a.span.1))) r else on (.code (.tables (← writtenOf cs))) r
    | .unturned name _ => do
      let q ← queryAt qs a
      on (.code (.each (table name) (.query q (q.scan matches .orderBy ..)) .skip)) (own a r).2
    | .transaction true _ => on .begins r
    | .transaction false none => match commitPieces [] ps with
      | some ps => pieces table es qs p ps r
      | none => fails "COMMIT without BEGIN TRANSACTION"
    | .transaction false (some _) => fails "ROLLBACK"
    | .routine _ => match qs a with
      | some (.made n d) => on (.code (.function n (if staysAfter n then .replace else .new) (!staysAfter n) d)) r
      | _ => fails "CREATE FUNCTION whose body has a query, or takes an argument of ANY TYPE, or could not be read once more"
    | .execute x => do
      let xs := (own a r).1
      let c ← match xs.head?.bind toldB, es a with
        | none, some E => outsideOf E xs
        | _, _ => textOf (fun _ => true) x.values.length (x.into.map table) xs
      on (.code c) (own a r).2
    | .outside .. => match es a with
      | none => fails "CALL by a contract"
      | some E => do
        let c ← outsideOf E (own a r).1
        on (.code c) (own a r).2
    | .call c => do
      let args ← argumentsOf table c (own a r).1
      if args.length ≠ c.args.length then fails "CALL: fewer statements were read than there are arguments"
      else on (.calls c.name args) (own a r).2
    | .back c => match bodyPieces [] ps with
      | some (n, args, body, ps') => do
        modify (bodyFor n body)
        pieces table es qs p (.code (.call n args) :: ps') (own a r).2
      | none => fails ("the end of a CALL without its start: " ++ c.name)
    | .zone _ => fails "SET @@time_zone"
    | .defined n ps' => match paramsIn table ps' with
      | some ps' => do
        modify ((n, none) :: ·)
        on (.code (.procedure n .replace ps' .skip)) r
      | none => fails "CREATE PROCEDURE with a parameter whose type is not covered"
    | .tableFunction .. => fails "CREATE TABLE FUNCTION"
    | .other arm => fails ("a statement of the kind " ++ arm)
    | .test .. | .turn _ | .row .. => fails "a condition where a statement is written"

/-- 意味: 書かれたスクリプト全体を組み立てたもの。 -/
def candidate (table : String → String) (es : Part → Option Effects) (qs : Part → Option Fact) (p : Prog Part) (r : Flow (Reading Part)) : Except String Code := do
  let ((ps, r'), ds) ← (pieces table es qs p [] r).run []
  match r' with
  | .done => .ok (joinPieces (filledIn ps ds))
  | _ => .error "statements that were read for no place"

end Flowtract.Translate
