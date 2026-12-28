import Flowtract.GoogleSql.Tree.Script.Said.Blocks
import Flowtract.GoogleSql.Tree.Script.Said.Calls
import Flowtract.GoogleSql.Tree.Script.Said.Checks
import Flowtract.GoogleSql.Tree.Script.Said.Contracted
import Flowtract.GoogleSql.Tree.Script.Said.Fields
import Flowtract.GoogleSql.Tree.Script.Said.Loops
import Flowtract.GoogleSql.Tree.Script.Said.Transaction

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Told — more forms of written scripts, by the statements that were read

`Says` says of statements, DECLARE, SET, IF and RAISE which written script the statements that were read stand for. `Told` says it of these forms too, with rules of its own, and besides: blocks, handlers that always fail, CASE x WHEN, SET of several
variables, statements that are read as several, functions, WHILE, REPEAT, LOOP, FOR, transactions, CALL and EXECUTE IMMEDIATE of processing for which the project has contracts, EXECUTE IMMEDIATE of a text that was computed, and CREATE PROCEDURE with CALL of the procedure. `told_matched`: such a script is matched with what was read, place by place.

A part of a script is followed by the next one by `Flow.append`, as the reader puts them together. What a place of the script is for says `PlaceKind`; the places at which nothing is read (the end of a block, BREAK, a RETURN, which is the last of its branch after what follows was moved) stand for nothing.

Not here: `SET @@time_zone`, ALTER of columns, and a WHILE whose body always fails (its body is not read).

Premises that no shape gives are written out in the constructors: that an expression has an outcome (`fields`, `picked`), that a check has one (`checked`, `passed`, `unturned`), what the tables hold where a ROLLBACK goes back to (`undone`), that BigQuery
does not refuse a statement for a reason outside the script (`passed`, `function`, `procedure`, `uncalled`), that processing outside the script does what its contracts say (`outside`), and that BigQuery reads a computed text as the statement that was read for it (`text`, `asked`, `askedInto`, `askedIntos`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {α : Type}

deriving instance DecidableEq for Param

/-- 意味: スクリプトの場所の役目。

* `plain` — テーブルか関数についての文か、行も列も変えない文。`κ` は、構文木だけから言う、文の種類と対象（`StatementKind`）
* `sets`、`fields` — 変数 `n` の SET と、変数 `ns` の SET
* `declares` — 変数 `ns` の DECLARE。`type` は、書かれた型と、その長さか桁数の制限
* `test` — IF、ELSEIF、WHEN の条件
* `subject` — `CASE x` の `x`。`n` は、その値を入れる変数
* `turn` — 繰り返しの条件
* `row`、`unturned` — 変数が `x` の FOR の 1 回分の行と、行の無い FOR
* `silent` — 何も読まない所（ブロックの終わり、BREAK、RETURN。後の文は続く分岐に移してあるので、RETURN はその分岐の最後にある）
* `begins`、`commits`、`undoes` — BEGIN TRANSACTION、COMMIT、ROLLBACK
* `outside` — 契約のある外の処理の CALL。`E` は、プロジェクトの契約の述べる効果
* `text` — `EXECUTE IMMEDIATE`。`values` は USING の値の数、`into` は INTO の変数、`E` は、契約があれば、その述べる効果
* `calls`、`backs` — スクリプトが作った手続き `n` の CALL の始まりと終わり。間に、本体の場所が並ぶ。`ps` は、手続きの引数、`outs` は、値を返す引数と、書かれた、それを受け取る変数
* `procedure` — 手続き `n` の CREATE PROCEDURE。`ps` は、その引数
* `other` — ほか -/
inductive PlaceKind where
  | plain (κ : StatementKind) | sets (n : String) | fields (ns : List String) | declares (ns : List String) (type : Option (Ty × Core.Conv)) | test | subject (n : String) | turn | row (x : String) | unturned (x : String) | silent | begins | commits | undoes | outside (E : Effects) | text (values : Nat) (into : List String) (E : Option Effects)
  | calls (n : String) (ps : List Param) (outs : List (String × String)) | backs (n : String) | procedure (n : String) (ps : List Param) | other
  deriving DecidableEq

/-- 意味: 契約のある外の処理の場所なら、契約の述べる効果。 -/
def PlaceKind.effects? : PlaceKind → Option Effects
  | .outside E => some E
  | .text _ _ E => E
  | _ => none

/-- 意味: FOR の 1 回。`a` は行の場所、`p` は本体の構文木、`x` と `r` は、それぞれのために読んだもの。`row` は行の値、`before` と `after` は、行の変数の見える前と、本体の後に見えるもの。 -/
structure Lap (α : Type) where
  a : α
  p : Flow α
  x : Reading α
  r : Flow (Reading α)
  row : List Value
  before : Scene
  after : Scene

/-- 意味: 回 `t` で、行の変数 `x` が見えるときに、見えるもの。 -/
def Lap.scene (t : Lap α) (x : String) (u : Ty) : Scene := { t.before with vars := (x, u, .keep) :: t.before.vars }

/-- 意味: 回を続けた構文木。 -/
def lapsOf : List (Lap α) → Flow α
  | [] => .done
  | t :: ts => .stmt t.a (t.p.append (lapsOf ts))

/-- 意味: 回を続けた、読んだもの。 -/
def readOf : List (Lap α) → Flow (Reading α)
  | [] => .done
  | t :: ts => .stmt t.x (t.r.append (readOf ts))

/-- 意味: 回が `Γ` から始まり、前の回の変数が終わった所から次の回が始まって、`Γ'` で終わること。 -/
def Laps (Γ' : Scene) : Scene → List (Lap α) → Prop
  | Γ, [] => Γ = Γ'
  | Γ, t :: ts => t.before = Γ ∧ (∃ N, t.after.vars = N ++ Γ.vars) ∧ Laps Γ' { t.after with vars := Γ.vars } ts

/-- 意味: 場所 `a` のために、順に、テーブルについての文 `cs` を読んだこと。どれも、変数のテーブルを変えない。 -/
def Lists (P : String → Bool) (Γ : Scene) (a : α) (xs : List (Reading α)) (cs : List Command) : Prop :=
  Each (fun x c => Stands Γ a x ∧ x.stmt = .other c ∧ ∀ n ∈ c.writes ++ c.dropped, P n = false) xs cs

/-- 意味: 場所 `a` のために読んだ `xs` が、テーブルについての書かれた文 `cs` と、その前後の、結果のある確かめであること。 -/
inductive Checked (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Any : Nat → Meaning → Prop) (W : World) (Γ : Scene) (a : α) (xs : List (Reading α)) (cs : List Command) : Prop
  | mk {cs' ks ls : List Command} {I : Meaning → Meaning → State → Prop} : xs ≠ [] → Lists P Γ a xs (ks ++ (cs' ++ ls)) → (Code.tables cs).Uses rd wr → (∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) →
      (Γ.saved = none ∨ ∀ c ∈ cs, c.barred = some false) → Covers S W.there I cs cs' → (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → I (m.meaning M) M m.tables) →
      (∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c) → (∀ M N st t, I M N st → Did W.there S M N st cs' (.ok t) → ∀ c ∈ ls, Weighs M (t.tables (S N)) c) → (∀ c ∈ ks ++ ls, c.writes ++ c.dropped = []) → Checked S P rd wr Any W Γ a xs cs

/-- 意味: `EXECUTE IMMEDIATE` の場所 `a` のために、文字列 `t` を実行する前に読んだもの。`x` は、文字列の式 `e` の値が `t` であることを、`as` は、USING の値 `us` を、`bs` は、加えた検査を読んだものである。 -/
structure Opens (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Any : Nat → Meaning → Prop) (W : World) (Γ : Scene) (a : α) (x : Reading α) (as bs : List (Reading α)) (e : Expr) (us : List (String × Expr)) (t : String) : Prop where
  before : Before (W.frozen S) S P wr (fun M => ∃ k, Any k M) Γ x as bs e us t
  parts : ∀ y ∈ x :: (as ++ bs), y.part = a
  zone : Γ.zone = none
  depth : Γ.depth + 1 < depthLimit
  text : e.Meets (.within rd)
  values : ∀ u ∈ us, u.2.Meets (.within rd)

/-- 意味: `Γ` で実行した文字列の中で見えるもの。USING の値だけが見える。`C` は、呼び出した側の変数。 -/
abbrev Scene.told (Γ : Scene) (us : List (String × Expr)) (C : List (List Var)) : Scene := Γ.inside (us.map fun u => (u.1, u.2.type)) C

/-- 意味: `Γ` の中で実行する文字列 `t` を、BigQuery が `r` と読むこと。 -/
def ReadsAs (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Γ : Scene) (us : List (String × Expr)) (t : String) (r : Read) : Prop :=
  ∀ C m s, Like (W.frozen S) S P wr (Γ.told us C) m s → W.read m t = r

/-- 意味: 読んだものの文が書くか消すテーブルの名前。変数のテーブルも含む。 -/
def _root_.Flowtract.GoogleSql.Tree.Original.marks : Original → List String
  | .set b | .setIf _ b => b.tables
  | .other c => c.writes ++ c.dropped

/-- 意味: 読んだスクリプト `f` の文が書くか消すテーブルの名前。変数のテーブルも含む。 -/
def touchedOf : Flow (Reading α) → List String
  | .done | .raise .. => []
  | .stmt a r => a.stmt.marks ++ touchedOf r
  | .ifs _ _ _ y n r | .guarded y _ n r => touchedOf y ++ (touchedOf n ++ touchedOf r)

theorem spares_marks {k : String} : ∀ {f : Flow (List Nat × Reading α)}, k ∉ touchedOf (f.map (·.2)) → Spares (places α) k f
  | .done, _ | .raise .., _ => trivial
  | .stmt a r, h => by
    simp only [Flow.map, touchedOf, List.mem_append, not_or] at h
    refine ⟨?_, spares_marks h.2⟩
    show a.2.stmt.Spares k
    cases e : a.2.stmt <;> rw [e] at h <;> exact h.1
  | .ifs _ _ _ y n r, h | .guarded y _ n r, h => by
    simp only [Flow.map, touchedOf, List.mem_append, not_or] at h
    exact ⟨spares_marks h.1, spares_marks h.2.1, spares_marks h.2.2⟩

/-- **The written script, by the statements that were read: every form of this module.** `Any k M`: `M` is a meaning a statement that starts at the time `k` may have.

意味: `code` が、構文木のスクリプト `p` を、場所ごとに読んだもの `r` の文と条件で書いたものであること。`Γ` と `Γ'` は、前と後に見えるもの。`Says` の述べる形のほかに、ブロック、必ず失敗するハンドラー、CASE x WHEN、
いくつもの変数の SET、いくつもの文として読む文、関数、繰り返し、トランザクションを含む。繰り返しのどの回も、同じ書かれた条件と本体を読んだものである。 -/
inductive Told (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Any : Nat → Meaning → Prop) (kind : α → PlaceKind) : World → Scene → Code → Flow α → Flow (Reading α) → Scene → Prop
  | weaker {W Γ Γ' c p r} {I : AtPlace} : (∀ n x, Γ.holds n x → I n x) → Told S P rd wr Any kind W { Γ with holds := I } c p r Γ' → Told S P rd wr Any kind W Γ c p r Γ'
  | holds {W Γ Γ' c p r} {J : AtPlace} : Told S P rd wr Any kind W Γ c p r Γ' →
      (∀ {n m t s u}, Like (W.frozen S) S P wr Γ m s → c.Run W n m (.on t) → Like (W.frozen S) S P wr Γ' t u → (∀ k, k ∉ touchedOf r → s.lookup k = none → u.lookup k = none) → J.Met t.tables) → Told S P rd wr Any kind W Γ c p r { Γ' with holds := J }
  | skip {W Γ} : Told S P rd wr Any kind W Γ .skip .done .done Γ
  | silent {W Γ a} : kind a = .silent → Told S P rd wr Any kind W Γ .skip (.stmt a .done) .done Γ
  | seq {W Γ Γ1 Γ2 c d p q r s} : Told S P rd wr Any kind W Γ c p r Γ1 → Told S P rd wr Any kind W Γ1 d q s Γ2 → Told S P rd wr Any kind W Γ (.seq c d) (p.append q) (r.append s) Γ2
  | stmt {W Γ a x c κ} : kind a = .plain κ → κ.fits [c] = true → Stands Γ a x → x.stmt = .other c → c.bare = true → (Γ.saved = none ∨ c.barred = some false) → (∀ n ∈ c.writes ++ c.dropped, P n = false) → c.Leaves Γ.holds.written →
      Told S P rd wr Any kind W Γ (.tables [c]) (.stmt a .done) (.stmt x .done) Γ
  | set {W Γ a x n u l e} : kind a = .sets n → Gave Γ a u l e n x → (n, u, l) ∈ Γ.vars → P n = true → Told S P rd wr Any kind W Γ (.set n e) (.stmt a .done) (.stmt x .done) Γ
  | declare {W Γ a xs ns u type l value} : kind a = .declares ns (type.map (·, l)) → ns ≠ [] → Each (Gave Γ a u l (startValue u value)) ns xs → type.or (value.map (·.type)) = some u → ns.Nodup → (∀ n ∈ ns, n ∉ Γ.vars.map (·.1)) →
      (∀ n ∈ ns, P n = true) → Told S P rd wr Any kind W Γ (.declare ns type l value) (.stmt a .done) (xs.foldr .stmt .done) (Γ.push (ns.map fun n => (n, u, l)).reverse)
  | dead {W Γ Γ' c p r} : c.Stops W → p.fails = true → Shut r → Told S P rd wr Any kind W Γ c p r Γ'
  | raise {W Γ Γ' e a p x r} : Told S P rd wr Any kind W Γ (.raise e) (.raise a p) (.raise x r) Γ'
  | ifs {W Γ Γ' a a1 a2 x x1 x2 c d p q r s} : kind a = .test → Stands Γ a x → Told S P rd wr Any kind W Γ c p r Γ' → Told S P rd wr Any kind W Γ d q s Γ' →
      Told S P rd wr Any kind W Γ (.ifs x.cond c d) (.ifs a a1 a2 p q .done) (.ifs x x1 x2 r s .done) Γ'
  | block {W Γ Γ' c p r} {N : Scope} : Told S P rd wr Any kind W Γ c p r Γ' → Γ'.vars = N ++ Γ.vars → Told S P rd wr Any kind W Γ (.block c) p r { Γ' with vars := Γ.vars }
  | guarded {W Γ Γ' c h p q r s a x} {N : Scope} : Told S P rd wr Any kind W Γ c p r Γ' → Γ'.vars = N ++ Γ.vars → h.Stops W → q.fails = true → Shut s →
      Told S P rd wr Any kind W Γ (.guarded c h) (.guarded p a q .done) (.guarded r x s .done) { Γ' with vars := Γ.vars }
  | hold {W Γ Γ' a x n e e' c p r} {N : Scope} : kind a = .subject n → Stands Γ a x → Assigns e.type .keep e e' → Puts n e.type e' x.stmt → n ∉ Γ.vars.map (·.1) → P n = true →
      Told S P rd wr Any kind W { Γ with vars := (n, e.type, .keep) :: Γ.vars } c p r Γ' → Γ'.vars = N ++ (n, e.type, .keep) :: Γ.vars →
      Told S P rd wr Any kind W Γ (.hold n e c) (.stmt a p) (.stmt x r) { Γ' with vars := Γ.vars }
  | fields {W Γ a x b ns ls t} : kind a = .fields ns → Stands Γ a x → x.stmt = .set b → Lays b ls → (∀ y ∈ ls, Assigns y.type .keep y.written y.whole) → b.tables = ns → ns.Nodup → Holds Γ.vars ns (ls.map fun y => (y.type, .keep)) →
      (∀ n ∈ ns, P n = true) → (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → Ready M (s.values x.vars) (s.tables (S M)) ls) →
      Told S P rd wr Any kind W Γ (.fields ns (.makeStruct t (ls.map (·.written)))) (.stmt a .done) (.stmt x .done) Γ
  | picked {W Γ a x b ns e c cs us} : kind a = .fields ns → Stands Γ a x → x.stmt = .set b → Picks b e c cs us → b.tables = ns → ns.Nodup → Holds Γ.vars ns (us.map fun u => (u, .keep)) → (∀ n ∈ ns, P n = true) →
      (∀ u ∈ us, Ty.steady u = true ∧ u.sql?.isSome = true) → (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → ¬ Expr.Ev (M.reading (s.values x.vars)) (.mk (s.tables (S M)) []) .empty .empty e (.ok none)) →
      Told S P rd wr Any kind W Γ (.fields ns e) (.stmt a .done) (.stmt x .done) Γ
  | checked {W Γ a xs cs κ} : kind a = .plain κ → κ.fits cs = true → Checked S P rd wr Any W Γ a xs cs → Told S P rd wr Any kind W Γ (.tables cs) (.stmt a .done) (xs.foldr .stmt .done) Γ
  | passed {W Γ a xs ls what name κ} : kind a = .plain κ → (κ = .passes ∨ ∃ n, κ = .creates .keep false n ∧ ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → m.tables.has W.there n false = some true) → Γ.saved = none → (∀ m, ¬ W.refuses m (.passed what name)) → Lists P Γ a xs ls →
      (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c) → (∀ c ∈ ls, c.writes ++ c.dropped = []) →
      Told S P rd wr Any kind W Γ (.passed what name) (.stmt a .done) (xs.foldr .stmt .done) Γ
  | function {W Γ a n f mode temp d} : kind a = .plain (.defines f) → (n = f ∨ n = functionOwn f) → Creates Γ n mode temp → ((temp = true ∧ d.body.mentions = [] ∧ d.body.Meets (.known Γ.funs)) ∨ ∀ m, ¬ W.refuses m (.function n d)) →
      Told S P rd wr Any kind W Γ (.function n mode temp d) (.stmt a .done) .done { Γ with funs := (n, d) :: Γ.funs }
  | whilstLast {W Γ a b o x x1 x2 x3 c} : kind a = .turn → kind o = .silent → Stands Γ a x →
      Told S P rd wr Any kind W Γ (.whilst x.cond c) (.ifs a b o (.raise b .done) (.stmt o .done) .done) (.ifs x x1 x2 (.raise x3 .done) .done .done) Γ
  | whilstTurn {W Γ Γ1 Γ' a b o x x1 x2 x3 c p q r s} {N : Scope} : kind a = .turn → Stands Γ a x → Told S P rd wr Any kind W Γ c p r Γ1 → Γ1.vars = N ++ Γ.vars →
      Told S P rd wr Any kind W { Γ1 with vars := Γ.vars } (.whilst x.cond c) q s Γ' →
      Told S P rd wr Any kind W Γ (.whilst x.cond c) (.ifs a b o (p.append q) (.raise o .done) .done) (.ifs x x1 x2 (r.append s) (.raise x3 .done) .done) Γ'
  | repeatsLast {W Γ Γ1 a b o x x1 x2 x3 c p r} {N : Scope} : kind a = .turn → kind o = .silent → Told S P rd wr Any kind W Γ c p r Γ1 → Γ1.vars = N ++ Γ.vars → Stands { Γ1 with vars := Γ.vars } a x →
      Told S P rd wr Any kind W Γ (.repeats c x.cond) (p.append (.ifs a o b (.stmt o .done) (.raise b .done) .done)) (r.append (.ifs x x1 x2 .done (.raise x3 .done) .done)) { Γ1 with vars := Γ.vars }
  | repeatsTurn {W Γ Γ1 Γ' a b o x x1 x2 x3 c p q r s} {N : Scope} : kind a = .turn → Told S P rd wr Any kind W Γ c p r Γ1 → Γ1.vars = N ++ Γ.vars → Stands { Γ1 with vars := Γ.vars } a x →
      Told S P rd wr Any kind W { Γ1 with vars := Γ.vars } (.repeats c x.cond) q s Γ' →
      Told S P rd wr Any kind W Γ (.repeats c x.cond) (p.append (.ifs a o b (.raise o .done) q .done)) (r.append (.ifs x x1 x2 (.raise x3 .done) s .done)) Γ'
  | loopLast {W Γ Γ1 a b o x x1 x2 x3 c d p r} {N : Scope} : kind a = .turn → kind o = .silent → Told S P rd wr Any kind W Γ c p r Γ1 → Γ1.vars = N ++ Γ.vars → Stands Γ1 a x →
      Told S P rd wr Any kind W Γ (.loop (.seq c (.seq (.ifs x.cond .leave .skip) d))) (p.append (.ifs a o b (.stmt o .done) (.raise b .done) .done)) (r.append (.ifs x x1 x2 .done (.raise x3 .done) .done)) { Γ1 with vars := Γ.vars }
  | loopTurn {W Γ Γ1 Γ2 Γ' a b o x x1 x2 x3 c d p p' q r r' s} {N : Scope} : kind a = .turn → Told S P rd wr Any kind W Γ c p r Γ1 → Stands Γ1 a x → Told S P rd wr Any kind W Γ1 d p' r' Γ2 → Γ2.vars = N ++ Γ.vars →
      Told S P rd wr Any kind W { Γ2 with vars := Γ.vars } (.loop (.seq c (.seq (.ifs x.cond .leave .skip) d))) q s Γ' →
      Told S P rd wr Any kind W Γ (.loop (.seq c (.seq (.ifs x.cond .leave .skip) d))) (p.append (.ifs a o b (.raise o .done) (p'.append q) .done)) (r.append (.ifs x x1 x2 (.raise x3 .done) (r'.append s) .done)) Γ'
  | each {W Γ Γ' x q b rows t c} {ts : List (Lap α)} : q.scan.Meets (.within rd) → q.rounds = some rows → (b = false → rows.length ≤ 1) → rows.mapM RoundRow.values = some (ts.map (·.row)) →
      (Ty.struct (Rows.query q b).fields).sql? = some t → t.storedAsIs = true → x ∉ Γ.vars.map (·.1) → P x = true → Laps Γ' Γ ts →
      (∀ y ∈ ts, kind y.a = .row x ∧ y.x.part = y.a ∧ filled? x (Rows.query q b).fields y.x.stmt = some y.row) → (∀ y ∈ ts, Told S P rd wr Any kind W (y.scene x (.struct (Rows.query q b).fields)) c y.p y.r y.after) →
      Told S P rd wr Any kind W Γ (.each x (.query q b) c) (lapsOf ts) (readOf ts) Γ'
  | unturned {W Γ a x xs q b t c ls} : kind a = .unturned x → q.scan.Meets (.within rd) → q.rounds = some [] → (Ty.struct (Rows.query q b).fields).sql? = some t → t.storedAsIs = true → x ∉ Γ.vars.map (·.1) → P x = true → Γ.saved = none →
      Lists P Γ a xs ls → (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c) → (∀ c ∈ ls, c.writes ++ c.dropped = []) →
      Told S P rd wr Any kind W Γ (.each x (.query q b) c) (.stmt a .done) (xs.foldr .stmt .done) Γ
  | procedure {W Γ a n ps body} : kind a = .procedure n ps → Γ.saved = none → (∀ m, ¬ W.refuses m (.procedure n ⟨ps, body⟩)) → Told S P rd wr Any kind W Γ (.procedure n .replace ps body) (.stmt a .done) .done { Γ with procs := (n, ⟨ps, body⟩) :: Γ.procs }
  | uncalled {W Γ a n ps what} : kind a = .procedure n ps → Γ.saved = none → (∀ m, ¬ W.refuses m (.passed what n)) → Told S P rd wr Any kind W Γ (.passed what n) (.stmt a .done) .done Γ
  | called {W} {Γ Γ' : Scene} {a z n p args xs xs' xs'' hs cs cs' save outs q u} : kind a = .calls n p.params (givesBack p.params args) → kind z = .backs n → Γ.procs.lookup n = some p → Γ.depth + 1 < depthLimit → p.params.length = args.length → Γ.zone = none →
      (∀ e ∈ args, e.Uses rd) → (∀ y ∈ xs ++ xs', y.part = a) → (∀ y ∈ xs'', y.part = z) → Enters (W.frozen S) S P wr (fun M => ∃ k, Any k M) Γ (p.params.zip args) xs xs' hs cs save → Leaves P Γ Γ' p.params args xs'' cs' save outs →
      (∀ C, Told S P rd wr Any kind W { Γ with vars := hs.map fun h => (h.2, h.1.2, .keep), depth := Γ.depth + 1, callers := C } p.body q u { Γ' with callers := C }) → Γ'.funs = Γ.funs → Γ'.saved = Γ.saved → Γ'.zone = none → (∀ x ∈ Γ.vars, save x.1 ∉ touchedOf u) →
      Told S P rd wr Any kind W Γ (.call n args) (.stmt a (q.append (.stmt z .done))) (Flow.append (Flow.append (xs.foldr .stmt .done) (xs'.foldr .stmt .done)) (Flow.append u (xs''.foldr .stmt .done))) { Γ with procs := Γ'.procs, holds := Γ'.holds }
  | committed {W} {Γ Γ' : Scene} {a b c p r} : kind a = .begins → kind b = .commits → Γ.saved = none → (∀ v, Told S P rd wr Any kind W { Γ with saved := some v } c p r { Γ' with saved := some v }) →
      Told S P rd wr Any kind W Γ (.seq .start (.seq c .commit)) (.stmt a (p.append (.stmt b .done))) r { Γ' with saved := none }
  | outside {W Γ a E name text args ts ns C as xs hs qs gs js r} : (kind a).effects? = some E → E.fits name text.isSome args.length ts ns C = true → W.Keeps wr name C → Γ.zone = none → Γ.saved = none →
      (text.isSome = true → Γ.depth + 1 < depthLimit) → (∀ e ∈ text.toList ++ args, e.Meets (.within rd)) → (∀ y ∈ served as xs qs gs js, y.2.part = a) → Serves W S P rd wr (fun M => ∃ k, Any k M) Γ text args ts ns C as xs hs qs gs js →
      ((served as xs qs gs js).map (·.1)).Nodup → (served as xs qs gs js).map (·.2) = r → Told S P rd wr Any kind W Γ (.outside name text args ts ns) (.stmt a .done) (r.foldr .stmt .done) Γ
  | text {W Γ a E x as bs xs e us t cs} : kind a = .text us.length [] E → Opens S P rd wr Any W Γ a x as bs e us t → ReadsAs W S P wr Γ us t (.other (.tables cs)) → (∀ C, Checked S P rd wr Any W (Γ.told us C) a xs cs) → (∀ v ∈ Γ.vars, P v.1 = true) →
      Told S P rd wr Any kind W Γ (.execute e [] us) (.stmt a .done) ((x :: ((as ++ bs) ++ xs)).foldr .stmt .done) Γ
  | asked {W Γ a E x as bs y e us t q b} : kind a = .text us.length [] E → Opens S P rd wr Any W Γ a x as bs e us t → ReadsAs W S P wr Γ us t (.query q) → y.part = a → y.on = true → y.stmt = .other (.query b q) → (∀ C, VarTypes.Sees y.vars (Γ.told us C)) →
      Told S P rd wr Any kind W Γ (.execute e [] us) (.stmt a .done) ((x :: ((as ++ bs) ++ [y])).foldr .stmt .done) Γ
  | askedInto {W Γ a E x as bs y e us t q n u l e'} : kind a = .text us.length [n] E → Opens S P rd wr Any W Γ a x as bs e us t → ReadsAs W S P wr Γ us t (.query q) → y.part = a → y.on = true → (∀ C, VarTypes.Sees y.vars (Γ.told us C)) →
      (n, u, l) ∈ Γ.vars → P n = true → q.output.map (·.2.type) = [u] → q.output.map (·.2.id) = q.scan.head.ids → Assigns u l (.subquery u "SCALAR" [] none q.scan) e' → Puts n u e' y.stmt →
      Told S P rd wr Any kind W Γ (.execute e [n] us) (.stmt a .done) ((x :: ((as ++ bs) ++ [y])).foldr .stmt .done) Γ
  | askedIntos {W Γ a E x as bs d zs ys e us t q q' n b} : kind a = .text us.length (ys.map (·.1)) E → Opens S P rd wr Any W Γ a x as bs e us t → ReadsAs W S P wr Γ us t (.query q) → (∀ z ∈ d :: zs, z.part = a) → d.on = true →
      (∀ C, VarTypes.Sees d.vars (Γ.told us C)) → d.stmt = .other (.create n .replace b q') → (q'.scan = q.scan ∧ q'.output.map (·.2.id) = q.output.map (·.2.id)) → q.output.map (·.2.type) = ys.map (·.2.1) → q'.types = (ys.map (·.2.1)).filterMap Ty.sql? →
      P n = true → n ∉ Γ.vars.map (·.1) → ys ≠ [] → (ys.map (·.1)).Nodup → zs.length = ys.length → (∀ i c y, zs[i]? = some c → ys[i]? = some y → Receives P Γ n ys.length i c y) →
      Told S P rd wr Any kind W Γ (.execute e (ys.map (·.1)) us) (.stmt a .done) ((x :: ((as ++ bs) ++ d :: zs)).foldr .stmt .done) Γ
  | undone {W Γ a b c p r xs ys ss} {V : Scope} {J : AtPlace} : kind a = .begins → kind b = .undoes → Restored P Γ.vars ss xs r ys → Γ.saved = none → Γ.callers = [] →
      (∀ s ∈ ss, ∀ K, Γ.holds s.target.name (some (some K)) → s.target.Fits K) → (∀ s ∈ ss, Γ.holds s.target.name none → Stood W S s.target) →
      c.Calm W Γ.procs → (∀ v, Told S P rd wr Any kind W.still { Γ with saved := some v } c p r { Γ with vars := V, saved := some v, holds := J }) →
      Told S P rd wr Any kind W Γ (.seq .start (.seq c .rollback)) (.stmt a (p.append (.stmt b .done))) (Flow.append (xs.foldr .stmt .done) (Flow.append r (ys.foldr .stmt .done))) { Γ with vars := V }

/-! ## The parts of a marked script -/

/-- 意味: 読んだものの部分のすべて。`Flow.places` と違い、RAISE の後ろに続くものも含む。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Flow.every {β : Type} : Flow β → List β
  | .done => []
  | .stmt a r | .raise a r => a :: r.every
  | .ifs c _ _ yes no r => c :: (yes.every ++ (no.every ++ r.every))
  | .guarded b _ h r => b.every ++ (h.every ++ r.every)

theorem every_append {β : Type} {q : Flow β} : ∀ {p : Flow β}, (p.append q).every = p.every ++ q.every
  | .done => rfl
  | .stmt _ p | .raise _ p => congrArg (List.cons _) (every_append (p := p))
  | .ifs _ _ _ _ _ p | .guarded _ _ _ p => by simp [Flow.append, Flow.every, every_append (p := p)]

theorem places_every {β : Type} : ∀ {p : Flow β}, ∀ a ∈ p.places, a ∈ p.every
  | .done, _, h | .raise .., _, h => by cases h
  | .stmt _ p, a, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (places_every a h)
  | .ifs _ _ _ y n p, a, h => by
    simp only [Flow.places, Flow.every, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp_right (Or.imp (places_every a) (Or.imp (places_every a) (places_every a)))
  | .guarded b _ g p, a, h => by
    simp only [Flow.places, Flow.every, List.mem_append] at h ⊢
    exact h.imp (places_every a) (Or.imp (places_every a) (places_every a))

theorem stmts_every {β : Type} : ∀ {xs : List β}, ∀ a ∈ xs, a ∈ (xs.foldr Flow.stmt .done).every
  | _ :: _, a, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (stmts_every a h)

theorem map_append {β γ : Type} {h : β → γ} : ∀ {r s : Flow γ} {f : Flow β}, f.map h = r.append s → ∃ f1 f2 : Flow β, f = f1.append f2 ∧ f1.map h = r ∧ f2.map h = s
  | .done, _, f, hf => ⟨.done, f, rfl, rfl, hf⟩
  | .stmt _ r, _, .stmt a f, hf => by
    obtain ⟨rfl, hk⟩ := Flow.stmt.inj hf
    obtain ⟨f1, f2, rfl, rfl, rfl⟩ := map_append hk
    exact ⟨.stmt a f1, f2, rfl, rfl, rfl⟩
  | .raise _ r, _, .raise a f, hf => by
    obtain ⟨rfl, hk⟩ := Flow.raise.inj hf
    obtain ⟨f1, f2, rfl, rfl, rfl⟩ := map_append hk
    exact ⟨.raise a f1, f2, rfl, rfl, rfl⟩
  | .ifs _ _ _ _ _ r, _, .ifs c y n yes no f, hf => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hk⟩ := Flow.ifs.inj hf
    obtain ⟨f1, f2, rfl, rfl, rfl⟩ := map_append hk
    exact ⟨.ifs c y n yes no f1, f2, rfl, rfl, rfl⟩
  | .guarded _ _ _ r, _, .guarded b k hd f, hf => by
    obtain ⟨rfl, rfl, rfl, hk⟩ := Flow.guarded.inj hf
    obtain ⟨f1, f2, rfl, rfl, rfl⟩ := map_append hk
    exact ⟨.guarded b k hd f1, f2, rfl, rfl, rfl⟩

theorem map_done {β γ : Type} {h : β → γ} {f : Flow β} (hf : f.map h = .done) : f = .done := by cases f <;> cases hf; rfl

theorem map_raise {β γ : Type} {h : β → γ} {f : Flow β} {x : γ} {r : Flow γ} (hf : f.map h = .raise x r) : ∃ a g, f = .raise a g ∧ h a = x ∧ g.map h = r := by
  cases f <;> cases hf; exact ⟨_, _, rfl, rfl, rfl⟩

theorem map_guarded {β γ : Type} {h : β → γ} {f : Flow β} {x : γ} {r s q : Flow γ} (hf : f.map h = .guarded r x s q) : ∃ b a g k, f = .guarded b a g k ∧ h a = x ∧ b.map h = r ∧ g.map h = s ∧ k.map h = q := by
  cases f <;> cases hf; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- One `.ifs` with nothing behind it. -/
theorem map_test {β γ : Type} {h : β → γ} {f : Flow β} {x x1 x2 : γ} {ry rn : Flow γ} (hf : f.map h = .ifs x x1 x2 ry rn .done) :
    ∃ c a b y n, f = .ifs c a b y n .done ∧ h c = x ∧ y.map h = ry ∧ n.map h = rn := by
  obtain ⟨c, a, b, y, n, g, rfl, h1, h2, h3, h4⟩ := map_ifs hf
  cases map_done h4
  exact ⟨c, a, b, y, n, rfl, h1, h2, h3⟩

theorem map_exit {β γ : Type} {h : β → γ} {f : Flow β} {x : γ} (hf : f.map h = .raise x .done) : ∃ a, f = .raise a .done := by
  obtain ⟨a, g, rfl, _, h2⟩ := map_raise hf
  cases map_done h2
  exact ⟨a, rfl⟩

theorem map_run_done {β γ : Type} {h : β → γ} {xs : List γ} {f : Flow β} (hf : f.map h = xs.foldr .stmt .done) : ∃ as : List β, f = as.foldr .stmt .done ∧ as.map h = xs := by
  obtain ⟨as, g, rfl, h1, h2⟩ := map_run hf
  cases map_done h2
  exact ⟨as, rfl, h1⟩

theorem each_map {β γ δ : Type} {Q : γ → δ → Prop} {h : β → γ} : ∀ {as : List β} {cs : List δ}, Each Q (as.map h) cs → Each (fun a c => Q (h a) c) as cs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, each_map h2⟩

theorem each_all {β δ : Type} {Q : β → δ → Prop} : ∀ {as : List β} {cs : List δ}, Each Q as cs → ∀ a ∈ as, ∃ c, Q a c
  | _ :: _, c :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨c, h1⟩
    · exact each_all h2 a ha

theorem each_imp {β δ : Type} {Q R : β → δ → Prop} (h : ∀ a c, Q a c → R a c) : ∀ {as : List β} {cs : List δ}, Each Q as cs → Each R as cs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, each_imp h h2⟩

/-- 意味: 回の並びに、読んだものの印を付けた場所と部分を入れたもの。 -/
def marked : List (Lap α) → List ((List Nat × Reading α) × Flow (List Nat × Reading α)) → List (Round (List Nat × Reading α))
  | t :: ts, m :: ms => ⟨m.1, m.2, t.row, t.before, t.after⟩ :: marked ts ms
  | _, _ => []

/-- The marked rounds of a FOR. -/
theorem map_laps : ∀ {ts : List (Lap α)} {f : Flow (List Nat × Reading α)} {Γ Γ' : Scene}, f.map (·.2) = readOf ts → Laps Γ' Γ ts →
    ∃ rs : List (Round (List Nat × Reading α)), f = turnsOf rs ∧ Linked Γ' Γ rs ∧ rs.map (·.row) = ts.map (·.row) ∧
      ∀ r ∈ rs, ∃ t ∈ ts, r.a.2 = t.x ∧ r.f.map (·.2) = t.r ∧ r.row = t.row ∧ r.before = t.before ∧ r.after = t.after ∧ ∀ b, b = t.x ∨ b ∈ t.r.every → b ∈ (readOf ts).every
  | [], f, _, _, hf, hl => ⟨[], map_done hf, hl, rfl, nofun⟩
  | t :: ts, f, _, _, hf, ⟨h1, h2, h3⟩ => by
    obtain ⟨a, g, rfl, ha, hg⟩ := map_stmt hf
    obtain ⟨g1, g2, rfl, h4, h5⟩ := map_append hg
    obtain ⟨rs, rfl, h6, h7, h8⟩ := map_laps h5 h3
    refine ⟨⟨a, g1, t.row, t.before, t.after⟩ :: rs, rfl, ⟨h1, h2, h6⟩, by simp [h7], fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨t, List.mem_cons_self, ha, h4, rfl, rfl, rfl, fun b hb => by
        simp only [readOf, Flow.every, every_append, List.mem_cons, List.mem_append]; exact hb.imp_right .inl⟩
    · obtain ⟨t', h9, h10, h11, h12, h13, h14, h15⟩ := h8 r hr
      exact ⟨t', List.mem_cons_of_mem _ h9, h10, h11, h12, h13, h14, fun b hb => by
        simp only [readOf, Flow.every, every_append, List.mem_cons, List.mem_append]; exact .inr (.inr (h15 b hb))⟩

/-! ## The forms are matched with what was read -/

variable {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Any : Nat → Meaning → Prop} {kind : α → PlaceKind}

theorem opened_flow {β : Type} {a : β} {l m : List β} : ((a :: (l ++ m)).foldr Flow.stmt .done) = .stmt a (Flow.append (l.foldr .stmt .done) (m.foldr .stmt .done)) := by
  rw [List.foldr_cons, List.foldr_append]
  exact congrArg (Flow.stmt a) (List.recOn l rfl fun x _ ih => congrArg (Flow.stmt x) ih)

/-- Where the statements read for an EXECUTE IMMEDIATE stand: the text, the values, the checks, and the rest. -/
theorem opened {f : Flow (List Nat × Reading α)} {x : Reading α} {as bs xs : List (Reading α)} (h : f.map (·.2) = (x :: ((as ++ bs) ++ xs)).foldr .stmt .done) :
    ∃ a l1 l2 l3, f = (a :: ((l1 ++ l2) ++ l3)).foldr .stmt .done ∧ a.2 = x ∧ l1.map (·.2) = as ∧ l2.map (·.2) = bs ∧ l3.map (·.2) = xs := by
  obtain ⟨l, rfl, h'⟩ := map_run_done h
  cases l with
  | nil => cases h'
  | cons a l =>
    obtain ⟨h1, h2⟩ := List.cons.inj h'
    obtain ⟨l1, l3, rfl, h3, h4⟩ := List.map_eq_append_iff.1 h2
    obtain ⟨l1, l2, rfl, h5, h6⟩ := List.map_eq_append_iff.1 h3
    exact ⟨a, l1, l2, l3, rfl, h1, h5, h6, h4⟩

theorem lists_touched {Γ : Scene} {b : α} : ∀ {xs : List (Reading α)} {cs : List Command}, Lists P Γ b xs cs → ∀ n ∈ touchedOf (xs.foldr .stmt .done), P n = false
  | [], _, _, _, hn => by cases hn
  | _ :: _, [], h, _, _ => h.elim
  | x :: xs, c :: cs, ⟨⟨_, h1, h2⟩, h3⟩, n, hn => by
    rcases List.mem_append.1 hn with hn | hn
    · rw [h1] at hn; exact h2 n hn
    · exact lists_touched h3 n hn

/-- What `told_matched` asks of the world, together: it holds as well of the world in which nothing expires.

意味: 周り `W` について、どの場所でも、どの時刻の意味も選べること、時刻の生成が決まること、読むものが、書かれた内容によらず `S` のものであること、NULL の検査と NOT が、その意味を持つこと。 -/
structure Suits (W : World) (S : Meaning → Tables) (rd wr : String → Prop) (Can : List Nat × Reading α → Nat → Meaning → Prop) : Prop where
  meets : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none)
  zones : ∀ m N, W.At m N → Generates N
  still : W.Still rd wr S
  judges : ∀ j k, (W.meaning j k none).Judging

/-- **For all these forms the reading is the written script.**

題名: 書かれた文を場所ごとに読んだ、`Told` の形のスクリプトは、書かれたスクリプトに対応する

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `S` — 前からあるものの内容
* `kind` — 場所の役目
* `P` — 変数のテーブルの名前であること
* `Can` — 場所ごとの、選べる意味
* `Any` — 時刻 `k` に始まるどれかの文の、選べる意味
* `code` — 書かれたスクリプト
* `p` — 構文木のスクリプト
* `r` — 場所ごとに読んだもの
* `Γ`、`Γ'` — 前と後に見えるもの
* `f` — `r` に、場所の印を付けたもの -/
theorem told_matched {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none)) (hA : ∀ a k M, a.2.on = true → Can a k M → Any k M)
    (hL : ∀ k M, Any k M → M.Limiting) (hK : ∀ k M, Any k M → M.Comparing) (hG : ∀ m N, W.At m N → Generates N) (hE : ∀ a k, ∃ M, Can a k M) (hS : W.Still rd wr S) (hJ : ∀ j k, (W.meaning j k none).Judging) (hP : ∀ M n r, P n = true → ¬ S M n r) {code : Code} {p : Flow α} {r : Flow (Reading α)} {Γ Γ' : Scene}
    (h : Told S P rd wr Any kind W Γ code p r Γ') : ∀ f : Flow (List Nat × Reading α), f.map (·.2) = r → (∀ a ∈ r.every, a.Uses rd wr) → Matched W S P rd wr Can (places α) Γ code f Γ' := by
  have at_ : ∀ {W : World} {Γ : Scene} {b : α} {a : List Nat × Reading α}, Suits W S rd wr Can → Stands Γ b a.2 → At W Γ Can a := fun hW h => h.at_scene fun j k => hW.meets _ j k h.2.1
  have limits : ∀ {Γ : Scene} {b : α} {a : List Nat × Reading α}, Stands Γ b a.2 → ∀ k M, Can a k M → M.Limiting := fun h k M hM => hL k M (hA _ k M h.2.1 hM)
  have listed : ∀ {Γ : Scene} {b : α} {as : List (List Nat × Reading α)} {cs : List Command}, Lists P Γ b (as.map (·.2)) cs → Reads (places α) Γ P as cs ∧ ∀ a ∈ as, Stands Γ b a.2 := fun h =>
    ⟨each_imp (fun _ _ h => ⟨h.1.2.2.2, h.2⟩) (each_map h), fun a ha => (each_all (each_map h) a ha).choose_spec.1⟩
  have cans : ∀ {W : World} {Γ : Scene} {b : α} {as : List (List Nat × Reading α)}, Suits W S rd wr Can → (∀ a ∈ as, Stands Γ b a.2) → ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone) := fun hW h j k e a ha => (at_ hW (h a ha)).can j k e
  have weigh : ∀ {W : World} {Γ : Scene} {b : α} {as : List (List Nat × Reading α)} {ls : List Command}, Lists P Γ b (as.map (·.2)) ls →
      (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Any k M → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c) →
      ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → ∀ c ∈ ls, Weighs (m.meaning M) (m.tables.tables (S M)) c := by
    intro W Γ b as ls h1 h2 m s k M hm hM c hc
    cases as with
    | nil => cases ls with
      | nil => cases hc
      | cons => exact h1.elim
    | cons a as => exact h2 k M hm (hA a k M ((listed h1).2 a List.mem_cons_self).2.1 (hM a List.mem_cons_self)) c hc
  have table_ : ∀ {W : World} {Γ : Scene} {b : α} {as : List (List Nat × Reading α)} {cs : List Command}, Suits W S rd wr Can → Checked S P rd wr Any W Γ b (as.map (·.2)) cs → Matched W S P rd wr Can (places α) Γ (.tables cs) (as.foldr .stmt .done) Γ := by
    intro W Γ b as cs hW h
    obtain ⟨hne, hr, hu1, hv, hb, hc, hi, hk, hl, hks⟩ := h
    obtain ⟨r1, r2⟩ := listed hr
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil as (fun e => hne (by rw [e]; rfl))
    exact checked_matched hu1 hv hb (cans hW r2) hc (fun k M hm hM => hi k M hm (hA a k M (r2 a ha).2.1 (hM a ha))) hk hl hks r1
  have told_ : ∀ (a : List Nat × Reading α) (k : Nat) (M : Meaning), a.2.on = true → Can a k M → M.Limiting ∧ M.Comparing ∧ ∃ k, Any k M := fun a k M h h' => ⟨hL k M (hA a k M h h'), hK k M (hA a k M h h'), k, hA a k M h h'⟩
  have hW : Suits W S rd wr Can := ⟨hC, hG, hS, hJ⟩
  clear hC hG hS hJ
  induction h with
  | weaker hw _ ih => exact fun f hf hu => (ih hW f hf hu).weaker hw
  | holds _ hj ih => exact fun f hf hu => .holds (ih hW f hf hu) fun h1 h2 h3 h4 => hj h1 h2 h3 fun k hk => h4 k (spares_marks (hf ▸ hk))
  | skip => exact fun f hf _ => by cases map_done hf; exact .skip
  | silent => exact fun f hf _ => by cases map_done hf; exact .skip
  | seq _ _ i1 i2 =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, h1, h2⟩ := map_append hf
    rw [every_append] at hu
    exact .seq (i1 hW f1 h1 fun b hb => hu b (List.mem_append_left _ hb)) (i2 hW f2 h2 fun b hb => hu b (List.mem_append_right _ hb))
  | stmt _ _ h1 h2 hb h3 h4 h5 =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, hg⟩ := map_stmt hf
    cases map_done hg
    exact inside_matched h2 h1.2.2.2 h3 h4 (hu _ List.mem_cons_self) h1.2.1 (at_ hW h1).can h5
  | set _ hg hn hp =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, hg'⟩ := map_stmt hf
    cases map_done hg'
    obtain ⟨h1, e', h2, h4⟩ := hg
    obtain ⟨b, hb⟩ := h4.assign
    rw [hb] at h4
    obtain ⟨c1, c2, c3⟩ := h4.computes h2.type
    exact .set (h2.reads (h4.reads ((hu a.2 List.mem_cons_self h1.2.1).2.2 _ hb))) (timely_all (W := World.frozen _ S) (at_ hW h1).can) h1.2.2.2 hb c1 c2 c3 (fun _ _ hM => h2.takes (limits h1 _ _ hM)) hn hp h2.type h2.steady
  | @declare _ Γ a0 xs ns u type l value _ hne hg hty hd hn hp =>
    intro f hf hu
    obtain ⟨as, rfl, rfl⟩ := map_run_done hf
    obtain ⟨e1, e2⟩ := gave_gives (S := S) hW.meets (fun a k M ha hM => hL k M (hA a k M ha hM)) hg fun a ha => hu a.2 (stmts_every _ (List.mem_map_of_mem ha))
    obtain ⟨e2, e3, e4⟩ := e2 hne
    exact .declare (fun e he => by cases he; exact e2) e1 hty hd hn hp e3 e4
  | dead h1 _ h3 =>
    intro f hf _
    subst hf
    exact .dead h1 (by have := h3.1; rwa [map_fails] at this) (unread_places h3.2)
  | raise => intro f hf _; obtain ⟨a, g, rfl, _, _⟩ := map_raise hf; exact .dead (fails_raise _ _) rfl nofun
  | ifs _ h1 _ _ i1 i2 =>
    intro f hf hu
    obtain ⟨c, a, b, y, n, rfl, rfl, rfl, rfl⟩ := map_test hf
    simp only [Flow.every, List.mem_cons, List.mem_append] at hu
    exact choice_matched (at_ hW h1) (hu _ (.inl rfl)) (i1 hW _ rfl fun b hb => hu b (.inr (.inl hb))) (i2 hW _ rfl fun b hb => hu b (.inr (.inr (.inl hb))))
  | block _ hv ih => exact fun f hf hu => block_matched (ih hW f hf hu) hv
  | guarded _ hv hh _ hs ih =>
    intro f hf hu
    obtain ⟨b, a, g, k, rfl, rfl, rfl, rfl, hk⟩ := map_guarded hf
    cases map_done hk
    simp only [Flow.every, List.mem_append] at hu
    exact guarded_matched (ih hW _ rfl fun b hb => hu b (.inl hb)) hv hh hs
  | hold _ h1 h2 h3 h4 h5 _ hv ih =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, rfl⟩ := map_stmt hf
    exact hold_matched (at_ hW h1) (limits h1) (hu _ List.mem_cons_self) ⟨⟨_, h2, h3⟩, h4, h5⟩ (ih hW _ rfl fun b hb => hu b (List.mem_cons_of_mem _ hb)) hv
  | fields _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, hg⟩ := map_stmt hf
    cases map_done hg
    exact fields_matched (at_ hW h1) (limits h1) (hu _ List.mem_cons_self) h2 h3 h4 h5 h6 h7 h8 fun k M hm hM => h9 k M hm (hA _ k M h1.2.1 hM)
  | picked _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, hg⟩ := map_stmt hf
    cases map_done hg
    exact picked_matched (at_ hW h1) (hu _ List.mem_cons_self) h2 h3 h4 h5 h6 h7 h8 fun k M hm hM => h9 k M hm (hA _ k M h1.2.1 hM)
  | checked _ _ h1 =>
    intro f hf hu
    obtain ⟨as, rfl, rfl⟩ := map_run_done hf
    exact table_ hW h1
  | passed _ _ hs hw hr hl hks =>
    intro f hf hu
    obtain ⟨as, rfl, rfl⟩ := map_run_done hf
    obtain ⟨r1, r2⟩ := listed hr
    have h := idle_before (idle_matched (rd := rd) hs (cans hW r2) (weigh hr hl) hks r1) (Matched.passed (S := S) (P := P) (rd := rd) (wr := wr) (Can := Can) (R := places α) hs hw)
    rwa [flow_append_done] at h
  | function _ _ h1 h2 => exact fun f hf _ => by cases map_done hf; exact .function h1 h2
  | whilstLast _ _ h1 =>
    intro f hf hu
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, hn⟩ := map_test hf
    obtain ⟨r, rfl⟩ := map_exit hy
    cases map_done hn
    simp only [Flow.every, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .whilstLast (R := places α) (hu _ (.inl rfl) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees done_rests
  | whilstTurn _ h1 _ hv _ i1 i2 =>
    intro f hf hu
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, hn⟩ := map_test hf
    obtain ⟨f1, f2, rfl, rfl, rfl⟩ := map_append hy
    obtain ⟨r, rfl⟩ := map_exit hn
    simp only [Flow.every, every_append, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .whilstTurn (R := places α) (hu _ (.inl rfl) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees (i1 hW _ rfl fun b hb => hu b (.inr (.inl (.inl hb)))) hv (i2 hW _ rfl fun b hb => hu b (.inr (.inl (.inr hb))))
  | repeatsLast _ _ _ hv h1 i1 =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, rfl, h2⟩ := map_append hf
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, hn⟩ := map_test h2
    obtain ⟨r, rfl⟩ := map_exit hn
    cases map_done hy
    simp only [Flow.every, every_append, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .repeatsLast (R := places α) (i1 hW _ rfl fun b hb => hu b (.inl hb)) hv (hu _ (.inr (.inl rfl)) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees done_rests
  | repeatsTurn _ _ hv h1 _ i1 i2 =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, rfl, h2⟩ := map_append hf
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, rfl⟩ := map_test h2
    obtain ⟨r, rfl⟩ := map_exit hy
    simp only [Flow.every, every_append, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .repeatsTurn (R := places α) (i1 hW _ rfl fun b hb => hu b (.inl hb)) hv (hu _ (.inr (.inl rfl)) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees (i2 hW _ rfl fun b hb => hu b (.inr (.inr (.inr (.inl hb)))))
  | loopLast _ _ _ hv h1 i1 =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, rfl, h2⟩ := map_append hf
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, hn⟩ := map_test h2
    obtain ⟨r, rfl⟩ := map_exit hn
    cases map_done hy
    simp only [Flow.every, every_append, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .loopLast (R := places α) (i1 hW _ rfl fun b hb => hu b (.inl hb)) hv (hu _ (.inr (.inl rfl)) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees done_rests
  | loopTurn _ _ h1 _ hv _ i1 i2 i3 =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, rfl, h2⟩ := map_append hf
    obtain ⟨c, a, b, y, n, rfl, rfl, hy, hn⟩ := map_test h2
    obtain ⟨r, rfl⟩ := map_exit hy
    obtain ⟨f3, f4, rfl, rfl, rfl⟩ := map_append hn
    simp only [Flow.every, every_append, List.mem_cons, List.mem_append] at hu
    have j := at_ hW h1
    exact .loopTurn (R := places α) (i1 hW _ rfl fun b hb => hu b (.inl hb)) (hu _ (.inr (.inl rfl)) j.on).1 (timely_all (W := World.frozen _ S) j.can) j.sees (i2 hW _ rfl fun b hb => hu b (.inr (.inr (.inr (.inl (.inl hb)))))) hv
      (i3 hW _ rfl fun b hb => hu b (.inr (.inr (.inr (.inl (.inr hb))))))
  | each h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    intro f hf hu
    obtain ⟨rs, rfl, r1, r2, r3⟩ := map_laps hf h9
    refine each_matched h1 (fun N m r hN hr => ?_) h5 h6 h7 h8 r1 (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨K, k1, k2⟩ := listed_rounds (W := World.frozen _ S) (hW.zones m N hN) h2 h3
      rw [h4] at k1; cases k1
      rw [r2]; exact k2 r hr
    · obtain ⟨t, ht, e1, -, e2, -, -, -⟩ := r3 r hr
      rw [e1, e2]; exact (h10 t ht).2.2
    · obtain ⟨t, ht, -, e1, -, e2, e3, e4⟩ := r3 r hr
      have := ih t ht hW r.f e1 fun b hb => hu b (e4 b (.inr hb))
      rw [e3]; unfold Round.scene; rw [e2]; exact this
  | unturned _ h1 h2 h3 h4 h5 h6 hs hr hl hks =>
    intro f hf hu
    obtain ⟨as, rfl, rfl⟩ := map_run_done hf
    obtain ⟨r1, r2⟩ := listed hr
    refine unturned_matched h1 (fun N m r hN hr => ?_) h3 h4 h5 h6 hs (cans hW r2) (weigh hr hl) hks r1
    obtain ⟨K, k1, k2⟩ := listed_rounds (W := World.frozen _ S) (hW.zones m N hN) h2 fun _ => Nat.zero_le _
    cases k1; exact k2 r hr
  | committed _ _ hs _ ih => exact fun f hf hu => committed_matched hs fun v => ih v hW f hf hu
  | procedure _ hs h => exact fun f hf _ => by cases map_done hf; exact .procedure hs h
  | uncalled _ hs h => exact fun f hf _ => by cases map_done hf; exact .passed hs h
  | called _ _ hl hd ha hz hu1 _ _ he hb _ hf hg hz' hk ih =>
    intro f hf0 hu
    obtain ⟨f1, f2, rfl, h1, h2⟩ := map_append hf0
    obtain ⟨g1, g2, rfl, e1, e2⟩ := map_append h1
    obtain ⟨g3, g4, rfl, e3, e4⟩ := map_append h2
    obtain ⟨as, rfl, rfl⟩ := map_run_done e1
    obtain ⟨as', rfl, rfl⟩ := map_run_done e2
    obtain ⟨as'', rfl, rfl⟩ := map_run_done e4
    subst e3
    exact call_matched (fun _ => rfl) hP hW.meets (fun a k M h1 h2 => ⟨hL k M (hA a k M h1 h2), k, hA a k M h1 h2⟩) hl hd ha hz hu1 he hb
      (fun C => ih C hW g3 rfl fun b hb => hu b (by simp only [every_append, List.mem_append]; exact .inr (.inl hb))) hf hg hz' fun x hx => spares_marks (hk x hx)
  | outside _ _ hk hz hg hd hm _ hs hn he =>
    intro f hf hu
    obtain ⟨l, rfl, h1⟩ := map_run_done hf
    obtain ⟨g, rfl⟩ := retagged hn (h1.trans he.symm)
    rw [← served_tag]
    exact outside_matched hW.still hP (fun a j k => hW.meets a j k) (fun a k M h1 h2 => ⟨hL k M (hA a k M h1 h2), k, hA a k M h1 h2⟩) hW.judges hk hz hg hd hm (hs.tag g)
  | @text _ Γ _ _ _ _ _ _ _ us _ _ _ ho hr hc hv =>
    intro f hf hu
    obtain ⟨a, l1, l2, xs, rfl, rfl, rfl, rfl, rfl⟩ := opened hf
    rw [opened_flow]
    refine text_matched (Γ' := Γ.told us []) (fun _ => rfl) hP hW.meets told_ ho.zone ho.depth ho.text ho.values ho.before (fun C m s hm => hr C m s (Like.frozen.1 hm)) (fun C => table_ hW (hc C)) rfl rfl fun v hv' => spares_marks fun h => ?_
    rw [map_stmts] at h
    obtain ⟨_, h1, _⟩ := hc []
    exact Bool.noConfusion ((hv v hv').symm.trans (lists_touched h1 _ h))
  | asked _ ho hr _ h1 h2 h3 =>
    intro f hf hu
    obtain ⟨a, l1, l2, xs, rfl, rfl, rfl, rfl, hx⟩ := opened hf
    obtain ⟨b, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hx
    rw [opened_flow]
    exact text_query_matched (fun _ => rfl) hP hW.meets told_ ho.zone ho.depth ho.text ho.values ho.before (fun C m s hm => hr C m s (Like.frozen.1 hm)) ((hu b.2 (stmts_every _ (by simp)) h1).2.1 _ h2).1 h1 h2 h3
  | askedInto _ ho hr _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    intro f hf hu
    obtain ⟨a, l1, l2, xs, rfl, rfl, rfl, rfl, hx⟩ := opened hf
    obtain ⟨b, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hx
    rw [opened_flow]
    obtain ⟨b', hb⟩ := h8.assign
    have hq := h7.reads ((hb ▸ h8).reads ((hu b.2 (stmts_every _ (by simp)) h1).2.2 _ hb))
    exact text_into_matched (fun _ => rfl) hP hW.meets told_ ho.zone ho.depth ho.text ho.values ho.before (fun C m s hm => hr C m s (Like.frozen.1 hm)) hq.2 h1 h2 h3 h4 h5 h6 h7 h8
  | askedIntos _ ho hr _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    intro f hf hu
    obtain ⟨a, l1, l2, xs, rfl, rfl, rfl, rfl, hx⟩ := opened hf
    obtain ⟨d, zs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hx
    rw [opened_flow]
    have hq := ((hu d.2 (stmts_every _ (by simp)) h1).2.1 _ h3).1
    exact text_intos_matched (fun _ => rfl) hP hW.meets told_ ho.zone ho.depth ho.text ho.values ho.before (fun C m s hm => hr C m s (Like.frozen.1 hm)) (h4.1 ▸ hq) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by simpa using h11) fun i c y hc hy => h12 i c.2 y (by rw [List.getElem?_map, hc]; rfl) hy
  | undone _ _ hr hs hc hw hb hq _ ih =>
    intro f hf hu
    obtain ⟨f1, f2, rfl, h1, h2⟩ := map_append hf
    obtain ⟨as, rfl, rfl⟩ := map_run_done h1
    obtain ⟨f3, f4, rfl, rfl, h3⟩ := map_append h2
    obtain ⟨bs, rfl, rfl⟩ := map_run_done h3
    simp only [every_append, List.mem_append] at hu
    exact undone_matched hE hW.still hP hr hs hc hw hb hq fun v => ih v ⟨hW.meets, hW.zones, hW.still, hW.judges⟩ _ rfl fun b hb => hu b (.inr (.inl hb))

end Flowtract.GoogleSql.Tree.Reference
