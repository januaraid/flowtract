import Flowtract.Extract
import Flowtract.Translate
import Flowtract.Verify
import Flowtract.Verify.Certificate
import Flowtract.Verify.Refutation

/-!
# Flowtract.SemanticsDigest — which semantics a verification was made under

There is no hand-maintained name of a "semantics version". The formal semantics a proof
goal is stated in is identified by a **digest that is computed**: from the content of the
declarations that give a goal its meaning and of everything they refer to. The version of
Flowtract itself (an entry of `ImplIdentity.toolVersions`) is the identification meant
for users; it is not what identifies the semantics.

* **Scope.** The declarations named in `roots` — the meaning of a generated goal
  (`Goal.denote`, and through it the semantics of a version, of a closure, of a node with
  its update, of SQL evaluation, and the meaning of stated assumptions), the meaning of
  satisfiability of assumptions (`satDenote`), the decision whether a closure is inside the
  formalized range (`closureStatus`), the schema of the target (`targetSchema`), the conversion
  of SQL and the concrete goals (below) — and every declaration reachable from them by references. The list of roots is a choice,
  written here explicitly; what is reachable is not a choice.
* **Deliberately outside the scope.** The generation of proof goals and the decisions of
  acceptance (`genGoal`, `verify`, `classify`, `observeWith`, `evidenceVerdict`, the checks
  of types, of the scope of assumptions, of the version and of the environment, the
  location of a typing fault, the classification of an assumption) are not reachable from
  the roots and are not meant to be: a goal is generated anew at every run and compared
  with the goal an evidence item declares, so a change of the generation or of an
  acceptance decision cannot make old evidence count as a proof of the present goal. A **saved result**
  is another matter: it was made by the rules of the version that wrote it, and these are identified by a
  value of their own, beside this one (`Verify.Saved.Kind.acceptance`, computed by `Verifier.Acceptance`).
* **The conversion from SQL to the formal model** is in the scope as far as it is a Lean
  definition: the roots `Translate.step` (what is asked of the analyzer, the pinned analyzer
  build, its settings and the limits of its runtime — the digests of the module and of the
  descriptor set are constants of `GoogleSql.Analyzer.pinned` and so part of the content —, the
  decoding and the reading by rules of its answers, the conversion into the core, the use of
  the declared contracts, the checks before a translation is delivered, the judgement) and
  `Translate.Delivered.render` (the Lean source `translate` hands on). A change of any of these
  changes the digest. **Outside the scope, and a trust boundary:** the analyzer module itself
  (identified by its pinned digest only) and the shell that runs it.
* **The connection of a translation to the goals** is a definition and theorems: the program a
  goal is about, with all its cases, is `Verify.modelOf` of what `Translate.step` delivered in the run. Theorems are not part
  of the scope (a proof does not change what a goal means); the definitions they are about are.
* **Computing the value.** This file defines the computation. Running it on the compiled
  environment of a project and on the environment of the tool is the work of the
  verifier program (reading the environment and SHA-256 are its trust boundary); no
  digest value may be presented as computed where that program did not compute it.
* **The concrete proof goals** are in the scope: the roots `Verify.Model.run` (the meaning of the
  model of a run, `GoogleSql.Core.Closure.run`, from which all of the core semantics is
  reached), `Verify.Runs` (every premise of a goal: what external calls may answer under the
  contracts, the schema premise of the input tables and of the tables that are there before the run, which
  tables are not there, the stated assumptions, the sizes the execution environment can hold and the moments
  of the run), and `Verify.postGoal`, `Verify.successGoal`, `Verify.runGoal`,
  `Verify.satGoal` and `Verify.satShown` (the propositions a proof is checked against). The type
  of every theorem a verification accepts is one of these applied to the model of the run, so a
  change of any of them, or of anything they refer to, changes the digest. The same propositions about
  a pipeline with cases (`Verify.Program.postGoal` and the others), and the step from a model to
  such a pipeline (`Verify.Model.program`), are roots as well. The form in which
  the kernel is asked is in the scope too: the certified goals (`Verify.certPost` and the
  others, and through them `Verify.Program.toTree`), and the trees by which the reading of the
  requirement systems and of the evidence is certified (`Spec.systemsTree`,
  `Spec.evidenceTree`). How a run is assembled from the facts of the proof check
  (`Flowtract.Verify.Run`) is an acceptance decision and stays outside, like `verify`.
* **The contracts a project declares are not part of this value**: they are the project's, are
  arguments of every goal, and are identified by their content of their own
  (`Verify.Saved.Kind.contracts`). What a contract *means* (`Core.Contract`,
  `Core.World.Conforms`) is reached from `Verify.Runs` and is part of it.
* **Other identifications by the same method.** `closureDigest` is the same computation
  for any list of root names; the content identity of a statement, of an assumption, of a
  proof theorem and of a requirement system is the digest of the closure of that constant
  (for a requirement system: of the system constant and of every statement and assumption
  constant it names, `specRoots`).
* **The bytes that are hashed** are defined here (`Closure.serialize`): a length-prefixed
  encoding that is injective (`serialize_injective`). So the hypothesis of
  `digest_sensitive_sha` is about the hash of two byte strings only.
* **Method.** The declarations are read from the compiled Lean environment of the running
  tool as an `Catalog.Extraction` (the reading the requirement catalog already uses). Each
  declaration has a content identity (`Catalog.Decl.digest`: name, kind, type, body,
  members; not documentation, not the wording of the source). The root names are turned
  into content identities, the references are followed with `Reach.reach` — the same
  traversal the catalog and the work packages use — and the result (`Closure`: the
  identities of the roots, and every reachable identity with the identities it refers to)
  is hashed.
* **Determinism.** `closure` and `digest` are functions of the extraction, the root names
  and the hash; the order of the traversal is fixed by the list of roots and by the order
  of the references inside each declaration, both of which are part of what is identified.
  Nothing depends on a clock, a path or the order of files.
* **Dependencies.** A declaration of the project is identified by its content and followed
  further. A declaration from outside (the Lean distribution, `Std`) is identified by its
  name, its type and the identity of the library it comes from, and is not followed
  further (`Catalog.depsOf`). The proof of a theorem is not part of the scope: it does not
  change what a goal means.
* **Fail closed.** If a root is not found, if the references of a reachable declaration
  are not available, or if the bound of the traversal is reached, there is no digest
  (`missing_root_no_digest`; `Reach.reach`). A missing digest is never replaced by a
  constant.
* **What is proved.** What the closure covers (`closure_covers`); a change outside the
  closure does not change the digest (`closure_stable`, `digest_stable` — by design:
  an edit that the meaning of goals does not depend on does not invalidate evidence); a
  different closure gives a different digest unless the hash collides on these two inputs
  (`digest_sensitive`), and equal digests mean the same dependency graph below the same
  roots under the same assumption (`digest_eq_same_semantics`). That the hash does not
  collide is a stated hypothesis, not a theorem.
* **Trust boundary** (`TrustBoundary`): that the extraction is what the Lean environment
  contains, that a content identity names one content, that a library identity names one
  library content, the hash, and that `Checkers.semantics` is the value this definition
  gives for the environment of the running tool.

No list of digests is kept, no history, no compatibility table: a digest is compared with
the digest of the running tool, and nothing else.
-/

namespace Flowtract.SemanticsDigest

open Flowtract Flowtract.Reach Flowtract.Catalog

/-- The declarations the semantics digest starts from. Every name is resolved when this
file is compiled, so a renamed or deleted root breaks the build.

意味: 意味論のダイジェストの出発点とする宣言の一覧。証明目標の意味（`Goal.denote`）、前提が同時に
成り立ちうることの意味（`satDenote`）、依存閉包が対応範囲にあるかの判定（`closureStatus`）、対象
テーブルのスキーマ（`targetSchema`）、SQL の変換、具体的な証明目標と反例の命題。この一覧は選択であり、
ここに明示する。一覧から参照をたどって届く宣言は、選択ではなく機械的に決まる。

意図して一覧の外に置くもの: 証明目標の生成（`genGoal`）と受理の判定（`verify`、`classify`、証拠の
判定、型・前提の範囲・版・実行環境の検査など）。証明目標は毎回生成し直して、証拠が宣言する目標と
照合するので、これらが変わっても、古い証拠が現在の目標の証明として数えられることは無い。保存した検証結果は、それを書いた版の
受理の規則で得られたものなので、規則の側を別の値で識別して比べる（`Verify.Saved.Kind.acceptance`）。

SQL から形式モデルへの変換は、Lean の定義である範囲で対象に入る: `Translate.step`（解析器への要求、固定した
解析器のビルドとその設定・上限、答えの復号と読み取り、中核の形式への変換、契約の対応付け、渡す前の検査、判定）と、
`translate` が渡す Lean のソースの書き出し `Translate.Delivered.render`。対象の外にあり、信頼境界であるもの:
解析器のモジュールそのもの（固定したダイジェストで識別するだけ）と、それを動かすシェル。定理は対象に入らない
（証明は目標の意味を変えない）が、定理が述べている定義は入る。

具体的な証明目標も対象に入る: モデルの実行 `Verify.Model.run`、目標の前提の全体 `Verify.Runs`（契約、入力と
実行の前から在るテーブルのスキーマ、まだ無いテーブル、述べた前提、大きさの上限、実行の時点）、証明が検査される命題 `Verify.postGoal`・`Verify.successGoal`・
`Verify.runGoal`（正常実行）・`Verify.satGoal`・`Verify.satShown`。検証が受理する定理の型は、これらを今回の
モデルに適用したものである。場合分けのあるパイプラインについての同じ命題 `Verify.Program.postGoal` などと、モデルからそれを作る
`Verify.Model.program` も入る。カーネルに問うときの形（木で述べた目標、要件体系と証拠の木）と、反例が検査される命題も
同じく入る。プロジェクトが宣言した契約の内容は、この値に入らず、別に識別する。契約が何を意味するかの定義は入る。

例: `Verify.Runs` からは、契約の意味 `Core.World.Conforms`、入力の行の条件 `Verify.InputRow`、SQL の評価に届く。 -/
def roots : List Lean.Name :=
  [``Flowtract.Goal.denote, ``Flowtract.satDenote, ``Flowtract.closureStatus, ``Flowtract.targetSchema,
    ``Flowtract.Translate.step, ``Flowtract.Translate.Delivered.render,
    ``Flowtract.Verify.Model.run, ``Flowtract.Verify.Runs,
    ``Flowtract.Verify.postGoal, ``Flowtract.Verify.successGoal, ``Flowtract.Verify.runGoal,
    ``Flowtract.Verify.satGoal, ``Flowtract.Verify.satShown,
    ``Flowtract.Verify.Model.program, ``Flowtract.Verify.Program.toTree,
    ``Flowtract.Verify.Program.postGoal, ``Flowtract.Verify.Program.successGoal, ``Flowtract.Verify.Program.runGoal,
    ``Flowtract.Verify.Program.satGoal, ``Flowtract.Verify.Program.satShown,
    ``Flowtract.Verify.Program.postRefutes, ``Flowtract.Verify.Program.runRefutes,
    ``Flowtract.Verify.certDeclared, ``Flowtract.Verify.schemasTree, ``Flowtract.Verify.certPost, ``Flowtract.Verify.certSuccess,
    ``Flowtract.Verify.certRun, ``Flowtract.Verify.certSat, ``Flowtract.Verify.certShown,
    ``Flowtract.Spec.systemsTree, ``Flowtract.Spec.evidenceTree,
    ``Flowtract.Verify.postRefutes, ``Flowtract.Verify.runRefutes,
    ``Flowtract.Verify.certPostRefutes, ``Flowtract.Verify.certRunRefutes]

/-- 意味: 出発点の宣言の名前を、抽出結果の宣言の名前と同じ書き方の文字列にしたもの。

例: `Flowtract.Goal.denote`。 -/
def rootNames : List String := roots.map (·.toString)

/-- What is hashed: the content identities of the roots, in the order of the list of roots,
and every reachable content identity with the content identities it refers to.

意味: ダイジェストを計算する対象。出発点の宣言の内容識別子（一覧の順）と、そこから参照をたどって
届くすべての宣言の内容識別子（それぞれ、直接参照する宣言の内容識別子の一覧つき）。内容識別子は
宣言の名前・種類・型・本体・構成要素から計算した値なので、この一覧は「どの名前の宣言がどの内容
か」を、届く範囲の全部について定める。

例: `Goal.denote` の内容識別子と、それが参照する `versionSem`、`asDenote` などの内容識別子。 -/
structure Closure where
  /-- 意味: 出発点の宣言の内容識別子。出発点の一覧と同じ順。 -/
  roots : List Digest
  /-- 意味: 出発点から届く宣言それぞれの内容識別子と、その宣言が直接参照する宣言の内容識別子の一覧。 -/
  entries : List (Digest × List Digest)
  deriving DecidableEq, Repr

/-- 意味: 名前の一覧を、抽出結果 `x` の宣言の内容識別子の一覧にする。一つでも見つからない名前が
あれば「なし」。

例: `Flowtract.Goal.denote` から、その宣言の内容識別子。 -/
def rootIds (x : Extraction) (names : List String) : Option (List Digest) :=
  names.mapM fun n => (x.find n).map (·.digest)

/-- The closure of the named declarations in an extracted environment. `none`: a root is
not found, the references of a reachable declaration are not available, or the bound was
reached.

意味: 抽出結果 `x`（Lean の環境から読み取った宣言の全体）の中で、名前の一覧 `names` の宣言から
参照をたどって届く範囲。出発点が見つからない、届く宣言の参照先が入手できない、歩数の上限に達した、
のいずれかなら「なし」で、そのときダイジェストは作られない。

例: Flowtract 自身の仕様の抽出結果と `rootNames` から、意味論を定める宣言の全体。 -/
def closure (limit : Nat) (x : Extraction) (names : List String) : Option Closure :=
  (rootIds x names).bind fun ds =>
    (reach (projectOf x).deps limit ds []).map fun r => ⟨ds, r⟩

/-- **The semantics digest**: the hash of the closure of `roots` in the environment of the
running tool. `h` is the hash (SHA-256 of a canonical serialization in the product).

意味: 意味論のダイジェスト。実行中のツールの Lean の環境の抽出結果 `x` について、`roots` から届く
範囲（`closure`）を要約関数 `h` に掛けた値。範囲が決まらなければ「なし」。手で書く値ではない。

例: Flowtract 自身の仕様の抽出結果から計算した `sha256:…`。 -/
def digest (h : Closure → Digest) (limit : Nat) (x : Extraction) : Option Digest :=
  (closure limit x rootNames).map h

/-! ## What the closure covers -/

/-- 題名: 意味論のダイジェストを計算する範囲は、出発点の宣言をすべて含み、参照について閉じている

**The closure contains the roots and is closed under references.** Every root has an
entry, every entry carries exactly the references of its declaration, and everything
referred to has an entry again.

**範囲は、出発点をすべて含み、参照について閉じている。** 出発点の宣言はどれも範囲にあり、範囲の
各項目に付いた参照先は、その宣言の実際の参照先であり、参照先もまた範囲にある。したがって、証明
目標の意味が（参照をたどって）依存する宣言は、どれも範囲に入っている。

変数:
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — Lean の環境から読み取った宣言の全体。例: Flowtract 自身の仕様の抽出結果
* `names` — 出発点の宣言の名前の一覧。例: `rootNames`
* `c` — 求めた範囲。例: 意味論を定める宣言の内容識別子の一覧 -/
theorem closure_covers (limit : Nat) (x : Extraction) (names : List String) (c : Closure)
    (h : closure limit x names = some c) :
    rootIds x names = some c.roots ∧ Covers (projectOf x).deps c.roots c.entries := by
  unfold closure at h
  cases hr : rootIds x names with
  | none => simp [hr] at h
  | some ds =>
    simp only [hr, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨r, hreach, rfl⟩ := h
    exact ⟨rfl, reach_covers _ _ _ _ hreach⟩

/-- 題名: 依存を辿った結果は、その結果の各項目で参照先が同じ別の依存の情報を使って辿っても同じになる

A traversal gives the same result for every dependency function that agrees with the
given one on the entries of the result. -/
theorem reach_congr (deps deps' : Digest → Option (List Digest)) :
    ∀ (n : Nat) (work : List Digest) (acc r : List (Digest × List Digest)),
      reach deps n work acc = some r → (∀ e ∈ r, deps' e.1 = deps e.1) →
      reach deps' n work acc = some r := by
  intro n
  induction n with
  | zero =>
    intro work acc r h _
    cases work with
    | nil => simpa [reach] using h
    | cons d rest => simp [reach] at h
  | succ n ih =>
    intro work acc r h hagree
    cases work with
    | nil => simpa [reach] using h
    | cons d rest =>
      simp only [reach] at h ⊢
      by_cases hv : acc.any (fun e => decide (e.1 = d)) = true
      · simp only [hv, ite_true] at h ⊢
        exact ih rest acc r h hagree
      · simp only [hv, Bool.false_eq_true, ite_false] at h ⊢
        cases hd : deps d with
        | none => simp [hd] at h
        | some ds =>
          simp only [hd] at h
          have hmem : (d, ds) ∈ r :=
            (reach_spec deps n (ds ++ rest) (acc ++ [(d, ds)]) r h).1 (d, ds) (by simp)
          have hd' : deps' d = some ds := by rw [hagree (d, ds) hmem]; exact hd
          simp only [hd']
          exact ih (ds ++ rest) (acc ++ [(d, ds)]) r h hagree

/-- 題名: 出発点の内容識別子と範囲の中の参照先が同じ別の環境では、意味論の範囲は同じになる（範囲の外の変更は範囲を変えない）

**A change outside the closure does not change the closure.** If in another
environment the root names lead to the same content identities and every content identity
of the closure has the same references, the closure is the same — whatever else differs
between the two environments.

**範囲の外の変更は、範囲を変えない。** 別の環境 `y` で、出発点の名前が同じ内容識別子に解決され、
範囲の中のどの内容識別子についても参照先が同じなら、`y` での範囲は `x` での範囲と同じである。
範囲に入らない宣言（たとえば要件カタログの表示、報告の組み立て、コマンドの引数の扱い）を
どう変えても、範囲は変わらない。

変数:
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 一方の環境の抽出結果。例: 変更前の Flowtract の仕様
* `y` — もう一方の環境の抽出結果。例: カタログの表示だけを変えたあとの仕様
* `names` — 出発点の宣言の名前の一覧。例: `rootNames`
* `c` — `x` での範囲。例: 意味論を定める宣言の内容識別子の一覧
* `e` — 範囲の中の項目の一つ。例: `versionSem` の内容識別子と、その参照先 -/
theorem closure_stable (limit : Nat) (x y : Extraction) (names : List String) (c : Closure)
    (h : closure limit x names = some c) (hroots : rootIds y names = rootIds x names)
    (hdeps : ∀ e ∈ c.entries, (projectOf y).deps e.1 = (projectOf x).deps e.1) :
    closure limit y names = some c := by
  unfold closure at h ⊢
  rw [hroots]
  cases hr : rootIds x names with
  | none => simp [hr] at h
  | some ds =>
    simp only [hr, Option.bind_some, Option.map_eq_some_iff] at h ⊢
    obtain ⟨r, hreach, rfl⟩ := h
    exact ⟨r, reach_congr _ _ limit ds [] r hreach hdeps, rfl⟩

/-- 題名: 出発点の内容識別子と範囲の中の参照先が同じ別の環境では、意味論のダイジェストは同じになる（範囲の外の変更は値を変えない）

**A change outside the closure does not change the semantics digest.** By design: an
edit the meaning of proof goals does not depend on leaves the identification of the
semantics as it is.

**範囲の外の変更は、意味論のダイジェストを変えない。** 証明目標の意味が依存しない宣言の変更では、
意味論の識別値は同じままである（意図した設計: 意味論に関わらない変更で、識別が変わることはない）。

変数:
* `h` — 範囲を要約値にする関数。例: 正準な直列化の SHA-256
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 一方の環境の抽出結果。例: 変更前の Flowtract の仕様
* `y` — もう一方の環境の抽出結果。例: カタログの表示だけを変えたあとの仕様
* `c` — `x` での範囲。例: 意味論を定める宣言の内容識別子の一覧
* `e` — 範囲の中の項目の一つ。例: `versionSem` の内容識別子と、その参照先 -/
theorem digest_stable (h : Closure → Digest) (limit : Nat) (x y : Extraction) (c : Closure)
    (hx : closure limit x rootNames = some c) (hroots : rootIds y rootNames = rootIds x rootNames)
    (hdeps : ∀ e ∈ c.entries, (projectOf y).deps e.1 = (projectOf x).deps e.1) :
    digest h limit y = digest h limit x := by
  unfold digest
  rw [hx, closure_stable limit x y rootNames c hx hroots hdeps]

/-! ## A change of the semantics changes the digest -/

/-- 題名: 要約関数がこの二つの範囲で衝突しないなら、一方の範囲にだけある宣言があれば、意味論のダイジェストは違う

**A changed declaration inside the closure changes the digest**, unless the hash
collides on the two closures. If some declaration reachable from the roots in one
environment has a content identity that no reachable declaration of the other environment
has — its type, its body, its members or its name differ, or it is no longer referred to —
the two digests differ. The hypothesis `hcoll` states the only way they could be equal: a
collision of the hash on exactly these two inputs. The statement is exactly this and no
more: different closures give different values provided the hash does not collide on these
two closures. That a change which matters to the semantics is reflected in the digest rests
on the trust boundary — the content identity of a declaration, the hash, the choice of the
roots — not on this theorem.

**範囲の中の宣言が変われば、ダイジェストが変わる（要約関数がこの 2 つの入力で衝突しない限り）。**
一方の環境で出発点から届く宣言の内容識別子のうち、他方の環境で届くどの宣言の内容識別子とも違う
ものが一つでもあれば（型・本体・構成要素・名前のどれかが変わった、または参照されなくなった）、
2 つのダイジェストは違う。仮定 `hcoll` は、要約関数がこの 2 つの範囲で衝突しないことである。
衝突しないことは証明しておらず、仮定として明示している。この命題が述べるのは、「範囲が違い、
要約関数がこの 2 つの範囲で衝突しなければ、値が違う」ことだけである。意味論に影響する変更が
識別値に反映されることの実質は、この命題にではなく、信頼境界（宣言の内容識別子が内容を表すこと、
要約関数、出発点の選択）にある。

変数:
* `h` — 範囲を要約値にする関数。例: 正準な直列化の SHA-256
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 一方の環境の抽出結果。例: 変更前の Flowtract の仕様
* `y` — もう一方の環境の抽出結果。例: `Closure.run` の定義を変えたあとの仕様
* `cx` — `x` での範囲。例: 変更前の、意味論を定める宣言の内容識別子の一覧
* `cy` — `y` での範囲。例: 変更後の一覧
* `e` — `x` での範囲の項目で、その内容識別子が `y` での範囲に無いもの。例: 変更前の `Closure.run`
* `e'` — `y` での範囲の任意の項目。例: 変更後の `Closure.run` -/
theorem digest_sensitive (h : Closure → Digest) (limit : Nat) (x y : Extraction)
    (cx cy : Closure) (hx : closure limit x rootNames = some cx)
    (hy : closure limit y rootNames = some cy)
    (e : Digest × List Digest) (he : e ∈ cx.entries) (hne : ∀ e' ∈ cy.entries, e'.1 ≠ e.1)
    (hcoll : h cx = h cy → cx = cy) : digest h limit x ≠ digest h limit y := by
  unfold digest
  rw [hx, hy]
  intro heq
  have hc := hcoll (by simpa using heq)
  subst hc
  exact hne e he rfl

/-- 題名: 要約関数が衝突しないなら、意味論のダイジェストが同じ二つの環境では、出発点の内容識別子と、そこから下の依存グラフ（範囲）が同じである

**Equal digests mean the same semantics content**, unless the hash collides: the root
names lead to the same content identities in both environments, and one dependency graph
below them is the graph of both.

**ダイジェストが同じなら、意味論の内容が同じである（要約関数が衝突しない限り）。** 2 つの環境で、
出発点の名前は同じ内容識別子に解決され、その下の依存グラフ（届く宣言の内容識別子と参照先）は
同一である。

変数:
* `h` — 範囲を要約値にする関数。例: 正準な直列化の SHA-256
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 一方の環境の抽出結果。例: 証拠を作ったツールの仕様
* `y` — もう一方の環境の抽出結果。例: 検査するツールの仕様
* `d` — 両方の環境で得られた同じダイジェスト。例: `sha256:9f…`
* `cx` — `x` での範囲。例: 証拠を作ったツールの、意味論を定める宣言の一覧
* `cy` — `y` での範囲。例: 検査するツールの一覧 -/
theorem digest_eq_same_semantics (h : Closure → Digest) (limit : Nat) (x y : Extraction)
    (d : Digest) (hx : digest h limit x = some d) (hy : digest h limit y = some d)
    (hcoll : ∀ cx cy, closure limit x rootNames = some cx → closure limit y rootNames = some cy →
      h cx = h cy → cx = cy) :
    ∃ c : Closure, rootIds x rootNames = some c.roots ∧ rootIds y rootNames = some c.roots ∧
      Covers (projectOf x).deps c.roots c.entries ∧
      Covers (projectOf y).deps c.roots c.entries := by
  unfold digest at hx hy
  cases hcx : closure limit x rootNames with
  | none => simp [hcx] at hx
  | some cx =>
    cases hcy : closure limit y rootNames with
    | none => simp [hcy] at hy
    | some cy =>
      simp only [hcx, hcy, Option.map_some, Option.some.injEq] at hx hy
      have hc := hcoll cx cy hcx hcy (hx.trans hy.symm)
      subst hc
      obtain ⟨h1, h2⟩ := closure_covers limit x rootNames cx hcx
      obtain ⟨h3, h4⟩ := closure_covers limit y rootNames cx hcy
      exact ⟨cx, h1, h3, h2, h4⟩

/-- 題名: 出発点の宣言が一つでも環境に無ければ、意味論のダイジェストは作られない

**Without every root there is no digest.** A root that is not in the environment is
not skipped.

**出発点の宣言が一つでも環境に無ければ、ダイジェストは無い。** 見つからない出発点を飛ばして
計算することはない。

変数:
* `h` — 範囲を要約値にする関数。例: 正準な直列化の SHA-256
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 環境の抽出結果。例: `Goal.denote` を読み取れなかった抽出結果
* `n` — 見つからない出発点の名前。例: `Flowtract.Goal.denote` -/
theorem missing_root_no_digest (h : Closure → Digest) (limit : Nat) (x : Extraction)
    (n : String) (hn : n ∈ rootNames) (hf : x.find n = none) : digest h limit x = none := by
  have key : ∀ (l : List String), n ∈ l →
      l.mapM (fun n => (x.find n).map (·.digest)) = none := by
    intro l
    induction l with
    | nil => intro hm; cases hm
    | cons a l ih =>
      intro hm
      rw [List.mapM_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [hf]
      · cases (x.find a).map (·.digest) with
        | none => rfl
        | some v => simp [ih hm]
  unfold digest closure rootIds
  simp [key rootNames hn]

/-! ## Other roots, and the bytes that are hashed -/

/-- **The digest of the closure of any roots**: the computation of `digest` for a given
list of root names. Used for the content identity of a statement, an assumption, a proof
theorem (`[name]`) and of a requirement system (`specRoots`).

意味: 任意の出発点についての、範囲のダイジェスト。`digest` と同じ計算を、与えた名前の一覧から行う。
要件の文・前提・証明の定理の内容の識別値（その定数 1 つを出発点にする）と、要件体系の識別値
（`specRoots`）に使う。範囲が決まらなければ「なし」。

例: `Shop.amountsPositive` を出発点にした値は、その定義と、それが参照する定義の内容で決まる。 -/
def closureDigest (h : Closure → Digest) (limit : Nat) (x : Extraction) (names : List String) :
    Option Digest :=
  (closure limit x names).map h

/-- **The semantics digest is the closure digest of `roots`.** -/
theorem digest_eq_closureDigest (h : Closure → Digest) (limit : Nat) (x : Extraction) :
    digest h limit x = closureDigest h limit x rootNames := rfl

/-- The roots of the identification of a requirement system: the constant of the system,
then the statement constants and the assumption constants it names, in the order given.

意味: 要件体系の識別値の出発点。要件体系の定数、続いて、それが名前で挙げる要件の文の定数と前提の
定数（与えた順）。要件体系の値だけでなく、文と前提の定義の内容が変わっても、識別値が変わる。

例: `Shop.spec`、`Shop.amountsPositive`、`Shop.ordersUnique`。 -/
def specRoots (system : Lean.Name) (statements assumptions : List Lean.Name) : List String :=
  (system :: statements ++ assumptions).map (·.toString)

/-- A natural number as bytes: the byte `n` if `n < 255`, otherwise the byte 255 followed
by the encoding of `n - 255`.

意味: 自然数をバイト列にしたもの。255 未満ならその値の 1 バイト、そうでなければ 255 の 1 バイトに
続けて `n - 255` の符号。

例: 3 は `[3]`、300 は `[255, 45]`。 -/
def encNat (n : Nat) : List UInt8 :=
  if n < 255 then [UInt8.ofNat n] else 255 :: encNat (n - 255)
termination_by n
decreasing_by omega

/-- 意味: 符号 `enc` が、続きがあっても一意に読めること。2 つの値の符号にそれぞれ続きを付けた列が
等しければ、値も続きも等しい。 -/
def PrefixFree {α : Type} (enc : α → List UInt8) : Prop :=
  ∀ x y r r', enc x ++ r = enc y ++ r' → x = y ∧ r = r'

theorem ofNat_ne_255 {n : Nat} (h : n < 255) : UInt8.ofNat n ≠ 255 := by
  intro he
  have := congrArg UInt8.toNat he
  simp at this
  omega

theorem ofNat_inj {n m : Nat} (hn : n < 255) (hm : m < 255) (h : UInt8.ofNat n = UInt8.ofNat m) :
    n = m := by
  have := congrArg UInt8.toNat h
  simp at this
  omega

theorem encNat_prefixFree : PrefixFree encNat := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro y r r' h
    rw [encNat.eq_1 x, encNat.eq_1 y] at h
    by_cases hx : x < 255 <;> by_cases hy : y < 255
    · simp only [hx, hy, ite_true, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨ofNat_inj hx hy h.1, h.2⟩
    · simp only [hx, hy, ite_true, ite_false, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (ofNat_ne_255 hx)
    · simp only [hx, hy, ite_true, ite_false, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1.symm (ofNat_ne_255 hy)
    · simp only [hx, hy, ite_false, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih (x - 255) (by omega) (y - 255) r r' h
      exact ⟨by omega, h2⟩

/-- 意味: バイトの並びを、長さを先頭に付けて符号にしたもの。 -/
def encBytes (l : List UInt8) : List UInt8 := encNat l.length ++ l

theorem encBytes_prefixFree : PrefixFree encBytes := by
  intro x y r r' h
  simp only [encBytes, List.append_assoc] at h
  obtain ⟨hl, h2⟩ := encNat_prefixFree _ _ _ _ h
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨h3, h4⟩

/-- 意味: 文字列を、UTF-8 のバイト列の長さとそのバイト列で符号にしたもの。 -/
def encString (s : String) : List UInt8 := encBytes s.toByteArray.data.toList

theorem encString_prefixFree : PrefixFree encString := by
  intro x y r r' h
  obtain ⟨h1, h2⟩ := encBytes_prefixFree _ _ _ _ h
  refine ⟨String.toByteArray_inj.1 ?_, h2⟩
  exact ByteArray.ext (Array.toList_inj.1 h1)

/-- 意味: 並びを、要素の数と、各要素の符号を順に並べたもので符号にしたもの。 -/
def encList {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encNat xs.length ++ xs.flatMap enc

theorem flatMap_prefixFree {α : Type} {enc : α → List UInt8} (he : PrefixFree enc) :
    ∀ (xs ys : List α) (r r' : List UInt8), xs.length = ys.length →
      xs.flatMap enc ++ r = ys.flatMap enc ++ r' → xs = ys ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, r, r', hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := he _ _ _ _ h
    obtain ⟨h3, h4⟩ := flatMap_prefixFree he xs ys r r' (by simpa using hl) h2
    exact ⟨by rw [h1, h3], h4⟩

theorem encList_prefixFree {α : Type} {enc : α → List UInt8} (he : PrefixFree enc) :
    PrefixFree (encList enc) := by
  intro x y r r' h
  simp only [encList, List.append_assoc] at h
  obtain ⟨hl, h2⟩ := encNat_prefixFree _ _ _ _ h
  exact flatMap_prefixFree he x y r r' hl h2

/-- 意味: 範囲の項目 1 つ（宣言の内容識別子と、参照先の内容識別子の並び）の符号。 -/
def encEntry (e : Digest × List Digest) : List UInt8 := encString e.1 ++ encList encString e.2

theorem encEntry_prefixFree : PrefixFree encEntry := by
  intro x y r r' h
  simp only [encEntry, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encString_prefixFree _ _ _ _ h
  obtain ⟨h3, h4⟩ := encList_prefixFree encString_prefixFree _ _ _ _ h2
  exact ⟨Prod.ext h1 h3, h4⟩

/-- **The bytes of a closure**: the roots, then the entries, every list with its length
and every string with the length of its UTF-8 bytes in front.

意味: ダイジェストを計算する対象（範囲）を、バイト列にしたもの。出発点の内容識別子の並び、続いて
項目の並び。どの並びも要素の数を、どの文字列も UTF-8 のバイト数を先頭に付ける。製品は、このバイト列の
SHA-256 を計算する。

例: 出発点が 1 つ、項目が 1 つの範囲は、`[1]`、出発点の文字列、`[1]`、項目、の順。 -/
def Closure.serialize (c : Closure) : ByteArray :=
  ⟨(encList encString c.roots ++ encList encEntry c.entries).toArray⟩

/-- 題名: 直列化したバイト列が同じ二つの範囲は、同じ範囲である

**The serialization is injective**: two closures with the same bytes are the same
closure. So a difference of closures is a difference of the hashed bytes, and the only
way two different closures get the same digest is a collision of the hash on their bytes.

**直列化は単射である。** バイト列が同じ 2 つの範囲は、同じ範囲である。したがって、範囲の違いは
要約されるバイト列の違いであり、違う範囲が同じダイジェストになるのは、要約関数がそのバイト列で
衝突するときだけである。

変数:
* `c` — 一方の範囲。例: 変更前の、意味論を定める宣言の内容識別子の一覧
* `c'` — もう一方の範囲。例: 変更後の一覧 -/
theorem serialize_injective (c c' : Closure) (h : c.serialize = c'.serialize) : c = c' := by
  have h1 : encList encString c.roots ++ (encList encEntry c.entries ++ []) =
      encList encString c'.roots ++ (encList encEntry c'.entries ++ []) := by
    simpa [Closure.serialize] using congrArg (fun b => b.data.toList) h
  obtain ⟨hr, h2⟩ := encList_prefixFree encString_prefixFree _ _ _ _ h1
  obtain ⟨he, -⟩ := encList_prefixFree encEntry_prefixFree _ _ _ _ h2
  cases c; cases c'; simp_all

/-- 題名: バイト列の要約関数が二つの範囲の直列化で衝突しないなら、一方の範囲にだけある宣言があれば、意味論のダイジェストは違う

**A different closure gives a different digest unless the hash collides on the two
byte strings.** `digest_sensitive` with the hash of the canonical bytes: the hypothesis
is now about the hash function `sha` on two byte strings, and about nothing else.

**範囲が違えば、要約関数がその 2 つのバイト列で衝突しない限り、ダイジェストは違う。**
`digest_sensitive` を、正準なバイト列の要約について述べたもの。仮定は、要約関数 `sha` が 2 つの
バイト列で衝突しないことだけである（衝突しないことは証明していない）。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `limit` — 参照をたどる歩数の上限。例: 100000
* `x` — 一方の環境の抽出結果。例: 変更前の Flowtract の仕様
* `y` — もう一方の環境の抽出結果。例: `Closure.run` の定義を変えたあとの仕様
* `cx` — `x` での範囲。例: 変更前の一覧
* `cy` — `y` での範囲。例: 変更後の一覧
* `e` — `x` での範囲の項目で、その内容識別子が `y` での範囲に無いもの。例: 変更前の `Closure.run`
* `e'` — `y` での範囲の任意の項目。例: 変更後の `Closure.run` -/
theorem digest_sensitive_sha (sha : ByteArray → Digest) (limit : Nat) (x y : Extraction)
    (cx cy : Closure) (hx : closure limit x rootNames = some cx)
    (hy : closure limit y rootNames = some cy)
    (e : Digest × List Digest) (he : e ∈ cx.entries) (hne : ∀ e' ∈ cy.entries, e'.1 ≠ e.1)
    (hcoll : sha cx.serialize = sha cy.serialize → cx.serialize = cy.serialize) :
    digest (fun c => sha c.serialize) limit x ≠ digest (fun c => sha c.serialize) limit y :=
  digest_sensitive _ limit x y cx cy hx hy e he hne fun h => serialize_injective _ _ (hcoll h)

end Flowtract.SemanticsDigest
