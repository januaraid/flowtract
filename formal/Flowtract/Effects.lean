import Flowtract.Cli
import Flowtract.Assumption

/-!
# Flowtract.Effects — what an operation may do to the outside world
(REQ-19, REQ-20, REQ-30, D03)

An operation of the command line acts on the outside world only through **effects**.
The permission (`allowed`) is stated **per operation**:

| operation | reads | writes | runs | BigQuery |
|---|---|---|---|---|
| `describe` | nothing | nothing | nothing | no |
| `instruct` | project, requirements, the product to repair | nothing | nothing | no |
| `check` | project, requirements, the product | nothing | elaborator and proof checker, sandboxed | no |
| `verify`, `release` | project, requirements | the report, if an output directory is named | elaborator and proof checker, sandboxed | no |
| `docs` | project, requirements, baseline, stored results | the catalog | elaborator (structure extraction), sandboxed | no |
| `run-checks` | project, requirements | the check records | nothing | the generated check queries only |

Proved about the permission:

* **Non-destructive by default.** Without an explicitly named output directory nothing is
  written (`no_write_without_out`). An existing file is replaced only with the explicit
  option `overwrite` (`no_overwrite_unless_explicit`). Nothing is written into a
  directory the operation reads (`inputs_not_written`): the requirement repository, the
  project, the baseline and stored results are never changed, so a generated or checked
  requirement never replaces the current one implicitly — taking it over is an act of
  the people who own the repository. Operations that only answer write nothing at all
  (`answer_operations_write_nothing`).
* **BigQuery.** No operation changes anything on BigQuery (`no_bigquery_write`). A query
  runs only on the explicit operation `run-checks`, and it is bound to four things: an
  assumption the specification states, **the** read-only check query generated for that
  assumption, the snapshot and the execution context the invocation names
  (`bigquery_bound`). No other query text, snapshot or context is permitted.
* **No external transmission** (`no_network`): Flowtract calls no AI and sends SQL,
  schemas, data and credentials nowhere.
* **Untrusted input does not widen the permission.** The permission is a function of the
  invocation and of what Flowtract itself derives from the selected specification (the
  stated assumptions and their generated check queries). No compiled artifact, SQL text,
  Lean source, proof artifact or other product appears in it. A file name derived from
  untrusted input is used only if it is a plain name (`write_confined`,
  `safeName_no_separator`).
* **No arbitrary command.** The programs that can be run are a fixed, closed list
  (`Program`), each only by the operations that need it (`spawn_bound`).

**Lean artifacts are untrusted programs.** Lean source — written by a person or generated
by an AI — can run arbitrary code while it is elaborated (macros, elaborators,
initializers, compile-time evaluation), and a proof object is a file from an untrusted
origin. The axiom audit and the kernel check say whether a proof is *valid*; they say
nothing about what processing the file may *do* to the machine. Therefore every program
run on such an artifact runs in a sandbox (`spawn_sandboxed`). This includes the
generation of the catalog: extracting the structure of a statement elaborates the Lean
source of the requirement repository, which is untrusted in exactly the same way.

**External trust boundary.** The specification states the permission. Enforcing it —
that a path is really inside a directory and that two directory names really denote
different places (symbolic links, device names, case folding, nesting), that the sandbox
really denies network and file access, that the BigQuery credentials in use cannot
write, that the query sent is the generated one and reads the named snapshot — depends
on the operating system, the sandbox mechanism, BigQuery and the permissions configured
for the account. These are not proved here.
-/

namespace Flowtract.Effects

open Flowtract Flowtract.Cli Flowtract.Sql

/-- The external programs an operation can run. A closed list.

意味: Flowtract の操作が起動できる外部プログラムの種類。Lean の解釈プログラムと証明検査
プログラムの二つだけで、これ以外は起動できない。

例: `check` 操作が、提出された証明を確かめるために起動する証明検査プログラム。 -/
inductive Program where
  /-- Elaborates Lean source: into proof objects, or into the terms whose structure the
  catalog shows. Executes code contained in the source. -/
  | leanElaborator
  /-- Replays proof objects in a kernel and audits their axioms. -/
  | proofChecker
  deriving DecidableEq, Repr

/-- 意味: 外部プログラムを起動するときの隔離のしかた。隔離なしか、隔離環境の中かのどちらか。

例: 証明検査プログラムを、ネットワークにも作業用の写しの外のファイルにも触れられない
隔離環境で起動する。 -/
inductive Isolation where
  | none
  /-- No network, no access to files outside the working copy of the artifact.

  意味: 隔離環境の中で起動すること。ネットワークを使えず、対象の作業用の写しの外にある
  ファイルに触れられない。 -/
  | sandbox
  deriving DecidableEq, Repr

/-- 意味: 操作が外の世界に対して行う一つひとつの働きかけ（ファイルの読み書き、通信、
BigQuery への問い合わせ、プログラムの起動）。操作が外部に及ぼすことは、すべてこの形で表す。

例: 出力ディレクトリ `out` に `report.json` というファイルを新しく作ること。 -/
inductive Effect where
  /-- Read a file `name` in directory `dir`.

  意味: ディレクトリ `dir` にあるファイル `name` を読むこと。

  例: 要件リポジトリのディレクトリ `reqs` にある `Sales.lean` を読む。 -/
  | readFile (dir name : String)
  /-- Create a file `name` that does not exist yet in directory `dir`.

  意味: ディレクトリ `dir` に、まだ存在しないファイル `name` を新しく作ること。

  例: 出力ディレクトリ `out` に `report.json` を作る。 -/
  | createFile (dir name : String)
  /-- Replace an existing file `name` in directory `dir`.

  意味: ディレクトリ `dir` に既にあるファイル `name` を置き換えること。

  例: 出力ディレクトリ `out` に既にある `report.json` を新しい内容で置き換える。 -/
  | replaceFile (dir name : String)
  /-- Communicate with anything other than BigQuery.

  意味: BigQuery 以外の相手と通信すること。`destination` は通信の相手先。

  例: 外部の AI サービスのアドレスへ SQL を送ること。 -/
  | network (destination : String)
  /-- Run a query that only reads, as the check of one assumption, on the data of a
  snapshot, in an execution context.

  意味: 一つの前提を確かめる検査として、読み取りだけのクエリを BigQuery で実行すること。
  どの前提か（`assumption`）、どのクエリか（`query`）、どのスナップショットのデータか
  （`snapshot`）、どの実行コンテキストか（`context`）を伴う。

  例: 前提「`orders` の `customer_id` 列は NULL でない」の検査クエリを、スナップショット
  `2026-12-01T00:00:00Z`、実行コンテキスト `prod-eu` で実行する。 -/
  | bigQueryCheck (assumption : String × Digest) (query : Query) (snapshot : String)
      (context : String)
  /-- Change data, tables, views, routines or settings on BigQuery.

  意味: BigQuery 上のデータ、テーブル、ビュー、ルーチン、設定を変更すること。`statement` は
  実行する文。

  例: `DELETE FROM sales_daily WHERE ...` を実行すること。 -/
  | bigQueryWrite (statement : String)
  /-- 意味: 外部プログラム `program` を、隔離のしかた `isolation` で起動すること。

  例: 証明検査プログラムを隔離環境の中で起動する。 -/
  | spawn (program : Program) (isolation : Isolation)
  deriving DecidableEq

/-- 意味: 働きかけの大分類。手元のファイルの読み取り、手元のファイルへの書き込み、外部との
通信、BigQuery、プログラムの実行の五つ。 -/
inductive EffectClass where
  | localRead
  /-- 意味: 手元のファイルへの書き込み（ファイルを作る、または置き換える）という分類。 -/
  | localWrite
  /-- 意味: BigQuery 以外の相手との通信という分類。 -/
  | externalCommunication
  /-- 意味: BigQuery に対する働きかけ（検査クエリの実行、または変更）という分類。 -/
  | bigQuery
  | execution
  deriving DecidableEq, Repr

/-- 意味: 一つの働きかけが、どの大分類に属するかを答える。ファイルを作ることと置き換える
ことは、どちらも「手元のファイルへの書き込み」に属する。

例: `out` に `report.json` を作る働きかけの分類は「手元のファイルへの書き込み」。 -/
def Effect.cls : Effect → EffectClass
  | .readFile .. => .localRead
  | .createFile .. => .localWrite
  | .replaceFile .. => .localWrite
  | .network _ => .externalCommunication
  | .bigQueryCheck .. => .bigQuery
  | .bigQueryWrite _ => .bigQuery
  | .spawn .. => .execution

/-- A plain file name: letters, digits, `-`, `_`, `.`; not empty, not `.` or `..`.

意味: ファイル名が「素直な名前」かどうかの判定。英数字と `-`、`_`、`.` だけからなり、空で
なく、`.` でも `..` でもないとき真になる。

例: `report.json` は真、`../secret` や `a/b` は偽。 -/
def safeName (n : String) : Bool :=
  n != "" && n != "." && n != ".." &&
    n.toList.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- A plain name contains no path separator and no drive or stream separator.

変数:
* `n` — 素直な名前と判定されたファイル名。例: `report.json` -/
theorem safeName_no_separator (n : String) (h : safeName n = true) :
    '/' ∉ n.toList ∧ '\\' ∉ n.toList ∧ ':' ∉ n.toList := by
  simp only [safeName, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    exact absurd (h.2 _ hm) (by decide)

/-! ## What each operation may do -/

/-- The options whose directories (or files) an operation may read.

意味: 操作ごとに、読んでよい場所を指すオプションの一覧。操作は、ここに挙がるオプションで
指定されたディレクトリ（またはファイル）だけを読める。

例: `verify` 操作が読めるのは、プロジェクトと要件リポジトリのオプションで指定された場所。
`describe` 操作は何も読まない。 -/
def reads : Operation → List Opt
  | .describe => []
  | .instruct => [.project, .requirements, .artifact]
  | .check => [.project, .requirements, .artifact]
  | .verify => [.project, .requirements]
  | .release => [.project, .requirements]
  | .docs => [.project, .requirements, .baseline, .results]
  | .docsSite => [.catalogs]
  | .runChecks => [.project, .requirements]

/-- The operations that write files (into the output directory). -/
def writes : Operation → Bool
  | .verify | .release | .docs | .docsSite | .runChecks => true
  | .describe | .instruct | .check => false

/-- The programs an operation may run. -/
def programs : Operation → List Program
  | .check | .verify | .release => [.leanElaborator, .proofChecker]
  | .docs => [.leanElaborator]
  | .describe | .instruct | .docsSite | .runChecks => []

/-- The directories an invocation reads. -/
def readRoots (inv : Invocation) : List String :=
  (reads inv.operation).filterMap inv.get

/-- What an invocation grants. Besides the invocation it contains only what Flowtract
itself derives from the selected specification.

意味: 一回のコマンド実行に与えられる許可の根拠。コマンドの呼び出し内容と、選ばれた仕様から
Flowtract 自身が導くもの（仕様が述べる前提と、その検査クエリ）だけからなる。

例: `run-checks` の呼び出し（スナップショットと実行コンテキストを指定）と、対象の仕様が述べる
前提の集合、各前提の検査クエリの組。 -/
structure Grant where
  /-- 意味: 許可のもとになるコマンドの呼び出し（操作と、指定されたオプション）。 -/
  invocation : Invocation
  /-- The assumptions the selected specification states.

  意味: 選ばれた仕様が述べている前提の集合。 -/
  statedAssumptions : AssumptionSet
  /-- The check query Flowtract generates for an assumption (`Assumption.checkQuery`): a
  query that only reads. `none`: no check query can be generated.

  意味: 前提ごとに Flowtract が生成する検査クエリ（読み取りだけのクエリ）。検査クエリを
  生成できない前提には「なし」を返す。 -/
  checkQuery : (String × Digest) → Option Query

/-- The grant of an invocation about a request; `decode` reads which generated
assumption form a stated assumption denotes.

意味: コマンドの呼び出しと検証の依頼から、許可の根拠を組み立てる。前提の集合は依頼の仕様が
述べる全前提、検査クエリは `decode` が読み取った前提の形から生成したものになる。

例: `run-checks` の呼び出しと、対象テーブル `sales_daily` の検証の依頼から作った許可の根拠。 -/
def grantOf (inv : Invocation) (r : Request)
    (decode : (String × Digest) → Option Assumption.Assumption) : Grant :=
  ⟨inv, r.spec.allAssumptions, fun a => (decode a).map (·.checkQuery)⟩

/-- A file may be written here: the operation writes, this is the output directory the
invocation names, it is none of the directories the operation reads, and the name is
plain. -/
def writable (g : Grant) (dir name : String) : Bool :=
  writes g.invocation.operation && g.invocation.get .out == some dir &&
    !(readRoots g.invocation).contains dir && safeName name

/-- **The permission.**

意味: 許可の根拠 `g` のもとで、ある働きかけが許されるかどうかの判定。読み取りは操作が読める
場所だけ、書き込みは指定された出力ディレクトリへ素直な名前でだけ、置き換えは明示の
オプションがあるときだけ、BigQuery は `run-checks` で生成された検査クエリだけ、プログラムの
起動は隔離環境でだけ許され、外部との通信と BigQuery の変更は常に許されない。

例: 出力ディレクトリを指定しない `verify` では、ファイルを作る働きかけは許されない。 -/
def allowed (g : Grant) : Effect → Bool
  | .readFile dir _ => (readRoots g.invocation).contains dir
  | .createFile dir name => writable g dir name
  | .replaceFile dir name => writable g dir name && g.invocation.get .overwrite == some "yes"
  | .network _ => false
  | .bigQueryCheck a q snap ctx =>
    g.invocation.operation == .runChecks && g.statedAssumptions.contains a &&
      g.checkQuery a == some q && g.invocation.get .snapshot == some snap &&
      g.invocation.get .context == some ctx
  | .bigQueryWrite _ => false
  | .spawn p iso => (programs g.invocation.operation).contains p && iso == .sandbox

/-- Everything an operation did is permitted. The obligation of the implementation.

意味: 操作が実際に行った働きかけの列が、すべて許可されたものであること。製品の実装が
守るべき義務にあたる。

例: `verify` の実行で行われた、要件ファイルの読み取り、証明検査プログラムの隔離起動、
報告ファイルの作成が、どれも許可の範囲内である。 -/
def Permitted (g : Grant) (trace : List Effect) : Prop := ∀ e ∈ trace, allowed g e = true

/-- **No external transmission**, under any invocation.

変数:
* `g` — 許可の根拠（どの呼び出しでもよい）。例: `verify` の呼び出しから作った許可の根拠
* `d` — 通信の相手先。例: 外部の AI サービスのアドレス -/
theorem no_network (g : Grant) (d : String) : allowed g (.network d) = false := rfl

/-- **Nothing on BigQuery is changed**, under any invocation.

変数:
* `g` — 許可の根拠（どの呼び出しでもよい）。例: `run-checks` の呼び出しから作った許可の根拠
* `s` — BigQuery 上で何かを変更する文。例: `DELETE FROM sales_daily WHERE ...` -/
theorem no_bigquery_write (g : Grant) (s : String) : allowed g (.bigQueryWrite s) = false :=
  rfl

/-- What every permitted write satisfies, whether it creates or replaces a file. -/
theorem writable_iff (g : Grant) (dir name : String) :
    writable g dir name = true ↔
      writes g.invocation.operation = true ∧ g.invocation.get .out = some dir ∧
      dir ∉ readRoots g.invocation ∧ safeName name = true := by
  simp [writable, and_assoc]

/-- A local write is one of the two write effects on a writable place. -/
theorem write_writable (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name, writable g dir name = true ∧
      (e = .createFile dir name ∨ e = .replaceFile dir name) := by
  cases e with
  | createFile d n => exact ⟨d, n, h, Or.inl rfl⟩
  | replaceFile d n =>
    simp only [allowed, Bool.and_eq_true] at h
    exact ⟨d, n, h.1, Or.inr rfl⟩
  | readFile _ _ | network _ | bigQueryCheck _ _ _ _ | bigQueryWrite _ | spawn _ _ => cases he

/-- **Writes are confined**: only into the output directory the invocation names, under a
plain file name.

変数:
* `g` — 許可の根拠。例: 出力ディレクトリ `out` を指定した `verify` の呼び出しから作った許可の根拠
* `e` — 許可された、手元のファイルへの書き込みにあたる働きかけ。例: `out` に `report.json` を作ること
* `dir` — 書き込み先のディレクトリ（呼び出しが指定した出力ディレクトリ）。例: `out`
* `name` — 書き込むファイルの名前（素直な名前）。例: `report.json` -/
theorem write_confined (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name, g.invocation.get .out = some dir ∧
      safeName name = true ∧ (e = .createFile dir name ∨ e = .replaceFile dir name) := by
  obtain ⟨dir, name, hw, hk⟩ := write_writable g e he h
  have := (writable_iff g dir name).1 hw
  exact ⟨dir, name, this.2.1, this.2.2.2, hk⟩

/-- **Nothing is written unless an output directory is named.**

変数:
* `g` — 出力ディレクトリを指定していない呼び出しの許可の根拠。例: 出力先を指定しない `verify` の呼び出しから作った許可の根拠
* `e` — 手元のファイルへの書き込みにあたる働きかけ。例: カレントディレクトリに `report.json` を作ること -/
theorem no_write_without_out (g : Grant) (hn : g.invocation.get .out = none) (e : Effect)
    (he : e.cls = .localWrite) : allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hout, _⟩ := write_confined g e he h
    rw [hn] at hout
    cases hout

/-- **No existing file is replaced without the explicit option.** -/
theorem no_overwrite_unless_explicit (g : Grant) (dir name : String)
    (h : allowed g (.replaceFile dir name) = true) :
    g.invocation.get .overwrite = some "yes" := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- **The inputs are never written**: no file is created or replaced in a directory the
operation reads — the requirement repository, the project, the baseline, stored results
or the product under check. -/
theorem inputs_not_written (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) (dir name : String)
    (hk : e = .createFile dir name ∨ e = .replaceFile dir name) :
    allowed g (.readFile dir name) = false := by
  obtain ⟨d, n, hw, hk'⟩ := write_writable g e he h
  have hd : d = dir := by
    rcases hk with rfl | rfl <;> rcases hk' with h' | h' <;> cases h' <;> rfl
  subst hd
  have := ((writable_iff g d n).1 hw).2.2.1
  simp [allowed, this]

/-- **Operations that only answer write nothing**: describing, instructing and checking
leave the file system as it is, whatever options are given. -/
theorem answer_operations_write_nothing (g : Grant)
    (hop : g.invocation.operation = .describe ∨ g.invocation.operation = .instruct ∨
      g.invocation.operation = .check) (e : Effect) (he : e.cls = .localWrite) :
    allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hw, _⟩ := write_writable g e he h
    have := ((writable_iff g dir name).1 hw).1
    rcases hop with ho | ho | ho <;> simp [writes, ho] at this

/-- **A query on BigQuery is bound**: it runs only on the explicit operation, for an
assumption of the granted set, it is the check query generated for that assumption, and
it runs on the snapshot and in the execution context the invocation names.

変数:
* `g` — 許可の根拠。例: スナップショットと実行コンテキストを指定した `run-checks` の呼び出しから作った許可の根拠
* `a` — 検査の対象とされた前提（名前と内容の識別値の組）。例: 前提「`orders` の `customer_id` 列は NULL でない」
* `q` — BigQuery で実行されるクエリ。例: `SELECT customer_id FROM orders WHERE customer_id IS NULL`
* `snap` — クエリが読むスナップショット。例: `2026-12-01T00:00:00Z`
* `ctx` — クエリを実行する実行コンテキスト。例: `prod-eu` -/
theorem bigquery_bound (g : Grant) (a : String × Digest) (q : Query) (snap ctx : String)
    (h : allowed g (.bigQueryCheck a q snap ctx) = true) :
    g.invocation.operation = .runChecks ∧ a ∈ g.statedAssumptions ∧
    g.checkQuery a = some q ∧ g.invocation.get .snapshot = some snap ∧
    g.invocation.get .context = some ctx := by
  simpa [allowed, and_assoc] using h

/-- For the grant of a request: the assumption is one the specification states, and the
query is the generated check query of the assumption form it denotes.

変数:
* `inv` — コマンドの呼び出し。例: スナップショットと実行コンテキストを指定した `run-checks` の呼び出し
* `r` — 検証の依頼（どの仕様の前提を確かめるか）。例: 対象テーブル `sales_daily` の検証の依頼
* `decode` — 仕様に書かれた前提が、どの形の前提を表すかを読み取る関数。例: 前提の名前と識別値から「`orders` の 2 列目は NULL でない」を読み取る関数
* `a` — 検査の対象とされた前提（名前と内容の識別値の組）。例: 前提「`orders` の `customer_id` 列は NULL でない」
* `q` — BigQuery で実行されるクエリ。例: `SELECT customer_id FROM orders WHERE customer_id IS NULL`
* `snap` — クエリが読むスナップショット。例: `2026-12-01T00:00:00Z`
* `ctx` — クエリを実行する実行コンテキスト。例: `prod-eu`
* `A` — `a` から読み取られた前提の形。例: 「`orders` の 2 列目は NULL でない」 -/
theorem bigquery_stated (inv : Invocation) (r : Request)
    (decode : (String × Digest) → Option Assumption.Assumption) (a : String × Digest)
    (q : Query) (snap ctx : String)
    (h : allowed (grantOf inv r decode) (.bigQueryCheck a q snap ctx) = true) :
    inv.operation = .runChecks ∧ a ∈ r.spec.allAssumptions ∧
    ∃ A, decode a = some A ∧ q = A.checkQuery := by
  obtain ⟨hop, ha, hq, _, _⟩ := bigquery_bound _ a q snap ctx h
  refine ⟨hop, ha, ?_⟩
  simp only [grantOf, Option.map_eq_some_iff] at hq
  obtain ⟨A, hA, rfl⟩ := hq
  exact ⟨A, hA, rfl⟩

/-- Every operation other than `run-checks` never touches BigQuery.

変数:
* `g` — `run-checks` 以外の操作の呼び出しの許可の根拠。例: `verify` の呼び出しから作った許可の根拠
* `e` — BigQuery に対する働きかけ。例: 検査クエリをスナップショット上で実行すること -/
theorem no_bigquery_unless_run_checks (g : Grant) (hop : g.invocation.operation ≠ .runChecks)
    (e : Effect) (he : e.cls = .bigQuery) : allowed g e = false := by
  cases e with
  | bigQueryCheck a q s c => simp [allowed, hop]
  | bigQueryWrite s => rfl
  | readFile _ _ | createFile _ _ | replaceFile _ _ | network _ | spawn _ _ => cases he

/-- **A program runs only in a sandbox** — the proof checker and the elaborator, also
when the elaborator only extracts the structure of statements for the catalog.

変数:
* `g` — 許可の根拠。例: `check` の呼び出しから作った許可の根拠
* `p` — 起動される外部プログラム。例: 証明検査プログラム
* `iso` — その起動の隔離のしかた。例: 隔離環境の中での起動 -/
theorem spawn_sandboxed (g : Grant) (p : Program) (iso : Isolation)
    (h : allowed g (.spawn p iso) = true) : iso = .sandbox := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- A program is run only by an operation that needs it. -/
theorem spawn_bound (g : Grant) (p : Program) (iso : Isolation)
    (h : allowed g (.spawn p iso) = true) : p ∈ programs g.invocation.operation := by
  simp only [allowed, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

/-- Reads stay in the directories the invocation names for what the operation reads.

変数:
* `g` — 許可の根拠。例: 要件リポジトリ `reqs` を指定した `verify` の呼び出しから作った許可の根拠
* `dir` — 読み取るファイルのあるディレクトリ。例: `reqs`
* `name` — 読み取るファイルの名前。例: `Sales.lean`
* `o` — その操作が読んでよい場所を指すオプションで、`dir` を指定しているもの。例: 要件リポジトリを指定するオプション -/
theorem read_confined (g : Grant) (dir name : String)
    (h : allowed g (.readFile dir name) = true) :
    ∃ o ∈ reads g.invocation.operation, g.invocation.get o = some dir := by
  simp only [allowed, readRoots, List.contains_iff_mem, List.mem_filterMap] at h
  exact h

/-- A permitted trace contains no external transmission and no change on BigQuery.

変数:
* `g` — 許可の根拠。例: `verify` の呼び出しから作った許可の根拠
* `trace` — 操作が実際に行った働きかけの列（すべて許可されたもの）。例: 要件ファイルの読み取り、証明検査プログラムの隔離起動、報告ファイルの作成
* `e` — その列に含まれる一つの働きかけ。例: 報告ファイル `report.json` の作成
* `s` — BigQuery 上で何かを変更する任意の文。例: `DROP TABLE sales_daily` -/
theorem permitted_safe (g : Grant) (trace : List Effect) (h : Permitted g trace) :
    ∀ e ∈ trace, e.cls ≠ .externalCommunication ∧ (∀ s, e ≠ .bigQueryWrite s) := by
  intro e he
  have := h e he
  cases e with
  | network d => cases this
  | bigQueryWrite s => cases this
  | readFile _ _ | createFile _ _ | replaceFile _ _ | bigQueryCheck _ _ _ _ | spawn _ _ =>
    exact ⟨by simp [Effect.cls], fun s hs => by cases hs⟩

end Flowtract.Effects
