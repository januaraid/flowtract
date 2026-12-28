import Flowtract.Cli
import Flowtract.Provision

/-!
# Flowtract.Effects — what an operation may do to the outside world

An operation of the command line acts on the outside world only through **effects**.
The permission (`allowed`) is stated **per operation**:

| operation | reads | writes | runs |
|---|---|---|---|
| `describe` | nothing | nothing | translator (it prints the definitions) |
| `instruct` | Lean project, specification, compiled artifacts | the generated Lean module and the work package, if an output directory is named; the build area | model generator, translator, analyzer, Lean build, proof checker, the question to `git` |
| `check` | Lean project, specification, compiled artifacts | nothing but the build area | model generator, translator, analyzer, Lean build, proof checker, the question to `git` |
| `verify` | Lean project, specification, compiled artifacts | the report, if an output directory is named; the saved result, if a directory for it is named; the build area | model generator, translator, analyzer, Lean build, proof checker, the question to `git` |
| `translate` | Lean project, compiled artifacts | the translation, if an output directory is named; the build area | model generator, translator, analyzer, Lean build, the question to `git` |
| `assess` | compiled artifacts, metadata files, the Lean project if one is named | nothing; the build area of a named project | translator, analyzer; with a named project also model generator, Lean build, the question to `git` |
| `docs` | project, specification, baseline, given saved results and, to compare them, compiled artifacts and the packages the project requires | the catalog; if saved results are given, a temporary file for the question to the build tool | model generator (reads the compiled modules of the project) and, if saved results are given, the proof checker's program, which reads them and is asked about no proof, and the questions to `git` and to the Lean build tool |
| `docs-site` | generated catalog data | the assembled catalog | nothing |
| `init` | nothing but whether its files are already in the output directory | the files of a new project, each only where no file is (`Flowtract.Setup.init_writes_nothing_over`), and the compiled modules of the formal package (`Flowtract.Setup.init_places_fresh`) | translator (it runs `Flowtract.Setup`) |
| `upgrade` | `lakefile.toml`, `lakefile.lean` (whether it is there) and `lean-toolchain` of the project | with `--apply yes` only, `lakefile.toml` and `lean-toolchain` of the project (`amend_only_upgrade_apply`), and the compiled modules of the formal package (`place_only_init_upgrade`) | translator (it runs `Flowtract.Setup`) |
| `setup` | whether a toolchain, elan and curl are there, and whether the toolchain starts (`askToolchain`); an archive that is handed over | Flowtract's own directory for the user, or, through elan, one toolchain of elan (`setup_effects`, `Provision.writes_confined`) | elan or curl, for one toolchain, and not with `--plan yes` |

Proved about the permission:

* **Non-destructive by default.** Without an explicitly named directory to write into —
  the output directory or, for `verify` only, the directory the result is saved into —
  nothing is written outside the build area `.flowtract` of a building operation (`no_write_without_out`,
  `save_only_verify`, `area_confined`). Outside the build area an existing file is replaced only with the
  explicit option `overwrite` or, for a generated file nobody changed, by generating it again
  (`no_overwrite_unless_explicit`). Nothing is written directly into a directory the
  invocation names for reading (`inputs_not_written`); the files of a run in a directory below
  are protected one by one (see "Input files"). So a generated or checked requirement never
  replaces the current one implicitly — taking it over is an act of the people who own it.
  Operations that only answer create and replace no file at all
  (`answer_operations_write_nothing`: `describe`, `check` and `read`).
  These statements are about the files of the user. The one place inside the project that
  `verify`, `check`, `instruct`, `translate` and `assess` write without an output directory is the
  build area of Flowtract (see "The build area" below), which has effects of its own.
* **The build area.** The operations that build the Lean project write the file of
  Flowtract's own in the build area of the project the invocation names
  (`Effect.writeArea`), clear the build directory of that area at the start of every
  run (`Effect.clearArea`) and put the copy of the sources that the run builds from into
  the new directory of the run (`Effect.fillArea`), and nothing else: no other operation
  has these effects, they reach no other project and the files are a fixed list
  (`area_confined`, `area_only_when_building`); the clearing is permitted only for the
  named project (`removal_confined`).
* **What is removed.** Three effects remove something (`Effect.removes`,
  `removal_only`): the clearing of the build area; three steps of `setup`, which remove what an earlier
  `setup` made (`Provision.foreign_kept`); and — for the catalog operations, only
  with the explicit option `overwrite` and only in the output directory — the files of the
  catalog an earlier run wrote there (`Effect.removeRecorded`). Which files those are is read
  from the record that run left in the directory (`recordedFiles`): the record is taken only
  as Flowtract wrote it (`recordedFiles_generated`), so a name a person adds to it removes
  nothing.
* **Input files.** A directory inside the Lean project can be named as the output directory
  (the generated goals module is meant to be written into the source directory). What
  protects the files there is a decision per file, not the comparison of directory names:
  a file that the run reads as a source of the project — for `verify`, `check`, `instruct`
  and `translate` every file the copy of the sources takes (see "The build area") — is
  replaced only if it is a generated file as Flowtract wrote it (`unchanged`); no option
  lifts this, also not `overwrite` (`writeEffect`, its argument `input`;
  `writeEffect_input`). So when a run has written its files, every input file that is not an
  unchanged generated file has the content it had (`outputs_keep_inputs`), and so has every file
  that is none of the outputs. The catalog operations (`docs`, `docs-site`) have no such
  exception: they remove and write no file they read at all, and no file that is there
  and is not in the record of the earlier catalog (`replaceCatalog`,
  `catalog_keeps_inputs`). Which file on the disk is an input is found by the shell
  (see "External trust boundary"). For `verify`, `instruct` and `translate` the shell asks
  this specification for every file (`writeEffect`); `replaceCatalog` is run by no program,
  because `docs-site` starts no Lean program: the shell takes the same decision in code of
  its own, and that the two agree is checked by tests, not proved.
* **Generated files.** Every file that `instruct`, `verify` and `translate` write is one
  that Flowtract generates: the Lean module of the goals, the work package, the instruction
  text, the report, the saved result, the translation.
  Each begins with a marker line that carries a hash of all the rest of the file
  (`generatedAs`, in the form of its kind of file: `markings`). A file that is, as it
  stands, a generated file for its own body (`unchanged`: the first line is a marker line
  for the rest) may be replaced by the next run without the option `overwrite`
  (`Effect.replaceGenerated`); any other existing file — one that never was a generated
  file, and a generated file a person changed afterwards — is replaced only with it
  (`writeEffect`, `writeEffect_allowed`). So what is replaced without the option is
  exactly a text that generation writes (`unchanged_generated`,
  `writeEffect_keeps_changes`), and what generation writes is accepted when the hash is
  written without a line end (`generated_unchanged`, `generated_unchanged_of_hash`): no change a person made to a generated file is lost, unless
  that person also wrote the hash of the changed text into the first line. A marker
  without the hash of the present rest of the file is never enough. The content of the
  file on disk is read by the shell.
* **No external communication and no access to data** (`no_network`): there is no effect
  that reaches a database or any other system. Flowtract calls no AI, connects to no
  execution engine, runs no query, and sends SQL, schemas, data and credentials nowhere.
  `setup` is the one operation whose purpose is to have something fetched: it starts `elan` or
  `curl`, which communicate; Flowtract itself has no code for it. This start is an effect of its own
  (`Effect.provision`), permitted to `setup` only (`provision_only_setup`).
* **What is read** is named (`read_confined`, `reading_confined`): the places the
  invocation names for reading, a file that is already at a place it names for writing, and
  — for an operation that builds the project — the directories of the packages the project
  requires by a local path, which its manifest names and the invocation does not, and the
  packages it requires at a fixed revision, which are looked at before the build tool is
  started (`Effect.lookAtPackages`; `docs` looks at both kinds, and only when saved results
  are given). They are the directories the manifest names (`Grant.packages`); that the shell reads
  the manifest as the build tool does is not part of the model.
* **Untrusted input does not widen the permission.** The permission is a function of the
  invocation and, only for the reading of packages, of the directories the manifest of the named
  project lists. No compiled artifact, SQL text, Lean source, proof artifact or other
  product appears in it. A file name derived from untrusted input is used only if it is a
  plain name (`write_confined`, `safeName_no_separator`).
* **No arbitrary command.** The programs Flowtract starts are a fixed, closed list
  (`Program`), each only by the operations that need it (`spawn_bound`), and, for `setup` only,
  elan, curl and the programs of the toolchain that was found (`start_bound`). `git` is among
  them with one question that only reads (`Program.repositoryQuery`).
* **Resource limits.** Every operation that runs a program accepts the time limit and the
  memory limit (`limits_cover_programs`, `limits_cover_starts`), and every invocation has finite, positive
  limits (`Cli.limits_positive`). A run stopped by a limit ends as interrupted, without a
  report (`Cli.exit_five_iff`). Whatever a run did before it was stopped is permitted if
  the whole run would have been (`permitted_prefix`): in particular nothing was written
  into a directory the operation reads, and no existing file was replaced without the
  explicit option.

**What the permission is about, and what it is not.** The permission describes what
Flowtract itself does: which files it reads and writes, that it communicates with nothing
outside, which programs it starts. It does not describe what a started program does.
Lean source — written by a person or generated by an AI — can run arbitrary code while it
is elaborated (macros, elaborators, initializers, compile-time evaluation), and Flowtract
does not claim to restrict the side effects of Lean code the user supplies. The
generation of the catalog (`docs`) is different in what it starts, not in what is
claimed: it starts the model generator, which loads the **compiled modules** of the
project (the project is built beforehand, by the user's own build) and builds the display
model from the declarations it finds there. It elaborates no source text and is not
written to run code of the project; but it reads files produced from Lean code the user
supplies, and no guarantee is claimed about what loading and evaluating them can do.
Flowtract requires no isolation mechanism of the
operating system in order to run; whoever processes code they do not trust prepares an
isolated environment for it (a container, a virtual machine, a restricted account). That
is the responsibility of the user or of their organization.

Isolation of the run-time environment and logical soundness of proofs are different
matters. Whether a proof is *valid* is decided by the kernel check and the audit of its
axioms (`Flowtract.Verification`); none of those checks depends on, or is weakened by,
how the environment is isolated.

**External trust boundary.** The specification states the permission and the decision per
file. Enforcing it —
that a path is really inside a directory, that two directory names really denote
different places and that the file at a place is one the run reads (symbolic links,
junctions, short names, letter case, nesting) — depends on the
operating system. This is not proved here: the shell resolves the output directory and
the file in it and compares which entries of the file system they and the directories
that are read really are (`output` in the shell). What it looks at is the state before the
files are put in place; immediately before a file is replaced it is read again and compared. A
directory on the way that is exchanged, or a file that is changed, between that look and the
writing is not seen. Neither is the enforcement of the resource
limits: there is no model of the operating system, of running time or of memory here, so
that a run is in fact stopped when a limit is exceeded, that the stop is safe, and that a
file being written at that moment is not left half-written, are obligations of the
implementation and stay outside the proofs. Two writes of `init` and `upgrade` are not effects
of this model and stay with the shell: when `init` stops because a file appeared while it
wrote, it removes the files it created in that run, and only those; and `upgrade` replaces a
file by writing `<name>.flowtract-upgrade` beside it and renaming it over the file (removed after
a failed write), and ends with 3 without writing anything when such a file is there already.
Both concern only files the run created itself.

**The build area (`verify`, `check`, `instruct`, `translate`, and `assess` with a project).** These operations build
the Lean project the invocation names with the Lean build tool (`Program.leanElaborator`:
`lake build`) — `translate` the modules that declare the schemas, the others the
specification and, where proofs are checked, the proofs. They do not build into the build
directory of the user (`.lake/build` inside the project), which they neither read, change
nor remove, and they do not build the sources where they lie: they build **a copy of the
sources taken when the run has the lock of the build area**, in a directory of Flowtract's own inside the
project, the build area `.flowtract` (`areaName`). What Flowtract itself does there is
modelled: it writes its own file of the area (`Effect.writeArea`: the lock file;
`areaFiles`); **at the start of every run** it clears the build directory of the area
(`Effect.clearArea`): it removes `.flowtract/build` with everything in it and makes it
again with two new, empty directories of the run in it — the directory of the run, under
a name no earlier run had, and the one the build tool is given as its artifact cache;
and it fills the directory of the run (`Effect.fillArea`, with the directories of the packages) with the copy the build tool
builds: the files of the project directory, the files of the directory of every package
that the manifest of the project (`lake-manifest.json`) names by a local path — directly
or through another such package; the formal package of Flowtract excepted, see below —,
each without its directories `.lake`, `.flowtract` and `.git` (inside these directories no link is followed: a
link that leads to a file or a directory ends the run as unusable input, a link that
leads nowhere is left out; a link at or above the directory of the project or of such a
package is followed, and the way through it must be the same before and after the
readings); the `lakefile.toml` of the project and of each of these packages with the
output directories of the package taken out (lake's defaults inside the copy apply), and
the manifest in which the copied packages are named at their copies. The copy is made
while nothing of it changes: the sources are read again after they were copied, and the
copy is made anew if a file differs (the shell gives up after a few attempts: unusable
input). The compiled artifacts the invocation names are read in the same passes (they
are inputs the invocation names: `readFile`). So what a run builds and judges is one
consistent content of the sources and of the artifacts, the content they had at one
moment after the run took the lock, as far as the shell can see a change (what it cannot
see is stated in `TrustBoundary` and in the reports); a source that is edited afterwards changes nothing
of that run. Nothing an earlier run compiled of the project's own modules or of the
modules of a package named by a local path is used again: every run compiles them from
the copy, whatever a source reads while it is elaborated (a file inside the directory of
its package: it is in the copy); a run that was interrupted leaves a directory the next
run removes; and a compiler that an interrupted run left running writes into a directory
no later run reads. Not copied and not built again, but used where the build tool finds
them: the packages the manifest names at a fixed revision of a repository (their
directory under the packages directory of the project) and the formal package of
Flowtract itself (the package named `flowtract-formal`; a part of the tool, whose
semantics the verifier compares with its own) — a stated trust boundary of the reports
(`Verify.trustStatements`). The lock is held from before the clearing until the run
ends. This happens also for `check` and `translate` and without an output directory.
`Effect.fillArea` reads directories the invocation does not name: those of the packages
the manifest of the project names by a local path (the build tool reads the same
directories when it builds the project). The effect carries them, and `reading_confined`
says that beside the named places and the directories the manifest names (`Grant.packages`) nothing
else is read; no theorem bounds which directories a manifest can name.
Proved: these effects are permitted only to the operations that build, only for the
project the invocation names and only for the listed file (`area_confined`,
`area_only_when_building`); the clearing is permitted only for the named project
(`removal_confined`), and the only other removals are that of a recorded earlier catalog and
those of `setup` (`removal_only`). **Not covered,
and no theorem of this module says anything about it**: what the build tool writes — the
compiled files in `.flowtract/build`, and whatever it builds for the packages at a fixed
revision and for the formal package, in their own directories — is the effect
of a started program, not an effect of the type `Effect`; that the copy of the sources is
complete and is the content of one moment (the reading of the directories, the second
reading and their comparison are program code of the shell); that the directory the shell removes is really the
directory `.flowtract/build` inside the named project (links, junctions) depends on the
operating system and is an obligation of the implementation; how a file is put in place
(`createFile`, `replaceFile` and `replaceGenerated` stand for writing the whole content
under a temporary name in the same output directory and moving it to its name; the
temporary name is not an effect of its own); the making of the output directory (when
the directory the invocation names as its output does not exist, the shell makes it, with
the directories above it that do not exist: `translate`, `verify` and `instruct`
immediately before the first file is put in place and after the write was judged
permitted, so that a run of these that writes no file makes none; `docs` and `docs-site`
when the output is prepared, before the catalog is generated, so that a run of these that
fails afterwards can leave an empty output directory, and `docs` makes the directories inside
the output directory that its files lie in. `Effect` has no constructor for the making
of a directory and no theorem of this module says anything about it: it is made only on
the path to the output directory the invocation names and inside that directory); and what
`inputs_not_written`, `no_write_without_out` and `answer_operations_write_nothing` say is
about the creation and replacement of files of the user as `createFile`, `replaceFile` and
`replaceGenerated` model them — the project directory gains the directory `.flowtract`.
-/

namespace Flowtract.Effects

open Flowtract Flowtract.Cli

/-- The external programs an operation can run. A closed list.

意味: Flowtract の操作が起動できる外部プログラムの種類。Lean の解釈プログラム、証明検査
プログラム、カタログの表示モデルの生成プログラム、コンパイル済み成果物の読み取りプログラム、SQL の変換プログラム、
GoogleSQL の解析器と、答えを聞くためだけに起動する二つ（`git` への問い、ビルドツールへの問い）だけで、これ以外は起動できない。

例: `check` 操作が、提出された証明を確かめるために起動する証明検査プログラム。 -/
inductive Program where
  /-- Elaborates Lean source into proof objects: the Lean build tool run on the Lean
  project of the user (`lake build` of the modules with the specification, the proofs and
  the generated module). Executes code contained in the source. It writes the compiled
  files of the project, and of the packages it requires by a local path, into the build
  directory of the build area of Flowtract (`.flowtract/build` inside the project, from
  the copy of the sources there; the build directory `.lake/build` of the user is not
  used), and builds the packages at a fixed revision, when they are out of date, in their own
  directories. What it writes is not an effect of the type `Effect` (module text, "The
  build area").

  意味: Lean のソースを解釈して証明の対象にするプログラム。ソースに含まれるコードを実行する。
  プロジェクトのコンパイルした結果は、Flowtract のビルド領域のビルド用ディレクトリ（プロジェクトの中の
  `.flowtract/build`）に書く。利用者のビルド用ディレクトリ（`.lake/build`）は使わない。プロジェクトが
  要求するパッケージは、古くなっているときに、それぞれのディレクトリでビルドする。このプログラムが書くものは、
  `Effect` が表す働きかけには含まれない。 -/
  | leanElaborator
  /-- Builds the display model of the catalog. It loads the compiled modules of the
  project (built beforehand) and reads the declarations in them; it elaborates no source
  text.

  意味: カタログの表示モデルを作るプログラム。プロジェクトのコンパイル済みのモジュール（事前に
  ビルドされたもの）を読み込み、そこにある宣言から表示モデルを作る。ソースの解釈はしない。 -/
  | modelGenerator
  /-- Replays proof objects in a kernel and audits their axioms: the verifier of this
  specification, which loads the compiled modules of the project, reads the requirement
  systems and the evidence as literals, compares the type of every named theorem with the
  goal of the run and reports the facts `Flowtract.Verify.Run` decides from. -/
  | proofChecker
  /-- Runs the reading rules of this specification (`Flowtract.Adapter.Read`) on the
  content of the compiled artifacts that it is handed. It opens no file, elaborates no
  source and loads no code of the user.

  意味: コンパイル済み成果物の読み取りの規則（この仕様の定義そのもの）を、渡された成果物の内容に
  対して実行するプログラム。自分ではファイルを開かず、ソースを解釈せず、利用者のコードを読み
  込まない。 -/
  | artifactReader
  /-- Runs the translation step of this specification (`Flowtract.Translate.step`) on the
  document it is handed: the content of the compiled artifacts, the declared schemas and
  the answers of the analyzer. It opens no file, elaborates no source and loads no code of
  the user.

  意味: 変換の 1 段（この仕様の定義 `Flowtract.Translate.step` そのもの）を、渡された文書（成果物の
  内容、スキーマの宣言、解析器の答え）に対して実行するプログラム。自分ではファイルを開かず、
  ソースを解釈せず、利用者のコードを読み込まない。 -/
  | translator
  /-- The pinned GoogleSQL analyzer: a WebAssembly module built from the official GoogleSQL
  source, run inside the shell's WebAssembly runtime with no import (no file, no clock, no
  network). It is handed a request and answers bytes.

  意味: 固定した GoogleSQL の解析器。公式の GoogleSQL のソースからビルドした WebAssembly の
  モジュールで、シェルの WebAssembly ランタイムの中で、インポートなし（ファイル、時計、通信なし）で
  実行する。要求を受け取り、バイト列を答える。 -/
  | analyzer
  /-- `git`, asked one question that only reads (`git rev-parse --show-toplevel
  --absolute-git-dir HEAD`): which repository it works on in the directory of a package the
  manifest names at a fixed revision, and at which commit that is. The answer has to be the package itself and no
  repository above it, before the build tool is started. Flowtract starts `git` with no
  other command; it fetches, checks out and changes nothing with it.

  意味: `git` への、読むだけの問い。リビジョンを固定したパッケージのディレクトリで、`git` がどのリポジトリを
  操作するかと、そのコミットを聞く。ビルドツールを起動する前に、それが上のディレクトリのリポジトリ（利用者のものなど）でなく、
  パッケージ自身であることを確かめるために使う。取得、チェックアウト、変更の命令では起動しない。 -/
  | repositoryQuery
  /-- The Lean build tool of the installed toolchain, asked whether the compiled modules of
  the project are up to date with its sources (`lake build --no-build`). It builds
  nothing; it can leave a file that says so beside the build record of a module. To answer, it
  loads the configuration of the project and of its packages, as for every build. It is told
  where the packages at a fixed revision are (`Effect.handOver`), so that it starts no `git`
  to fetch or check one out.

  意味: コンパイル済みのモジュールが今のソースのものかどうかの、Lean のビルドツールへの問い
  （`lake build --no-build`）。何もビルドしない。答えるために、プロジェクトとパッケージの設定（lakefile）を
  読み込む。リビジョンを固定したパッケージの場所を渡すので（`Effect.handOver`）、取得やチェックアウトのための
  `git` は動かさない。 -/
  | buildStateQuery
  deriving DecidableEq, Repr

/-- 意味: 操作が外の世界に対して行う一つひとつの働きかけ（ファイルの読み書き、通信、
プログラムの起動）。操作が外部に及ぼすことは、すべてこの形で表す。

例: 出力ディレクトリ `out` に `report.json` というファイルを新しく作ること。 -/
inductive Effect where
  /-- Read a file `name` in directory `dir`.

  意味: ディレクトリ `dir` にあるファイル `name` を読むこと。

  例: 仕様のディレクトリ `reqs` にある `Sales.lean` を読む。 -/
  | readFile (dir name : String)
  /-- Create a file `name` that does not exist yet in directory `dir`.

  意味: ディレクトリ `dir` に、まだ存在しないファイル `name` を新しく作ること。

  例: 出力ディレクトリ `out` に `report.json` を作る。 -/
  | createFile (dir name : String)
  /-- Replace an existing file `name` in directory `dir`.

  意味: ディレクトリ `dir` に既にあるファイル `name` を置き換えること。

  例: 出力ディレクトリ `out` に既にある `report.json` を新しい内容で置き換える。 -/
  | replaceFile (dir name : String)
  /-- Replace an existing file `name` in directory `dir` that is a generated file nobody
  changed (`unchanged`): a file an earlier run of Flowtract wrote, as that run wrote it.

  意味: ディレクトリ `dir` に既にあるファイル `name` のうち、生成されたまま変更されていないもの
  （`unchanged`。以前の実行が書いた、そのままのファイル）を置き換えること。 -/
  | replaceGenerated (dir name : String)
  /-- Read the file `name` that is already at a place the run may write to, in directory
  `dir`: the decision how the output is written needs what is there (`writeEffect`,
  `recordedFiles`).

  意味: 出力する場所 `dir` に既にあるファイル `name` を読むこと。書いてよいかどうかを決めるために読む。 -/
  | readOutput (dir name : String)
  /-- Remove the file `name` in directory `dir` that belongs to a catalog an earlier run
  wrote there, according to the record that run left (`recordedFiles`).

  意味: ディレクトリ `dir` に以前の実行が書いたカタログのファイル `name` を削除すること。どのファイルが
  それかは、その実行が残した記録による（`recordedFiles`）。 -/
  | removeRecorded (dir name : String)
  /-- Create or replace the file `name` of Flowtract's own in the build area of the Lean
  project in directory `project` (`areaName`, `areaFiles`).

  意味: ディレクトリ `project` の Lean プロジェクトのビルド領域（`.flowtract`）に、Flowtract 自身の
  ファイル `name`（ロックのファイル）を作る、または置き換えること。

  例: プロジェクト `flowtract` のビルド領域に `lock` を書く。 -/
  | writeArea (project name : String)
  /-- Fill the directory of the run in the build area of the Lean project in directory
  `project` with the copy of the sources that the run builds: the files of the project
  directory and of the directories of the packages its manifest names by a local path
  (without their directories `.lake`, `.flowtract` and `.git`; no link is followed: a
  link that leads to a file or a directory ends the run before anything is built, so
  nothing from a place a link leads to is copied), the
  lakefiles with the output directories taken out, and the manifest that
  names the copies. Done once per run, after `clearArea`, into the new directory of the
  run. It creates files inside `.flowtract/build` only; when the sources change while
  they are copied, it removes the unfinished copy it made itself, inside that directory
  of the run, and makes it again; it removes nothing else.

  意味: ディレクトリ `project` の Lean プロジェクトのビルド領域にある、この実行のディレクトリに、
  この実行がビルドするソースの写しを置くこと。写すのは、プロジェクトのディレクトリのファイルと、
  プロジェクトのマニフェストがローカルパスで挙げるパッケージのディレクトリのファイル（それぞれの
  `.lake`、`.flowtract`、`.git` を除く。リンクはたどらない。ファイルやディレクトリを指すリンクが
  あれば、何もビルドせずに実行を終えるので、リンクの指す先の内容を写すことはない）、出力先の指定を取り除いた lakefile、
  写しの場所を指すマニフェストである。実行ごとに 1 回、`clearArea` の後に行う。書くのは
  `.flowtract/build` の中だけである。写している間にソースが変わったときは、自分が作った
  途中の写し（この実行のディレクトリの中）を削除して作り直す。ほかには何も削除しない。

  `packages` は、写すローカルパスのパッケージのディレクトリの一覧である。

  例: 検証の初めに、要件と証明のソースを、この実行のディレクトリに写す。 -/
  | fillArea (project : String) (packages : List String)
  /-- Look at the packages of the project in directory `project`, `packages` their directories.
  Of one at a fixed revision: whether it is there, whether its `.git` has what `git`
  requires, and, where no `git` can be started, the commit it is at. Of one named by a local
  path (only for `docs`): its source files, as they are compared with the list a saved result
  recorded. Files are read; nothing is written.

  意味: ディレクトリ `project` のプロジェクトのパッケージを調べること。`packages` は、そのディレクトリの一覧である。
  リビジョンを固定したものは、在ること、`.git` に要るものがそろっていること（`git` を起動できないときは、どのコミットに
  在るかも）を確かめる。ローカルパスのものは、`docs` が保存された結果と比べるために、ソースのファイルを読む。何も書かない。

  例: 検証の初めに、Mathlib が、マニフェストの指すリビジョンに在ることを確かめる。 -/
  | lookAtPackages (project : String) (packages : List String)
  /-- Hand the program `program` a list it reads from a file: write it into a new file in the
  directory of the system for temporary files, and remove this file when the program has
  ended (it stays there when Flowtract itself is killed or interrupted before). Nothing that is already there is written to. Used for the Lean build tool
  (`Program.buildStateQuery`), which takes the places of the packages from a file only.

  意味: プログラム `program` に、ファイルで渡す一覧を、システムの一時ファイルのディレクトリの新しいファイルに書き、
  プログラムが終わったら、そのファイルを消すこと（その前に Flowtract 自身が強制終了・中断されれば、残る）。既にあるものには書かない。

  例: `docs` が、パッケージの場所の一覧を、ビルドツールへの問いに添える。 -/
  | handOver (program : Program)
  /-- Clear the build directory of the build area of the Lean project in directory
  `project` (`.flowtract/build` inside it): remove it with everything in it and make it
  again with the new, empty directories of the run in it (the directory the build tool
  builds into, and the directory it is given as its artifact cache). Done at the start of
  every run.

  意味: ディレクトリ `project` の Lean プロジェクトのビルド領域にあるビルド用ディレクトリ
  （`.flowtract/build`）を、中身ごと削除し、その中に、この実行のための新しい空のディレクトリ
  （ビルドツールのビルド先と、ビルドツールに渡すキャッシュ用のディレクトリ）を作り直すこと。
  実行のたびに、初めに行う。利用者のビルド用ディレクトリ（`.lake/build`）ではない。

  例: 前回の実行が残したビルド用ディレクトリを削除し、今回の実行の空のディレクトリを作る。 -/
  | clearArea (project : String)
  /-- Communicate with anything outside the machine: a database, an execution engine, an
  AI service, any network address.

  意味: 手元の計算機の外の相手（データベース、実行エンジン、AI サービス、その他のネットワーク上の
  相手）と通信すること。`destination` は通信の相手先。

  例: 外部の AI サービスにリクエストを送る。 -/
  | network (destination : String)
  /-- 意味: 外部プログラム `program` を起動すること。起動したプログラムが何をするかは、この
  働きかけには含まれない。

  例: 証明検査プログラムを起動する。 -/
  | spawn (program : Program)
  /-- Replace the file `name` of the Lean project in directory `project` with its upgraded
  content (`Flowtract.Setup.upgrade`): only `lakefile.toml` and `lean-toolchain`
  (`upgradeFiles`), only by `upgrade`, only with `--apply yes`.

  意味: ディレクトリ `project` の Lean プロジェクトのファイル `name` を、更新した内容で置き換えること。
  `lakefile.toml` と `lean-toolchain` だけで、`upgrade` が `--apply yes` のときだけ許される。 -/
  | amendProject (project name : String)
  /-- Place the compiled modules of the formal package that the release carries in the packages directory of the Lean
  project in directory `project` (`Flowtract.Setup.placement`): only `init` for the project it makes, and `upgrade` with
  `--apply yes`. The files that lie beside the programs of the release are read; what is compiled there already for an
  earlier release is moved to another name in the same directory, and nothing is replaced or removed.

  意味: リリースに入っている、形式パッケージのコンパイル済みのモジュールを、ディレクトリ `project` の Lean プロジェクトのパッケージの
  ディレクトリに置くこと。`init` が作るプロジェクトと、`--apply yes` を付けた `upgrade` だけに許される。以前のリリースのために
  コンパイルされたものが既にあれば、同じディレクトリの別の名前に移す。置き換えも削除もしない。 -/
  | placePackage (project : String)
  /-- Carry out the step `step` of the plan of `setup` (`Flowtract.Provision.plan`): start elan or curl
  for the toolchain of this release, or write in the places `Provision.Step.writes` names.

  意味: `setup` の手順 `step` を行うこと。このリリースのツールチェーンのために elan か curl を起動するか、
  手順ごとに決まっている場所（`Provision.Step.writes`）に書く。 -/
  | provision (step : Provision.Step)
  /-- Ask the toolchain that was found whether it starts: its own `lean` and `lake`, each started with
  `--version`. They are the programs in the directory of the toolchain, not the launcher of elan, so nothing is
  fetched.

  意味: 見つけたツールチェーンの `lean` と `lake` を `--version` で起動して、動くかどうかを確かめること。elan の起動プログラムでは
  なく、ツールチェーンのディレクトリにあるものを動かすので、何も取得しない。 -/
  | askToolchain
  deriving DecidableEq

/-- 意味: 働きかけの大分類。手元のファイルの読み取り、手元のファイルへの書き込み、外部との
通信、プログラムの実行の四つ。 -/
inductive EffectClass where
  | localRead
  /-- 意味: 手元のファイルへの書き込み（ファイルを作る、または置き換える）という分類。 -/
  | localWrite
  /-- 意味: 出力先にある、以前のカタログのファイルの削除という分類。 -/
  | outputRemoval
  /-- 意味: 手元の計算機の外の相手との通信という分類。 -/
  | externalCommunication
  | execution
  /-- 意味: Flowtract のビルド領域（プロジェクトの中の `.flowtract`）への働きかけという分類。 -/
  | buildArea
  /-- 意味: 起動するプログラムに渡す、一時ファイルの書き込みと削除という分類。 -/
  | handOver
  /-- 意味: `upgrade` が、指定されたプロジェクトの `lakefile.toml` と `lean-toolchain` を書き換えるという分類。 -/
  | projectAmend
  /-- 意味: `init` と `upgrade` が、形式パッケージのコンパイル済みのモジュールをプロジェクトに置くという分類。 -/
  | packagePlace
  /-- 意味: `setup` が、ツールチェーンを用意するという分類。 -/
  | provisioning
  deriving DecidableEq, Repr

/-- 意味: 一つの働きかけが、どの大分類に属するかを答える。ファイルを作ることと置き換える
ことは、どちらも「手元のファイルへの書き込み」に属する。

例: `out` に `report.json` を作る働きかけの分類は「手元のファイルへの書き込み」。 -/
def Effect.cls : Effect → EffectClass
  | .readFile .. => .localRead
  | .readOutput .. => .localRead
  | .removeRecorded .. => .outputRemoval
  | .createFile .. => .localWrite
  | .replaceFile .. => .localWrite
  | .replaceGenerated .. => .localWrite
  | .writeArea .. => .buildArea
  | .clearArea _ => .buildArea
  | .fillArea .. => .buildArea
  | .lookAtPackages .. => .localRead
  | .handOver _ => .handOver
  | .network _ => .externalCommunication
  | .spawn .. => .execution
  | .amendProject .. => .projectAmend
  | .placePackage _ => .packagePlace
  | .provision _ => .provisioning
  | .askToolchain => .execution

/-- A plain file name: letters, digits, `-`, `_`, `.`; not empty, not `.` or `..`.

意味: ファイル名が「素直な名前」かどうかの判定。英数字と `-`、`_`、`.` だけからなり、空で
なく、`.` でも `..` でもないとき真になる。

例: `report.json` は真、`../secret` や `a/b` は偽。 -/
def safeName (n : String) : Bool :=
  n != "" && n != "." && n != ".." &&
    n.toList.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- 題名: 単純な名前と判定されたファイル名には、パスの区切り（/、\）もドライブの区切り（:）も無い

A plain name contains no path separator and no drive or stream separator.

変数:
* `n` — 素直な名前と判定されたファイル名。例: `report.json` -/
theorem safeName_no_separator (n : String) (h : safeName n = true) :
    '/' ∉ n.toList ∧ '\\' ∉ n.toList ∧ ':' ∉ n.toList := by
  simp only [safeName, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    exact absurd (h.2 _ hm) (by decide)

/-- A path below a directory, written with `/`, whose parts are all plain names.

意味: ディレクトリの下の相対パス（区切りは `/`）で、どの部分も素直な名前であること。

例: `decl/3.json` は真、`../secret` や `/etc/hosts` は偽。 -/
def safePath (n : String) : Bool := (n.splitOn "/").all safeName

/-- 題名: 部分がすべて単純な名前の相対パスには、親のディレクトリ（..）も、ほかの区切り（\、:）も無い

**A safe relative path stays below its directory**: no part of it is `..`, `.` or empty
(so it is not absolute), and none has another separator.

変数:
* `n` — 相対パス。例: `decl/3.json`
* `c` — その部分。例: `decl` -/
theorem safePath_stays (n : String) (h : safePath n = true) (c : String)
    (hc : c ∈ n.splitOn "/") :
    c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." ∧ '\\' ∉ c.toList ∧ ':' ∉ c.toList := by
  have hs := List.all_eq_true.1 h c hc
  obtain ⟨_, h1, h2⟩ := safeName_no_separator c hs
  simp only [safeName, Bool.and_eq_true, bne_iff_ne] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, h1, h2⟩

/-! ## What each operation may do -/

/-- The options whose directories (or files) an operation may read.

意味: 操作ごとに、読んでよい場所を指すオプションの一覧。操作は、ここに挙がるオプションで
指定されたディレクトリ（またはファイル）だけを読める。

例: `verify` 操作が読めるのは、プロジェクトと仕様のディレクトリのオプションで指定された場所。
`describe` 操作は何も読まない。 -/
def reads : Operation → List Opt
  | .describe => []
  | .instruct =>
    [.project, .requirements, .compiled, .compiledIncremental, .compiledFullRefresh]
  | .check => [.project, .requirements, .compiled, .compiledIncremental, .compiledFullRefresh]
  | .verify => [.project, .requirements, .compiled, .compiledIncremental, .compiledFullRefresh]
  | .read => [.compiled, .compiledIncremental, .compiledFullRefresh]
  | .translate => [.project, .compiled, .compiledIncremental, .compiledFullRefresh]
  | .assess => [.project, .metadata, .compiled, .compiledIncremental, .compiledFullRefresh]
  | .docs =>
    [.project, .requirements, .baseline, .results, .compiled, .compiledIncremental,
      .compiledFullRefresh]
  | .docsSite => [.catalogs]
  | .init => []
  | .upgrade => [.project]
  | .setup => [.archive]

/-- The operations that write files (into the output directory). `upgrade` writes into no
output directory: what it may change is the effect of its own `Effect.amendProject`. -/
def writes : Operation → Bool
  | .verify | .instruct | .translate | .docs | .docsSite | .init => true
  | .describe | .check | .read | .assess | .upgrade | .setup => false

/-- The operations that write files Flowtract generates anew at every run (the Lean
module with the model and the goals, the work package, the instruction text, the report, the
saved result, the translation), and may
therefore replace a generated file that nobody changed (`unchanged`).

意味: 実行のたびに生成し直すファイル（モデルと証明目標の Lean モジュール、作業パッケージ、作業の指示、検証の報告、保存結果、変換の結果）を書く操作。これらの
操作は、生成されたまま変更されていない既存のファイルを置き換えてよい。 -/
def regenerates : Operation → Bool
  | .verify | .instruct | .translate => true
  | _ => false

/-- The operations that write a catalog: many files, some in directories below the output
directory (`docs`), which replace an earlier catalog as a whole.

意味: カタログを書く操作。出力先の下のディレクトリにもファイルを書き（`docs`）、以前のカタログは
まるごと置き換える。 -/
def writesCatalog : Operation → Bool
  | .docs | .docsSite => true
  | _ => false

/-- Whether an operation may write a file of this name into its output directory: a plain
name; for `docs` also a path whose parts are plain names.

意味: 操作が、出力先に、この名前のファイルを書いてよいか。素直な名前のとき。`docs` では、部分がすべて
素直な名前の相対パスのときも。 -/
def nameOk (op : Operation) (name : String) : Bool :=
  safeName name || ((op == .docs || op == .init) && safePath name)

/-- The programs an operation may run. `describe`, `init` and `upgrade` start the translator, because
what they print and write are definitions of this specification, which that program runs. `setup` starts
programs that are none of these: `Effect.provision`, `Effect.askToolchain`. -/
def programs : Operation → List Program
  | .check | .verify | .instruct =>
    [.modelGenerator, .translator, .analyzer, .leanElaborator, .proofChecker, .repositoryQuery]
  | .docs => [.modelGenerator, .proofChecker, .repositoryQuery, .buildStateQuery]
  | .read => [.artifactReader]
  | .translate | .assess => [.modelGenerator, .translator, .analyzer, .leanElaborator, .repositoryQuery]
  | .describe | .init | .upgrade => [.translator]
  | .docsSite | .setup => []

/-- The operations that build the Lean project of the user, and therefore use the build
area: those that may run the Lean build tool.

意味: 利用者の Lean プロジェクトをビルドする操作（Lean のビルドツールを起動できる操作）。これらの
操作だけが、ビルド領域を使う。 -/
def builds (op : Operation) : Bool := (programs op).contains .leanElaborator

/-- The programs that are started only to answer a question.

意味: 答えを聞くためだけに起動するプログラム（`git` への問いと、ビルドツールへの問い）。 -/
def Program.isQuestion : Program → Bool
  | .repositoryQuery | .buildStateQuery => true
  | _ => false

/-- Whether an invocation may start a program: one of its operation; for `docs` the two
questions only when saved results are given, with which the project is compared; for `assess`
without a Lean project only the translator and the analyzer.

意味: 呼び出し `inv` で、プログラム `p` を起動してよいか。その操作のプログラムであること。`docs` では、二つの問いは、
保存された検証結果が指定されたときだけ。`assess` では、Lean のプロジェクトが指定されなければ、変換のプログラムと解析器だけ。 -/
def mayStart (inv : Invocation) (p : Program) : Bool :=
  (programs inv.operation).contains p &&
    (inv.operation != .docs || !p.isQuestion || (inv.get .results).isSome) &&
    (inv.operation != .assess || p == .translator || p == .analyzer || (inv.get .project).isSome)

/-- Whether an invocation looks at the packages of the project: where it may ask `git` about
them.

意味: 呼び出しが、プロジェクトのパッケージを調べるか（`git` に問える呼び出し）。 -/
def looksAtPackages (inv : Invocation) : Bool := mayStart inv .repositoryQuery

/-- The option that names the Lean project of an operation: `docs` takes it from
`requirements`.

意味: 操作が、Lean のプロジェクトを受け取るオプション。`docs` では、仕様のディレクトリのオプション。 -/
def projectOption : Operation → Opt
  | .docs => .requirements
  | _ => .project

/-- The name of the build area of Flowtract inside a Lean project.

意味: Lean プロジェクトの中の、Flowtract のビルド領域のディレクトリ名。 -/
def areaName : String := ".flowtract"

/-- The files of Flowtract's own in the build area: the lock file. (The directory `build`
beside it is cleared by `Effect.clearArea`, filled by `Effect.fillArea` and written by
the build tool.)

意味: ビルド領域にある Flowtract 自身のファイル。ロックのファイルだけである。
（並びにある `build` ディレクトリは、実行の初めに作り直し、ソースの写しを置き、ビルドツールが書く。） -/
def areaFiles : List String := ["lock"]

/-- The files of a Lean project that `upgrade` may change.

意味: `upgrade` が書き換えてよい、プロジェクトのファイル。 -/
def upgradeFiles : List String := ["lakefile.toml", "lean-toolchain"]

/-- The directories an invocation reads. -/
def readRoots (inv : Invocation) : List String :=
  (reads inv.operation).filterMap inv.get

/-- What an invocation grants: it is determined by the invocation and, for the reading of packages only,
by the directories the manifest of the named project lists.

意味: 一回のコマンド実行に与えられる許可の根拠。コマンドの呼び出し内容と、（パッケージを読むことについてだけ）指定された
プロジェクトのマニフェストが挙げるディレクトリからなる。

例: 出力ディレクトリ `out` を指定した `verify` の呼び出し。 -/
structure Grant where
  /-- 意味: 許可のもとになるコマンドの呼び出し（操作と、指定されたオプション）。 -/
  invocation : Invocation
  /-- 意味: 指定されたプロジェクトのマニフェスト（lake-manifest.json）が挙げるパッケージのディレクトリ。 -/
  packages : List String := []

/-- The directories an invocation names for writing: the output directory and, for
`verify`, the directory the result is saved into. No other option names a place to write.

意味: 呼び出しが、書き込み先として指定したディレクトリ。出力ディレクトリ（`out`）と、検証結果の保存先
（`save-result`。`verify` だけのオプション）。 -/
def outRoots (inv : Invocation) : List String := [Opt.out, .saveResult].filterMap inv.get

/-- A file may be written here: the operation writes, this is a directory the invocation
names for writing, it is none of the directories the operation reads, and the name is
one the operation may write (`nameOk`: plain; for `docs` also a path of plain names). -/
def writable (g : Grant) (dir name : String) : Bool :=
  writes g.invocation.operation && (outRoots g.invocation).contains dir &&
    !(readRoots g.invocation).contains dir && nameOk g.invocation.operation name

/-- **The permission.**

意味: 許可の根拠 `g` のもとで、ある働きかけが許されるかどうかの判定。読み取りは操作が読める
場所だけ、（ビルド領域の外の）手元のファイルへの書き込みは指定された出力ディレクトリへ素直な名前でだけ、その置き換えは明示の
オプションがあるとき、または生成ファイルを生成し直す操作のときだけ（変更されていないかどうかは、ここではなく出力ファイルの書き方の決定 `writeEffect` が判定する）、プログラムの起動はその操作が使うプログラムだけ許され、外部との
通信は常に許されない。ビルド領域への働きかけ（自身のファイルを書くこと、ビルド用ディレクトリを
作り直すこと、この実行のディレクトリにソースの写しを置くこと）は、プロジェクトをビルドする操作が、呼び出しが指定したプロジェクトに対して行うときだけ
許される。これは Flowtract 自身が行う働きかけについての許可であり、起動した
プログラム（利用者が与えた Lean のコードを解釈するもの）が行うことまでは定めない。

例: 出力ディレクトリを指定しない `verify` では、ファイルを作る働きかけは許されない。 -/
def allowed (g : Grant) : Effect → Bool
  | .readFile dir _ => (readRoots g.invocation).contains dir
  | .readOutput dir name => writable g dir name
  | .removeRecorded dir name =>
    writable g dir name && writesCatalog g.invocation.operation &&
      g.invocation.get .overwrite == some "yes"
  | .createFile dir name => writable g dir name
  | .replaceFile dir name => writable g dir name && g.invocation.get .overwrite == some "yes"
  | .replaceGenerated dir name => writable g dir name && regenerates g.invocation.operation
  | .writeArea project name =>
    builds g.invocation.operation && g.invocation.get .project == some project &&
      areaFiles.contains name
  | .clearArea project =>
    builds g.invocation.operation && g.invocation.get .project == some project
  | .fillArea project packages =>
    builds g.invocation.operation && g.invocation.get .project == some project &&
      packages.all g.packages.contains
  | .lookAtPackages project packages =>
    looksAtPackages g.invocation &&
      g.invocation.get (projectOption g.invocation.operation) == some project &&
      packages.all g.packages.contains
  | .handOver p => mayStart g.invocation p && p == .buildStateQuery
  | .network _ => false
  | .spawn p => mayStart g.invocation p
  | .amendProject project name =>
    g.invocation.operation == .upgrade && g.invocation.get .apply == some "yes" &&
      g.invocation.get .project == some project && upgradeFiles.contains name
  | .placePackage project =>
    (g.invocation.operation == .init && g.invocation.get .out == some project) ||
      (g.invocation.operation == .upgrade && g.invocation.get .apply == some "yes" &&
        g.invocation.get .project == some project)
  | .provision _ => g.invocation.operation == .setup && g.invocation.get .plan == none
  | .askToolchain => g.invocation.operation == .setup

/-- Everything an operation did is permitted. The obligation of the implementation.

意味: 操作が実際に行った働きかけの列が、すべて許可されたものであること。製品の実装が
守るべき義務にあたる。

例: `verify` の実行で行われた、要件ファイルの読み取り、証明検査プログラムの起動、
報告ファイルの作成が、どれも許可の範囲内である。 -/
def Permitted (g : Grant) (trace : List Effect) : Prop := ∀ e ∈ trace, allowed g e = true

/-- 題名: プロジェクトのファイルを書き換えてよいのは、--apply yes を付けた upgrade が、指定されたプロジェクトの lakefile.toml か lean-toolchain を書き換えるときだけである

**Only `upgrade --apply yes` changes a file of the project, and only `lakefile.toml` and
`lean-toolchain` of the project it names.** Without the option the operation changes nothing
(its output is a report); no other operation has this effect.

変数:
* `g` — 許可の根拠
* `project` — 書き換えるプロジェクトのディレクトリ。例: `flowtract`
* `name` — 書き換えるファイル。例: `lakefile.toml` -/
theorem amend_only_upgrade_apply (g : Grant) (project name : String)
    (h : allowed g (.amendProject project name) = true) :
    g.invocation.operation = .upgrade ∧ g.invocation.get .apply = some "yes" ∧
      g.invocation.get .project = some project ∧ name ∈ upgradeFiles := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- 題名: 形式パッケージのコンパイル済みのモジュールを置いてよいのは、init が作るプロジェクトと、--apply yes を付けた upgrade のプロジェクトだけである

**Only `init`, in the project it makes, and `upgrade --apply yes`, in the project it names, place compiled modules.**

変数:
* `g` — 許可の根拠
* `project` — モジュールを置くプロジェクトのディレクトリ。例: `flowtract` -/
theorem place_only_init_upgrade (g : Grant) (project : String)
    (h : allowed g (.placePackage project) = true) :
    (g.invocation.operation = .init ∧ g.invocation.get .out = some project) ∨
      (g.invocation.operation = .upgrade ∧ g.invocation.get .apply = some "yes" ∧
        g.invocation.get .project = some project) := by
  simpa [allowed, and_assoc] using h

/-- 題名: ツールチェーンを用意する手順（取得するプログラムの起動を含む）が許されるのは、--plan の無い setup だけである

**Only `setup` has something fetched**, and not when only its plan is asked for. The toolchain `lake`
of an elan can fetch while it answers another operation is not an effect of Flowtract (module text,
"What the permission is about"). -/
theorem provision_only_setup (g : Grant) (s : Provision.Step) :
    allowed g (.provision s) = true ↔ g.invocation.operation = .setup ∧ g.invocation.get .plan = none := by
  simp [allowed]

/-- 題名: setup は、出力先にも、ビルド領域にも、プロジェクトにも書かない。計画の手順のほかに起動するのは、見つけたツールチェーンの lean と lake に版を聞くときだけである

**What `setup` may do** is to read the archive it is handed, to ask the toolchain it found whether it starts,
and the steps of its plan. -/
theorem setup_effects (g : Grant) (h : g.invocation.operation = .setup) (e : Effect)
    (he : allowed g e = true) :
    (∃ dir name, e = .readFile dir name ∧ g.invocation.get .archive = some dir) ∨ e = .askToolchain ∨
      ∃ s, e = .provision s := by
  cases e <;> simp_all [allowed, writable, writes, builds, programs, looksAtPackages, mayStart, readRoots, reads]

/-- 題名: どの呼び出しのもとでも、外部との通信は許されない

**No external communication**, under any invocation: no database, no execution engine,
no AI service, no other address.

変数:
* `g` — 許可の根拠（どの呼び出しでもよい）。例: `verify` の呼び出しから作った許可の根拠
* `d` — 通信の相手先。例: 外部の AI サービスのアドレス -/
theorem no_network (g : Grant) (d : String) : allowed g (.network d) = false := rfl

/-- 題名: ある場所に書いてよいのは、書く操作で、出力先か保存先として指定されたディレクトリそのものであり、読む場所でなく、ファイル名が通常のものであるとき、かつそのときに限る

The condition `writable` that every permitted write to a file of the user requires, whether it
creates or replaces a file (`createFile`, `replaceFile`, `replaceGenerated`). Effects on the build
area are not governed by `writable`: `area_confined` bounds them. -/
theorem writable_iff (g : Grant) (dir name : String) :
    writable g dir name = true ↔
      writes g.invocation.operation = true ∧ dir ∈ outRoots g.invocation ∧
      dir ∉ readRoots g.invocation ∧ nameOk g.invocation.operation name = true := by
  simp [writable, and_assoc]

/-- A place to write is named by the option `out` or by the option `save-result`. -/
theorem mem_outRoots (inv : Invocation) (dir : String) :
    dir ∈ outRoots inv ↔ inv.get .out = some dir ∨ inv.get .saveResult = some dir := by
  simp [outRoots, List.mem_filterMap]

/-- 題名: （ビルド領域の外の）手元のファイルへの許される書き込みは、書いてよい場所へのファイルの作成か置き換えである

A permitted write to a file of the user (class `localWrite`; the effects on the build area are of
another class) is one of the three write effects on a writable place. -/
theorem write_writable (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name, writable g dir name = true ∧
      (e = .createFile dir name ∨ e = .replaceFile dir name ∨ e = .replaceGenerated dir name) := by
  cases e with
  | createFile d n => exact ⟨d, n, h, Or.inl rfl⟩
  | replaceFile d n =>
    simp only [allowed, Bool.and_eq_true] at h
    exact ⟨d, n, h.1, Or.inr (Or.inl rfl)⟩
  | replaceGenerated d n =>
    simp only [allowed, Bool.and_eq_true] at h
    exact ⟨d, n, h.1, Or.inr (Or.inr rfl)⟩
  | readFile _ _ | readOutput _ _ | removeRecorded _ _ | network _ | spawn _ | writeArea _ _
  | clearArea _ | fillArea _ _ | lookAtPackages _ _ | handOver _ | amendProject _ _ | placePackage _ | provision _ | askToolchain => cases he

/-- 題名: （ビルド領域の外の）手元のファイルへの許される書き込みは、呼び出しが指定した出力先か保存先のディレクトリへの、通常のファイル名（docs では、通常の名前だけからなる相対パスも）での作成・置き換えだけである

**Writes to files of the user are confined**: only into a directory the invocation names
for writing — the output directory, or the directory a verification result is saved
into —, under a plain file name or, for `docs` and `init`, a relative path all of whose parts are plain
names (`safePath_stays`: it stays below the directory). The build area of Flowtract inside the project has
effects of its own, which `area_confined` bounds.

変数:
* `g` — 許可の根拠。例: 出力ディレクトリ `out` を指定した `verify` の呼び出しから作った許可の根拠
* `e` — 許可された、手元のファイルへの書き込みにあたる働きかけ。例: `out` に `report.json` を作ること
* `dir` — 書き込み先のディレクトリ（呼び出しが指定した出力ディレクトリ、または検証結果の保存先）。例: `out`
* `name` — 書き込むファイルの名前（素直な名前、`docs` では素直な名前からなる相対パスも）。例: `report.json` -/
theorem write_confined (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name,
      (g.invocation.get .out = some dir ∨ g.invocation.get .saveResult = some dir) ∧
      (safeName name = true ∨ ((g.invocation.operation = .docs ∨ g.invocation.operation = .init) ∧
        safePath name = true)) ∧
        (e = .createFile dir name ∨ e = .replaceFile dir name ∨ e = .replaceGenerated dir name) := by
  obtain ⟨dir, name, hw, hk⟩ := write_writable g e he h
  have := (writable_iff g dir name).1 hw
  exact ⟨dir, name, (mem_outRoots _ _).1 this.2.1, by simpa [nameOk] using this.2.2.2, hk⟩

/-- 題名: 出力先も検証結果の保存先も指定されていなければ、（ビルド領域の外の）手元のどのファイルも書き込まれない

**No file of the user is written unless a directory to write into is named**: the
output directory, or the directory the result of a verification is saved into. The build
area of Flowtract inside the project has effects of its own, which `area_confined` bounds.

変数:
* `g` — 出力ディレクトリも検証結果の保存先も指定していない呼び出しの許可の根拠。例: 出力先を指定しない `verify` の呼び出しから作った許可の根拠
* `e` — 手元のファイルへの書き込みにあたる働きかけ。例: カレントディレクトリに `report.json` を作ること -/
theorem no_write_without_out (g : Grant) (hn : g.invocation.get .out = none)
    (hs : g.invocation.get .saveResult = none) (e : Effect)
    (he : e.cls = .localWrite) : allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hout, _⟩ := write_confined g e he h
    rw [hn, hs] at hout
    rcases hout with hout | hout <;> cases hout

/-- 題名: 検証結果の保存先を指定した整った呼び出しは、verify の呼び出しである

**Only `verify` can be told to save a result**: a well-formed invocation of another
operation does not name the option, so for the other operations nothing is written outside the
build area unless the output directory is named.

**検証結果の保存先を指定できるのは `verify` だけである。** ほかの操作では、整った呼び出しにこの
オプションは無い。したがって、ほかの操作は、出力ディレクトリの指定が無ければ、ビルド領域の外には何も書き込まない。

変数:
* `inv` — 確認を通ったコマンドの呼び出し。例: `flowtract docs …`
* `dir` — 指定された保存先。例: `results` -/
theorem save_only_verify (inv : Invocation) (hw : WellFormed inv) (dir : String)
    (h : inv.get .saveResult = some dir) : inv.operation = .verify := by
  have hm : Opt.saveResult ∈ inv.operation.allowed := by
    exact hw.applicable _ (lookup_mem h)
  revert hm
  cases inv.operation <;> decide

/-- 題名: 生成されたまま変更されていない生成ファイルの置き換えを除き、（ビルド領域の外の）既存のファイルの置き換えが許されるのは、--overwrite yes が指定されたときだけである

**A file of the user is replaced as an ordinary file (`replaceFile`) only with the explicit
option.** Two other effects replace a file without it: a generated file nobody changed is
replaced by `replaceGenerated` (`writeEffect_keeps_changes`), and the lock file of the build
area is written by `writeArea` (`area_confined`). -/
theorem no_overwrite_unless_explicit (g : Grant) (dir name : String)
    (h : allowed g (.replaceFile dir name) = true) :
    g.invocation.get .overwrite = some "yes" := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- 題名: （ビルド領域の外の）手元のファイルへの許される書き込みの場所のファイルは、その操作が読むファイルではない

**No permitted write to a file of the user goes into a directory the invocation names for reading**: no file of the user is
created or replaced in a directory the operation reads — the specification, the project, the baseline, given results or the
product under check. This is a statement about the files of the user (`createFile`,
`replaceFile`, `replaceGenerated`). It compares the names of directories: about a file in a
directory below the project see `outputs_keep_inputs`. The build area of Flowtract inside the project has
effects of its own, which `area_confined` bounds (module text, "The build area"). -/
theorem inputs_not_written (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) (dir name : String)
    (hk : e = .createFile dir name ∨ e = .replaceFile dir name ∨ e = .replaceGenerated dir name) :
    allowed g (.readFile dir name) = false := by
  obtain ⟨d, n, hw, hk'⟩ := write_writable g e he h
  have hd : d = dir := by
    rcases hk with rfl | rfl | rfl <;> rcases hk' with h' | h' | h' <;> cases h' <;> rfl
  subst hd
  have := ((writable_iff g d n).1 hw).2.2.1
  simp [allowed, this]

/-- 題名: describe・check・read には、（ビルド領域の外の）手元のファイルの作成も置き換えも許されない

**Operations that only answer write no file of the user**: describing, checking and reading are
permitted to create or replace no file outside the build area, whatever options are given. (`instruct` writes the
generated Lean module and the work package into the named output directory, and nothing
without one: `no_write_without_out`.) This does not say that `check` leaves the file
system as it is: `check` builds the Lean project into the build area of Flowtract inside
the project (module text, "The build area"; `area_confined`). -/
theorem answer_operations_write_nothing (g : Grant)
    (hop : g.invocation.operation = .describe ∨ g.invocation.operation = .check ∨
      g.invocation.operation = .read)
    (e : Effect) (he : e.cls = .localWrite) :
    allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hw, _⟩ := write_writable g e he h
    have := ((writable_iff g dir name).1 hw).1
    rcases hop with ho | ho | ho <;> simp [writes, ho] at this

/-- 題名: プログラムの起動が許されるのは、そのプログラムがその操作の使う一覧にあり、docs の二つの問いについては保存された検証結果も指定され、assess の変換と解析器のほかのプログラムについては Lean のプロジェクトも指定されているとき、かつそのときに限る

**起動できるプログラムは、その操作が使うものだけである。** 起動できるプログラムは決まった
一覧（成果物の読み取り、SQL の変換、解析器、モデルの生成、Lean のビルド、証明の検査の各プログラムと、`git`・ビルドツールへの問い。`programs`）に限られ、そのうち、その操作が使うものだけが
許される。`docs` の二つの問い（`git` とビルドツール）は、保存された検証結果が指定されたときだけ、`assess` で変換と解析器のほかのプログラムは、Lean のプロジェクトが指定されたときだけである。任意のコマンドを起動する許可は無い。

変数:
* `g` — 許可の根拠。例: `check` の呼び出しから作った許可の根拠
* `p` — 起動される外部プログラム。例: 証明検査プログラム -/
theorem spawn_bound (g : Grant) (p : Program) :
    allowed g (.spawn p) = true ↔ p ∈ programs g.invocation.operation ∧
      (g.invocation.operation = .docs → p.isQuestion = true →
        (g.invocation.get .results).isSome = true) ∧
      (g.invocation.operation = .assess → p ≠ .translator → p ≠ .analyzer →
        (g.invocation.get .project).isSome = true) := by
  simp only [allowed, mayStart, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, ne_eq, Bool.not_eq_true', and_assoc, and_congr_right_iff]
  intro _
  refine and_congr ?_ ?_
  · cases p.isQuestion <;> cases (g.invocation.get .results).isSome <;> simp
  · by_cases ho : g.invocation.operation = .assess <;> by_cases h1 : p = .translator <;>
      by_cases h2 : p = .analyzer <;> simp [ho, h1, h2]

/-- 題名: 一時ファイルでの受け渡しが許されるのは、保存された検証結果を指定した docs が、ビルドツールに問うときだけである

**The temporary file of a hand-over**: only `docs`, only with saved results, only for the
question to the Lean build tool.

変数:
* `g` — 許可の根拠。例: `flowtract docs … --results flowtract-results` の呼び出しから作った許可の根拠
* `p` — ファイルを渡されるプログラム。例: ビルドツールへの問い -/
theorem hand_over_confined (g : Grant) (p : Program) (h : allowed g (.handOver p) = true) :
    p = .buildStateQuery ∧ g.invocation.operation = .docs ∧
      (g.invocation.get .results).isSome = true := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h, rfl⟩ := h
  have hs := (spawn_bound g .buildStateQuery).1 h
  have ho : g.invocation.operation = .docs := by
    cases ho : g.invocation.operation <;> simp [programs, ho] at hs ⊢
  exact ⟨rfl, ho, hs.2.1 ho rfl⟩

/-- 題名: ファイルの読み取りが許されるなら、そのディレクトリは、その操作が読むものとして呼び出しが指定したディレクトリである

Reads stay in the directories the invocation names for what the operation reads.

変数:
* `g` — 許可の根拠。例: 仕様のディレクトリ `reqs` を指定した `verify` の呼び出しから作った許可の根拠
* `dir` — 読み取るファイルのあるディレクトリ。例: `reqs`
* `name` — 読み取るファイルの名前。例: `Sales.lean`
* `o` — その操作が読んでよい場所を指すオプションで、`dir` を指定しているもの。例: 仕様のディレクトリを指定するオプション -/
theorem read_confined (g : Grant) (dir name : String)
    (h : allowed g (.readFile dir name) = true) :
    ∃ o ∈ reads g.invocation.operation, g.invocation.get o = some dir := by
  simp only [allowed, readRoots, List.contains_iff_mem, List.mem_filterMap] at h
  exact h

/-- The directories whose files an effect of Flowtract itself reads.

意味: Flowtract 自身の働きかけが、中のファイルを読むディレクトリ。 -/
def Effect.readsFrom : Effect → List String
  | .readFile dir _ => [dir]
  | .readOutput dir _ => [dir]
  | .fillArea project packages => project :: packages
  | .lookAtPackages project packages => project :: packages
  | _ => []

/-- 題名: Flowtract 自身が読むのは、読む場所・書く場所として指定されたディレクトリと、指定されたプロジェクトと、そのマニフェストが挙げるパッケージのディレクトリだけである

**Everything Flowtract itself reads is in one of four places**: a directory the
invocation names for what the operation reads, a directory it names for writing (a file
that is already there is looked at before it is replaced), or — for an operation that
builds the named project — the project and the packages it requires by a local path, which
are copied with it, or — for an invocation that may ask `git` about them — the packages of
the named project that are looked at. The packages are among the directories the manifest of the project
names (`Grant.packages`); that the shell reads the manifest rightly is not said here.

変数:
* `g` — 許可の根拠。例: `flowtract verify --project flowtract …` の呼び出しから作った許可の根拠
* `e` — 許可された働きかけ。例: ソースの写しを置くこと
* `dir` — 中のファイルが読まれるディレクトリ。例: 共有の定義のパッケージ
* `project`、`packages` — 指定されたプロジェクトと、その働きかけが挙げるパッケージのディレクトリの一覧 -/
theorem reading_confined (g : Grant) (e : Effect) (h : allowed g e = true) (dir : String)
    (hd : dir ∈ e.readsFrom) :
    dir ∈ readRoots g.invocation ∨ dir ∈ outRoots g.invocation ∨
      ∃ project packages,
        (e = .fillArea project packages ∧ builds g.invocation.operation = true ∨
          e = .lookAtPackages project packages ∧ looksAtPackages g.invocation = true) ∧
        g.invocation.get (projectOption g.invocation.operation) = some project ∧
        (dir = project ∨ dir ∈ packages ∧ dir ∈ g.packages) := by
  cases e with
  | readFile d n =>
    simp only [Effect.readsFrom, List.mem_singleton] at hd
    subst hd
    exact Or.inl (by simpa [allowed] using h)
  | readOutput d n =>
    simp only [Effect.readsFrom, List.mem_singleton] at hd
    subst hd
    exact Or.inr (Or.inl ((writable_iff g dir n).1 h).2.1)
  | fillArea p ps =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    have hp : projectOption g.invocation.operation = .project := by
      have hb := h.1.1
      cases ho : g.invocation.operation <;> simp [builds, programs, projectOption, ho] at hb ⊢
    exact Or.inr (Or.inr ⟨p, ps, .inl ⟨rfl, h.1.1⟩, hp ▸ h.1.2, (List.mem_cons.1 hd).imp id fun m => ⟨m, h.2 _ m⟩⟩)
  | lookAtPackages p ps =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    exact Or.inr (Or.inr ⟨p, ps, .inr ⟨rfl, h.1.1⟩, h.1.2, (List.mem_cons.1 hd).imp id fun m => ⟨m, h.2 _ m⟩⟩)
  | _ => simp [Effect.readsFrom] at hd

/-- 題名: 許された働きかけの並びには、外部との通信が無い

A permitted trace contains no external communication.

変数:
* `g` — 許可の根拠。例: `verify` の呼び出しから作った許可の根拠
* `trace` — 操作が実際に行った働きかけの列（すべて許可されたもの）。例: 要件ファイルの読み取り、証明検査プログラムの起動、報告ファイルの作成
* `e` — その列に含まれる一つの働きかけ。例: 報告ファイル `report.json` の作成 -/
theorem permitted_safe (g : Grant) (trace : List Effect) (h : Permitted g trace) :
    ∀ e ∈ trace, e.cls ≠ .externalCommunication := by
  intro e he
  have := h e he
  cases e with
  | network d => cases this
  | readFile _ _ | createFile _ _ | replaceFile _ _ | replaceGenerated _ _ | spawn _
  | readOutput _ _ | removeRecorded _ _ | writeArea _ _ | clearArea _ | fillArea _ _
  | lookAtPackages _ _ | handOver _ | amendProject _ _ | placePackage _ | provision _ | askToolchain =>
    simp [Effect.cls]

/-! ## The build area -/

/-- 題名: ビルド領域への働きかけが許されるのは、ビルドする操作が、指定されたプロジェクトの領域を空にする・ソースを写す・決まったファイルを書くときだけである

**The effects on the build area are confined**: they are permitted only to an
operation that builds the Lean project, only for the project the invocation names, and
they are the clearing of the build directory of the area, the filling of the directory
of the run with the copy of the sources, or the writing of one of the listed files of
Flowtract's own.

**ビルド領域への働きかけは、限られている。** 許されるのは、Lean プロジェクトをビルドする操作が、
呼び出しが指定したプロジェクトに対して行うときだけで、その中身は、ビルド領域のビルド用ディレクトリの
作り直し（削除して空で作ること）、この実行のディレクトリにソースの写しを置くこと、決められた
Flowtract 自身のファイルを書くことのどれかである。

変数:
* `g` — 許可の根拠。例: `flowtract verify --project flowtract …` の呼び出しから作った許可の根拠
* `e` — 許可された、ビルド領域への働きかけ。例: プロジェクト `flowtract` のビルド領域に `lock` を書くこと
* `project` — 呼び出しが指定したプロジェクトのディレクトリ。例: `flowtract`
* `name` — 書くファイルの名前。例: `lock` -/
theorem area_confined (g : Grant) (e : Effect) (he : e.cls = .buildArea)
    (h : allowed g e = true) :
    builds g.invocation.operation = true ∧
      ∃ project, g.invocation.get .project = some project ∧
        (e = .clearArea project ∨ (∃ packages, e = .fillArea project packages) ∨
          ∃ name ∈ areaFiles, e = .writeArea project name) := by
  cases e with
  | writeArea p n =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1, p, h.1.2, Or.inr (Or.inr ⟨n, h.2, rfl⟩)⟩
  | clearArea p =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, p, h.2, Or.inl rfl⟩
  | fillArea p ps =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, p, h.1.2, Or.inr (Or.inl ⟨ps, rfl⟩)⟩
  | readFile _ _ | readOutput _ _ | removeRecorded _ _ | createFile _ _ | replaceFile _ _
  | replaceGenerated _ _ | network _ | spawn _ | lookAtPackages _ _ | handOver _
  | amendProject _ _ | placePackage _ | provision _ | askToolchain => cases he

/-- 題名: ビルド領域への働きかけが許されるのは、verify・check・instruct・translate・assess だけである

**Only the operations that build use a build area**: `verify`, `check`, `instruct`, and
`translate` and `assess` (which build the modules that declare the schemas, so that they read
them from a compilation of the present sources, as the other three do). Reading the artifacts
and the catalog operations are permitted no effect on it.

**ビルド領域を使うのは、プロジェクトをビルドする操作（`verify`、`check`、`instruct`、`translate`、
`assess`）だけである。** `translate` と `assess` は、スキーマを宣言するモジュールをビルドする（ほかの三つと同じく、今のソースを
コンパイルした結果からスキーマを読むため）。成果物の読み取りとカタログの操作には、ビルド領域への
働きかけは一つも許されない。

変数:
* `g` — 許可の根拠。例: `flowtract read …` の呼び出しから作った許可の根拠
* `e` — ビルド領域への働きかけ。例: ビルド領域のビルド用ディレクトリの作り直し -/
theorem area_only_when_building (g : Grant) (e : Effect) (he : e.cls = .buildArea)
    (h : allowed g e = true) :
    g.invocation.operation = .verify ∨ g.invocation.operation = .check ∨
      g.invocation.operation = .instruct ∨ g.invocation.operation = .translate ∨
      g.invocation.operation = .assess := by
  have hb := (area_confined g e he h).1
  cases ho : g.invocation.operation <;> simp [builds, programs, ho] at hb ⊢

/-- 題名: ビルド領域を空にすることが許されるのは、指定されたプロジェクトについて、ビルドする操作だけである

**The build directory of the build area is cleared only in the project the invocation
names, and only by an operation that builds.** What else can be removed is stated by
`removal_only`.

**ビルド領域のビルド用ディレクトリの削除（作り直し）が許されるのは、呼び出しが指定したプロジェクトに
ついて、プロジェクトをビルドする操作が行うときだけである。** ほかに何が削除されうるかは
`removal_only` が述べる。

変数:
* `g` — 許可の根拠。例: `flowtract check --project flowtract …` の呼び出しから作った許可の根拠
* `project` — 削除の対象になるビルド領域を持つプロジェクトのディレクトリ。例: `flowtract` -/
theorem removal_confined (g : Grant) (project : String)
    (h : allowed g (.clearArea project) = true) :
    g.invocation.get .project = some project ∧ builds g.invocation.operation = true := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2, h.1⟩

/-- Whether an effect removes something that was there before it. (The temporary file of `Effect.handOver`
is made by the same effect.)

意味: その働きかけの前からあるものを削除する働きかけかどうか。ビルド領域のビルド用ディレクトリの作り直し、以前のカタログの
ファイルの削除、以前の setup が作ったディレクトリを消す setup の手順の 3 つ。プログラムに一覧を渡す働きかけ（`Effect.handOver`）が消すのは、その働きかけ自身が
作った一時ファイルなので、ここに入らない。 -/
def Effect.removes : Effect → Bool
  | .clearArea _ | .removeRecorded .. => true
  | .provision s => s.removes
  | _ => false

/-- 題名: 既にあるもののうち削除が許されるのは、指定されたプロジェクトのビルド領域のビルド用ディレクトリと、--overwrite yes を指定してカタログを書き直すときの、出力先にある以前のカタログのファイルと、setup が自分の置き場所と作業用ディレクトリから消すものだけである

**What an operation may remove**: the build directory of the build area of the named
project, for an operation that builds; or a file of an earlier catalog, for an operation
that writes a catalog, in the output directory it names, which is no place it reads, and
only with the explicit option; or, for `setup` (not with `--plan yes`), what lies in Flowtract's own two
places for the toolchain (`Provision.foreign_kept`: only what `setup` made). Nothing else is removed by a permitted effect, apart from a
temporary file the run made itself to hand it over to a program (`hand_over_confined`).

変数:
* `g` — 許可の根拠。例: `flowtract docs … --out site --overwrite yes` の呼び出しから作った許可の根拠
* `e` — 許可された、何かを削除する働きかけ
* `project` — ビルド領域を持つプロジェクトのディレクトリ
* `dir`、`name` — 出力先と、以前のカタログのファイルの名前。例: `site` と `decl/3.json` -/
theorem removal_only (g : Grant) (e : Effect) (hr : e.removes = true)
    (h : allowed g e = true) :
    (∃ project, e = .clearArea project ∧ g.invocation.get .project = some project ∧
        builds g.invocation.operation = true) ∨
      (∃ dir name, e = .removeRecorded dir name ∧ writesCatalog g.invocation.operation = true ∧
        dir ∈ outRoots g.invocation ∧ dir ∉ readRoots g.invocation ∧
        g.invocation.get .overwrite = some "yes") ∨
      ∃ s, e = .provision s ∧ g.invocation.operation = .setup ∧ g.invocation.get .plan = none ∧
        ∀ p ∈ s.writes, p = .ownToolchain ∨ p = .staging := by
  cases e with
  | clearArea p => exact Or.inl ⟨p, rfl, removal_confined g p h⟩
  | removeRecorded d n =>
    simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
    have hw := (writable_iff g d n).1 h.1.1
    exact Or.inr (Or.inl ⟨d, n, rfl, h.1.2, hw.2.1, hw.2.2.1, h.2⟩)
  | provision s =>
    have hs := (provision_only_setup g s).1 h
    refine Or.inr (Or.inr ⟨s, rfl, hs.1, hs.2, ?_⟩)
    cases s <;> simp_all [Effect.removes, Provision.Step.removes, Provision.Step.writes]
  | _ => cases hr

/-! ## Generated files -/

/-- **The marker of a generated Lean module**: the beginning of the first line of every
Lean module Flowtract generates. The line goes on with the hash of all the rest of the
file (`generated`).

意味: 生成した Lean モジュールの印。Flowtract が生成する Lean モジュールの最初の行の始まり。この行は、
ファイルの残り全体のハッシュ値で終わる。 -/
def generatedMarker : String :=
  "-- GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: "

/-- **How the marker line of one kind of generated file is written**: the text before the
hash of the rest of the file and the text after it. The kinds differ because the first
line has to be a line of the format of the file (a comment of Lean, the first member of a
JSON object, a comment of Markdown).

意味: 生成したファイルの種類ごとの、印の行の書き方。ハッシュ値の前に置く文字列と、後に置く文字列。
種類ごとに違うのは、1 行目が、そのファイルの形式の 1 行でなければならないからである（Lean のコメント、
JSON のオブジェクトの最初のメンバー、Markdown のコメント）。 -/
structure Marking where
  /-- 意味: ハッシュ値の前に置く文字列。 -/
  before : String
  /-- 意味: ハッシュ値の後に置く文字列。 -/
  after : String

/-- The marker line of the kind `m` for the hash `h`.

意味: 種類 `m` の印の行。前の文字列、ハッシュ値、後の文字列を、この順につないだもの。 -/
def Marking.line (m : Marking) (h : String) : String := m.before ++ h ++ m.after

/-- The marker line of a generated Lean module: a comment.

意味: 生成した Lean モジュールの印の行の書き方（Lean のコメント）。 -/
def leanMarking : Marking := { before := generatedMarker, after := "" }

/-- The marker line of a generated JSON document: the opening brace of the object and its
first member, `generated`. The rest of the file is the rest of the object.

意味: 生成した JSON 文書の印の行の書き方。オブジェクトの開き括弧と、最初のメンバー `generated`。
ファイルの残りは、オブジェクトの残りである。 -/
def jsonMarking : Marking :=
  { before := "{\"generated\": \"GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: "
    after := "\"," }

/-- The marker line of a generated Markdown text: a comment.

意味: 生成した Markdown の文書の印の行の書き方（コメント）。 -/
def markdownMarking : Marking :=
  { before := "<!-- GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with the option overwrite). Content: "
    after := " -->" }

/-- The marker line of a generated plain text (the report of `verify`).

意味: 生成した普通のテキスト（`verify` の報告）の印の行の書き方。 -/
def textMarking : Marking :=
  { before := "GENERATED BY FLOWTRACT. Replaced by the next run while nobody has changed it (a changed file is replaced only with --overwrite yes). Content: "
    after := "" }

/-- The kinds of generated files. A closed list.

意味: 生成したファイルの種類の一覧（Lean モジュール、JSON 文書、Markdown の文書、普通のテキスト）。これ以外は無い。 -/
def markings : List Marking := [leanMarking, jsonMarking, markdownMarking, textMarking]

/-- The first line of a text and what follows its line end; `none` if the text has no
line end.

意味: 文字の列を、最初の改行の前（1 行目）と後（残り）に分ける。改行が無ければ「なし」。 -/
def firstLine : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '\n' then some ([], cs)
    else (firstLine cs).map fun p => (c :: p.1, p.2)

/-- What `firstLine` answers puts the text together again. -/
theorem firstLine_eq {cs line rest : List Char} (h : firstLine cs = some (line, rest)) :
    cs = line ++ '\n' :: rest := by
  induction cs generalizing line with
  | nil => cases h
  | cons c cs ih =>
    unfold firstLine at h
    split at h
    · cases h; simp [*]
    · cases hf : firstLine cs with
      | none => simp [hf] at h
      | some p =>
        obtain ⟨l, r⟩ := p
        simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [ih hf]

/-- A line without a line end, followed by a line end, is the first line. -/
theorem firstLine_append {line rest : List Char} (h : '\n' ∉ line) :
    firstLine (line ++ '\n' :: rest) = some (line, rest) := by
  induction line with
  | nil => simp [firstLine]
  | cons c cs ih =>
    have hc : c ≠ '\n' := fun e => h (by simp [e])
    have hcs : '\n' ∉ cs := fun e => h (by simp [e])
    simp [firstLine, hc, ih hcs]

/-- **The text of a generated file** of the kind `m` with the body `body`: the marker
line, which carries the hash of the body, and the body. `hash`: the hash function (the
product uses SHA-256, written as hexadecimal digits).

意味: 種類 `m` の生成したファイルの内容。印の行（本体のハッシュ値を持つ）に、本体を続けたもの。`hash` は
ハッシュ関数（製品では SHA-256 の 16 進表記）。

例: 本体が生成した証明目標のモジュールなら、1 行目は印とそのモジュールのハッシュ値、2 行目からが本体。 -/
def generatedAs (m : Marking) (hash : String → String) (body : String) : String :=
  m.line (hash body) ++ "\n" ++ body

/-- **The text of a generated Lean module** with the body `body` (`generatedAs` for
`leanMarking`).

意味: 生成した Lean モジュールの内容。印の行（本体のハッシュ値で終わる）に、本体を続けたもの。 -/
def generated (hash : String → String) (body : String) : String :=
  generatedAs leanMarking hash body

/-- **Is the text a generated file that nobody changed?** Its first line is the marker
line, of one of the kinds, for all the rest of it.

意味: ファイルの内容が、生成されたまま変更されていないかの判定。1 行目が、残り全体に対する印の行
（どれかの種類の書き方で、残りのハッシュ値を持つもの）と一致するとき真。人が本体を書き換えたファイルは、
1 行目のハッシュ値が合わなくなるので偽になる。印があるだけで、ハッシュ値が合わないファイルは偽である。

例: 生成した `Goals.lean` に人が 1 行足すと、偽になる。 -/
def unchanged (hash : String → String) (content : String) : Bool :=
  match firstLine content.toList with
  | some (line, rest) =>
    markings.any fun m => line == (m.line (hash (String.ofList rest))).toList
  | none => false

/-- 題名: 変更されていない生成ファイルと判定される内容は、生成が書く内容そのものである

**What is accepted as an unchanged generated file is a text that generation writes.**
So replacing it loses nothing but a generated text: a change a person made to the body
makes the first line a line for another body, unless that person also wrote the hash of
the changed body into it.

**変更されていない生成ファイルと判定される内容は、生成が書く内容そのものである。** したがって、
それを置き換えても、失われるのは生成した内容だけである。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `content` — その場所に既にあるファイルの内容。例: 前回の実行が書いた `Goals.lean`
* `m` — 生成したファイルの種類。例: Lean モジュール
* `body` — その内容の 2 行目以降。例: 生成した証明目標のモジュール -/
theorem unchanged_generated (hash : String → String) (content : String)
    (h : unchanged hash content = true) :
    ∃ m ∈ markings, ∃ body, content = generatedAs m hash body := by
  unfold unchanged at h
  split at h
  · rename_i line rest hf
    obtain ⟨m, hm, he⟩ := List.any_eq_true.1 h
    refine ⟨m, hm, String.ofList rest, ?_⟩
    have := firstLine_eq hf
    simp only [beq_iff_eq] at he
    apply String.toList_inj.1
    simp [generatedAs, this, he]
  · cases h

/-- 題名: 印の行に改行が無ければ、生成が書いた内容は変更されていない生成ファイルと判定される

**What generation writes is accepted as an unchanged generated file**, when the marker
line is written without a line end (the fixed texts of the kinds have none, and
hexadecimal digits have none).

**生成が書いた内容は、変更されていない生成ファイルと判定される。** 印の行に改行が含まれないことが
前提である（種類ごとの決まった文字列にも、ハッシュ値の 16 進表記にも、改行は無い）。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `m` — 生成したファイルの種類。例: JSON 文書
* `body` — 生成する本体。例: 生成した証明目標のモジュール -/
theorem generated_unchanged (hash : String → String) (m : Marking) (hm : m ∈ markings)
    (body : String) (h : '\n' ∉ (m.line (hash body)).toList) :
    unchanged hash (generatedAs m hash body) = true := by
  have : (generatedAs m hash body).toList =
      (m.line (hash body)).toList ++ '\n' :: body.toList := by
    simp [generatedAs]
  unfold unchanged
  rw [this, firstLine_append h]
  exact List.any_eq_true.2 ⟨m, hm, by simp⟩

/-- **The marker line of each of the kinds contains no line end when the hash text
contains none.** The fixed texts before and after the hash have no line end.

**どの種類の印の行も、ハッシュ値の表記に改行が無ければ、改行を含まない。** 種類ごとに決まっている、
ハッシュ値の前後の文字列には、改行が無い。

変数:
* `m` — 生成したファイルの種類。例: Markdown の文書
* `h` — ハッシュ値の表記。例: SHA-256 の 16 進表記（64 文字） -/
theorem marking_line_no_break (m : Marking) (hm : m ∈ markings) (h : String)
    (hh : '\n' ∉ h.toList) : '\n' ∉ (m.line h).toList := by
  have key : '\n' ∉ m.before.toList ∧ '\n' ∉ m.after.toList := by
    simp only [markings, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> (set_option maxRecDepth 100000 in decide)
  simp only [Marking.line, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨key.1, hh⟩, key.2⟩

/-- 題名: ハッシュ関数が改行を書かなければ、生成が書いた内容は変更されていない生成ファイルと判定される

**What generation writes is accepted as an unchanged generated file, when the hash
function writes no line end** (`generated_unchanged` with its hypothesis about the marker
line reduced to the hash text: `marking_line_no_break`). That the hash function of the
product (SHA-256 written as hexadecimal digits, program code of the verifier) writes no
line end is not proved here; if it did, a generated file would not be recognised and would
not be replaced without the explicit option.

**ハッシュ値の表記に改行が無ければ、生成が書いた内容は、変更されていない生成ファイルと判定される。**
`generated_unchanged` の「印の行が改行を含まない」という前提を、ハッシュ値の表記だけについての前提に
したもの。製品のハッシュ関数（SHA-256 の 16 進表記。検証器のプログラム）の出力に改行が無いことは、ここでは
証明していない。仮に改行があれば、生成したファイルは生成したものと判定されず、明示のオプションなしには
置き換えられない（安全な側）。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `m` — 生成したファイルの種類。例: JSON 文書
* `body` — 生成する本体。例: 生成した証明目標のモジュール -/
theorem generated_unchanged_of_hash (hash : String → String) (m : Marking) (hm : m ∈ markings)
    (body : String) (h : '\n' ∉ (hash body).toList) :
    unchanged hash (generatedAs m hash body) = true :=
  generated_unchanged hash m hm body (marking_line_no_break m hm (hash body) h)

/-- **The files of an earlier catalog**, read from the record that the run which wrote it
left in the output directory: one name per line after the marker line (`textMarking`). `none`:
the record is not, as it stands, one that Flowtract wrote, or it has a name that is no
safe path — then nothing is removed and nothing is written.

The product reads the record with code of the shell (`catalog_record` in `lib.rs`), because
the catalog operations start no Lean program before that: a second implementation of this
definition. scripts/check_translate.py gives both the same records and compares the answers
(`flowtract-translate --catalog-record`).

意味: 以前の実行が出力先に残した記録から読んだ、そのカタログのファイルの名前の一覧。印の行のあとに、
1 行に 1 つ書いてある。記録が、Flowtract が書いたままのものでないとき、または素直な相対パスでない名前が
あるときは「なし」で、何も削除せず、何も書かない。 -/
def recordedFiles (hash : String → String) (record : String) : Option (List String) :=
  match firstLine record.toList with
  | none => none
  | some (line, rest) =>
    let names := ((String.ofList rest).splitOn "\n").filter (· ≠ "")
    if line == (textMarking.line (hash (String.ofList rest))).toList && names.all safePath then
      some names
    else none

/-- 題名: 削除の対象になるのは、Flowtract が書いたままの記録に挙がった、通常の名前だけからなる相対パスのファイルだけである

**The names taken from a record are names Flowtract wrote into it**: the record is the text
of a generated file, and every name is a safe path below the output directory.

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `record` — 出力先にある記録の内容
* `names` — そこから読んだファイルの名前。例: `catalog.json`、`decl/3.json`
* `body` — 記録の、印の行を除いた残り -/
theorem recordedFiles_generated (hash : String → String) (record : String)
    (names : List String) (h : recordedFiles hash record = some names) :
    (∃ body, record = generatedAs textMarking hash body ∧
        names = (body.splitOn "\n").filter (· ≠ "")) ∧
      ∀ n ∈ names, safePath n = true := by
  unfold recordedFiles at h
  cases hf : firstLine record.toList with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨line, rest⟩ := p
    simp only [hf] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      refine ⟨?_, fun n hn => List.all_eq_true.1 hc.2 n hn⟩
      refine ⟨String.ofList rest, ?_, rfl⟩
      apply String.toList_inj.1
      simp only [beq_iff_eq] at hc
      simp [generatedAs, firstLine_eq hf, hc.1]
    · cases h

/-- **How an output file is written.** No file there: it is created. A file there and
the explicit option `overwrite`: it is replaced — unless the run reads that file as an
input (`input`). A file there that is a generated file
nobody changed (`unchanged`), written by an operation that generates its files anew at
every run (`regen`: `regenerates` of the operation): it is replaced as a generated file.
Any other file is left as it is and nothing is written (`none`).

意味: 出力ファイルの書き方の決定。その場所にファイルが無ければ作る。ファイルがあって、明示の
オプション `overwrite` があれば置き換える。ただし、この実行が入力として読むファイル（`input`）は、
オプションがあっても、それだけでは置き換えない。ファイルがあって、生成された
まま変更されておらず、操作が
実行のたびに生成し直すもの（`regen`。操作の `regenerates`）であれば、生成したファイルとして置き換える。
それ以外の既存のファイルには触れず、何も書かない（「なし」）。

例: 生成した `Goals.lean` に人が手を入れていて、`--overwrite yes` が無ければ、書かない。人が書いた
`Translated.lean` がプロジェクトのソースの中にあれば、`--overwrite yes` があっても、書かない。 -/
def writeEffect (hash : String → String) (regen overwrite input : Bool)
    (existing : Option String) (dir name : String) : Option Effect :=
  match existing with
  | none => some (.createFile dir name)
  | some content =>
    if overwrite && !input then some (.replaceFile dir name)
    else if regen && unchanged hash content then some (.replaceGenerated dir name)
    else none

/-- 題名: 明示のオプションが無いとき、出力ファイルの書き方の決定が（ビルド領域の外の）既存のファイルに書くのは、その内容が生成の書く内容であるときだけである

**Without the explicit option, the decision how an output file is written (`writeEffect`)
writes over an existing file only if it is a text that generation writes.** (The lock file
of the build area is not written through this decision: `area_confined`.)

**明示のオプションが無いとき、出力ファイルの書き方の決定（`writeEffect`）が既存のファイルに書くのは、
その内容が生成の書く内容であるときに限る。**（ビルド領域のロックのファイルは、この決定を通らずに書かれる。）

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `regen` — 操作が、実行のたびに生成し直すファイルを書くものかどうか。例: `instruct` なら真
* `input` — その場所のファイルを、この実行が入力として読むかどうか
* `content` — その場所に既にあるファイルの内容。例: 前回の実行が書いた `Goals.lean`
* `dir`、`name` — 出力ディレクトリとファイル名。例: `Shop` と `Goals.lean`
* `e` — 決まった働きかけ。例: 生成したファイルとしての置き換え
* `m`、`body` — 生成したファイルの種類と、その本体。例: Lean モジュールと、生成した証明目標のモジュール -/
theorem writeEffect_keeps_changes (hash : String → String) (regen input : Bool)
    (content dir name : String)
    (e : Effect) (h : writeEffect hash regen false input (some content) dir name = some e) :
    ∃ m ∈ markings, ∃ body, content = generatedAs m hash body := by
  cases hu : unchanged hash content with
  | true => exact unchanged_generated hash content hu
  | false => simp [writeEffect, hu] at h

/-- 題名: 実行が入力として読む既存のファイルに書くと決まるのは、その内容が生成の書く内容であるときだけである（どのオプションでも）

**A file the run reads as an input is written over only if it is a text that generation
writes**, whatever the options are: the explicit option `overwrite` does not lift this.

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `regen` — 操作が、実行のたびに生成し直すファイルを書くものかどうか
* `overwrite` — `--overwrite yes` が指定されたかどうか
* `content` — その場所に既にあるファイルの内容。例: 人が書いた `Translated.lean`
* `dir`、`name` — 出力ディレクトリとファイル名。例: `Shop` と `Translated.lean`
* `e` — 決まった働きかけ -/
theorem writeEffect_input (hash : String → String) (regen overwrite : Bool)
    (content dir name : String) (e : Effect)
    (h : writeEffect hash regen overwrite true (some content) dir name = some e) :
    unchanged hash content = true ∧ ∃ m ∈ markings, ∃ body, content = generatedAs m hash body := by
  cases hu : unchanged hash content with
  | true => exact ⟨rfl, unchanged_generated hash content hu⟩
  | false => simp [writeEffect, hu] at h

/-- 題名: 書いてよい場所に、呼び出しに従って決めた書き込みは、許された働きかけである

**The decided write is a permitted one.** Into a place that is writable, with
`regen` and `overwrite` read from the invocation: whatever `writeEffect` decides is
allowed.

**決定した書き込みは、許可されたものである。** 書いてよい場所に、呼び出しの操作と `overwrite` に
従って書くとき、`writeEffect` が決めた働きかけは、どれも許可の範囲内である。

変数:
* `g` — 許可。例: `flowtract instruct … --out Shop` の呼び出しの許可
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `input` — その場所のファイルを、この実行が入力として読むかどうか
* `existing` — その場所に既にあるファイルの内容（無ければ「なし」）。例: 前回の実行が書いた `Goals.lean`
* `dir` — 出力ディレクトリ。例: `out`
* `name` — ファイル名。例: `Goals.lean`
* `e` — 決まった働きかけ。例: 生成したファイルとしての置き換え -/
theorem writeEffect_allowed (g : Grant) (hash : String → String) (input : Bool)
    (existing : Option String) (dir name : String)
    (hw : writable g dir name = true)
    (e : Effect)
    (h : writeEffect hash (regenerates g.invocation.operation)
      (g.invocation.get .overwrite == some "yes") input existing dir name = some e) :
    allowed g e = true := by
  cases existing with
  | none =>
    cases h
    exact hw
  | some content =>
    simp only [writeEffect] at h
    split at h
    · rename_i ho
      cases h
      simp only [Bool.and_eq_true] at ho
      simp [allowed, hw, ho.1]
    · split at h
      · rename_i hr
        cases h
        simp only [Bool.and_eq_true] at hr
        simp [allowed, hw, hr.1]
      · cases h

/-! ## The files after a run has written its outputs -/

/-- 意味: ある時点のファイルの内容。ディレクトリとファイル名の組ごとに、そこにあるファイルの内容
（無ければ「なし」）。 -/
abbrev Files := String × String → Option String

/-- One file a run writes.

意味: 実行が書く出力ファイル 1 つ。ディレクトリ、ファイル名、書く内容。 -/
structure Output where
  /-- 意味: 出力ディレクトリ。 -/
  dir : String
  /-- 意味: ファイル名。 -/
  name : String
  /-- 意味: 書く内容。 -/
  content : String

/-- 意味: 出力ファイルの場所（ディレクトリとファイル名の組）。 -/
def Output.place (o : Output) : String × String := (o.dir, o.name)

/-- 意味: ファイルの内容 `files` の、場所 `o.place` の内容を、出力 `o` の内容に変えたもの。 -/
def Files.put (files : Files) (o : Output) : Files :=
  fun p => if p = o.place then some o.content else files p

/-- **A run writes its output files**: every file is judged first (`writeEffect`, with what
is there now and whether the run reads it as an input); if one may not be written, none is
(`none`); otherwise all are put in place.

意味: 実行が出力ファイルを書いたあとの、ファイルの内容。初めにすべての出力ファイルについて書き方を
決め（`writeEffect`。いまある内容と、この実行がそれを入力として読むかどうかによる）、1 つでも書けない
ものがあれば、何も書かない（「なし」）。すべて書けるときは、すべてを置く。 -/
def writeOutputs (hash : String → String) (regen overwrite : Bool)
    (input : String × String → Bool) (files : Files) (outs : List Output) : Option Files :=
  if outs.all fun o =>
      (writeEffect hash regen overwrite (input o.place) (files o.place) o.dir o.name).isSome
  then some (outs.foldl Files.put files)
  else none

/-- Putting files in place changes no other place. -/
theorem foldl_put_other (outs : List Output) (files : Files) (p : String × String)
    (h : p ∉ outs.map Output.place) : outs.foldl Files.put files p = files p := by
  induction outs generalizing files with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2]
    simp [Files.put, h.1]

/-- 題名: 出力を書き終えたあとも、実行が入力として読むファイルのうち生成したままのもの以外と、出力の場所でないファイルは、どれも元の内容のままである

**When a run has written its outputs, its inputs are as they were**: a file that the run
reads as an input and that is not an unchanged generated file keeps its content, whatever
the options of the invocation are, and so does every file that is at the place of no
output. This is a statement about the decision and the files as the shell sees them; that
the shell names every input file as one is an obligation of the implementation.

**出力を書き終えたあとも、入力のファイルは元のままである。** 実行が入力として読むファイルは、
生成したまま変更されていないものを除き、どのオプションを付けても、元の内容のままである。出力の場所でない
ファイルも、元のままである。

変数:
* `hash` — ハッシュ関数。例: SHA-256 の 16 進表記
* `regen` — 操作が、実行のたびに生成し直すファイルを書くものかどうか
* `overwrite` — `--overwrite yes` が指定されたかどうか
* `input` — 場所ごとの、そのファイルをこの実行が入力として読むかどうか。例: プロジェクトのソースなら真
* `files` — 書く前のファイルの内容
* `after` — 書いたあとのファイルの内容
* `outs` — 実行が書く出力ファイルの一覧。例: `Shop` の `Goals.lean` と作業パッケージ
* `p` — 場所。例: `Shop` の `Requirements.lean`
* `content` — 書く前にその場所にあったファイルの内容 -/
theorem outputs_keep_inputs (hash : String → String) (regen overwrite : Bool)
    (input : String × String → Bool) (files after : Files) (outs : List Output)
    (h : writeOutputs hash regen overwrite input files outs = some after) :
    (∀ p content, input p = true → files p = some content →
        unchanged hash content = false →
        after p = some content) ∧
      ∀ p, p ∉ outs.map Output.place → after p = files p := by
  unfold writeOutputs at h
  split at h
  · rename_i hall
    cases h
    refine ⟨fun p content hp hc hm => ?_, fun p hp => foldl_put_other outs files p hp⟩
    rw [foldl_put_other outs files p, hc]
    intro hin
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hin
    have := List.all_eq_true.1 hall o ho
    rw [hp, hc] at this
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 this
    rw [(writeEffect_input hash regen overwrite content o.dir o.name e he).1] at hm
    cases hm
  · cases h

/-- 意味: ファイルの内容 `files` から、場所 `p` のファイルを除いたもの。 -/
def Files.remove (files : Files) (p : String × String) : Files :=
  fun q => if q = p then none else files q

/-- **A run replaces a catalog** (`docs`, `docs-site`): the files the record of the earlier
catalog names (`recorded`: their places) are removed and the files of the new one are put in
place — unless one of all these places is a file the run reads, or a new file would take the
place of a file that is there and is not recorded; then nothing is removed or written
(`none`). Places are where the files really are, links resolved.

No program runs this definition: the shell (`write_all`, `prepare_out`) takes the decision in
its own code, all of it before the first file is removed. A removal or a move that the
operating system refuses afterwards, and files the shell makes under temporary names, are not
in this model.

意味: `docs` と `docs-site` が、以前のカタログを新しいカタログに置き換えたあとの、ファイルの内容。
以前のカタログの記録に挙がったファイル（`recorded`）を削除し、新しいファイルを置く。そのうちの
1 つでも、この実行が読むファイルの場所であるとき、または、記録に無い既存のファイルの場所に書くことに
なるときは、何も削除せず、何も書かない（「なし」）。場所は、リンクをたどった、実際の場所である。製品はこの定義を実行せず、同じ判断を自分のコードで行う。 -/
def replaceCatalog (input : String × String → Bool) (files : Files)
    (recorded : List (String × String)) (outs : List Output) : Option Files :=
  if (recorded.all fun p => !input p) &&
      outs.all fun o => !input o.place && ((files o.place).isNone || recorded.contains o.place)
  then some (outs.foldl Files.put (recorded.foldl Files.remove files))
  else none

/-- Removing files changes no other place. -/
theorem foldl_remove_other (ps : List (String × String)) (files : Files) (p : String × String)
    (h : p ∉ ps) : ps.foldl Files.remove files p = files p := by
  induction ps generalizing files with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2]
    simp [Files.remove, h.1]

/-- 題名: カタログを書き直しても、その実行が読むファイルと、以前のカタログの記録に無い既存のファイルは、どれも元の内容のままである

**Replacing a catalog changes no file the run reads and no file that is not in the
record of the earlier catalog.** There is no exception for generated files: a catalog
that `docs-site` reads is never the one it replaces.

変数:
* `input` — 場所ごとの、そのファイルをこの実行が読むかどうか。例: `docs-site` が読むカタログのデータなら真
* `files` — 書く前のファイルの内容
* `after` — 書いたあとのファイルの内容
* `recorded` — 以前のカタログの記録に挙がったファイルの場所
* `outs` — 新しいカタログのファイルの一覧
* `p` — 場所
* `content` — 書く前にその場所にあったファイルの内容 -/
theorem catalog_keeps_inputs (input : String × String → Bool) (files after : Files)
    (recorded : List (String × String)) (outs : List Output)
    (h : replaceCatalog input files recorded outs = some after) :
    (∀ p, input p = true → after p = files p) ∧
      ∀ p content, files p = some content → p ∉ recorded → after p = some content := by
  unfold replaceCatalog at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.contains_iff_mem, Option.isNone_iff_eq_none] at hc
    have key : ∀ p, p ∉ recorded → p ∉ outs.map Output.place →
        outs.foldl Files.put (recorded.foldl Files.remove files) p = files p := by
      intro p hr ho
      rw [foldl_put_other outs _ p ho, foldl_remove_other recorded files p hr]
    refine ⟨fun p hp => key p ?_ ?_, fun p content hf hr => ?_⟩
    · intro hr
      rw [hc.1 p hr] at hp
      cases hp
    · intro ho
      obtain ⟨o, hom, rfl⟩ := List.mem_map.1 ho
      rw [(hc.2 o hom).1] at hp
      cases hp
    · rw [key p hr ?_, hf]
      intro ho
      obtain ⟨o, hom, rfl⟩ := List.mem_map.1 ho
      rcases (hc.2 o hom).2 with hn | hm
      · rw [hn] at hf; cases hf
      · exact hr hm
  · cases h

/-! ## Resource limits and interruption -/

/-- 題名: 外部のプログラムを起動しうる操作は、どれも時間の上限とメモリの上限のオプションを受け付ける

**プログラムを起動する操作は、どれも時間の上限とメモリの上限を受け付ける。** 証明の検査や
Lean の解釈を行う操作に、上限を指定できないものは無い（指定しなければ既定の上限が適用される:
`Cli.limits_default`）。

変数:
* `op` — 外部プログラムを起動しうる操作。例: 「要件検証」 -/
theorem limits_cover_programs (op : Operation) (h : programs op ≠ []) :
    Opt.timeLimit ∈ op.allowed ∧ Opt.memoryLimit ∈ op.allowed := by
  cases op <;> first | exact absurd rfl h | decide

/-- 題名: 許可された働きかけの列の前半部分は、どれも許可されている（途中で止まった実行も許可の範囲内である）

**途中で止まった実行が行ったことは、すべて許可の範囲内である。** 最後まで実行したときの
働きかけの列が許可されたものなら、そのどの前半部分も許可されたものである。したがって、資源の
上限で中断された実行も、許可された働きかけしか行っていない。たとえば、（ビルド領域の外の）手元のファイルへの書き込みで、
読み取る場所として名指したディレクトリそのもの（仕様、プロジェクト、比較対象、与えられた結果の各ディレクトリ）に書き込んだものは無く（その下の別のディレクトリを出力先に名指せば、そこには書く）、明示のオプションなしに
既存のファイルを置き換えたのは、生成ファイルを生成し直す操作が置き換えたときだけである
（削除は `removal_only` の範囲にある。ビルド領域への働きかけは `area_confined` の範囲にある）。

変数:
* `g` — 許可の根拠。例: 出力ディレクトリ `out` を指定した `verify` の呼び出しから作った許可の根拠
* `done` — 中断されるまでに行われた働きかけの列。例: 要件ファイルの読み取りと、証明検査プログラムの起動
* `rest` — 中断されなければ続けて行われたはずの働きかけの列。例: 報告ファイル `report.json` の作成 -/
theorem permitted_prefix (g : Grant) (done rest : List Effect)
    (h : Permitted g (done ++ rest)) : Permitted g done :=
  fun e he => h e (List.mem_append_left rest he)

end Flowtract.Effects
