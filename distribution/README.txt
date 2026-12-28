Flowtract @VERSION@ for @TARGET@
====================================================================

This is a DEVELOPMENT BUILD (a pre-release) of Flowtract, built from the commit
@COMMIT@ of @GIT@ (tag @TAG@).
It is not a stable version. Flowtract is under development: the verification covers a part of
GoogleSQL, and nothing here is a statement that the product is correct. `flowtract describe`
prints what is supported; `flowtract assess` says how far a project of yours lies within it.

The executables are not code-signed (see "Unsigned executables" below).


What is in this directory
-------------------------

  bin/                     flowtract and the four programs it starts and expects beside it:
                           flowtract-model, flowtract-read, flowtract-translate, flowtract-verify
  lib/package/             the compiled modules of the Flowtract Lean package a verification reads, compressed;
                           `flowtract init` and `flowtract upgrade` place them in your Lean project
  examples/shop/           a fictional sample: the Lean projects with the requirements and proofs of
                           one table, for Dataform and for dbt, and the compiled artifacts of both
  skills/flowtract/        the Agent Skill: steps for an AI agent that works with Flowtract (copy the
                           directory to where your agent reads skills; `flowtract describe` is the
                           source of the rules, the skill only lists the steps)
  docs/                    the user guides, in Japanese (see "A project of your own")
  CHANGELOG.md             what changed since the earlier builds, and how to migrate a project
  VERSION                  where this build comes from, and its identification
  LICENSE, NOTICE          the licence of Flowtract (Apache License 2.0) and its copyright notice
  THIRD-PARTY-NOTICES.md   the third-party software in the executables
  licenses/                the licence texts of that software

Keep the directory together: `flowtract` finds the other programs in its own directory. The formal
specification of Flowtract is a package a Lean project requires; `lake update` fetches its source, and
the compiled modules in lib/package save compiling it (see "First run"). They were compiled from that source when
the release was built. Every verification compares what it loads with what `flowtract` was built with,
computes the semantics digest from it and checks the proofs again. To compile the package yourself instead, delete
.lake/packages/flowtract-formal/.lake/build in your project and run `lake build`. No administrator rights are needed. This is all of
Flowtract, except the Lean toolchain that `flowtract setup` fetches (next section).

If the script install.sh or install.ps1 of the release put it here, run the script again to change to
another version (--version, on Windows -Version) or to remove Flowtract (--uninstall, -Uninstall; with
--all, -All, the toolchain too). If you unpacked the archive yourself, unpack a new version beside this
one, and remove a directory to remove its version.


What you need besides this directory
------------------------------------

  * The Lean toolchain @TOOLCHAIN@ (about 3 GB on disk). Once, run

        flowtract setup --plan yes      # only shows what would be fetched and written
        flowtract setup

    If the toolchain is there already, nothing happens. If elan, the toolchain manager of Lean, is
    there, elan fetches it; otherwise the curl of the system fetches the archive of the Lean project
    from GitHub, and its SHA-256 is compared with the one built into this release before it is
    unpacked into `.local/share/flowtract/toolchains` in your home directory (or below the directory
    the environment variable FLOWTRACT_HOME names). No default toolchain, no start-up file and no
    project is changed. An interrupted setup is repeated by running it again. Without a connection:
    fetch the archive the plan names in another way and give it with --archive <file>.
    Every other operation fetches nothing: without the toolchain it ends with exit code 5 and names
    `flowtract setup`. Only `flowtract --help` and `flowtract --version` work before it.
  * For a Lean project (not for `flowtract assess`): Git, and the command `lake` of the toolchain. If you
    have no elan, `flowtract setup` prints the directory to put on the search path for `lake`.
    `flowtract verify` refuses a project whose file `lean-toolchain` names another toolchain.
  * To compile a pipeline of your own: Dataform or dbt. The sample comes with compiled artifacts.

Not needed: Rust, a C or C++ compiler, Bazel, a WebAssembly toolchain, Docker, WSL, Python.
Flowtract connects to nothing when it runs, except that `setup` starts elan or curl. The Lean build tool `lake`, which Flowtract starts
in your Lean project, fetches the packages that project requires and are not there yet.


Put it on the search path
-------------------------

Windows (PowerShell), for the current session:

    $env:Path = "<where you unpacked>\@TOP@\bin;$env:Path"
    flowtract --version

Linux and macOS (bash, zsh), for the current session:

    export PATH="<where you unpacked>/@TOP@/bin:$PATH"
    flowtract --version

(After the script of the release the directory is `current/bin` below `.local/share/flowtract` in
your home directory, or below FLOWTRACT_HOME; it stays the same when the version changes.)

To keep it, add the same directory to the search path of your user account (Windows: "Edit
environment variables for your account"; Linux and macOS: the start-up file of your shell).


First run: verify the sample
----------------------------

The sample is examples/shop: a fictional online shop. Each of the two Lean projects requires
the Flowtract Lean package of this release in its lakefile.toml:

    [[require]]
    name = "flowtract-formal"
    git = "@GIT@"
    rev = "@PACKAGE_TAG@"

(@PACKAGE_TAG@ is the tag that holds the Lean package of the release @TAG@ only. `flowtract init`
writes the same lines into a new project, and `flowtract upgrade` changes an existing project to
them.)

Copy examples/shop to a place of your own first if the unpacked directory should stay as it came.

Windows only, and required unless the directory lies very close to the root of a drive: Git
must be allowed long paths. `lake update` makes Git clone the Flowtract repository into
.lake\packages\flowtract-formal of the Lean project, and Git first checks out its default
branch, whose longest file path has 142 characters, before it switches to @PACKAGE_TAG@; and
with the default setting of Git for Windows a path of 260 characters or more fails with
"Filename too long". Allow them for the current PowerShell session:

    $env:GIT_CONFIG_COUNT = "1"; $env:GIT_CONFIG_KEY_0 = "core.longpaths"; $env:GIT_CONFIG_VALUE_0 = "true"

or, once and for your account:

    git config --global core.longpaths true

Windows (PowerShell):

    cd "<where you unpacked>\@TOP@\examples\shop"
    flowtract upgrade --project dataform\flowtract --apply yes   # places the compiled modules of the package
    cd dataform\flowtract
    lake update        # fetches the Flowtract Lean package at @PACKAGE_TAG@, writes lake-manifest.json
    cd ..\..
    flowtract verify --framework dataform --dialect googlesql --engine bigquery `
      --project dataform\flowtract --compiled artifacts\dataform\compile.json `
      --target flowtract-fixture.mart.valid_orders
    echo $LASTEXITCODE

Linux and macOS:

    cd "<where you unpacked>/@TOP@/examples/shop"
    flowtract upgrade --project dataform/flowtract --apply yes   # places the compiled modules of the package
    (cd dataform/flowtract && lake update)
    flowtract verify --framework dataform --dialect googlesql --engine bigquery \
      --project dataform/flowtract --compiled artifacts/dataform/compile.json \
      --target flowtract-fixture.mart.valid_orders
    echo $?

Expected: exit code 0 and a report whose first line begins

    VERIFICATION ESTABLISHED: every formal proposition of the requirement system of
    flowtract-fixture.mart.valid_orders (3) is proved, and so is the normal execution ...

Three business propositions and, in its own section, normal execution are reported as proved.
What that means, and what it does not mean, is in the report itself and in the README of the
repository. A run takes some tens of seconds: it compiles the Lean project again every time.

The same table from the three dbt compile results (after the same two steps for
dbt/flowtract):

    flowtract verify --framework dbt --dialect googlesql --engine bigquery
      --project dbt/flowtract --compiled artifacts/dbt/creation
      --compiled-incremental artifacts/dbt/incremental
      --compiled-full-refresh artifacts/dbt/full-refresh
      --target flowtract-fixture.mart.valid_orders

(one line; join the lines with ` on PowerShell and with \ elsewhere). The translation alone,
which is not a verification:

    flowtract translate --framework dataform --dialect googlesql --engine bigquery
      --project dataform/flowtract --compiled artifacts/dataform/compile.json
      --target flowtract-fixture.mart.valid_orders

`flowtract verify` builds the Lean project into a directory `.flowtract` inside that project
and leaves the project's own build directory `.lake/build` as it is. `lake update` wrote
`lake-manifest.json`, which records the exact commit of the Flowtract Lean package: keep that
file with a project of your own (commit it), so that everyone builds against the same package.


A project of your own
---------------------

A Lean project that Flowtract verifies has a `lean-toolchain` file with the line

    @TOOLCHAIN@

and the `[[require]]` entry shown above in its `lakefile.toml`. The revision it names must be
the release this `flowtract` comes from (`flowtract --version` prints the entry): `flowtract
verify` compares the semantics digest of the package the project is built against with its
own, and a difference never establishes a verification (exit code 3 or 4). When you install another
release of Flowtract, `flowtract upgrade --project <dir>` says what to change, and prints the
steps of migrating the project in the order in which to do them; CHANGELOG.md has the same steps
with examples. With `--apply yes` it makes the first change itself: `rev` in `lakefile.toml`, the
line `subDir` of the earlier form (deleted) and `lean-toolchain`. It also places the compiled modules
of the package; what was compiled for the earlier release is moved to `.lake/build-before-@VERSION@`
in .lake/packages/flowtract-formal, and you can delete it. A project of an earlier build
does not compile before the other steps are done, so do not start with `lake build`.

`flowtract init --out <dir> --name <Module>` writes a new project with these files (it replaces
nothing), places the compiled modules of the package in it and prints the next steps, from the first `lake update flowtract-formal` on. `flowtract
describe` lists the operations and the steps of the work, and `flowtract instruct` gives work
packages for writing requirements and proofs, for a person or an AI agent.

Files Flowtract reads have to be UTF-8. Windows PowerShell writes UTF-16 with `>`, has no `<`,
and changes characters outside ASCII in a pipe; run such commands through cmd, for example

    cmd /c "dataform compile --json > compiled.json"
    cmd /c "flowtract import-bq-schema Pipeline.inputs < metadata.json > new-inputs.lean"

CONFIDENTIAL CONTENT. What Flowtract writes contains your SQL, table and column names, schemas,
requirement texts and, with a counterexample, its data: saved results (`--save-result`), reports
and translations written with `--out`, the work package and the instructions of `flowtract
instruct`, the generated goals module (`Goals.lean`), and the catalog and its page. Check them
before you commit, share or publish them.

The user guides are in docs/, in Japanese only: verify-guide.md (how to write requirements and
proofs, verify, read the report, save results), translate-guide.md (the compiled artifacts, the
declared schemas, the supported SQL) and assess-guide.md (how far an existing project lies within the
supported range, before anything is written). Other files they name are in the repository, at the tag of
this release (@GIT@/tree/@TAG@).

The README of the repository (@GIT@/blob/@TAG@/README.md) is the English account.
`flowtract describe` prints the commands, the exit codes, the supported SQL and the rules of the work.


Unsigned executables
--------------------

The executables are not code-signed, and on macOS they are not notarized.

  * macOS: a file downloaded with a web browser gets a quarantine mark, and macOS then refuses
    to start an unsigned program from it ("cannot be opened because the developer cannot be
    verified" or similar). A download with `curl` in a terminal does not get the mark:

        curl -sSfLO @GIT@/releases/download/@TAG@/flowtract-@VERSION@-macos-arm64.tar.gz
        tar -xzf flowtract-@VERSION@-macos-arm64.tar.gz

    The script install.sh uses curl too. If you downloaded with a browser, you can take the mark off
    this one directory, after you have compared the checksum:
    xattr -dr com.apple.quarantine "flowtract-@VERSION@-macos-arm64"
    Do not switch Gatekeeper off for the whole system.
  * Windows: SmartScreen may warn about a program it does not know when a downloaded file is
    started from Explorer; programs started from a terminal are normally not stopped. A zip
    file downloaded with a browser carries a mark that `Expand-Archive` passes on to the files;
    `Unblock-File` on the zip file before unpacking takes it off.

Compare the checksum before you run anything: the release page has, next to each archive, a
file `<archive>.sha256` and the list SHA256SUMS.

    Windows:  (Get-FileHash <archive> -Algorithm SHA256).Hash.ToLower()
    Linux:    sha256sum -c <archive>.sha256
    macOS:    shasum -a 256 -c <archive>.sha256

A checksum from the same page shows that the download is complete and is the file that was
published; it does not show who built it.


Problems and feedback
---------------------

Issues: @GIT@/issues  (the tracker is public: no real business data, SQL or internal names;
see docs/feedback-guide.md of the repository). Flowtract has no telemetry and reports nothing.
