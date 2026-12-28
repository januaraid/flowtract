/-!
# Flowtract.Provision — what `flowtract setup` does

`flowtract setup` makes the Lean toolchain of this release available on a computer that has none. The
Lean programs of Flowtract cannot run before that toolchain is there (they use its shared libraries),
so this decision cannot be taken by a Lean program started at that moment. It is taken here all the
same: the decision depends on a few yes-or-no facts only (`Facts`), so it is a finite table
(`rows`), which is written out once by Lean (`Flowtract.Provision.Table`) and built into `flowtract`. The
shell finds the facts, looks up the row (`Facts.index`), carries out the named steps and prints the
texts; it decides nothing of its own.

* What is fetched is one archive of the publisher of Lean, named here with its SHA-256 (`archive`), or,
  where elan is there, what `elan toolchain install` fetches.
* What is written is Flowtract's own directory for the user, or, through elan, the directory of this one
  toolchain among the toolchains of elan. No step writes the default toolchain, a start-up file of the
  shell or a project.
* What is removed is only what `setup` made (`foreign_kept`). The shell knows it by a file, the mark, that
  `setup` writes into every directory it makes. Anything else at the two places `setup` works in, and an
  archive of the user that lies there, is the fact `foreign`: then nothing is done and the user is told.
* The model of a computer (`Machine`) and of a step (`Step.run`) says what a step that succeeds leaves
  behind. That the programs behave so — curl, elan, the file system, the shell of Flowtract — is a trust
  boundary. A step that fails leaves the state of the steps before it: that is why the theorems speak
  about every beginning of a plan (`interrupted_recovers`, `never_incomplete`).

This module imports nothing, so that the table can be made without the rest of the specification.
-/

namespace Flowtract.Provision

/-- The toolchain of this release, as a `lean-toolchain` file names it.

意味: このリリースが使う Lean のツールチェーン。`lean-toolchain` のファイルの内容である。 -/
def toolchain : String := (include_str "../lean-toolchain").trimAscii.copy

/-- The systems the publisher's archive is named for here; `other` is every other one.

意味: 計算機の種類。書庫を決めてある 3 つと、それ以外。 -/
inductive Platform where
  | windowsX64
  | linuxX64
  | macosArm64
  | other
  deriving DecidableEq, Repr

/-- An archive of the publisher of Lean: its file name, its SHA-256 and its size in bytes.

意味: Lean の発行元が配布する書庫。ファイル名、SHA-256、大きさ（バイト）。 -/
structure Archive where
  file : String
  sha256 : String
  bytes : Nat
  deriving DecidableEq, Repr

/-- **The archive of the toolchain for a system**, as the release page of the publisher lists it with
its SHA-256 (GitHub computes it when the file is uploaded).

意味: 計算機の種類ごとの、ツールチェーンの書庫。値は発行元のリリースのページにあるもの。 -/
def archive : Platform → Option Archive
  | .windowsX64 => some ⟨"lean-4.36.0-windows.tar.zst", "8b910f5395fe13b70f2f662831e3fdbd523686e4ec999919927b1c18b505b696", 615922273⟩
  | .linuxX64 => some ⟨"lean-4.36.0-linux.tar.zst", "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb", 607649028⟩
  | .macosArm64 => some ⟨"lean-4.36.0-darwin_aarch64.tar.zst", "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd", 637952376⟩
  | .other => none

/-- Where the archive is fetched from. -/
def Archive.url (a : Archive) : String :=
  "https://github.com/leanprover/lean4/releases/download/v4.36.0/" ++ a.file

-- the archives are those of the toolchain `lean-toolchain` names: who raises the version changes both
#guard toolchain == "leanprover/lean4:v4.36.0"

/-- What the shell finds before it acts.

意味: `setup` が、何かをする前に調べる事実。 -/
structure Facts where
  /-- The system the executable was built for. -/
  platform : Platform
  /-- 意味: Flowtract のコマンドが使うことになるツールチェーンがあり、その lean と lake が起動する。 -/
  ready : Bool
  /-- 意味: Flowtract のコマンドが使うことになるツールチェーンがあるが、起動せず、setup が置いたものでもない。 -/
  broken : Bool
  /-- 意味: elan のプログラムがある。 -/
  elan : Bool
  /-- 意味: elan が、この版のツールチェーンのディレクトリを（壊れていても）既に持っている。 -/
  elanHolds : Bool
  /-- 意味: Flowtract 自身の置き場所に、この版のディレクトリが（壊れていても）ある。 -/
  ownHolds : Bool
  /-- 意味: 作業用ディレクトリか、この版の置き場所に、setup が作ったのではないもの（渡された書庫を含む）がある。 -/
  foreign : Bool
  /-- 意味: 取得に使うプログラム curl がある。 -/
  curl : Bool
  /-- 意味: 利用者が、取得済みの書庫を `--archive` で渡した。 -/
  handed : Bool
  deriving DecidableEq, Repr

/-- One step of the plan.

意味: `setup` が行う手順の一つ。 -/
inductive Step where
  /-- 意味: `elan toolchain install` を、この版だけについて起動する。 -/
  | elanInstall
  /-- 意味: Flowtract 自身の作業用ディレクトリを新しく作り、印を付ける。中断した以前の setup が残したものがあれば、消してから作る。 -/
  | makeStaging
  /-- 意味: curl を起動して、決められた書庫を作業用ディレクトリに取得する。 -/
  | download
  /-- 意味: 書庫の SHA-256 が、決められた値と一致することを確かめる。違えば、ここで止まる。 -/
  | checkArchive
  /-- 意味: 確かめた書庫を、作業用ディレクトリの中に展開する。 -/
  | unpack
  /-- 意味: Flowtract 自身の置き場所にある、壊れたディレクトリを消す。 -/
  | removeDamaged
  /-- 意味: 展開したツールチェーンに印を付け、名前の変更で、置き場所に移す。 -/
  | place
  /-- 意味: 作業用ディレクトリを消す。 -/
  | cleanStaging
  deriving DecidableEq, Repr

/-- The outcome of the decision.

意味: `setup` の判断。何もしない、elan に取得させる、自分の置き場所に入れる、行えない、のいずれか。 -/
inductive Route where
  | nothing
  | elan
  /-- 意味: Flowtract 自身の置き場所に入れる。書庫を渡されたか、壊れたものを取り替えるか、で手順が変わる。 -/
  | own (handed damaged : Bool)
  | unsupported
  | noDownloader
  /-- 意味: 使われることになるツールチェーンが壊れていて、setup のものではないので、行わない。 -/
  | broken
  /-- 意味: setup が作ったのではないものを消すことになるので、行わない。 -/
  | foreign
  deriving DecidableEq, Repr

/-- **The decision.** A toolchain that can be used is left as it is. One that does not start and is not
`setup`'s own is left too, and named: the commands would go on finding it first. Otherwise: an archive the
user hands over is used; an elan that does not have the toolchain fetches it (its later uses then find it
too); else curl fetches the archive into Flowtract's own directory, if nothing foreign lies there.

意味: 事実から、行うことを決める。使えるツールチェーンがあれば何もしない。無ければ、渡された書庫、elan、curl の
順に選ぶ。elan の持つ壊れたディレクトリには触れない。自分の置き場所に、setup が作ったのではないものがあれば、
行わない。 -/
def route (f : Facts) : Route :=
  if f.ready then .nothing
  else if f.broken then .broken
  else if !f.handed && f.elan && !f.elanHolds then .elan
  else if (archive f.platform).isNone then .unsupported
  else if f.foreign then .foreign
  else if f.handed || f.curl then .own f.handed f.ownHolds
  else .noDownloader

/-- The steps of a route, in their order.

意味: 判断ごとの手順。書庫の確認は展開より前にあり、壊れたものを消すのは、新しいものを展開した後である。 -/
def Route.steps : Route → List Step
  | .elan => [.elanInstall]
  | .own handed damaged =>
    [.makeStaging] ++ (if handed then [] else [.download]) ++ [.checkArchive, .unpack] ++
      (if damaged then [.removeDamaged] else []) ++ [.place, .cleanStaging]
  | _ => []

/-- **The plan** of `setup`.

意味: `setup` が行う手順の並び。 -/
def plan (f : Facts) : List Step := (route f).steps

/-- Whether a route is a refusal: `setup` cannot do anything and says why. -/
def Route.refused : Route → Bool
  | .unsupported | .noDownloader | .broken | .foreign => true
  | _ => false

/-! ## The places and the computer -/

/-- A place on the computer.

意味: 計算機の中の場所。Flowtract 自身の置き場所、その作業用ディレクトリ、elan のこの版のツールチェーン、それ以外。 -/
inductive Place where
  | ownToolchain
  | staging
  | elanToolchain
  /-- 意味: それ以外の場所。既定のツールチェーンの設定、ほかの版のツールチェーン、シェルの起動ファイル、利用者のプロジェクトなど。 -/
  | elsewhere (path : String)
  deriving DecidableEq, Repr

/-- The places a step writes or removes something in.

意味: 手順が書き込む（または消す）場所。 -/
def Step.writes : Step → List Place
  | .elanInstall => [.elanToolchain]
  | .makeStaging | .download | .unpack | .cleanStaging => [.staging]
  | .checkArchive => []
  | .removeDamaged => [.ownToolchain]
  | .place => [.staging, .ownToolchain]

/-- Whether a step starts a program that communicates: `elan` or `curl`.

意味: 外部と通信するプログラム（elan か curl）を起動する手順かどうか。 -/
def Step.fetches : Step → Bool
  | .elanInstall | .download => true
  | _ => false

/-- Whether a step removes something that was there before it.

意味: 前からあるものを消す手順かどうか。 -/
def Step.removes : Step → Bool
  | .makeStaging | .removeDamaged | .cleanStaging => true
  | _ => false

/-- What is in the working directory.

意味: 作業用ディレクトリの状態。無い、setup が作ったのではないものがある、空、書庫がある、確かめた書庫がある、展開済み。 -/
inductive Staging where
  | absent
  | foreign
  | empty
  | fetched
  | checked
  | unpacked
  deriving DecidableEq, Repr

/-- What is at the place of a toolchain.

意味: ツールチェーンの置き場所の状態。無い、壊れている、そろっている。 -/
inductive Held where
  | nothing
  | damaged
  | complete
  deriving DecidableEq, Repr

/-- The part of a computer `setup` is about.

意味: `setup` に関わる、計算機の状態。 -/
structure Machine where
  platform : Platform
  /-- 意味: elan のプログラムがある。 -/
  elan : Bool
  /-- 意味: elan の、この版のツールチェーンの状態。 -/
  elanTool : Held
  /-- 意味: Flowtract 自身の置き場所の状態。 -/
  ownTool : Held
  /-- 意味: Flowtract 自身の置き場所にあるものを、setup が作った。 -/
  ownMade : Bool
  /-- 意味: コマンドが先に見つけるツールチェーンが、起動せず、setup のものでもない。 -/
  broken : Bool
  /-- 意味: 検索パスにある lean が、そろったこの版のツールチェーンのものである。 -/
  onPath : Bool
  /-- 意味: curl がある。 -/
  curl : Bool
  /-- 意味: 作業用ディレクトリの状態。 -/
  staging : Staging
  /-- 意味: それ以外の場所にあるもの（場所の名前から内容への対応）。 -/
  elsewhere : String → String

/-- What the shell finds on a computer; `handed`: an archive is handed over.

意味: 計算機の状態から、`setup` が見つける事実。 -/
def Machine.facts (m : Machine) (handed : Bool) : Facts where
  platform := m.platform
  ready := !m.broken && (m.elanTool == .complete || m.ownTool == .complete || m.onPath)
  broken := m.broken
  elan := m.elan
  elanHolds := m.elanTool != .nothing
  ownHolds := m.ownTool != .nothing
  foreign := m.staging == .foreign || (m.ownTool != .nothing && !m.ownMade)
  curl := m.curl
  handed := handed

/-- What a step that succeeds leaves behind, whatever was there: `makeStaging` and `removeDamaged` would
remove foreign things too, which is why the plan must not have them then (`foreign_kept`). The archive a user hands over counts as fetched as soon
as the working directory is there: it is read where it lies.

意味: 成功した手順が、計算機をどう変えるか。前の手順が済んでいなければ、展開も配置も起こらない。 -/
def Step.run (handed : Bool) (m : Machine) : Step → Machine
  | .elanInstall => { m with elanTool := .complete }
  | .makeStaging => { m with staging := if handed then .fetched else .empty }
  | .download => { m with staging := .fetched }
  | .checkArchive => if m.staging = .fetched then { m with staging := .checked } else m
  | .unpack => if m.staging = .checked then { m with staging := .unpacked } else m
  | .removeDamaged => if m.ownTool = .damaged then { m with ownTool := .nothing } else m
  | .place =>
    if m.staging = .unpacked ∧ m.ownTool = .nothing then { m with ownTool := .complete, ownMade := true, staging := .empty } else m
  | .cleanStaging => { m with staging := .absent }

/-- The steps one after the other.

意味: 手順の並びを順に行ったあとの、計算機の状態。 -/
def run (handed : Bool) (m : Machine) (steps : List Step) : Machine :=
  steps.foldl (Step.run handed) m

/-- A run of `setup` in which every step succeeds.

意味: すべての手順が成功した `setup` の後の、計算機の状態。 -/
def setup (m : Machine) (handed : Bool) : Machine := run handed m (plan (m.facts handed))

/-- A run of `setup` that is stopped after its first `n` steps.

意味: 最初の `n` 個の手順だけを行って止まった `setup` の後の、計算機の状態。 -/
def stopped (m : Machine) (handed : Bool) (n : Nat) : Machine := run handed m ((plan (m.facts handed)).take n)

/-! ## What is proved -/

/-- 題名: 使えるツールチェーンが既にあれば、setup は何もしない

**What is there is not fetched again**: with a toolchain that can be used, the plan is empty. -/
theorem nothing_when_ready (f : Facts) (h : f.ready = true) : plan f = [] := by
  simp [plan, route, h, Route.steps]

/-- 題名: setup の手順が空になるのは、使えるツールチェーンが既にあるか、行えないと答えるときに限る

**No silent omission**: an empty plan without a toolchain is a refusal. -/
theorem plan_nil_iff (f : Facts) : plan f = [] ↔ f.ready = true ∨ (route f).refused = true := by
  unfold plan route
  split
  · simp_all [Route.steps]
  · repeat' split
    all_goals simp_all [Route.steps, Route.refused]

/-- 題名: setup が行えないと答えるのは、使えるツールチェーンが無く、次のどれかのときに限る。書庫を決めていない種類の計算機で、elan に取得させられない（書庫を渡されたか、elan が無いか、elan がこの版のディレクトリを既に持つ）。取得するプログラムも渡された書庫も無い。setup のものではないツールチェーンが壊れている。setup が作ったのではないものが、作業する場所にある

**When `setup` refuses.** -/
theorem refused_only (f : Facts) (h : (route f).refused = true) :
    f.ready = false ∧ ((f.platform = .other ∧ (f.handed = true ∨ f.elan = false ∨ f.elanHolds = true)) ∨ f.broken = true ∨ f.foreign = true ∨
      (f.curl = false ∧ f.handed = false ∧ (f.elan = false ∨ f.elanHolds = true))) := by
  have hp : (archive f.platform).isNone = true → f.platform = .other := by cases f.platform <;> simp [archive]
  revert h
  unfold route
  cases he : f.elan <;> cases hh : f.elanHolds
  all_goals
    repeat' split
    all_goals simp_all [Route.refused]

/-- Every plan has one of these forms. -/
theorem steps_cases (f : Facts) :
    plan f = [] ∨ (plan f = [.elanInstall] ∧ f.elan = true ∧ f.elanHolds = false ∧ f.handed = false ∧ f.broken = false) ∨
      (f.ready = false ∧ f.broken = false ∧ f.foreign = false ∧ (archive f.platform).isSome = true ∧
        plan f = (Route.own f.handed f.ownHolds).steps) := by
  unfold plan route
  repeat' split
  all_goals simp_all [Route.steps, Option.isSome_iff_ne_none]

/-- 題名: setup の後には、行えないと答えたのでない限り、使えるツールチェーンがある

**A run that succeeds reaches its aim.** -/
theorem setup_ready (m : Machine) (handed : Bool) (h : (route (m.facts handed)).refused = false) :
    ((setup m handed).facts handed).ready = true := by
  rcases steps_cases (m.facts handed) with hp | ⟨hp, _, _, _, hb⟩ | ⟨hr, hb, _, _, hp⟩
  · rw [setup, hp]
    rcases (plan_nil_iff _).1 hp with h' | h'
    · exact h'
    · rw [h] at h'; cases h'
  · rw [setup, hp]
    simpa [run, Step.run, Machine.facts] using hb
  · rw [setup, hp]
    obtain ⟨p, e, et, ot, om, b, op, c, s, w⟩ := m
    simp only [Machine.facts] at hb
    subst hb
    cases ot <;> cases handed <;> first
      | (simp [Machine.facts] at hr; done)
      | simp [run, Route.steps, Step.run, Machine.facts]

/-- 題名: setup をもう一度行っても、何も取得せず、何も変えない

**Idempotence**: after a run that succeeds, the plan of the next one is empty, whether or not an
archive is handed over, and the computer stays as it is. -/
theorem setup_twice (m : Machine) (handed again : Bool) (h : (route (m.facts handed)).refused = false) :
    plan ((setup m handed).facts again) = [] ∧ setup (setup m handed) again = setup m handed := by
  have hr : ((setup m handed).facts again).ready = true := setup_ready m handed h
  have hp := nothing_when_ready _ hr
  exact ⟨hp, by rw [setup, hp]; rfl⟩

/-- 題名: setup のどの手順も、書くのは、Flowtract 自身の置き場所と作業用ディレクトリか、elan のこの版のツールチェーンだけである。elan のものに書くのは、elan があり、この版をまだ持っていないときに限る

**Where a plan writes.** -/
theorem writes_confined (f : Facts) (s : Step) (hs : s ∈ plan f) (p : Place) (hp : p ∈ s.writes) :
    p = .ownToolchain ∨ p = .staging ∨ (p = .elanToolchain ∧ f.elan = true ∧ f.elanHolds = false) := by
  rcases steps_cases f with h | ⟨h, h1, h2, _⟩ | ⟨_, _, _, _, h⟩
  · rw [h] at hs; cases hs
  · rw [h, List.mem_singleton] at hs
    subst hs
    simp only [Step.writes, List.mem_singleton] at hp
    exact .inr (.inr ⟨hp, h1, h2⟩)
  · rw [h] at hs
    have : s ≠ .elanInstall := by
      rintro rfl
      revert hs
      cases f.handed <;> cases f.ownHolds <;> decide
    cases s <;> simp_all [Step.writes]
    · rcases hp with rfl | rfl <;> simp

/-- What no step changes, and the only change of the toolchain of elan. -/
theorem run_keeps (handed : Bool) (steps : List Step) (m : Machine) :
    (run handed m steps).platform = m.platform ∧ (run handed m steps).elan = m.elan ∧
      (run handed m steps).curl = m.curl ∧ (run handed m steps).onPath = m.onPath ∧
      (run handed m steps).elsewhere = m.elsewhere ∧ (run handed m steps).broken = m.broken ∧
      ((run handed m steps).elanTool = m.elanTool ∨ (run handed m steps).elanTool = .complete) := by
  induction steps generalizing m with
  | nil => simp [run]
  | cons s t ih =>
    have hs : (Step.run handed m s).platform = m.platform ∧ (Step.run handed m s).elan = m.elan ∧
        (Step.run handed m s).curl = m.curl ∧ (Step.run handed m s).onPath = m.onPath ∧
        (Step.run handed m s).elsewhere = m.elsewhere ∧ (Step.run handed m s).broken = m.broken ∧
        ((Step.run handed m s).elanTool = m.elanTool ∨ (Step.run handed m s).elanTool = .complete) := by
      cases s <;> simp only [Step.run] <;> (try split) <;> simp
    obtain ⟨h1, h2, h3, h4, h5, hb, h6⟩ := ih (Step.run handed m s)
    obtain ⟨k1, k2, k3, k4, k5, kb, k6⟩ := hs
    refine ⟨h1.trans k1, h2.trans k2, h3.trans k3, h4.trans k4, h5.trans k5, hb.trans kb, ?_⟩
    rcases h6 with h6 | h6
    · rcases k6 with k6 | k6
      · exact .inl (h6.trans k6)
      · exact .inr (h6.trans k6)
    · exact .inr h6

/-- 題名: setup は、途中で止まっても、ほかの場所（既定のツールチェーン、ほかの版、シェルの起動ファイル、利用者のプロジェクト）と、使えるツールチェーンを変えない

**Non-interference**, for every beginning of the steps, so also for a run that is stopped: every other
place keeps its content, and a complete toolchain stays complete. -/
theorem others_kept (m : Machine) (handed : Bool) (n : Nat) :
    (stopped m handed n).elsewhere = m.elsewhere ∧ (stopped m handed n).onPath = m.onPath ∧
      (m.elanTool ≠ .nothing → (stopped m handed n).elanTool = m.elanTool) ∧
      (m.ownTool = .complete → (stopped m handed n).ownTool = .complete) := by
  unfold stopped
  obtain ⟨_, _, _, hp, hw, _⟩ := run_keeps handed ((plan (m.facts handed)).take n) m
  refine ⟨hw, hp, ?_, ?_⟩
  · intro he
    have hk : ∀ (steps : List Step) (k : Machine), .elanInstall ∉ steps → (run handed k steps).elanTool = k.elanTool := by
      intro steps
      induction steps with
      | nil => intro k _; rfl
      | cons s t ih =>
        intro k hn
        have hs : (Step.run handed k s).elanTool = k.elanTool := by
          cases s <;> simp only [Step.run] <;> (try split) <;> first | rfl | simp at hn
        exact (ih _ (fun h => hn (List.mem_cons_of_mem _ h))).trans hs
    refine hk _ m fun hmem => ?_
    have hmem := List.mem_of_mem_take hmem
    rcases writes_confined _ _ hmem .elanToolchain (by simp [Step.writes]) with h | h | ⟨_, _, h⟩
    · cases h
    · cases h
    · simp [Machine.facts, he] at h
  · intro ho
    have : plan (m.facts handed) = [] := by
      cases hb : m.broken <;> simp [plan, route, Machine.facts, ho, hb, Route.steps]
    rw [this]
    simpa [run] using ho

/-- 題名: setup は、途中で止まっても、setup が作ったのではないものを、作業用ディレクトリからも、この版の置き場所からも消さない

**Nothing foreign is removed**, for every beginning of the steps. -/
theorem foreign_kept (m : Machine) (handed : Bool) (n : Nat) :
    (m.staging = .foreign → (stopped m handed n).staging = .foreign) ∧
      (m.ownTool ≠ .nothing → m.ownMade = false →
        (stopped m handed n).ownTool = m.ownTool ∧ (stopped m handed n).ownMade = false) := by
  unfold stopped
  rcases steps_cases (m.facts handed) with h | ⟨h, _⟩ | ⟨_, _, hf, _, _⟩
  · rw [h, List.take_nil]; exact ⟨id, fun _ h => ⟨rfl, h⟩⟩
  · rw [h]
    rcases n with _ | n
    · exact ⟨id, fun _ h => ⟨rfl, h⟩⟩
    · simp only [List.take_succ_cons, List.take_nil, run, List.foldl_cons, List.foldl_nil, Step.run]
      exact ⟨id, fun _ h => ⟨trivial, h⟩⟩
  · simp only [Machine.facts, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      Bool.not_eq_false'] at hf
    exact ⟨fun h => absurd h hf.1, fun h h' => by rcases hf.2 with k | k <;> simp_all⟩

/-- 題名: setup の手順は、書庫を展開するより前に、必ず SHA-256 を確かめる。確かめる値は、書庫を決めてある種類の計算機ごとに決まっている

**Nothing unpacked unchecked**: before `unpack` in a plan there is `checkArchive`, and a plan with these
steps exists only for a system whose archive is named. -/
theorem checked_before_unpacked (f : Facts) (before after : List Step) (h : plan f = before ++ .unpack :: after) :
    .checkArchive ∈ before ∧ (archive f.platform).isSome = true := by
  rcases steps_cases f with h' | ⟨h', _⟩ | ⟨_, _, _, ha, h'⟩
  · rw [h'] at h; simp at h
  · rw [h'] at h
    cases before with
    | nil => simp at h
    | cons _ t => cases t <;> simp at h
  · refine ⟨?_, ha⟩
    rw [h'] at h
    have key : ∀ (l : List Step) (n : Nat), l[n]? = some .unpack →
        l ∈ [(Route.own true true).steps, (Route.own true false).steps, (Route.own false true).steps, (Route.own false false).steps] →
        .checkArchive ∈ l.take n := by
      intro l n hn hl
      have hlt : n < 8 := by
        rcases Nat.lt_or_ge n 8 with h | h
        · exact h
        · have : l.length ≤ 8 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> decide
          rw [List.getElem?_eq_none (by omega)] at hn
          cases hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> revert hn <;>
        (have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega) <;>
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := key (Route.own f.handed f.ownHolds).steps before.length (by rw [h]; simp) (by cases f.handed <;> cases f.ownHolds <;> simp)
    rwa [h, List.take_left] at this

/-- 題名: setup がどこで止まっても、Flowtract 自身の置き場所に、不完全なツールチェーンを新しく残さない

**Nothing half done at the place that is used**: after any beginning of the steps, a damaged directory
at Flowtract's own place was there before. -/
theorem never_incomplete (m : Machine) (handed : Bool) (n : Nat)
    (h : (stopped m handed n).ownTool = .damaged) : m.ownTool = .damaged := by
  unfold stopped at h
  have hk : ∀ (steps : List Step) (k : Machine), (run handed k steps).ownTool = .damaged → k.ownTool = .damaged := by
    intro steps
    induction steps with
    | nil => intro k h; exact h
    | cons s t ih =>
      intro k h
      have := ih _ h
      revert this
      cases s <;> simp only [Step.run] <;> (try split) <;> simp_all
  exact hk _ m h

/-- What `setup` makes is never foreign to a later one. -/
theorem run_not_foreign (handed : Bool) (steps : List Step) (m : Machine) (h : (m.facts handed).foreign = false) :
    ((run handed m steps).facts handed).foreign = false := by
  induction steps generalizing m with
  | nil => exact h
  | cons s t ih =>
    refine ih _ ?_
    revert h
    cases s <;> cases handed <;> simp only [Step.run, Machine.facts] <;> (try split) <;> simp_all

/-- Whether `setup` refuses does not depend on what is at Flowtract's own place. -/
theorem refused_own (f : Facts) (b : Bool) : (route { f with ownHolds := b }).refused = (route f).refused := by
  unfold route
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

/-- 題名: 途中で止まった setup は、もう一度行えば、使えるツールチェーンに至る

**Recovery**: whatever beginning of the steps was carried out, a new run from the state it left either
finds the toolchain or carries out all its steps to the end. -/
theorem interrupted_recovers (m : Machine) (handed : Bool) (n : Nat)
    (h : (route (m.facts handed)).refused = false) :
    ((setup (stopped m handed n) handed).facts handed).ready = true := by
  rcases steps_cases (m.facts handed) with hp | ⟨hp, _, _, _, hb⟩ | ⟨hr, hb0, hf, _, _⟩
  · rw [stopped, hp, List.take_nil]
    exact setup_ready m handed h
  · rw [stopped, hp]
    cases n with
    | zero => exact setup_ready m handed h
    | succ n =>
      have hr : ((Step.run handed m .elanInstall).facts handed).ready = true := by
        simpa [Step.run, Machine.facts] using hb
      simp only [List.take_succ_cons, List.take_nil, run, List.foldl_cons, List.foldl_nil]
      rw [setup, nothing_when_ready _ hr]
      exact hr
  · obtain ⟨h1, h2, h3, h4, _, hb, h6⟩ := run_keeps handed ((plan (m.facts handed)).take n) m
    have kf := run_not_foreign handed ((plan (m.facts handed)).take n) m hf
    unfold stopped
    generalize run handed m ((plan (m.facts handed)).take n) = k at *
    cases hk : (k.facts handed).ready with
    | true =>
      rw [setup, nothing_when_ready _ hk]
      exact hk
    | false =>
      refine setup_ready k handed ?_
      have : k.facts handed = { m.facts handed with ownHolds := (k.facts handed).ownHolds } := by
        rcases h6 with h6 | h6
        · have hr' : (k.facts handed).ready = (m.facts handed).ready := hk.trans hr.symm
          have hf' : (k.facts handed).foreign = (m.facts handed).foreign := kf.trans hf.symm
          simp only [Machine.facts, Facts.mk.injEq] at hr' hf' ⊢
          exact ⟨h1, hr', hb, h2, by rw [h6], trivial, hf', h3, trivial⟩
        · simp only [Machine.facts] at hb0 hk
          simp [hb, hb0, h6] at hk
      rw [this, refused_own, h]

/-! ## What is said -/

/-- The ends of `setup` other than success.

意味: `setup` が、目的を果たせずに終わる理由。 -/
inductive Failure where
  /-- 意味: この種類の計算機の書庫は決めていない。 -/
  | unsupported
  /-- 意味: 取得に使う curl が無い。 -/
  | noDownloader
  /-- 意味: 渡された書庫が読めない。 -/
  | archiveUnreadable
  /-- 意味: 渡された書庫の SHA-256 が違う。 -/
  | archiveWrong
  | elanFailed
  | downloadFailed
  /-- 意味: 取得した書庫の SHA-256 が違う。 -/
  | downloadWrong
  /-- 意味: 書庫の展開か、置き場所への書き込みに失敗した。 -/
  | writeFailed
  /-- 意味: 置き場所が決まらない（環境変数 `FLOWTRACT_HOME` が絶対パスでない、またはホームディレクトリが無い）。 -/
  | noPlace
  /-- 意味: 別の setup が動いている。 -/
  | busy
  /-- 意味: 時間の上限で止まった。 -/
  | stopped
  /-- 意味: setup が起動したプログラムが、メモリの上限で止まった。 -/
  | outOfMemory
  /-- 意味: 手順は済んだのに、使えるツールチェーンが見つからない。 -/
  | stillMissing
  /-- 意味: setup が作ったのではないものが、作業する場所にある。 -/
  | foreign
  /-- 意味: setup のものではないツールチェーンが壊れている。 -/
  | broken
  deriving DecidableEq, Repr

def Failure.all : List Failure :=
  [.unsupported, .noDownloader, .archiveUnreadable, .archiveWrong, .elanFailed, .downloadFailed,
   .downloadWrong, .writeFailed, .noPlace, .busy, .stopped, .outOfMemory, .stillMissing,
   .foreign, .broken]

/-- The name of a failure in the table and in the JSON answer. -/
def Failure.name : Failure → String
  | .unsupported => "unsupportedSystem"
  | .noDownloader => "noDownloader"
  | .archiveUnreadable => "archiveUnreadable"
  | .archiveWrong => "archiveWrong"
  | .elanFailed => "elanFailed"
  | .downloadFailed => "downloadFailed"
  | .downloadWrong => "downloadWrong"
  | .writeFailed => "writeFailed"
  | .noPlace => "noPlace"
  | .busy => "busy"
  | .stopped => "stopped"
  | .outOfMemory => "memoryLimit"
  | .stillMissing => "stillMissing"
  | .foreign => "foreign"
  | .broken => "broken"

/-- The exit code of a failure, in the classes of `Flowtract.Cli.exitCode`: 3 an input that cannot be used
(the archive the user handed over), 4 a system that is not supported, 5 anything else.

意味: 失敗の終了コード。渡された書庫が使えなければ 3、対応しない計算機は 4、ほかは 5。 -/
def Failure.exit : Failure → Nat
  | .unsupported => 4
  | .archiveUnreadable | .archiveWrong => 3
  | _ => 5

/-- What happened. In braces: places the shell fills in (`placeholders`). -/
def Failure.cause : Failure → String
  | .unsupported => "Flowtract names no archive of Lean for this system (named are Windows x86_64, Linux x86_64 and macOS arm64)"
  | .noDownloader => "the program curl, which fetches the archive, was not found"
  | .archiveUnreadable => "the archive {archive} could not be read ({detail})"
  | .archiveWrong => "the archive {archive} is not the one this release names: its SHA-256 is {detail}, and {sha256} is expected for {file}"
  | .elanFailed => "elan did not install the toolchain ({detail})"
  | .downloadFailed => "the archive could not be fetched ({detail})"
  | .downloadWrong => "what was fetched is not the archive this release names: its SHA-256 is {detail}, and {sha256} is expected for {file}; it was not unpacked"
  | .writeFailed => "the toolchain could not be put in place ({detail})"
  | .noPlace => "there is no directory to put the toolchain in: {detail}; nothing was fetched and nothing was written"
  | .busy => "another flowtract setup is running for the same directory"
  | .stopped => "the time limit was reached; the working directory is left and the next flowtract setup clears it"
  | .outOfMemory => "the memory limit was reached by {detail}; if there is a working directory, the next flowtract setup clears it"
  | .stillMissing => "every step was carried out, and the toolchain is still not found ({detail})"
  | .foreign => "flowtract setup works at {detail}, and there is something there that it did not make, or the archive you named; nothing was removed and nothing was fetched"
  | .broken => "the Lean toolchain {toolchain} at {detail} is the one the commands of Flowtract find, and its programs lean and lake do not both start; flowtract setup did not put it there, so nothing was removed and nothing was fetched"

/-- What the user does about it. -/
def Failure.remedy : Failure → String
  | .unsupported => "Install elan (https://github.com/leanprover/elan) and run flowtract setup again: elan fetches the toolchain where the publisher has one for the system."
  | .noDownloader => "Install curl with the means of the system, or fetch {url} in another way and run flowtract setup --archive <that file>."
  | .archiveUnreadable => "Name the file as it was fetched from {url}, not unpacked."
  | .archiveWrong => "Fetch {url} again (a download that broke off has another SHA-256) and give that file."
  | .elanFailed => "See what elan said above. After a problem of the connection run flowtract setup again; or fetch {url} in another way and run flowtract setup --archive <that file>, which does not use elan."
  | .downloadFailed => "Check the connection (curl uses the proxy that HTTPS_PROXY names) and run flowtract setup again; or fetch {url} in another way and run flowtract setup --archive <that file>."
  | .downloadWrong => "Run flowtract setup again. If it happens again, something between this computer and the publisher changes the file (a proxy, for example): do not use the file, and fetch it over another connection."
  | .writeFailed => "Check that {home} can be written to and that about 3.5 GB are free there, or name another directory in the environment variable FLOWTRACT_HOME (for flowtract setup and for every later use), and run flowtract setup again."
  | .noPlace => "Give the environment variable FLOWTRACT_HOME an absolute path (the same for flowtract setup and for every later use), or remove it: then .local/share/flowtract in the home directory is used. Then run flowtract setup again."
  | .busy => "Wait until it has ended."
  | .stopped => "Run flowtract setup again with a larger --time-limit (seconds), or fetch {url} in another way and run flowtract setup --archive <that file>."
  | .outOfMemory => "Run flowtract setup again with a larger --memory-limit (megabytes), or without this option."
  | .stillMissing => "Run flowtract setup again; if it stays so, report it (https://github.com/januaraid/flowtract/issues) with this message."
  | .foreign => "Look at it and move it to another place if it is yours, or name another directory in the environment variable FLOWTRACT_HOME (for flowtract setup and for every later use); then run flowtract setup again."
  | .broken => "If elan installed it: `elan toolchain uninstall {toolchain}`. Otherwise install it again in the way it was installed, or take it off PATH. Then run flowtract setup again."

/-- 題名: 目的を果たさずに終わる setup は、どの理由でも、0 でない終了コードと、原因と、直し方を持つ

**Every failure has its cause and its remedy**, and never ends with 0 (or with 1 or 2, which mean
something else). -/
theorem failure_explained (x : Failure) :
    x ∈ Failure.all ∧ x.exit ∈ [3, 4, 5] ∧ x.cause ≠ "" ∧ x.remedy ≠ "" := by
  cases x <;> simp [Failure.all, Failure.exit, Failure.cause, Failure.remedy]

/-- The failure a refusal is reported as. -/
def Route.failure : Route → Option Failure
  | .unsupported => some .unsupported
  | .noDownloader => some .noDownloader
  | .foreign => some .foreign
  | .broken => some .broken
  | _ => none

/-- 題名: setup が何もせずに終わるとき、使えるツールチェーンが無ければ、必ず理由を述べる -/
theorem refusal_explained (r : Route) : r.refused = r.failure.isSome := by
  cases r <;> rfl

/-- What a step does, in words, before it is done: what is fetched from where, what is written where. -/
def Step.text : Step → String
  | .elanInstall => "start `elan toolchain install {toolchain}`: elan fetches the toolchain from the publisher of Lean over the network (about 650 MB) and writes it into its own directory of toolchains (about 3 GB); it checks no SHA-256 that Flowtract knows, and the default toolchain stays as it is"
  | .makeStaging => "make the working directory {staging} (and clear what an interrupted flowtract setup left there)"
  | .download => "start `curl` to fetch {url} ({size} MB) into the working directory"
  | .checkArchive => "compare the SHA-256 of the archive with {sha256}; stop if it differs"
  | .unpack => "unpack the archive in the working directory (about 3 GB)"
  | .removeDamaged => "remove the incomplete toolchain at {place}"
  | .place => "move the toolchain to {place}"
  | .cleanStaging => "remove the working directory"

/-- What is said when there is nothing to do. -/
def readyText : String := "The Lean toolchain {toolchain} is there: {found}. Nothing was fetched and nothing was changed."

/-- What is said after a run that carried out its steps. -/
def doneText : String := "The Lean toolchain {toolchain} is there now: {found}. No default toolchain, no start-up file of a shell and no project was changed."

/-- What is said when only the plan is shown (`--plan yes`). -/
def planText : String := "This is the plan of flowtract setup; nothing was fetched and nothing was written. Without --plan yes these steps are carried out."

/-- What a user does next where the toolchain is Flowtract's own: `lake` is not on the search path. -/
def nextOwn : String := "The commands of Flowtract find this toolchain themselves. For `lake`, where you call it yourself, put {bin} on the search path of the session."

/-- What is said where the directory was named in `FLOWTRACT_HOME`: later commands look for it there. -/
def homeNamed : String := "The environment variable FLOWTRACT_HOME names {home}: set it in every later session too, otherwise the commands of Flowtract do not find this toolchain."

/-- What is said about Git, which `lake update` needs, where it was not found. -/
def noGit : String := "git was not found: `lake` needs it to fetch the Lean package of Flowtract. flowtract setup does not install it (Windows: `winget install --id Git.Git`; macOS: `xcode-select --install`; Linux: the package manager of the system)."

/-! ## The table for the shell -/

/-- The systems in the order of the table. -/
def platforms : List Platform := [.windowsX64, .linuxX64, .macosArm64, .other]

/-- The number of a system in `platforms`. -/
def Platform.index : Platform → Nat
  | .windowsX64 => 0
  | .linuxX64 => 1
  | .macosArm64 => 2
  | .other => 3

/-- **The number of the row for the facts**: the system, then the eight facts as binary digits in the
order `ready`, `broken`, `elan`, `elanHolds`, `ownHolds`, `foreign`, `curl`, `handed`. The shell computes the same number.

意味: 事実から、表の行の番号を求める。シェルも同じ計算をする。 -/
def Facts.index (f : Facts) : Nat :=
  [f.ready, f.broken, f.elan, f.elanHolds, f.ownHolds, f.foreign, f.curl, f.handed].foldl (fun n b => 2 * n + b.toNat) f.platform.index

/-- All facts, in the order of their numbers. -/
def allFacts : List Facts :=
  let b := [false, true]
  platforms.flatMap fun p => b.flatMap fun r => b.flatMap fun x => b.flatMap fun e => b.flatMap fun eh =>
    b.flatMap fun oh => b.flatMap fun o => b.flatMap fun c => b.map fun g => ⟨p, r, x, e, eh, oh, o, c, g⟩

/-- **The table**: the decision for all facts.

意味: シェルに渡す表。すべての事実についての判断を、番号の順に並べたもの。 -/
def rows : List Route := allFacts.map route

/-- In a list whose elements have the numbers 0, 1, 2, … in its order, each stands at its number. -/
private theorem numbered {l : List Facts} (h : l.map Facts.index = List.range l.length) {f : Facts} (hf : f ∈ l) : l[f.index]? = some f := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hf
  have h := congrArg (fun m : List Nat => m[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range hi, Option.map_some, Option.some.injEq, e] at h
  rw [h, List.getElem?_eq_getElem hi, e]

/-- 題名: シェルが引く表の行は、どの事実についても、仕様の判断と同じである

**The table is the decision.** -/
theorem rows_index (f : Facts) : rows[f.index]? = some (route f) := by
  -- the numbers of the facts are 0, 1, 2, … in the order of the list
  have key : allFacts.map Facts.index = List.range allFacts.length := by decide +kernel
  have mem : f ∈ allFacts := by
    obtain ⟨p, r, x, e, eh, oh, o, c, g⟩ := f
    have hb (b : Bool) : b ∈ [false, true] := by cases b <;> decide
    have hp : p ∈ platforms := by cases p <;> decide
    unfold allFacts
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p, hp, r, hb r, x, hb x, e, hb e, eh, hb eh, oh, hb oh, o, hb o, c, hb c, g, hb g, rfl⟩
  rw [rows, List.getElem?_map, numbered key mem]; rfl

end Flowtract.Provision
