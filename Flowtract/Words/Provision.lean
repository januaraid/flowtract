import Flowtract.Words
import Flowtract.Words.Setup
import Flowtract.Provision
import Flowtract.Effects

/-! # Flowtract.Words.Provision — words for `flowtract setup`

Written after reading the definitions of `Flowtract.Provision` and of `Effects.Effect.provision`. -/

namespace Flowtract.Words
open Flowtract Flowtract.Provision

reading_noun pvPlatform : "計算機の種類" note "Windows x86_64、Linux x86_64、macOS arm64 と、それ以外。" := Platform
reading_noun pvPlatformOther : "書庫を決めていない種類" := Platform.other
reading_noun pvArchive : "Lean の書庫" note "発行元が配布する書庫のファイル名、SHA-256、大きさ。" := Archive
reading_phrase pvArchiveOf (p : Platform) : "{p}のために決めてある書庫（決めていなければ値なし）" := archive p
reading_noun pvFacts : "setup が調べた事実" := Facts
reading_phrase pvReady (f : Facts) : "{f}で、使えるツールチェーンが既にある" := f.ready = true
reading_phrase pvElan (f : Facts) : "{f}で、elan がある" := f.elan = true
reading_phrase pvPlatformOf (f : Facts) : "{f}の計算機の種類" := f.platform
reading_phrase pvBroken (f : Facts) : "{f}で、使われることになるツールチェーンが壊れていて、setup のものでもない" := f.broken = true
reading_phrase pvForeign (f : Facts) : "{f}で、setup が作ったのではないものが、作業する場所にある" := f.foreign = true
reading_phrase pvReadyWhether (f : Facts) : "{f}で、使えるツールチェーンが既にあるかどうか" := f.ready
reading_phrase pvElanWhether (f : Facts) : "{f}で、elan があるかどうか" := f.elan
reading_phrase pvElanHolds (f : Facts) : "{f}で、elan がこの版のツールチェーンを既に持つかどうか" := f.elanHolds
reading_phrase pvCurl (f : Facts) : "{f}で、curl があるかどうか" := f.curl
reading_phrase pvHanded (f : Facts) : "{f}で、書庫を渡されたかどうか" := f.handed
reading_noun pvStep : "setup の手順" := Step
reading_noun pvElanInstall : "elan にこの版を取得させる手順" := Step.elanInstall
reading_noun pvCheckArchive : "書庫の SHA-256 を確かめる手順" := Step.checkArchive
reading_noun pvUnpack : "書庫を展開する手順" := Step.unpack
reading_noun pvRoute : "setup の判断" note "何もしない、elan に取得させる、Flowtract 自身の置き場所に入れる、行えない、のいずれか。" := Route
reading_phrase pvRouteOf (f : Facts) : "{f}についての setup の判断" := route f
reading_phrase pvRefused (r : Route) : "{r}は、行えないという答えである" := r.refused = true
reading_phrase pvRefusedWhether (r : Route) : "{r}が、行えないという答えかどうか" := r.refused
reading_phrase pvFailureOf (r : Route) : "{r}が述べる、行えない理由（行えるなら値なし）" := r.failure
reading_phrase pvPlan (f : Facts) : "{f}についての setup の手順の並び" := plan f
reading_noun pvPlace : "計算機の中の場所" := Place
reading_noun pvOwnToolchain : "Flowtract 自身の置き場所" := Place.ownToolchain
reading_noun pvStaging : "setup の作業用ディレクトリ" := Place.staging
reading_noun pvElanToolchain : "elan の、この版のツールチェーン" := Place.elanToolchain
reading_phrase pvWrites (s : Step) : "{s}が書き込む場所の一覧" := s.writes
reading_noun pvHeld : "ツールチェーンの置き場所の状態" := Held
reading_noun pvHeldNothing : "何も無い状態" := Held.nothing
reading_noun pvHeldDamaged : "壊れたものがある状態" := Held.damaged
reading_noun pvHeldComplete : "そろったツールチェーンがある状態" := Held.complete
reading_noun pvStagingState : "作業用ディレクトリの状態" := Staging
reading_noun pvStagingForeign : "setup が作ったのではないものがある状態" := Staging.foreign
reading_noun pvMachine : "計算機の状態" := Machine
reading_phrase pvFactsOf (m : Machine) (handed : Bool) : "{m}で setup が見つける事実（書庫を渡したかどうかは{handed}）" := m.facts handed
reading_phrase pvElanTool (m : Machine) : "{m}での、elan のこの版のツールチェーンの状態" := m.elanTool
reading_phrase pvOwnTool (m : Machine) : "{m}での、Flowtract 自身の置き場所の状態" := m.ownTool
reading_phrase pvOwnMade (m : Machine) : "{m}で、Flowtract 自身の置き場所にあるものを setup が作ったかどうか" := m.ownMade
reading_phrase pvStagingOf (m : Machine) : "{m}での、作業用ディレクトリの状態" := m.staging
reading_phrase pvOnPath (m : Machine) : "{m}で、検索パスの lean がこの版のものかどうか" := m.onPath
reading_phrase pvElsewhere (m : Machine) : "{m}での、それ以外の場所の内容" note "既定のツールチェーンの設定、ほかの版、シェルの起動ファイル、利用者のプロジェクトなど。" := m.elsewhere
reading_phrase pvSetup (m : Machine) (handed : Bool) : "{m}で、すべての手順が成功した setup の後の状態（書庫を渡したかどうかは{handed}）" := setup m handed
reading_phrase pvStopped (m : Machine) (handed : Bool) (n : Nat) : "{m}で、最初の{n}個の手順だけを行って止まった setup の後の状態（書庫を渡したかどうかは{handed}）" := stopped m handed n
reading_noun pvFailure : "setup が目的を果たせずに終わる理由" := Failure
reading_noun pvFailureAll : "setup が目的を果たせずに終わる理由の一覧" := Failure.all
reading_phrase pvExit (x : Failure) : "{x}によって setup が終わるときの終了コード" := x.exit
reading_phrase pvCause (x : Failure) : "{x}について述べる原因の文" := x.cause
reading_phrase pvRemedy (x : Failure) : "{x}について述べる直し方の文" := x.remedy
reading_noun pvRows : "シェルが引く表の行の並び" := rows
reading_phrase pvIndex (f : Facts) : "{f}から求める表の行の番号" := f.index
reading_phrase pvEffect (s : Step) : "{s}を行うこと" := Effects.Effect.provision s
reading_noun pvAsk : "見つけたツールチェーンの lean と lake に版を聞くこと" := Effects.Effect.askToolchain
reading_noun pvOperation : "ツールチェーンを用意する操作（setup）" := Cli.Operation.setup
reading_noun pvOptPlan : "手順を示すだけにするオプション" note "--plan。値は yes だけ。" := Cli.Opt.plan
reading_noun pvOptArchive : "取得済みの書庫を渡すオプション" note "--archive。" := Cli.Opt.archive

reading_names Flowtract.Provision.nothing_when_ready : "f" => "調べた事実"
reading_names Flowtract.Provision.plan_nil_iff : "f" => "調べた事実"
reading_names Flowtract.Provision.refused_only : "f" => "調べた事実"
reading_names Flowtract.Provision.setup_ready : "m" => "元の計算機", handed => "書庫指定"
reading_names Flowtract.Provision.setup_twice : "m" => "元の計算機", handed => "初回の書庫指定", again => "再実行の書庫指定"
reading_names Flowtract.Provision.writes_confined : "f" => "調べた事実", "s" => "手順", "p" => "場所"
reading_names Flowtract.Provision.others_kept : "m" => "元の計算機", handed => "書庫指定", "n" => "手順の数"
reading_names Flowtract.Provision.foreign_kept : "m" => "元の計算機", handed => "書庫指定", "n" => "手順の数"
reading_names Flowtract.Provision.checked_before_unpacked : "f" => "調べた事実", before => "展開前の手順", after => "展開後の手順"
reading_names Flowtract.Provision.never_incomplete : "m" => "元の計算機", handed => "書庫指定", "n" => "手順の数"
reading_names Flowtract.Provision.interrupted_recovers : "m" => "元の計算機", handed => "書庫指定", "n" => "手順の数"
reading_names Flowtract.Provision.failure_explained : "x" => "終わる理由"
reading_names Flowtract.Provision.refusal_explained : "r" => "判断"
reading_names Flowtract.Provision.rows_index : "f" => "調べた事実"
reading_names Flowtract.Effects.provision_only_setup : "g" => "許可の根拠", "s" => "手順"
reading_names Flowtract.Effects.setup_effects : dir => "ディレクトリ", name => "ファイル名", "g" => "許可の根拠", "e" => "作用"

end Flowtract.Words
