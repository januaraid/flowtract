import Flowtract.Words
import Flowtract.Words.Review
import Flowtract.Setup
import Flowtract.Effects
import Flowtract.Assist

/-! # Flowtract.Words.Setup — words for `flowtract init`, `flowtract upgrade` and the description of the work

Written after reading the definitions of `Flowtract.Setup`, of the effect `Effects.Effect.amendProject`
and of the fields of the description of the work (`Flowtract.Assist`). -/

namespace Flowtract.Words
open Flowtract

section
open Flowtract.Setup

reading_noun suRelease : "実行ファイルのリリース"
  note "実行ファイルが知っている自身のリリース。製品のリリースのタグ（ソースからのビルドでは無い）と、ビルドに使った Lean のツールチェーン。" := Release
reading_phrase suReleaseTag (r : Release) : "{r}のタグ（ソースからのビルドでは値なし）" := r.tag
reading_phrase suReleaseToolchain (r : Release) : "{r}の Lean のツールチェーン" := r.toolchain
reading_noun suDefaultRoot : "モジュールの根の既定の名前（Pipeline）" := defaultRoot
reading_phrase suInitFiles (r : Release) (root : String) : "{r}について、モジュールの根の名前を{root}として init が書くファイル（相対パスと内容の組）の一覧"
  note "flowtract.toml、lakefile.toml（リリースの形式パッケージを要求する）、lean-toolchain、.gitignore と、空の一覧を持つ 4 つのモジュール。" := initFiles r root
reading_noun suInitBlockers : "出力先が既に Lake のプロジェクトであることを示すファイル（lakefile.lean と lake-manifest.json）"
  note "init が書くファイルには含まれず、一つでも存在すれば init は何も書かない。" := initBlockers
reading_phrase suInitNeed (r : Release) (root : String) : "{r}について、根の名前を{root}としたとき、init が有無を確かめるパスの一覧"
  note "init が書くファイルと、lakefile.lean と lake-manifest.json。" := initNeed r root
reading_noun suAnswer : "init や upgrade の答え"
  note "終了コード、標準出力の文、標準エラーの 1 行、書くファイル（相対パスと内容の組）の一覧。" := Answer
reading_phrase suAnswerFiles (a : Answer) : "{a}が書くファイルの一覧" := a.files
reading_phrase suInitAnswer (r : Release) (inv : Cli.Invocation) (existing : List String) (found : Found) :
    "{r}の実行ファイルが、既にあるパスを{existing}、モジュールの置き場所の調査結果を{found}として{inv}に返す init の答え" := initAnswer r inv existing found
reading_noun suProjectFiles : "upgrade がプロジェクトで見つけたもの"
  note "lakefile.toml と lean-toolchain の内容（無ければ値なし）と、lakefile.lean があるかどうか。" := ProjectFiles
reading_phrase suLakefileToml (p : ProjectFiles) : "{p}のうち lakefile.toml の内容"
  note "ファイルが存在しなければ値なし。" := p.lakefileToml
reading_phrase suUpgradeAnswer (r : Release) (inv : Cli.Invocation) (p : ProjectFiles) (found : Found) :
    "{r}の実行ファイルが、{p}について、モジュールの置き場所の調査結果を{found}として{inv}に返す upgrade の答え" := upgradeAnswer r inv p found
reading_phrase suLinesOf (s : String) : "{s}を改行で区切った行の一覧"
  note "行末の復帰文字（CR）は、その行に残る。" := linesOf s
reading_phrase suTextOf (ls : List String) : "{ls}を改行で結合した文字列" := textOf ls
reading_noun suEdit : "行の変更"
  note "何行目（0 から数える）を、どの行に変えるか、または消すか。" := Edit
reading_phrase suEditIdx (e : Edit) : "{e}が変える行の位置（0 から数える）" := e.idx
reading_phrase suEditNew (e : Edit) : "{e}のあとの行（消すなら値なし）" := e.new
reading_phrase suEdits (tag : String) (ls : List String) : "リリース{tag}に合わせるための、行{ls}への変更の一覧"
  note "形式パッケージの要求に rev の行があるときだけ、その rev の行をリリースのパッケージのタグ（lean-v…）にし、subDir の行を消す。rev の行が無ければ何も変えない。" := edits tag ls
reading_phrase suApplyEdits (es : List Edit) (ls : List String) : "行{ls}に変更{es}を当てた行の一覧"
  note "変更の無い行はそのまま、順も変えずに残る。" := applyEdits es ls
reading_phrase suKeyOf (l : String) : "行{l}のキー"
  note "行が キー = 値 の形なら、等号の前を前後の空白を除いて取り出したもの。それ以外の行（見出し、注釈、空行）では値なし。" := keyOf l
reading_phrase suOwnerOf (ls : List String) (i : Nat) : "行{ls}のうち、位置{i}の行が属する表の見出しの位置"
  note "その位置か、それより前にある、最後の見出しの行（[…] か [[…]]）の位置。そのような行が一つも存在しなければ値なし。" := ownerOf ls i
reading_phrase suIsFormalRequire (ls : List String) (h : Nat) : "行{ls}の位置{h}の見出しは、形式パッケージを要求する [[require]] である"
  note "その表の中に、name = \"flowtract-formal\" の行がある。" := isFormalRequire ls h = true

end

reading_noun suMigration : "移行の手順"
  note "以前のリリースのプロジェクトを、このリリースに移すための手順の一つ。" := Setup.Migration
reading_noun suMigrations : "移行の手順の一覧" := Setup.migrations
reading_phrase suMigrationLast (m : Setup.Migration) : "{m}が要る最後の開発ビルドの番号（どの更新にも要るなら値なし）" := m.last
reading_phrase suStepsFrom (build : Option Nat) : "開発ビルド{build}のプロジェクトに示す手順の一覧" := Setup.stepsFrom build
reading_noun suUpgradeFiles : "upgrade が書き換えてよいファイル（lakefile.toml と lean-toolchain）" := Effects.upgradeFiles
reading_phrase suAmendProject (project name : String) : "ディレクトリ{project}の Lean プロジェクトのファイル{name}を、更新した内容で置き換えること" :=
  Effects.Effect.amendProject project name
reading_noun suPackagePlace : "形式パッケージのコンパイル済みのモジュールを置くこと"
  note "init が作るプロジェクトと、--apply yes を付けた upgrade のプロジェクトの、パッケージのディレクトリに置く。" := Effects.EffectClass.packagePlace
reading_phrase suPlacePackage (project : String) : "ディレクトリ{project}の Lean プロジェクトに、形式パッケージのコンパイル済みのモジュールを置くこと" :=
  Effects.Effect.placePackage project
reading_noun suCompiledDir : "形式パッケージのコンパイルの結果のディレクトリ"
  note "プロジェクトのパッケージのディレクトリの中の flowtract-formal の、.lake/build。" := Setup.compiledDir
reading_noun suPartDir : "置く前に写しておくディレクトリ"
  note "写している途中で止まっても、写し終えたものと取り違えないための、別の名前。.lake/build-part。" := Setup.partDir
reading_phrase suAsideDir (tag : String) : "以前のコンパイルの結果を移す先（リリース{tag}に上げるとき）" := Setup.asideDir tag
reading_noun suFound : "モジュールの置き場所の調査結果"
  note "リリースに、置けるモジュールがあるかと、置く場所に関わるパスのうち、既にあるもの。" := Setup.Found
reading_phrase suFoundPresent (f : Setup.Found) : "{f}のうち、既にあるパスの一覧" := f.present
reading_noun suPlacement : "モジュールの置き方" := Setup.Placement
reading_phrase suPlacementInto (p : Setup.Placement) : "{p}で、モジュールを置くディレクトリ" := p.into
reading_phrase suPlacementAside (p : Setup.Placement) : "{p}で、先にあるディレクトリを移す先（移すものが無ければ値なし）" := p.aside
reading_phrase suAnswerPlace (a : Setup.Answer) : "{a}でのモジュールの置き方（置かないなら値なし）" := a.place
reading_noun suOperationInit : "プロジェクトを作る操作（init）" := Cli.Operation.init
reading_noun suOperationUpgrade : "プロジェクトを更新する操作（upgrade）" := Cli.Operation.upgrade
reading_noun suOptApply : "書き換えの同意のオプション" note "--apply。値は yes だけで、upgrade がファイルを書き換えるのは、これがあるときだけ。" := Cli.Opt.apply
reading_noun suOptModuleName : "モジュールの根の名前のオプション" note "--name。init が書くモジュールの根の名前。" := Cli.Opt.moduleName
reading_phrase suZipIdx {α : Type} (l : List α) : "{l}の各要素に、0 から数えた位置を添えた一覧" := l.zipIdx
reading_phrase suSublist {α : Type} (l m : List α) : "{l}は{m}の部分列である"
  note "後の一覧から、残す要素の順を保ったまま、いくつかの要素を取り除いて得られる一覧であること。" := l.Sublist m

reading_noun suDirective : "作業の規則" note "作業パッケージと describe が、作業の種類ごとに挙げる規則の一つ。" := Assist.Directive


reading_names Flowtract.Setup.init_writes_nothing_over : existing => "既存のパスの一覧", found => "置き場所の調査結果", inv => "呼び出し", "f" => "ファイル"
reading_names Flowtract.Setup.init_all_or_nothing : existing => "既存のパスの一覧", found => "置き場所の調査結果", inv => "呼び出し"
reading_names Flowtract.Setup.upgrade_without_apply_writes_nothing : found => "置き場所の調査結果", inv => "呼び出し", "p" => "見つけたプロジェクトのファイル"
reading_names Flowtract.Setup.upgrade_files_named : found => "置き場所の調査結果", inv => "呼び出し", "p" => "見つけたプロジェクトのファイル", "f" => "ファイル", text => "設定ファイルの内容", tag => "リリースのタグ"
reading_names Flowtract.Setup.upgrade_edits_named : tag => "リリースのタグ", ls => "設定ファイルの行", "e" => "行の変更", hd => "見出しの位置", "l" => "変える行"
reading_names Flowtract.Setup.upgrade_lakefile_keeps : es => "行の変更の一覧", ls => "設定ファイルの行"
reading_names Flowtract.Setup.upgrade_steps_complete : build => "プロジェクトの使う開発ビルドの番号", "m" => "手順", last => "手順の要る最後の開発ビルド", "n" => "番号"
reading_names Flowtract.Setup.textOf_linesOf : "s" => "文字列"
reading_names Flowtract.Setup.placement_keeps : tag => "リリースのタグ", newRevision => "版の変更の有無", "f" => "置き場所の調査結果", "p" => "置き方"
reading_names Flowtract.Setup.placed_permitted : "g" => "許可の根拠", project => "プロジェクトのディレクトリ", "r" => "リリース", "p" => "見つけたプロジェクトのファイル", found => "置き場所の調査結果"
reading_names Flowtract.Setup.init_places_fresh : existing => "既存のパスの一覧", found => "置き場所の調査結果", inv => "呼び出し", "p" => "置き方"
reading_names Flowtract.Setup.upgrade_places_keeping : found => "置き場所の調査結果", inv => "呼び出し", "p" => "見つけたプロジェクトのファイル", "q" => "置き方", text => "設定ファイルの内容", tag => "リリースのタグ"
reading_names Flowtract.Effects.place_only_init_upgrade : project => "プロジェクトのディレクトリ"
reading_names Flowtract.Effects.amend_only_upgrade_apply : project => "プロジェクトのディレクトリ", name => "ファイル名"

end Flowtract.Words
