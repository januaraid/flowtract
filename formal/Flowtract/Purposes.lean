import Flowtract.Catalog

/-!
# Flowtract.Purposes — what the requirements of Flowtract are for

The purposes and goals of Flowtract itself, and the requirements each goal refers to
(`Catalog.Purpose`). The catalog shows this tree next to the requirements.

This is a reading aid written by the authors. It is **not** a requirement and it proves
nothing: that a goal refers to requirements whose propositions are proved does not mean
the goal is achieved, and that every requirement is referred to does not mean the
requirements are complete. A goal without requirements and a requirement without a goal
are shown as such; nothing is linked only to fill the tree. The relation "is for" is
neither a logical dependency nor a data flow.

Each entry says what it is (`kind`) and answers one question: the purpose says why, a
goal says which state is to be reached, a means says how that state is reached. A
requirement listed under a means is something that means needs in order to work; why it
is needed is the requirement's own `purpose` text, which is not repeated here.

The table of `docs/requirements.md` §7 is made from this file (`Help.Guides.purposes`). The titles
and descriptions are the authors'. A requirement that two means need is referred to by
both (REQ-16 under G4-3 and G5-1). REQ-48 (operating systems) is placed under goal G6 by
the owner's decision (2026-12-13, eighth directive); the means G6-2 and the adjusted
wording of G6 are the authors'.
-/

namespace Flowtract.Purposes

open Flowtract.Catalog

def goals : List Purpose := [
  { id := "P", kind := "purpose", title := "データパイプラインの品質を維持しながら、開発・検証の工数を削減する",
    description := { summary := "Dataform / dbt の BigQuery 変換について、テストの作成と実行、レビュー、検証にかかる工数を、品質を下げずに減らす。形式検証はそのための手段である。", notes := "工数の削減率は仮説であり、測定していない。" } },
  { id := "G1", kind := "goal", title := "要件を、厳密で機械的に検証できる形で定義できる", parent := "P",
    description := { summary := "要件の正本は Lean の形式仕様だけである。自然言語の要件文は管理しない。要件は最終テーブルごとに 1 つの体系として持ち、一部の条件だけを形式化した段階から使える。" } },
  { id := "G1-1", kind := "means", title := "要件を Lean の命題として書く", parent := "G1",
    description := { summary := "自然言語の要件文は読み方が分かれ、機械的に検証できない。外部の AI と人が、要件を Lean の命題として書く。Flowtract は、そのための材料を渡し、下書きを検査する。定義と依存の管理には Lean が備える仕組みを使い、Flowtract 独自の管理の仕組みを重ねて作らない。" },
    requirements := [{ id := "REQ-01" }, { id := "REQ-46" }, { id := "REQ-47" }] },
  { id := "G2", kind := "goal", title := "人が、要件の妥当性と網羅性を効率的にレビューできる", parent := "P",
    description := { summary := "要件が正しいか、不足が無いかは、形式証明では決まらない。人が判断するための材料を、推測を加えずに示す。Lean を読み書きできない人が、形式仕様が自分の求める要件どおりかを、自分で読んで判断できるようにする。" } },
  { id := "G2-1", kind := "means", title := "要件体系の全体を俯瞰できるように示す", parent := "G2",
    description := { summary := "プロジェクトの要件の全体を、Lean に書かれたとおりに、目的・目標・手段とのつながりとともに、要件カタログとして示す。無い情報は無いと示し、推測で補わない。", notes := "人が判断できるのは、読めたものについてだけである。" },
    requirements := [{ id := "REQ-03" }, { id := "REQ-51" }, { id := "REQ-55" }, { id := "REQ-56" }] },
  { id := "G2-2", kind := "means", title := "要件の変更の内容を、2 つの版の比較で示す", parent := "G2",
    description := { summary := "利用者が指定した 2 つの版の要件を比べ、追加・削除・変更を項目ごとに示す。", notes := "変わったところを見落とすと、変更後の要件はレビューされないままになる。", outOfScope := "比較は構造の違いを示すもので、検証の方式ではない。" },
    requirements := [{ id := "REQ-43" }] },
  { id := "G2-3", kind := "means", title := "個々の形式仕様を、Lean を読めない人が論理を追える言葉で示し、原文までたどれるようにする", parent := "G2",
    description := { summary := "形式命題を、元の命題と照合できた日本語の読み下し、構造の表、数式とともに示し、それぞれから Lean の原文までたどれるようにする。照合できない部分は、Lean の原文のまま示す。", notes := "読めなければ、レビューは形式化した者を信じることに置き換わる。読めない部分を原文のまま示すことは、レビューを妨げるだけだが、間違った読み下しは、誤った判断を生む。" },
    requirements := [{ id := "REQ-45" }, { id := "REQ-49" }] },
  { id := "G3", kind := "goal", title := "SQL とパイプラインが要件を満たすことを、形式的に検証できる", parent := "P",
    description := { summary := "試した入力だけでなく、前提を満たすすべての入力について、要件が成り立つことを証明で確かめる。検証するのは、現在の仕様にある形式化済みの条件のすべてで、対象は最終テーブルの依存閉包の全体である。証明は外部の AI か人が書き、Flowtract は、毎回、現在の入力から生成した証明目標に対して検査する。" } },
  { id := "G3-1", kind := "means", title := "検証に必要な入力を、公式のコンパイル成果物から忠実に取り込む", parent := "G3",
    description := { summary := "Dataform・dbt の公式 CLI が出力したコンパイル済みの成果物から、対象とその依存閉包の SQL と依存を読み取る。欠落や不一致は補わずに断る。", notes := "証明が実際のパイプラインについてのものであるためには、検証するものが、実際に動くものと同じでなければならない。", outOfScope := "ソースの取得、版の選択、コンパイルは、利用者と CI が行う。" },
    requirements := [{ id := "REQ-05" }, { id := "REQ-06" }, { id := "REQ-21" }, { id := "REQ-26" }] },
  { id := "G3-2", kind := "means", title := "SQL とパイプラインを、意味を保ったまま形式モデルに変換する", parent := "G3",
    description := { summary := "SQL を GoogleSQL の解析器で解析し、その結果を形式モデルに変換する。変換が受け付けた文について、変換が意味を保つことを、形式意味論の上で証明する（受け付けない文は、対応範囲外として断る）。SQL の式だけでなく、パイプラインの実行の意味論も形式化する。", notes := "証明するのは変換したものなので、変換が意味を変えれば、証明は実際のパイプラインについて何も言わない。" },
    requirements := [{ id := "REQ-07" }, { id := "REQ-32" }] },
  { id := "G3-3", kind := "means", title := "対応している範囲を定め、検証できないものを誤って受理しない", parent := "G3",
    description := { summary := "意味を定めていない処理を、近い意味や推測で置き換えて証明すると、誤った証明済みになる。外部のテーブルに求める性質は Lean に明示した前提として、意味の決まっていない外部の関数やモデルに仮定することは契約として書き、どちらも結果とともに示す。どちらも無い処理は断る。" },
    requirements := [{ id := "REQ-31" }, { id := "REQ-33" }, { id := "REQ-52" }, { id := "REQ-53" }] },
  { id := "G3-4", kind := "means", title := "形式命題と証明を、作った者に依らず、健全に検査する", parent := "G3",
    description := { summary := "証明と反例を作るのは外部の AI か人で、Flowtract は検査する。別の仕様や別の実装についての証明、別の命題の証明、仕様に無い前提に依る証明、不完全な証明、矛盾した前提からの証明は、要件を確かめていない。作った者の報告を根拠にせず、Lean のカーネルで検査する。" },
    requirements := [{ id := "REQ-04" }, { id := "REQ-08" }, { id := "REQ-13" }, { id := "REQ-18" }, { id := "REQ-23" }, { id := "REQ-24" }, { id := "REQ-25" }] },
  { id := "G3-5", kind := "means", title := "証明した定義を、製品でそのまま実行する", parent := "G3",
    description := { summary := "形式仕様の実行できる定義を、Lean の定義のまま製品で実行し、同じ判定を別の言語で実装し直さない。Lean で実行しない部分（入出力、プロセスの制御、描画）は、信頼境界として明示する。", notes := "形式仕様について証明したことが製品に当てはまるのは、製品が形式仕様の定義どおりに動くときだけである。" },
    requirements := [{ id := "REQ-22" }] },
  { id := "G3-6", kind := "means", title := "最終テーブルの出力の列を、仕様の述べる列と照合する", parent := "G3",
    description := { summary := "最終テーブルの列の名前・型・順序を仕様に書き、SQL がそのとおりの列を出力することを確かめる。", notes := "列の名前は、テーブルを読む人やシステムへの約束である。名前が変わったり入れ替わったりすると、値が正しくても、下流は誤った値を読む。" },
    requirements := [{ id := "REQ-50" }] },
  { id := "G4", kind := "goal", title := "形式検証によって、テストの工数を削減できる", parent := "P",
    description := { summary := "工数の削減は、要件の形式検証（G3）によって得られる。テストを減らせるのは、形式証明によって成立が確かめられた性質についてである。そのために、何が証明され、何をほかの方法で確かめる必要が残るかを明確にする（G4-3）。", outOfScope := "どのテストを減らすかは利用者が判断し、Flowtract は判定しない。", notes := "削減の効果は仮説であり、測定していない。" } },
  { id := "G4-3", kind := "means", title := "形式証明で確かめられた性質と、別に確かめる必要がある条件を、明確にする", parent := "G4",
    description := { summary := "テストを減らしてよいかどうかを判断するには、何が証明され、その証明が何を前提にし、どの前提を外部で確かめる必要があり、どの条件が形式化されていないかが分からなければならない。Flowtract は、その根拠を報告に示すところまでを受け持つ。", notes := "報告の要件は、G5-1 と同じものである。" },
    requirements := [{ id := "REQ-16" }] },
  { id := "G5", kind := "goal", title := "証明結果と、その範囲を、取り違えずに把握できる", parent := "P",
    description := { summary := "何が確かめられ、何が確かめられていないかを取り違えると、確かめていないものを信頼することになる。" } },
  { id := "G5-1", kind := "means", title := "証明結果を明確に報告する", parent := "G5",
    description := { summary := "形式化された条件の結果は、証明済み・未証明・反例ありのいずれかである。未証明の理由、依る前提、形式化されていない条件は、結果とは別に示す。報告は、何についての結果かを特定する情報を持つ。" },
    requirements := [{ id := "REQ-12" }, { id := "REQ-14" }, { id := "REQ-16" }] },
  { id := "G5-2", kind := "means", title := "反例を、理解できる形で示す", parent := "G5",
    description := { summary := "成り立たない場合は、何が反例かを示す。示すのは検査を通った反例だけで、形式モデルの上の反例を、実データの違反と取り違えない。" },
    requirements := [{ id := "REQ-11" }] },
  { id := "G5-3", kind := "means", title := "CI から、技術的な検証結果を利用できるようにする", parent := "G5",
    description := { outOfScope := "リリースしてよいかどうかの判断と承認は、外部の CI/CD と組織が受け持つ。", summary := "Flowtract は、技術的な検証結果を、終了コードと機械可読な結果で返す。" },
    requirements := [{ id := "REQ-17" }] },
  { id := "G6", kind := "goal", title := "実際の業務環境で、利用者の環境のまま、安全に使える", parent := "P",
    description := { summary := "実行時の安全性と、利用者の OS でそのまま使えることを扱う。", outOfScope := "証明の検査の健全性は G3 が受け持つ。" } },
  { id := "G6-1", kind := "means", title := "実行時の安全性を保つ", parent := "G6",
    description := { summary := "利用者のファイルを意図せず変更しない。Flowtract 自身は、外部と通信せず、実データにアクセスしない。ファイルを書くのは、指定された出力先と、プロジェクトをビルドする操作がプロジェクトの中に置くビルド領域（.flowtract）だけである。時間の上限はどの OS でも課し、メモリの上限は課せる OS で課す。上限で止まった実行は、証明済みとも反例ありとも扱わず、中断として終わる。", outOfScope := "利用者の Lean コードの副作用は制限せず、隔離された環境の用意は利用者の責任である。" },
    requirements := [{ id := "REQ-19" }, { id := "REQ-20" }, { id := "REQ-28" }, { id := "REQ-30" }] },
  { id := "G6-2", kind := "means", title := "利用者の OS のまま、追加の環境を求めずに動かす", parent := "G6",
    description := { summary := "業務で使う環境は利用者ごとに違い、別の OS の層やビルド環境の用意を求めると、使える場面が狭まる。Windows・macOS・Linux のそれぞれで、同じ解釈と同じ結果で動かす（公式に対応するのは、Windows x86_64、Linux x86_64、macOS arm64 である）。" },
    requirements := [{ id := "REQ-48" }, { id := "REQ-54" }] }]

/-- The structured description of Flowtract's own catalog (named by `project` in `flowtract.toml`).

意味: Flowtract 自身のカタログについての説明。何についての仕様かは `flowtract.toml` の `about` に書き、
ここには、レビューの状態、実装の状態、限界を役割ごとに分けて書く。 -/
def project : Describe.OverviewText := {
  notes := [.paragraph "ここに示す目的・目標・手段・要件・条件の文は、設計上の決定に基づいて作者が書いたもので、個々の要件の意味的なレビューは済んでいない。", .paragraph "条件の文と形式命題が合っているかどうか、条件に不足が無いかどうかは、確定していない。形式命題の無い条件は、そのことを示して載せている。", .paragraph "このカタログで定理とあるのは、形式仕様の定義どうしの関係を Lean が検査したという意味で、要件が妥当であると人が確認した、あるいは承認したという意味ではない。独立した AI によるレビューは、数学的な保証ではない。", .paragraph "このカタログが公開されていることは、要件の承認も製品の正しさの保証も意味しない。"]
  state := [.paragraph "製品の検証エンジンは、最初の版を実装した（操作 verify・check・instruct。実行時エラーが起きないことの証明目標と、利用者や外部の AI が書いた反例の候補の検査を含む。実装者の作業であり、承認されていない。動かした環境と回数は有限で、開発計画に記録している）。対応している SQL の範囲は狭く、増分更新のノードを含むパイプラインは断る。"]
  limits := [.paragraph "形式モデルで確認した反例が、実際の BigQuery で再現するとは限らない。", .paragraph "製品は、形式仕様の定義の多くをそのまま実行するが、製品の全体がここに示す要件を満たすことは、証明していない: 定義の周りのプログラム（ファイルの受け渡し、Lean の環境の読み取り、カーネルによる検査の呼び出し、SQL の解析器の実行）が正しいことは信頼境界であり、実装の証明義務は、どれも証明されていない。"] }

end Flowtract.Purposes
