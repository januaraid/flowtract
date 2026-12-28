import Flowtract.Adapter.Makers
import Flowtract.Adapter.Library
import Flowtract.Translate.Notices
import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt

/-!
# Flowtract.Verify.ReadingJa — Japanese for what the reading of the artifacts asks to confirm

The page lists the warnings of a saved result among the premises to confirm (`Viewer.reading_there`). A text without an entry here is
shown in English. The English of a key is the one of the tables of keys: if it is changed there alone, the build stops here.

意味: 成果物の読み取りが確認を求める英語の文の、日本語の訳。
-/

namespace Flowtract.Verify.ReportJa

open Flowtract.Adapter

/-- 意味: 設定のキーが伴う、確認する事実の文とその訳。 -/
def settingTexts : List (String × String) :=
  [ (Dbt.revokePremise,
     "パイプラインを実行するアカウントが、表かビューの権限を変えられること。dbt は、設定に無い権限を、フックが与えたものも含めて、取り消すことがある。その後のフック、後のモデル、読む人は、それを必要としないこと。失敗が起こるのは表に書き込んだ後で、dbt がその後に送るもの（フックなど）と、その表を読むモデルは、実行されなくなる。"),
    (Dbt.columnDocsPremise,
     "dbt は、表かビューに書き込んだ後で、記述された列の説明と、列のポリシータグを書き込む。policy_tags に書かれたタグを付け、書かれていない列のタグは無くす。保存された行は変わらないが、読む人に見える値は変わりうる。BigQuery がこれを受け付けることと、後のモデルを含む読む人が、列の値を、隠されずに読めることを、外部で確認する。"),
    (Dbt.functionDocsPremise,
     "関数を作った後に、dbt がその説明を書き込めること。BigQuery が関数についてこれを受け付けることは、確認していない。"),
    ("Where rights depend on these tags, the account that runs the pipeline can still read and write the table; a query over a wildcard table needs the same tags on all its tables.",
     "これらのタグによって権限が決まる場合に、パイプラインを実行するアカウントが、引き続きテーブルを読み書きできること。ワイルドカードテーブルへの問い合わせでは、対象のすべてのテーブルに同じタグが要る。"),
    ("The account that runs the pipeline may read the column unmasked: the policy tags of a column change what other queries are allowed to see, not the rows that are stored.",
     "パイプラインを実行するアカウントが、マスクされていない値を読めること。列のポリシータグが変えるのは、ほかの問い合わせに見える値であり、保存される行ではない。"),
    (historyPremise,
     "実行がこの表を変える直前に、ストリーミングで書き込まれた行が無いこと。enable_change_history があると、BigQuery は、最近ストリーミングで書き込まれた行に対する UPDATE、DELETE、MERGE を断る。"),
    ("The account that runs the pipeline may use the encryption key.",
     "パイプラインを実行するアカウントが、暗号鍵を使えること。"),
    ("Every query that reads this table has a condition that refers to the partitioning column only, among them the table's own incremental query, the statement that updates it and the SQL sent around it; a query without such a filter fails. Not every such condition is a partition filter. BigQuery was seen to refuse DATETIME_TRUNC(c, …) and CAST(c AS DATE) of a DATETIME column (DATE(c) was accepted), SAFE_CAST(c AS DATE) and SAFE.DATE(c) of a TIMESTAMP column (CAST and DATE were accepted) and RANGE_BUCKET(c, …).",
     "この表を読むどの問い合わせも、パーティションの列だけによる条件で絞り込んでいること。表自身の増分のクエリ、表を更新する文、その前後に送る SQL も含む。この条件の無い問い合わせは失敗する。このような条件が、どれも絞り込みと認められるわけではない。BigQuery が拒むことを観察したのは、DATETIME の列の DATETIME_TRUNC(c, …) と CAST(c AS DATE)（DATE(c) は受け付けた）、TIMESTAMP の列の SAFE_CAST(c AS DATE) と SAFE.DATE(c)（CAST と DATE は受け付けた）、RANGE_BUCKET(c, …) である。"),
    ("An existing table of this name has the same partitioning as declared here: BigQuery refuses to replace a table by one with another partitioning, and the run fails.",
     "同じ名前の表が既に在るなら、そのパーティションの分け方が、ここでの宣言と同じであること。分け方の違う表への置き換えは BigQuery が断り、実行は失敗する。"),
    ("An existing table of this name has the same clustering as declared here; otherwise replacing it can fail.",
     "同じ名前の表が既に在るなら、そのクラスタ化が、ここでの宣言と同じであること。違うと、置き換えが失敗することがある。"),
    ("The columns of the existing table are those of the query. Otherwise the tool fails (FAIL) or adds and removes columns of the table (EXTEND, SYNCHRONIZE), and the state after the run is another one.",
     "既に在る表の列が、クエリの列と同じであること。違うと、ツールは失敗するか（FAIL）、表の列を足し引きし（EXTEND、SYNCHRONIZE）、実行の後の状態は別のものになる。"),
    ("the SQL calls functions that the project defines; confirm that they were built from this state of the project before the model runs (`dbt build` builds them, `dbt run` does not), and, where a contract is declared for one, that it is what the contract says",
     "SQL は、プロジェクトが定義する関数を呼び出す。モデルを実行する前に、それらの関数が、プロジェクトのこの状態から作られていること（`dbt build` は作り、`dbt run` は作らない）。関数に契約が宣言されているなら、その関数が契約のとおりであること。"),
    ("Before it creates anything, dbt sends the query once more on its own (WHERE FALSE), to compare its columns with the contract, and this query ends without an error, also for a view, whose creation itself evaluates nothing.",
     "dbt は、表やビューを作る前に、列を契約（contract）と比べるために、クエリだけをもう一度送る（WHERE FALSE）。この問い合わせが、エラーにならないこと。作るときに何も評価されないビューでも、同じである。"),
    ("The account that runs the pipeline may change the access list of the other dataset.",
     "パイプラインを実行するアカウントが、もう一方のデータセットのアクセスの一覧を変えられること。"),
    ("The jobs of the model end within the configured time.",
     "モデルのジョブが、設定した時間の中で終わること。"),
    ("Every model this one reads, directly or through others, was built successfully in the same run; with on_error a model can be run although one it depends on failed, and then reads an old table.",
     "このモデルが直接または間接に読むどのモデルも、同じ実行の中で作成に成功していること。on_error があると、依存先のモデルが失敗してもこのモデルが実行されることがあり、そのとき古い表を読む。"),
    ("The additional view that dbt writes under the name without the version is none of the tables of the verified closure. If the model sets grant_access_to, the account may change the access list of that dataset for this view.",
     "dbt がバージョンの付かない名前で書く追加のビューが、検証した閉包のどの表でもないこと。モデルに grant_access_to があれば、アカウントが、このビューのために、そのデータセットのアクセスの一覧を変えられること。"),
    ("No reader uses the table while the run replaces it: when an existing table has another partitioning than declared here, dbt deletes it before it creates the new one. The number of partitions is within the limits of BigQuery.",
     "実行が表を置き換えている間に、表を読むものが無いこと。既に在る表のパーティションの分け方がここでの宣言と違うとき、dbt は、新しい表を作る前にそれを削除する。パーティションの数が、BigQuery の上限の中にあること。"),
    ("No reader uses the table while the run replaces it: when an existing table has another clustering than declared here, dbt deletes it before it creates the new one.",
     "実行が表を置き換えている間に、表を読むものが無いこと。既に在る表のクラスタ化がここでの宣言と違うとき、dbt は、新しい表を作る前にそれを削除する。"),
    ("The columns of the existing table are those of the query. Otherwise dbt fails (fail) or changes the columns of the table (append_new_columns, sync_all_columns), and the state after the run is another one.",
     "既に在る表の列が、クエリの列と同じであること。違うと、dbt は失敗するか（fail）、表の列を変え（append_new_columns、sync_all_columns）、実行の後の状態は別のものになる。"),
    ("The source is an external table: its rows are read from files or another system at the moment of the query. Whenever a statement reads it, they can be read, fit the declared columns, and stay the same while the statement runs.",
     "このソースは外部テーブルである。その行は、問い合わせの時点で、ファイルかほかのシステムから読まれる。文が読むときには、いつも、その行を読むことができ、宣言した列に合い、文を実行する間は変わらないこと。"),
    ("The table has a column with the name in field and exactly the declared data_type (date when none is written), among the columns of the query or those dbt adds; otherwise the creation of the table and of the intermediate table of every update fails. Flowtract gives the statement that creates the table to the analyzer with this clause, but does not compare the types itself.",
     "表に、field に書かれた名前で、宣言された data_type とちょうど同じ型（書かれていなければ date）の列が在ること。クエリの列でも、dbt が足す列でもよい。そうでないと、表の作成と、更新のたびの途中の表の作成が失敗する。Flowtract は、この句の付いた作成の文を解析器に渡すが、型を自分では比べていない。"),
    ("The table has the columns named here, among the columns of the query or those dbt adds, with types BigQuery can cluster by; otherwise the creation of the table and of the intermediate table of every update fails. Flowtract gives the statement that creates the table to the analyzer with this clause, but does not compare the types itself.",
     "表に、ここに書かれた名前で、BigQuery がクラスタ化に使える型の列が在ること。クエリの列でも、dbt が足す列でもよい。そうでないと、表の作成と、更新のたびの途中の表の作成が失敗する。Flowtract は、この句の付いた作成の文を解析器に渡すが、型を自分では比べていない。"),
    ("Nothing of the installed dbt reads this key: neither dbt itself, nor its adapter, nor a macro that runs when the table is written. It decides neither whether, nor when, nor from what the table is built, nor what is built. The examined versions (dbt-core " ++ Studied.Product.dbtCore.version ++ ", dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ") do not read it for a table, a view, a materialized view or an incremental model, but dbt may be another version 1, and the version of its adapter is not in the artifacts. What the compiled SQL took from the key is already in it.",
     "使っている dbt のどこも、このキーを読まないこと。dbt 自身も、そのアダプターも、表に書き込むときに動くマクロもである。このキーは、表を作るかどうか、いつ作るか、何から作るか、何を作るかを、どれも決めない。調べた版（dbt-core " ++ Studied.Product.dbtCore.version ++ "、dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ "）は、表、ビュー、マテリアライズドビュー、増分のモデルについて、このキーを読まない。ただし、使っている dbt は別の 1.x の版かもしれず、アダプターの版は成果物に書かれていない。コンパイル済みの SQL がこのキーから受け取ったものは、既にその SQL に入っている。"),
    (Dbt.laterKeyPremise,
     "使っている dbt のどこも、このキーを読まないこと。dbt 自身も、そのアダプターも、表に書き込むときに動くマクロもである。このキーは、表を作るかどうか、いつ作るか、何から作るか、何を作るかを、どれも決めない。調べた版（dbt-core " ++ Studied.Product.dbtCore.version ++ "、dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ "）は、表、ビュー、マテリアライズドビュー、増分のモデルについて、このキーを読まない。ただし、使っている dbt は別の 1.x の版かもしれず、アダプターの版は成果物に書かれていない。この名前は dbt 2 が定めているので、dbt 2 に上げると、キーの意味が変わる。dbt 2 の成果物では、値が空でなければ、Flowtract はこのキーを断る。"),
    ("Nothing of the installed dbt reads this key for this model: neither dbt itself, nor its adapter, nor a macro that runs when the table is written. It decides neither whether, nor when, nor from what the table is built, nor what is built. The examined versions (dbt-core " ++ Studied.Product.dbtCore.version ++ ", dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ") read it only for another kind of node (a seed, a snapshot, a function, a Python model or a test), but dbt may be another version 1, and the version of its adapter is not in the artifacts.",
     "使っている dbt のどこも、このモデルについて、このキーを読まないこと。dbt 自身も、そのアダプターも、表に書き込むときに動くマクロもである。このキーは、表を作るかどうか、いつ作るか、何から作るか、何を作るかを、どれも決めない。調べた版（dbt-core " ++ Studied.Product.dbtCore.version ++ "、dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ "）は、ほかの種類のノード（シード、スナップショット、関数、Python のモデル、テスト）でだけ、このキーを読む。ただし、使っている dbt は別の 1.x の版かもしれず、アダプターの版は成果物に書かれていない。"),
    ("The options, the partitioning and the clustering of the existing materialized view are those declared here; otherwise dbt leaves it as it is (continue) or fails (fail). With max_staleness or hours_to_expiration dbt finds a difference in every run after the creation, so that fail then always fails.",
     "既に在るマテリアライズドビューのオプション、パーティション、クラスタ化が、ここに宣言したものであること。そうでないと、dbt は、それをそのまま残す（continue）か、失敗する（fail）。max_staleness か hours_to_expiration が在ると、dbt は、作成の後のどの実行でも違いを見つけるので、fail なら必ず失敗する。"),
    ("BigQuery accepts the partitioning: a materialized view is partitioned like its base table. When the existing view has another partitioning, dbt creates it anew, and no reader uses it meanwhile.",
     "BigQuery がこの分け方を受け付けること。マテリアライズドビューは、元の表と同じように分ける。既に在るビューの分け方が違うと、dbt は作り直す。その間に、このビューを読むものが無いこと。"),
    ("When the existing view has another clustering, dbt creates it anew, and no reader uses it meanwhile.",
     "既に在るビューのクラスタ化が違うと、dbt は作り直す。その間に、このビューを読むものが無いこと。"),
    ("The table is read before the configured number of hours after its load has passed; then BigQuery deletes it.",
     "この表が読まれるのは、読み込みから、設定された時間がたつ前であること。その時間がたつと、BigQuery は表を消す。"),
    ("The seed is loaded without an error although this option is set: a seed is loaded into a table without partitions.",
     "このオプションが在っても、シードが失敗せずに読み込まれること。シードは、パーティションの無い表に読み込まれる。"),
    ("The seed was loaded successfully before the models that read it; with on_error a model can be run although one it depends on failed, and then reads an old table.",
     "シードが、それを読むモデルより前に、失敗せずに読み込まれていること。on_error が在ると、依存先が失敗してもモデルが実行されることがあり、そのときは古い表を読む。"),
    ("BigQuery accepts the partition expiration written here for this table; otherwise every creation of the table fails. The loss of rows itself is part of the formal model: rows can be gone after any statement, for each reader different ones. If the partitioning by a date or time column and the number of days are understood, these are the rows whose partition can have reached that age, the rows without a value in that column, and those outside the years 1960 to 2159; otherwise any rows.",
     "ここに書かれたパーティションの有効期限を、BigQuery がこの表について受け付けること。そうでないと、表の作成は毎回失敗する。行が消えることは、形式モデルに含まれている。どの文の後でも行が消えていることがあり、消えている行は読むものごとに違う。日付か時刻の列による分け方と日数が分かるときに消えうるのは、パーティションがその日数に達しうる行、その列に値の無い行、1960 年から 2159 年までの外の行である。分からないときは、どの行も消えうる。"),
    ("Every query of the pipeline and every reader of the results reads the table or view before its expiration; at that time BigQuery deletes it as a whole. The time therefore lies after the end of the run that writes the table. An incremental run does not extend it.",
     "パイプラインのどの問い合わせも、結果を読むどの利用者も、表かビューを、その有効期限より前に読むこと。期限が来ると、BigQuery は、その全体を削除する。したがって、期限は、表に書き込む実行が終わるより後である。増分の実行は、期限を延ばさない。"),
    ("dbt replaces the partitions by one copy job each. The formal model has all copy jobs of a run as one replacement of these partitions. To be confirmed: the existing table has the partitioning declared here and the columns of the query, in the same order, and every copy job of a run succeeds. No copy job of an earlier run, such as one that stopped, is still running when a run starts. While the copy jobs run, and after a run that stopped among them, some partitions are the new ones and the others the old ones. There a requirement about every partition by itself holds if it holds before and after the copy jobs; one about several partitions together, such as a total, keys that are unique in the whole table, or two days that agree, can be broken. The nodes of this pipeline that read the table wait for all copy jobs. Readers outside it can meet such a state, and what they see is not covered by the verification. The next run after such a stop is covered if the assumptions about the rows of the table before the run hold of such a state too; that is to be confirmed.",
     "dbt は、パーティションを、1 つにつき 1 つのコピーのジョブで置き換える。形式モデルは、1 回の実行のコピーのジョブすべてを、これらのパーティションをまとめて置き換える 1 つの処理として扱う。確認すること：既に在る表のパーティションの分け方がここでの宣言と同じで、列がクエリの列と、順序も含めて同じであること。実行のどのコピーのジョブも成功すること。途中で止まった実行などの、前の実行のコピーのジョブが、次の実行の始まる時に、まだ動いていないこと。コピーのジョブの実行中と、その途中で止まった実行の後では、新しいパーティションと古いパーティションが混ざる。そこでも、パーティション 1 つずつについての要件は、コピーの前と後で成り立つなら成り立つ。いくつかのパーティションにまたがる要件（合計、テーブル全体でのキーの一意性、2 つの日の一致など）は、崩れることがある。このパイプラインの、この表を読むノードは、すべてのコピーのジョブを待つ。パイプラインの外で読む人は、この状態を見ることがあり、そこで見えるものは検証の対象に含まれない。止まった後の次の実行は、実行の前の表の行についての前提が、この状態でも成り立つなら、検証の対象に含まれる。成り立つことは、確認すること。")]

/-- 意味: キーの表に無い、読み取りの警告の文とその訳。 -/
def warningTexts : List (String × String) :=
  [ (Translate.addedNotice,
     "このノードの送るスクリプトには、Flowtract が、行を変える文を書き加えることがある。期限で消えうる行の削除と、ほかの者も書くテーブルの写しである。このノードについては、分割ごとの更新が、新しい行の属する分割だけを置き換えることを、証明していない。書き加えた後の文の並びが、分岐に沿ったスクリプトのどの結果も許すことは、このノードが works_on_copy の警告にも挙がっていなければ、証明してある。それには、文と文の間か、条件とその先の文の間に、行が期限で消える結果も入る。消えるのは、スクリプト自身の書いた行（前の内容を持ち越すノードでは、自分のテーブルの行だけ）、スクリプトの前から在る自分のテーブルの行、期限の宣言された入力や前のノードの行である。行が消える結果については、同じ時点では、証明目標のどの文にとっても現在の時刻が同じであることを、証明せずに前提としている。このノードは、証明目標を見て確かめること。"),
    (Translate.copyNotice,
     "このノードの文は、プロジェクトのほかの要素も書くテーブルか、期限つきで宣言されたテーブルを書くことがあり、そのとき Flowtract は、文を写しの上で働かせる。または、このノードの依存先に、スクリプトの前の内容の形を Flowtract が知らない、期限つきのテーブルがある。このノードについては、証明目標の文の並びが、分岐に沿ったスクリプトのどの結果も許すことを、証明していない。文と文の間に行が期限で消えても、消えなくても、同じである。このノードは、証明目標を見て確かめること。"),
    (Translate.heldNotice,
     "このノードの文が、自分の文が書き、どのノードも作らないこのテーブルを、書く文のほかで読む。だから、実行の前にこのテーブルに何があるかは、入力である。対象の行は、それによりうる。実行の前にこのテーブルに何があるかを、Flowtract の外で確認すること。"),
    (Translate.aloneNotice,
     "このノードの文は、どのノードも作らないこのテーブルを書き、書いたものを読み返さない。書かれたままのスクリプトのどの結果も証明目標が許すことは、ノードの実行の間にほかの誰もこのテーブルを書かない場合についてだけ証明してある。そうであることを Flowtract の外で確認すること。そうでなければ、このノードについての結果は、証明目標の見直しによる。"),
    (Translate.jobsNotice,
     "このノードは、文をいくつものジョブに分けて送ることがある。書かれたままの文をジョブの順に行うどの結果も証明目標が許すことは、どのジョブのスクリプトも、説明書の挙げる形のどれかであるときに証明してある。そうであるかどうかを、Flowtract はまだ計算しない。ほかの形のスクリプトのあるノードについて証明してあるのは、Flowtract の読んだとおりの文のことである。そのノードは、証明目標を見て確かめること。"),
    (Dbt.headerPremise,
     "dbt は、一時的なモデルの sql_header を送らない。一時的なモデルの SQL を、それを使うモデルに埋め込むだけである。これは dbt 1 について調べた。dbt 2 については、一時的なモデルとは何かからの推論である。Flowtract の外で確認すること：この SQL が実行されることに頼るものが無いこと。dbt 2 では、dbt がそれを実行しないことも確認する。"),
    (pointerElsewherePremise,
     "dbt は、名前を挙げたモデルのほかに、版の付かないモデルの名前でビューを書き、このノードは、その名前のテーブルを読むか、その名前の関数を呼ぶ。Flowtract の外で確認すること：このノードが読むか呼ぶものが、検証したもの（宣言した入力、依存閉包の中の定義、または外部の契約が述べるもの）であり、そのビューが、それに取って代わらず、実行の間に変わらないこと。"),
    (Dbt.pointerNamePremise,
     "このモデルのほかに dbt が書くビューの名前を、プロジェクトのマクロ（generate_latest_version_pointer_alias）が決める。Flowtract は、そのマクロを読まない。Flowtract の外で確認すること：そのビューの名前が、検証する依存閉包が作るか読むテーブルの名前でも、呼ぶ関数の名前でもないこと。"),
    (Adapter.makerPremise .first,
     "このノードは、自分で、または読むビューや呼ぶ関数を通して、このものを使い、プロジェクトの、名前を挙げた要素が、同じ名前（大文字と小文字は区別せずに比べる）のものを作るか、変えるか、消す。その要素は、このノードの依存先に無い。その要素は、どのノードよりも先に動く。Flowtract の外で確認すること：その要素が残すものが、検証したもの（依存閉包の中の定義か、外部の契約が述べるもの）であること。"),
    (Adapter.makerPremise .ordered,
     "このノードは、自分で、または読むビューや呼ぶ関数を通して、このものを使い、プロジェクトの、名前を挙げた要素が、同じ名前（大文字と小文字は区別せずに比べる）のものを作るか、変えるか、消す。その要素は、このノードの依存先に無い。その要素は、このノードより先に動くが、ノードがそれを待つのは、アサーションを通してだけなので、その要素の中身は何も検証していない。Flowtract の外で確認すること：その要素が残すものが、検証したもの（依存閉包の中の定義か、外部の契約が述べるもの）であること。"),
    (Adapter.makerPremise .after,
     "このノードは、自分で、または読むビューや呼ぶ関数を通して、このものを使い、プロジェクトの、名前を挙げた要素が、同じ名前（大文字と小文字は区別せずに比べる）のものを作るか、変えるか、消す。その要素は、このノードの依存先に無い。その要素は、このノードより後に動く。初回には、使うものがまだ無く、2 回目からは、前の実行が残したものを使う。このように使うノードを依存閉包に持つ対象は断る。ノードより先に作り、依存を宣言すること。"),
    (Adapter.makerPremise .unknown,
     "このノードは、自分で、または読むビューや呼ぶ関数を通して、このものを使い、プロジェクトの、名前を挙げた要素が、同じ名前（大文字と小文字は区別せずに比べる）のものを作るか、変えるか、消す。その要素は、このノードの依存先に無い。どちらが先に動くかを、宣言された依存は決めていない。初回には、使うものが無いことがあり、2 回目からは、前の実行のものを使うことがある。このように使うノードを依存閉包に持つ対象は断る。その要素を、ノードの依存先として宣言すること。"),
    (Adapter.hiddenPremise,
     "プロジェクトの、名前を挙げた要素は、文字列からは分からないこと（実行時に作る文、手続きの呼び出し、プログラム、成果物に無い文）をする。それらは、このノードの依存先に無い。Flowtract の外で確認すること：初回も含めて、このノードが実行されるときには、いつも、それらのどれも、挙げたものやテーブルを、作っても、変えても、置き換えても、消してもおらず、この実行の書くものを見せるビューを、そこに残してもいないこと。または、依存を宣言し、文を書き出すこと。"),
    (Adapter.casePremise,
     "ノードはこのテーブルを読むか作り、プロジェクトの別のノードが、大文字と小文字だけが違う名前のテーブルを作る。BigQuery は、データセットを is_case_insensitive を付けて作っていなければ、2 つを別のテーブルとして扱う。付けて作っていれば、2 つのノードが書く 1 つのテーブルになる。Flowtract の外で確認すること：データセットが大文字と小文字を区別すること。または、一方の名前を変えること。"),
    (Adapter.writtenPremise true .first,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、どのノードよりも先に動く。行について仮定しているのは、仕様が入力テーブルについて述べることだけである。Flowtract の外で確認すること：初回も含めて、ノードがこのテーブルを読むときには、どの状態でも、いつも、宣言した列を持つテーブルが在り、それらの前提が成り立つこと。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise true .ordered,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより先に動くが、ノードがそれを待つのは、アサーションを通してだけなので、その要素の中身は何も検証していない。行について仮定しているのは、仕様が入力テーブルについて述べることだけである。Flowtract の外で確認すること：初回も含めて、ノードがこのテーブルを読むときには、どの状態でも、いつも、宣言した列を持つテーブルが在り、それらの前提が成り立つこと。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise true .after,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより後に動く。ノードは、前の実行が残したものを読み、初回には、その要素の関わらないものがもし在れば、それを読む。テーブルかビューを作るのがその要素だけなら、初回には何も無く、その実行は失敗する。この順序は、2 つの間に入る要素（在れば、要素の名前とともに挙げる）のすべてを動かす実行で成り立つ。選んだ要素だけの実行で、そのどれかを省くと、保たれないことがある。行について仮定しているのは、仕様が入力テーブルについて述べることだけである。Flowtract の外で確認すること：初回も含めて、ノードがこのテーブルを読むときには、どの状態でも、いつも、宣言した列を持つテーブルが在り、それらの前提が成り立つこと。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise true .after true,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより後に動くが、この名前を、ビューか外部テーブルにしうる。ノードは、2 回目の実行からは、前の実行が作ったものを通して読み、そのときに見えるものを読む。この実行が、ほかの所にもう書いた行も、その中に在りうる。初回には、この名前のものが無いことがあり、その実行は失敗する。行について仮定しているのは、仕様が入力テーブルについて述べることだけである。Flowtract の外で確認すること：初回も含めて、ノードがこのテーブルを読むときには、どの状態でも、いつも、宣言した列を持つテーブルが在り、それらの前提が成り立つこと。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise true .unknown,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。どちらが先に動くかを、宣言された依存は決めていない。ノードは、前の実行が残した行も、この実行が書く行も、その要素の文と文の間の状態も、読みうる。テーブルかビューを作るのがその要素だけなら、初回には何も無く、その実行は失敗する。行について仮定しているのは、仕様が入力テーブルについて述べることだけである。Flowtract の外で確認すること：初回も含めて、ノードがこのテーブルを読むときには、どの状態でも、いつも、宣言した列を持つテーブルが在り、それらの前提が成り立つこと。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise false .first,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、どのノードよりも先に動く。Flowtract の外で確認すること：ノードが読むときも、実行の終わりにも、テーブルの行が、依存閉包のノードの作ったものであること。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise false .ordered,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより先に動くが、ノードがそれを待つのは、アサーションを通してだけなので、その要素の中身は何も検証していない。Flowtract の外で確認すること：ノードが読むときも、実行の終わりにも、テーブルの行が、依存閉包のノードの作ったものであること。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise false .after,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより後に動く。ノードは、前の実行が残したものを読み、初回には、その要素の関わらないものがもし在れば、それを読む。テーブルかビューを作るのがその要素だけなら、初回には何も無く、その実行は失敗する。この順序は、2 つの間に入る要素（在れば、要素の名前とともに挙げる）のすべてを動かす実行で成り立つ。選んだ要素だけの実行で、そのどれかを省くと、保たれないことがある。Flowtract の外で確認すること：ノードが読むときも、実行の終わりにも、テーブルの行が、依存閉包のノードの作ったものであること。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise false .after true,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。その要素は、このノードより後に動くが、この名前を、ビューか外部テーブルにしうる。ノードは、2 回目の実行からは、前の実行が作ったものを通して読み、そのときに見えるものを読む。この実行が、ほかの所にもう書いた行も、その中に在りうる。初回には、この名前のものが無いことがあり、その実行は失敗する。Flowtract の外で確認すること：ノードが読むときも、実行の終わりにも、テーブルの行が、依存閉包のノードの作ったものであること。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    (Adapter.writtenPremise false .unknown,
     "ノードは、このテーブルを読むか作り、このノードの依存先に無い、名前を挙げたプロジェクトの要素の SQL に、そのテーブルに書き込むか、置き換えるか、消しうる所がある。どちらが先に動くかを、宣言された依存は決めていない。ノードは、前の実行が残した行も、この実行が書く行も、その要素の文と文の間の状態も、読みうる。テーブルかビューを作るのがその要素だけなら、初回には何も無く、その実行は失敗する。Flowtract の外で確認すること：ノードが読むときも、実行の終わりにも、テーブルの行が、依存閉包のノードの作ったものであること。または、そのテーブルかビューをプロジェクトのノード（モデル）にするか、その要素を依存先として宣言し、合わせて検証すること。"),
    ("The queries of the verified nodes that read this table filter on the partitioning column. Every other query that reads it has to do so as well; without such a filter it fails. For BigQuery this includes a query on a view or a materialized view that reads this table.",
     "検証の対象のノードがこの表を読む問い合わせは、どれも、パーティションの列で絞り込んでいる。ほかにこの表を読む問い合わせも、すべてそうしていること。この条件の無い問い合わせは失敗する。このテーブルを読むビューやマテリアライズドビューへの問い合わせにも、BigQuery は同じ条件を求める。"),
    ("The table that is read requires a partition filter. Where the SQL of this node reads it, it has a condition that refers to the partitioning column only; otherwise the query fails. A logical view that reads it without the filter leaves the filter to every query that reads the view. Not every such condition is a partition filter. BigQuery was seen to refuse DATETIME_TRUNC(c, …) and CAST(c AS DATE) of a DATETIME column (DATE(c) was accepted), SAFE_CAST(c AS DATE) and SAFE.DATE(c) of a TIMESTAMP column (CAST and DATE were accepted) and RANGE_BUCKET(c, …).",
     "読まれる表は、パーティションの絞り込みを要求する。このノードの SQL がその表を読むところでは、パーティションの列だけによる条件で絞り込んでいること。そうでないと問い合わせは失敗する。絞り込まずに読む論理ビューは、絞り込みを、そのビューを読むすべての問い合わせに任せている。このような条件が、どれも絞り込みと認められるわけではない。BigQuery が拒むことを観察したのは、DATETIME の列の DATETIME_TRUNC(c, …) と CAST(c AS DATE)（DATE(c) は受け付けた）、TIMESTAMP の列の SAFE_CAST(c AS DATE) と SAFE.DATE(c)（CAST と DATE は受け付けた）、RANGE_BUCKET(c, …) である。"),
    ("The document has the structure the reading rules know (every key classified), but this Dataform core version is not the examined one (" ++ Studied.Product.dataform.version ++ "). To be confirmed outside Flowtract: this version writes the compile result with the same meaning and runs the same statements as the examined version.",
     "文書の構造は、読み取りの規則が知っているものである（どのキーも分類済み）。ただし、この Dataform core の版は、調べた版（" ++ Studied.Product.dataform.version ++ "）ではない。Flowtract の外で確認すること：この版が、コンパイル結果を同じ意味で書き、調べた版と同じ文を実行すること。"),
    ("A macro of a package other than dbt / dbt_bigquery that, by its name, can replace a built-in macro. The macro body is not read. To be confirmed outside Flowtract: the statements that create and update the tables of the verified closure are the standard ones of dbt-bigquery (CREATE OR REPLACE TABLE ... AS for creation and full refresh, MERGE on the unique key / INSERT for the incremental run), i.e. this macro does not change them.",
     "dbt と dbt_bigquery 以外のパッケージのマクロで、名前から見て、組み込みのマクロに取って代わりうるもの。マクロの本体は読んでいない。Flowtract の外で確認すること：検証した閉包の表を作り、更新する文が、dbt-bigquery の標準のものであること（作成と全件更新では CREATE OR REPLACE TABLE ... AS、増分の実行では、一意キーによる MERGE か INSERT）。つまり、このマクロがそれらの文を変えないこと。"),
    ("If something with the name of the snapshot exists before a run, it is a table (dbt stops at a view), and it has exactly the columns the creation of the snapshot writes: the same names with the same capital and small letters, and the same types. Otherwise dbt adds or changes columns first, and with the strategy check treats every row as changed when the query has a new column; the state after such a run is not covered.",
     "snapshot と同じ名前のものが実行の前に在るなら、それが表であり（ビューなら dbt は止まる）、その列が、snapshot の作成が書く列とちょうど同じであること（大文字と小文字も含めて同じ名前、同じ型）。違うと、dbt は先に列を足すか変える。クエリに新しい列があるとき、方式 check は、どの行も変わったものとして扱う。そのような実行の後の状態は、検証の範囲に無い。"),
    ("The snapshot is run by dbt build, or by dbt snapshot in its place in the order of the dependencies: dbt run does not run snapshots. In between, nothing else writes the tables that the closure reads.",
     "snapshot が、dbt build によって、または、依存の順の中でのその位置での dbt snapshot によって実行されること。dbt run は snapshot を実行しない。その間に、閉包が読む表に、ほかの何も書き込まないこと。"),
    ("The SQL of the snapshot does not depend on the full-refresh flag or on the state of the warehouse at the time of compiling. dbt compiles it again for every run; compile results that were given were compared, one that was not given was not.",
     "snapshot の SQL が、全件更新の指定にも、コンパイルの時点のウェアハウスの状態にも依存しないこと。dbt は、実行のたびにコンパイルし直す。渡されたコンパイル結果は比べたが、渡されなかったものは比べていない。"),
    ("dbt sends the standard statements for snapshots: no macro of the project or of a package replaces the strategy, the hash of the arguments, the intermediate table, the comparison of values or the MERGE.",
     "dbt が、snapshot の標準の文を送ること。つまり、プロジェクトのマクロもパッケージのマクロも、方式、引数のハッシュ、途中の表、値の比較、MERGE のどれも置き換えないこと。"),
    ("No compile result of the explicit full refresh was given, so the SQL of this snapshot or function was not compared with its rendering under the full-refresh flag. dbt passes the flag (flags.FULL_REFRESH) to every rendering, and a run with the flag does not rebuild a snapshot. To be confirmed outside Flowtract: this SQL does not depend on the full-refresh request of a run.",
      "明示の全件更新のコンパイル結果が与えられていないので、この snapshot か関数の SQL を、全件更新の指定つきの展開と比べていない。dbt は、この指定（flags.FULL_REFRESH）をどの展開にも渡し、指定つきの実行でも snapshot は作り直さない。外部で確認すること: この SQL が、実行の全件更新の指定に依存しない。"),
    ("No compile result of the explicit full refresh was given, so the compiled code of this table or view was not compared with its rendering under the full-refresh flag. dbt passes the flag (flags.FULL_REFRESH) to the body of every model. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run.",
     "明示的な全件更新のコンパイル結果が渡されていないので、この表かビューのコンパイル済みのコードを、全件更新の指定のもとでのものと比べていない。dbt は、この指定（flags.FULL_REFRESH）を、どのモデルの本文にも渡す。Flowtract の外で確認すること：このモデルの SQL が、実行の全件更新の指定に依存しないこと。"),
    ("The model is declared never to be rebuilt (full_refresh: false) and no compile result of the explicit full refresh was given. dbt renders the model body with flags.FULL_REFRESH set when a run is given the flag, also for such a model. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run. (Giving --compiled-full-refresh lets the reading compare one rendering under the flag; it does not settle this.)",
     "このモデルは、作り直さないと宣言されていて（full_refresh: false）、明示的な全件更新のコンパイル結果は渡されていない。実行にこの指定があると、dbt は、このようなモデルの本文も、flags.FULL_REFRESH を立てて展開する。Flowtract の外で確認すること：このモデルの SQL が、実行の全件更新の指定に依存しないこと。（--compiled-full-refresh を渡すと、この指定のもとでの展開の 1 つと比べる。それだけでは、このことは決まらない。）"),
    ("The model is declared never to be rebuilt (full_refresh: false). Its compiled code was compared with ONE rendering under the full-refresh flag only; the state of the warehouse in which that compile result was made is not recorded, and for such a model the rendering under the flag also depends on whether its table exists. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run, in either state.",
     "このモデルは、作り直さないと宣言されている（full_refresh: false）。そのコンパイル済みのコードは、全件更新の指定のもとでの展開の 1 つとだけ比べた。そのコンパイル結果を作ったときのウェアハウスの状態は記録されておらず、このようなモデルでは、指定のもとでの展開は、表が在るかどうかにも依存する。Flowtract の外で確認すること：どちらの状態でも、このモデルの SQL が、実行の全件更新の指定に依存しないこと。"),
    (Dbt.ephemeralKeyPremise,
      "一時的（ephemeral）なモデルは、自分の文を送らない（dbt 1 について調べた。dbt 2 については調べておらず、一時的なモデルとは何かからの推論である）。dbt は、その SQL を、使う側のモデルのコンパイル済みのコードに埋め込み、Flowtract が読むのは、そのコードである。外部で確認すること: このキーが影響するのは、そのコードを通してか、成果物のほかの記載を通してだけである。"),
    ("dbt does not run the hooks of an ephemeral model: it only puts its SQL into the models that use it. This was examined for dbt 1; for dbt 2 it is only concluded from what an ephemeral model is. To be confirmed outside Flowtract: nothing depends on this SQL having been run, and with dbt 2 also that dbt does not run it.",
      "dbt は、一時的（ephemeral）なモデルのフックを実行しない。その SQL を、使う側のモデルの SQL に埋め込むだけである。これは dbt 1 について調べた。dbt 2 については、一時的なモデルとは何かからの推論である。外部で確認すること: この SQL が実行されたことに頼るものが無い。dbt 2 では、dbt がそれを実行しないことも確認する。"),
    ("dbt does not run a hook with transaction: false for a table, a view or an incremental model on BigQuery. To be confirmed outside Flowtract: nothing depends on this SQL having been run.",
     "dbt は、BigQuery では、表、ビュー、増分のモデルについて、transaction: false のフックを実行しない。Flowtract の外で確認すること：この SQL が実行されたことに、何も依存していないこと。"),
    ("The artifacts have the structure the reading rules know (manifest v12, run-results v6, every key classified), but this dbt-core version is not the examined one (" ++ Studied.Product.dbtCore.version ++ "). To be confirmed outside Flowtract: this version writes the artifacts with the same meaning and runs the same statements as the examined one.",
     "成果物の構造は、読み取りの規則が知っているものである（manifest v12、run-results v6、どのキーも分類済み）。ただし、この dbt-core の版は、調べた版（" ++ Studied.Product.dbtCore.version ++ "）ではない。Flowtract の外で確認すること：この版が、成果物を同じ意味で書き、調べた版と同じ文を実行すること。"),
    ("the name of this node of the project, which is outside the dependency closure, matches a wildcard table the closure reads: confirm that the rows of the wildcard table with this table satisfy the stated premises whenever a statement of the closure reads them; between two statements these rows may change",
     "プロジェクトのこのノードは依存閉包の外にあるが、その名前が、閉包の読むワイルドカードテーブルに当てはまる。この表を含めたワイルドカードテーブルの行が、閉包のどの文が読むときにも、明示された前提を満たすことを確認する。文と文の間では、行が変わってよい。"),
    (Dbt.batchPremise,
     "成果物には、バッチが読む表に dbt が付ける event_time の絞り込みも、1 回の実行にどのバッチがあるか（begin、lookback、時計、--event-time-start、--event-time-end、dbt retry による）も、書かれていない。検証したのは 1 つのバッチで、長さが batch_size で、UTC で区切りがそろい、9999-01-01 より前に始まるどの期間についても、dbt 1.12 が書くとおりの絞り込みを付けたものである。Flowtract の外で確認すること：(1) プロジェクトに、独自のマクロ get_incremental_microbatch_sql が無く、dbt が、event_time を宣言した表を指すどの ref と source にもこの絞り込みを付け、バッチごとに SQL のほかの部分を変えないこと。(2) 実行のどのバッチも成功したこと（dbt は、失敗したバッチの後も続け、一部の成功と報告する）。(3) 同時に動くバッチが、1 つずつ順に動いたときと同じ表を残すこと。モデルが読む外部の入力は、バッチとバッチの間で変わってよい。変わるなら、入力とこの表の関係について証明したことは、1 つのバッチと、そのバッチが読んだ内容についてのものであり、表の全体と、入力の 1 つの内容との関係ではない。(4) 実行の前のこの表について仕様が仮定することが、どのバッチの前にも、つまり前のバッチが残した内容についても、成り立つこと。検証していないこと：実行したバッチが、すべてのデータを含むこと（event_time が NULL の行は、どのバッチにも入らない）。") ]

/-- 意味: 成果物の読み取りが確認を求める文とその訳のすべて。 -/
def readingTexts : List (String × String) := settingTexts ++ warningTexts

#guard
  let known := (Dataform.allFields ++ Dbt.allFields).flatMap fun fs => fs.filterMap fun f => match f.cls with | .premise _ t => some t | _ => none
  settingTexts.all (fun x => (known ++ [filterPremise, Dbt.pointerPremise, Dbt.customKeyPremise, Dbt.elsewhereKeyPremise, Dbt.laterKeyPremise, Dbt.columnDocsPremise]).contains x.1) &&
    known.all fun t => settingTexts.any (·.1 == t)
#guard Dbt.snapshotFacts.all fun t => warningTexts.any (·.1 == t)

end Flowtract.Verify.ReportJa
