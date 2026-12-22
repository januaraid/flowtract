import Flowtract.Adapter.Json
import Flowtract.Translate.Render

/-!
# Flowtract.Verify.ReportJa — Japanese for the fixed English texts of a saved report

A saved verification result (`verify --save-result`) carries the texts of the report in English,
as the verifier wrote them: the trust boundary, the outside premises, normal execution, the
counterexamples. The catalog shows them to people who review in Japanese. This module pairs
each fixed English text with its Japanese; `docs --results` (`Saved.shownJson`) attaches the
pairs whose English occurs in the saved document, and the page shows the Japanese with the
English original beside it.

The pairing is by the exact English text: a text that is not exactly one of these (a report of
another version of Flowtract, a changed wording) gets no Japanese and is shown in English, so
a Japanese text is never shown for an English text it does not translate. That the Japanese
says the same as the English is not proved: the translations were written for this module and
are a review matter, like every text for people. The English stays the original.

意味: 保存した検証結果の英語の定型文（信頼境界、外部の前提、正常実行、反例の文）に、日本語の訳を
対応づける。対応は英語の文の完全一致による。一致しない文には訳を付けず、英語のまま示す。訳が英語と
同じことを言うことは証明していない（人向けの文として、レビューの対象である）。
-/

namespace Flowtract.Verify.ReportJa

open Flowtract.Adapter (Json)

/-- **The fixed texts and their Japanese**: (the English as the verifier writes it, the Japanese).

意味: 定型文と、その日本語の訳の組（検証器が書くとおりの英語、日本語）。 -/
def fixed : List (String × String) :=
  [
    -- trust
    ("The analyzer is a WebAssembly module that the Flowtract project builds from the published GoogleSQL source (identity.analyzer); it is not a product or a guarantee of the authors of GoogleSQL. That it resolves a statement as BigQuery does is assumed, not proved. An answer is matched with its request by the identifier of the request only: the answer repeats neither the SQL text nor the catalog. What is checked of its content: the tables the converted statement reads are among the tables the other entry point of the analyzer listed for the node, and every column it uses was introduced where the statement can see it, with the same type. That the shell sent the bytes of each request and returned the bytes of the module's answer, the WebAssembly runtime and the operating system are trusted.",
     "解析器は、Flowtract プロジェクトが公開された GoogleSQL のソースからビルドする WebAssembly モジュールである（identity.analyzer）。GoogleSQL の作者の製品でも保証でもない。解析器が文を BigQuery と同じように解決することは仮定であり、証明していない。回答は、要求の識別子だけによって要求に対応付ける。回答は SQL の文面もカタログも繰り返さない。回答の内容について検査するのは次のことである。変換した文が読む表は、解析器のもう 1 つの入口がそのノードについて挙げた表の中にある。文が使うどの列も、その文から見える場所で、同じ型で導入されている。シェルが各要求のバイト列を送り、モジュールの回答のバイト列を返したこと、WebAssembly の実行環境、オペレーティングシステムは信頼する。"),
    -- trust
    ("The answer of the analyzer is decoded with the descriptor set of that build (Flowtract.Proto.decode) and read by rules that can be written back (Flowtract.GoogleSql.Tree.read). Proved: the bytes are an encoding of the decoded message, and two inputs decoded to the same message carry the same content (Flowtract.Proto.decode_faithful); an accepted answer is what the rules write back from the tree they read, up to fields that hold their default and places in the text (Flowtract.GoogleSql.Tree.read_written, read_determines); every constant of an accepted answer is written in the text of the SQL in one of the permitted forms, so that a value the analyzer computed itself is not taken for a constant of the statement (read_constants); every call of a declared external function writes the declared name (read_names). Trusted: that the specification of the encoding is the protocol-buffer encoding, that the descriptor set describes the messages of the module, the table of defaults, and that the value the analyzer gives to a permitted constant is the value BigQuery gives to it.",
     "解析器の回答は、そのビルドの記述子集合で復号し（Flowtract.Proto.decode）、書き戻すことのできる規則で読む（Flowtract.GoogleSql.Tree.read）。証明していること：バイト列は復号したメッセージの符号化であり、同じメッセージに復号される 2 つの入力は同じ内容を持つ（Flowtract.Proto.decode_faithful）。受理する回答は、規則が、読み取った木から書き戻すものと同じである。違いうるのは、既定の値を持つフィールドと、文面の中の位置だけである（Flowtract.GoogleSql.Tree.read_written、read_determines）。受理する回答のどの定数も、許された形のどれかで SQL の文面に書かれている。したがって、解析器が自分で計算した値を、文の定数と取り違えることは無い（read_constants）。宣言された外部の関数のどの呼び出しも、宣言された名前を書いている（read_names）。信頼すること：符号化の仕様が protocol buffer の符号化であること、記述子集合がモジュールのメッセージを記述していること、既定の値の表、許された定数に解析器が与える値が、BigQuery の与える値であること。"),
    -- trust
    ("The conversion of the resolved statements into the plans of the formal model keeps the meaning: what is established of the delivered closure, under the contracts of the project, holds of every run that the resolved statements of this call permit, on input tables with all their declared columns, and none of these runs fails (Flowtract.Translate.step_preserved). The meaning of the resolved statements is the one the specification gives to them (Flowtract.GoogleSql.Tree.Sem). That this meaning is the meaning of GoogleSQL and of BigQuery is assumed, not proved, and so is that a function name and signature number of the analyzer mean the function of the model they are read as.",
     "解決済みの文を形式モデルの実行計画へ変換することは、意味を保つ。渡した依存閉包について、プロジェクトの契約のもとで確立したことは、宣言されたすべての列を持つ入力テーブルの上で、この呼び出しの解決済みの文が許すどの実行についても成り立ち、それらの実行はどれも失敗しない（Flowtract.Translate.step_preserved）。解決済みの文の意味は、仕様が与えるものである（Flowtract.GoogleSql.Tree.Sem）。この意味が GoogleSQL と BigQuery の意味であることは仮定であり、証明していない。解析器の関数名とシグネチャ番号が、それとして読んだモデルの関数を意味することも、同じである。"),
    -- trust
    ("Which errors may occur outside the result is part of that meaning. BigQuery may evaluate expressions on rows that a condition drops, and in other orders than the statement is written in. The errors this can cause are taken to be those the specification lists (Flowtract.GoogleSql.Core.Rel.Fault); the documentation of BigQuery does not say that there are no others, and this cannot be proved.",
     "結果に現れないところで、どのエラーが起こりうるかは、その意味の一部である。BigQuery は、条件が落とす行の上でも、また文に書かれた順序と違う順序でも、式を評価することがある。それが引き起こしうるエラーは、仕様が挙げるもの（Flowtract.GoogleSql.Core.Rel.Fault）であるとする。BigQuery の文書は、ほかに無いとは述べておらず、このことは証明できない。"),
    -- trust
    ("Assumed about such evaluations: where a join has the equation a.k = b.k, an expression over a.k is not evaluated with b.k on rows of b without a partner (not observed in a finite number of trials); an aggregate is not computed over the pairs of rows that a join condition or WHERE drops, only over the rows of one side of a join counted once each; over an input without rows a constant expression such as DIV(1, 0) is not evaluated; and a correlated subquery that uses the outer row in its SELECT list only does not fail with more than one row while the outer table is empty (not observed).",
     "そのような評価について仮定すること：結合に等式 a.k = b.k があるとき、a.k についての式が、相手の無い b の行の b.k で評価されることは無い（有限回の試行では観測していない）。集計は、結合条件や WHERE が落とす行の組の上では計算されず、結合の片側の行を 1 回ずつ数えたものの上でだけ計算されうる。行の無い入力の上では、DIV(1, 0) のような定数の式は評価されない。外側の行を SELECT の一覧でだけ使う相関サブクエリは、外側のテーブルが空の間、2 行以上という理由で失敗しない（観測していない）。"),
    -- trust
    ("What an external function, model or service does is described by its contract (contracts), which the project declares. That the real processing satisfies its contract is an outside premise. A contract says nothing about processing it does not name, and what it leaves open is treated as possible, a different result for every call and a failure included.",
     "外部の関数、モデル、サービスが何をするかは、プロジェクトが宣言する契約（contracts）が述べる。実際の処理が契約を満たすことは、外部の前提である。契約は、名指していない処理については何も述べない。契約が決めていないことは、起こりうるものとして扱う。呼び出しごとに違う結果も、失敗も含む。"),
    -- trust
    ("A statement whose result holds an array with a NULL element fails, and a NULL array is stored as an empty array. These two rules rest on the documentation and on a finite number of observations.",
     "結果に NULL の要素を持つ配列がある文は失敗し、NULL の配列は空の配列として保存される。この 2 つの規則は、文書と、有限回の観測に基づく。"),
    -- trust
    ("Tables and logical views are different in the model (Flowtract.GoogleSql.Core.Node): a table holds the result of its query from the moment its node is run; a logical view holds its query, and a node that reads the view evaluates that query together with its own. A view target is translated only when every node of its closure is a view; what is said of it is said of its evaluation on the inputs of any moment of reference. That BigQuery runs a reader of a view as one statement with the query of the view in its place is assumed.",
     "表と論理ビューは、モデルの中で異なる（Flowtract.GoogleSql.Core.Node）。表は、そのノードが実行された時点から、クエリの結果を保持する。論理ビューはクエリを保持し、ビューを読むノードが、自分のクエリと一緒にそのクエリを評価する。対象がビューであるものは、依存閉包のすべてのノードがビューであるときだけ翻訳する。それについて述べることは、任意の参照時点の入力に対する評価について述べることである。BigQuery が、ビューを読む側を、ビューの場所にそのクエリを置いた 1 つの文として実行することは仮定である。"),
    -- trust
    ("The schema of the table of a node of the closure is not declared: it is derived from the node's own translation (the names and types of its output columns, in output order) and given to the analyzer for the statements of the later nodes. That the framework and BigQuery create the table with exactly these columns in this order is assumed, not proved.",
     "依存閉包のノードの表のスキーマは、宣言されたものではない。ノード自身の翻訳から導き（出力列の名前と型。出力の順序）、後のノードの文のために解析器に渡す。フレームワークと BigQuery が、ちょうどこれらの列をこの順序で持つ表を作ることは仮定であり、証明していない。"),
    -- trust
    ("Every delivered resolved statement is the reading of the answer handed over for the request that was built from the compiled SQL of the node, the tables of its declared dependencies and the contracts of the project (Flowtract.Translate.step_origin); the delivered closure is the conversion of exactly these statements (Flowtract.Translate.step_converts). These are statements about one call of the translation step; that the shell hands the same answers to every call of one run is trusted. That the framework and BigQuery run the statements of a closure in dependency order is assumed, not proved.",
     "渡したどの解決済みの文も、ノードのコンパイル済みの SQL、宣言された依存先の表、プロジェクトの契約から組み立てた要求について手渡された回答の読みである（Flowtract.Translate.step_origin）。渡した依存閉包は、ちょうどこれらの文の変換である（Flowtract.Translate.step_converts）。これらは翻訳ステップの 1 回の呼び出しについて述べている。シェルが 1 回の実行のすべての呼び出しに同じ回答を渡すことは信頼する。フレームワークと BigQuery が依存閉包の文を依存の順に実行することは仮定であり、証明していない。"),
    -- trust
    ("The declared schemas of the external input tables (identity.schemasSha256) and the parts of the contracts that are data (identity.contractsSha256) are read, without evaluating code of the project, from Lean modules that Flowtract had lake compile in this run: from a copy of the sources of the project and of the packages it names by a local path, taken when the run began and read a second time for comparison, in a build area of its own inside the project (.flowtract); nothing that the user or an earlier run compiled of them is used. The packages the project requires at a fixed revision are used as lake finds them, and so is the formal package of Flowtract, which, when the project names it by a local path, must consist of the compiled modules the tool was built with. Compiling runs lake, the Lean compiler and code of the project (its lakefile, and macros, elaborators and commands of its source files) with the rights of the caller, without a sandbox. Trusted, not proved: lake and the Lean compiler, that is, that the compiled modules are the compilation of the copied sources; the copying and its comparison; the packages at a fixed revision as they are found; the loading of the compiled modules and the reading of the declaration from them. The translation step itself is handed the schemas and the contracts as documents and recomputes their digests; it does not see how they were obtained. That the data read of a contract are those of the constant is compared by the Lean kernel in a verification, not here.",
     "外部入力表の宣言されたスキーマ（identity.schemasSha256）と、契約のうちデータである部分（identity.contractsSha256）は、プロジェクトのコードを評価せずに、Flowtract がこの実行で lake にコンパイルさせた Lean モジュールから読む。それらは、プロジェクトのソースと、プロジェクトがローカルパスで名指すパッケージのソースのコピー（実行の開始時に取り、比較のために 2 回目に読む）から、プロジェクトの中にある Flowtract 自身のビルド領域（.flowtract）でコンパイルする。利用者や以前の実行がそれらからコンパイルしたものは、何も使わない。プロジェクトが固定されたリビジョンで要求するパッケージは、lake が見つけたとおりに使う。Flowtract の形式パッケージも同じであり、プロジェクトがそれをローカルパスで名指すときは、ツールのビルドに使ったコンパイル済みモジュールと一致しなければならない。コンパイルは、lake、Lean のコンパイラ、プロジェクトのコード（lakefile と、ソースファイルのマクロ、エラボレータ、コマンド）を、呼び出した人の権限で、サンドボックス無しに実行する。信頼し、証明していないこと：lake と Lean のコンパイラ、つまりコンパイル済みモジュールがコピーしたソースのコンパイル結果であること。コピーとその比較。固定されたリビジョンの、見つかったとおりのパッケージ。コンパイル済みモジュールの読み込みと、そこからの宣言の読み取り。翻訳ステップ自身は、スキーマと契約を文書として渡され、そのダイジェストを計算し直す。それらがどのように得られたかは見ていない。契約から読み取ったデータが定数のデータと同じであることは、ここではなく、検証のときに Lean のカーネルが比べる。"),
    -- trust
    ("A proposition is reported as proved when the Lean kernel accepted a theorem of the project as a proof of the goal generated in this run from the model of the given compiled artifacts, and the theorem depends on no axiom other than propext, Classical.choice and Quot.sound. The goal is built by the verifier from the translation of this run, never read from a generated file: a proof made for another model, another statement or other assumptions is not accepted. What the kernel is asked is stated over a certificate of the model: the verifier writes the model of this run a second time as a tree of numbers, texts and lists (Flowtract.Verify.Model.toTree, a definition of the specification that is proved to determine the model, Model.toTree_injective), the kernel must accept that the model term the verifier built has exactly this tree, and for every theorem the kernel must accept that it proves the goal for every model with this tree (Flowtract.Verify.certPost and its siblings; equivalent to the goal of the model by the theorem certPost_iff). So the correctness of the large model term the verifier builds is not trusted: a wrong term is either rejected by the kernel, which ends the run as a failure, or cannot make the kernel accept a proof for another model. In the same way the kernel must find the requirement systems and the evidence, as the constants of the project define them, equal to what the verifier read from them (Flowtract.Spec.systemsTree, evidenceTree; for the requirement systems equal up to the texts written for people — titles, purposes, the words of conditions, descriptions —, which the verifier does not certify and which change no verdict and no exit code: Flowtract.Verify.outcome_of_systemTree; a title, purpose or condition text is shown in this report only where it is written as a text literal), and the data it read of the contracts of external processing equal to those of the constant the goals refer to, with no two contracts for one callee and with every query of the closure well typed under them (Flowtract.Verify.certDeclared); otherwise the run ends as a failure. Trusted: the Lean kernel and toolchain and the loading of the compiled modules of the project; the compiled code of the verifier that computes the tree of the model of this run and writes it as a literal (numerals, string literals and list constructors only); that naming a constant of the project by its name (the statements, the assumptions, the theorems, the constants of the systems and of the evidence) refers to that constant; and the code of the verifier that puts these questions to the kernel and records the answers (the second check of every theorem and of what it depends on, the collection of axioms).",
     "命題を証明済みと報告するのは、与えられたコンパイル済み成果物のモデルからこの実行で生成した目標の証明として、Lean のカーネルがプロジェクトの定理を受理し、その定理が propext、Classical.choice、Quot.sound 以外の公理に依存しないときである。目標は検証器がこの実行の翻訳から組み立てる。生成されたファイルから読むことは無い。別のモデル、別の文、別の前提のために作られた証明は受理しない。カーネルに問うことは、モデルの証明書の上で述べる。検証器は、この実行のモデルを、数と文字と並びの木としてもう一度書く（Flowtract.Verify.Model.toTree。仕様の定義であり、木がモデルを決めることを証明している。Model.toTree_injective）。カーネルは、検証器が組み立てたモデルの項がちょうどこの木を持つことを受理しなければならず、どの定理についても、この木を持つすべてのモデルについて目標を証明していることを受理しなければならない（Flowtract.Verify.certPost とその仲間。モデルの目標と同値であることは、定理 certPost_iff）。したがって、検証器が組み立てる大きなモデルの項の正しさは信頼していない。誤った項は、カーネルが拒んで実行が失敗に終わるか、別のモデルについての証明をカーネルに受理させることができないか、のどちらかである。同じように、カーネルは、プロジェクトの定数が定める要件体系と証拠が、検証器がそこから読み取ったものと等しいと認めなければならない（Flowtract.Spec.systemsTree、evidenceTree。要件体系については、人向けの文 ― 題名、目的、条件の言葉、説明 ― を除いて等しいこと。人向けの文は検証器が確かめず、どの判定も終了コードも変えない：Flowtract.Verify.outcome_of_systemTree。題名、目的、条件の文は、文字列リテラルとして書かれているときだけ、この報告に示す）。さらに、外部の処理の契約から読み取ったデータが、目標が指す定数のデータと等しく、1 つの相手に 2 つの契約が無く、依存閉包のどのクエリにも、その契約のもとで型が付くことも認めなければならない（Flowtract.Verify.certDeclared）。そうでなければ、実行は失敗に終わる。信頼すること：Lean のカーネルとツールチェーン、プロジェクトのコンパイル済みモジュールの読み込み。この実行のモデルの木を計算し、リテラル（数、文字列、並びの構成子だけ）として書く、検証器のコンパイル済みのコード。プロジェクトの定数（文、前提、定理、要件体系と証拠の定数）を名前で指すと、その定数を指すこと。これらの問いをカーネルに出し、答えを記録する検証器のコード（すべての定理とその依存先の 2 回目の検査、公理の収集）。"),
    -- trust
    ("What a proved goal says about the SQL of this run is a theorem (Flowtract.Verify.verified_run; Flowtract.Verify.verified_core states the same of the formal model alone): for every day of the run and every external processing that satisfies the contracts, and on all input tables that have the declared columns, conform to the declared schemas and satisfy all the stated assumptions, provided that the measured sizes fit INT64 where that is a listed premise, the formal model has a run that succeeds and none that can fail; every run that the resolved statements read from the analyzer's answers permit succeeds; and what it leaves in the target satisfies the statement of every postcondition proposition. Not proved: that the resolved statements permit a run at all (the formal model does). The only premise about the translation is that the translation step delivered it; what the translation itself rests on is stated above. Normal execution is a statement about the formal SQL semantics: failures that semantics does not have (quotas, resource limits, permissions, failures of the framework or of the job) are not excluded by it.",
     "証明された目標がこの実行の SQL について何を述べるかは、定理である（Flowtract.Verify.verified_run。Flowtract.Verify.verified_core は、同じことを形式モデルだけについて述べる）。どの実行日でも、契約を満たすどの外部の処理でも、宣言された列を持ち、宣言されたスキーマに合い、明示されたすべての前提を満たすどの入力テーブルの上でも、測った大きさが INT64 に収まる（前提として挙げた場合）ならば、次が成り立つ。形式モデルには成功する実行があり、失敗しうる実行は無い。解析器の回答から読んだ解決済みの文が許すどの実行も成功する。その実行が対象に残すものは、すべての事後条件の命題の文を満たす。証明していないこと：解決済みの文が、そもそも実行を許すこと（形式モデルは許す）。翻訳についての前提は、翻訳ステップがそれを渡したことだけである。翻訳そのものが何に基づくかは、上に述べた。正常実行は、形式的な SQL の意味論についての文である。その意味論に無い失敗（クォータ、資源の制限、権限、フレームワークやジョブの失敗）は除外しない。"),
    -- trust
    ("A contract of external processing is a declaration of the project, never a fact Flowtract looked at. A result that rests on a contract holds for every behaviour the contract permits, and for the real processing only if that satisfies the contract. What a contract does not say is assumed nowhere: not that the same input gives the same answer, not the absence of NULL, not a number of rows, not the absence of failure. That one external processing can satisfy the contracts, together with all other premises, is part of the satisfiability theorem of the evidence; that the real one does is confirmed outside Flowtract.",
     "外部の処理の契約は、プロジェクトの宣言であり、Flowtract が調べた事実ではない。契約に頼る結果は、契約が許すどの振る舞いについても成り立つ。実際の処理については、それが契約を満たすときにだけ成り立つ。契約が述べていないことは、どこでも仮定しない。同じ入力に同じ答えが返ること、NULL が無いこと、行の数、失敗しないことは、どれも述べられていなければ仮定しない。1 つの外部の処理が、ほかのすべての前提と一緒に契約を満たしうることは、証拠の充足可能性の定理の一部である。実際の処理が満たすことは、Flowtract の外で確認する。"),
    -- trust
    ("The premises of a proof have four origins, and the report names the one of each: the author of the requirements, the declared schema of an input table, the capacity of the execution environment, and a contract. Those of the execution environment are generated by Flowtract, only where the SQL measures the size in question, and from a closed list: a number of rows, a row number or a length is within INT64 (Flowtract.GoogleSql.Core.SizeKind). Flowtract never generates that a division by zero, an overflow of a sum or another error does not occur.",
     "証明の前提の出どころは 4 つあり、報告は前提ごとにそれを示す。要件の作成者、入力テーブルの宣言されたスキーマ、実行環境の容量、契約である。実行環境についての前提は、SQL がその大きさを測るところに限って、決まった一覧から Flowtract が生成する。行の数、行番号、長さが INT64 に収まること、である（Flowtract.GoogleSql.Core.SizeKind）。0 除算、合計のオーバーフロー、そのほかのエラーが起こらないという前提を、Flowtract が生成することは無い。"),
    -- trust
    ("A dependency on a Dataform assertion decides the order of the run only. That an assertion holds is no premise and no conclusion of a proof. When an assertion fails, Dataform does not run the nodes that depend on it, and their tables stay as they were; normal execution does not say that this does not happen.",
     "Dataform のアサーションへの依存は、実行の順序だけを決める。アサーションが成り立つことは、証明の前提でも結論でもない。アサーションが失敗すると、Dataform は、それに依存するノードを実行せず、そのテーブルは前のまま残る。正常実行は、これが起こらないとは述べていない。"),
    -- trust
    ("What the satisfiability theorem shows about the rows of the input tables is reported per proposition as far as the theorem states it (Flowtract.Verify.satShown). It decides nothing: assumptions that only empty tables satisfy are accepted, and a proof under them says nothing about tables with rows.",
     "充足可能性の定理が、入力テーブルの行について示したことは、定理が述べている範囲で、命題ごとに報告する（Flowtract.Verify.satShown）。これは何も判定しない。空のテーブルだけが満たす前提も受け入れる。そのような前提のもとの証明は、行のあるテーブルについては何も述べない。"),
    -- trust
    ("A proposition is reported as counterexample only when the Lean kernel accepted a theorem of the project as a proof that the data of a constant of the project are a counterexample for the model of this run (Flowtract.Verify.postRefutes, runRefutes): the data name declared input tables only; the input is one the declared tables can hold (Flowtract.Verify.InputRow, the same schema premise as that of the proof goals) and satisfies the stated assumptions the goal of the proposition is stated under (the common assumptions and the individual assumptions of the proposition; for normal execution all stated assumptions); the contracts permit the answers of external processing that the data assume; the formal model permits a run on them that shows what the data say, whatever the answers and days are that the data do not list; and that run violates the statement or can meet the stated error; allowed axioms only. The question is put over the tree of the model of this run and over the tree of the data the verifier read from the constant, which the kernel must find equal to the tree of the constant itself (Flowtract.Verify.certPostRefutes and certRunRefutes, equivalent to the refutation by certPostRefutes_iff and certRunRefutes_iff), so the data printed in a report are the data the theorem is about. A candidate for which any of this is not confirmed is reported as not confirmed and is not a counterexample. A counterexample is one in the formal model: nothing was run on BigQuery, the model permits every behaviour the documented semantics and the contracts do not exclude, and a run it permits need not occur on a real system; the choices of the engine in the presented run (the order in which rows are seen, the rows computed early) are part of the proof and are not reported. Where the data of a failing run state a cause (the node, the place in its query, the row, the kind of the error), that cause is part of the proposition the kernel confirmed (Flowtract.Verify.Counterexample.CauseHolds) and is reported as confirmed: it is one cause that exists in the formal model, never shown to be the only one. Where the data state no cause, the kind of the error is confirmed and no place is. That complete input tables of the formal model exist for the input of a confirmed counterexample — every declared table with every declared column — is a theorem of the specification (Flowtract.Verify.confirmed_counterexample_realizable); the violating run is one of the formal model, and it is not proved that the resolved statements permit it (the formal model drops no run that they permit, and may permit more). It says nothing about a real environment, and the contents of the columns outside the value model are abstract in the model. Proofs and counterexamples speak about the same contents of the declared input tables (Flowtract.Verify.admissible_data). In machine-readable documents every INT64 value is a text of decimal digits with its type beside it, never a JSON number. The formal model permits the error of an expression also on a row that a condition such as WHERE drops (Flowtract.GoogleSql.Core.Rel.Fault: no order is assumed between a condition and the expressions computed from the same rows). So a WHERE guard does not exclude a run-time error in the model, and an error on such a row is a confirmable counterexample to normal execution although an evaluation that applies the condition first succeeds; it need not reproduce on BigQuery. Ways out: IF or CASE around the expression, the SAFE. form of the function, or a stated assumption on the input. Trusted as for a proof: the kernel, the loading of the compiled modules, and the code of the verifier that reads the data, writes their tree as a literal, puts the question and records the answer.",
     "命題を反例と報告するのは、プロジェクトの定数のデータがこの実行のモデルについての反例であることの証明として、Lean のカーネルがプロジェクトの定理を受理したときだけである（Flowtract.Verify.postRefutes、runRefutes）。すなわち、データは宣言された入力テーブルだけを名指す。入力は、宣言されたテーブルが持ちうるものであり（証明目標と同じスキーマの前提、Flowtract.Verify.InputRow）、命題の目標に付く前提（要件体系の共通の前提と、その命題の個別の前提。正常実行ではすべての前提）を満たす。データが仮定する外部の処理の答えを、契約が許す。形式モデルは、データに無い答えや実行日が何であっても、データの述べる結果を示す実行を許す。その実行は、文に違反するか、述べられたエラーが起こりうる。依存する公理は、許されたものだけである。問いは、この実行のモデルの木と、検証器が定数から読み取ったデータの木の上で出す。カーネルは、後者が定数自身の木と等しいと認めなければならない（Flowtract.Verify.certPostRefutes と certRunRefutes。反証と同値であることは certPostRefutes_iff と certRunRefutes_iff）。したがって、報告に印刷するデータは、定理が述べているデータである。このうちどれかが確認できない候補は、確認されなかったと報告し、反例ではない。反例は形式モデルの中のものである。BigQuery では何も実行していない。モデルは、文書化された意味論と契約が除外しないどの振る舞いも許すので、モデルの許す実行が実際のシステムで起こるとは限らない。示した実行でのエンジンの選択（行を見る順序、先に計算する行）は、証明の一部であり、報告しない。失敗する実行のデータが原因（ノード、クエリの中の場所、行、エラーの種類）を述べているとき、その原因は、カーネルが確認した命題の一部であり（Flowtract.Verify.Counterexample.CauseHolds）、確認されたものとして報告する。形式モデルに存在する 1 つの原因であり、ただ 1 つの原因であるとは示していない。データが原因を述べていないときは、エラーの種類は確認されているが、場所は確認されていない。確認された反例の入力について、宣言されたすべての列を持つ、宣言されたすべてのテーブルが形式モデルに存在することは、仕様の定理である（Flowtract.Verify.confirmed_counterexample_realizable）。違反する実行は形式モデルのものであり、解決済みの文がそれを許すことは証明していない（形式モデルは、解決済みの文が許す実行を落とさず、より多くを許すことがある）。実際の環境については何も述べない。値のモデルの外の列の内容は、モデルの中では抽象的である。証明と反例は、宣言された入力テーブルの同じ内容について述べる（Flowtract.Verify.admissible_data）。機械可読の文書では、INT64 の値はどれも、型を添えた 10 進の文字列であり、JSON の数ではない。形式モデルは、WHERE などの条件が落とす行の上でも、式のエラーを許す（Flowtract.GoogleSql.Core.Rel.Fault。条件と、同じ行から計算する式との間に、順序を仮定しない）。したがって、WHERE による防御は、モデルの中では実行時エラーを除外しない。そのような行の上のエラーは、条件を先に適用する評価が成功する場合でも、正常実行への反例として確認されうる。BigQuery で再現するとは限らない。避ける方法：式を IF や CASE で囲む、関数の SAFE. の形を使う、入力についての前提を明示する。証明と同じように信頼すること：カーネル、コンパイル済みモジュールの読み込み、データを読み取り、その木をリテラルとして書き、問いを出し、答えを記録する検証器のコード。"),
    -- trust
    ("The stated assumptions and the declared schemas of the external input tables are premises of the proofs. Of a declared schema the premises are: the columns of the value model with their types; that a column with the mode REQUIRED holds no NULL, and neither does a REQUIRED field of a STRUCT that is there; and that there is no NULL array and no array with a NULL element, which no BigQuery table can hold. Flowtract generates them from the declaration, and the author states nothing twice. For a REQUIRED column outside the value model (a type without value semantics, a collation) no such premise is stated, and none is needed, because no converted statement reads it. A constraint that BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY) is never a premise unless it is stated as an assumption. The columns of intermediate tables and of the target are never taken as REQUIRED. That they hold in a real environment is confirmed outside Flowtract (they are listed in the report as outside premises and as assumptions needing outside confirmation). An assumption is listed there because it is among the hypotheses of an accepted proof, not because the proof could not do without it.",
     "明示された前提と、外部入力テーブルの宣言されたスキーマは、証明の前提である。宣言されたスキーマについての前提は、値のモデルの列とその型、モードが REQUIRED の列に NULL が無いこと（NULL でない STRUCT の中の REQUIRED の欄も同じ）、NULL の配列も、NULL の要素を持つ配列も無いこと（BigQuery のどのテーブルも持ちえない）である。Flowtract がこれらを宣言から生成し、作成者は何も二度書かない。値のモデルの外の REQUIRED の列（値の意味論を持たない型、照合順序）については、そのような前提を述べない。変換したどの文もそれを読まないので、必要もない。BigQuery が強制しない制約（PRIMARY KEY、FOREIGN KEY）は、前提として明示されない限り、前提にならない。中間のテーブルと対象の列を REQUIRED とみなすことは無い。これらが実際の環境で成り立つことは、Flowtract の外で確認する（報告には、外部の前提、および外部での確認が必要な前提として挙げる）。前提がそこに挙がるのは、受理された証明の仮定の中にあるからであり、証明がそれ無しではできないからではない。"),
    -- counterexampleScope
    ("This is a counterexample in the formal model, confirmed by a Lean proof the kernel checked: the input below satisfies the declared schemas (every row has exactly the columns of the value model, in each a value of the declared type, no NULL where the declaration says REQUIRED, no NULL array and no array with a NULL element) and the stated assumptions the goal of the proposition is stated under (the common assumptions of the requirement system and the individual assumptions of the proposition; for normal execution all stated assumptions); the answers of external processing it uses are permitted by the contracts; and the formal model of the given compiled artifacts permits the run below on it. It is not a reproduction on BigQuery: Flowtract ran no SQL and read no data, and the formal model permits every behaviour the documented semantics and the contracts do not exclude, so a run the model permits need not occur on a real system.",
     "これは形式モデルの中の反例であり、カーネルが検査した Lean の証明によって確認されている。以下の入力は、宣言されたスキーマ（どの行もちょうど値のモデルの列を持ち、各列に宣言された型の値があり、REQUIRED と宣言された場所に NULL が無く、NULL の配列も、NULL の要素を持つ配列も無い）と、命題の目標に付く前提（要件体系の共通の前提と、その命題の個別の前提。正常実行ではすべての前提）を満たす。使っている外部の処理の答えは、契約が許すものである。与えられたコンパイル済み成果物の形式モデルは、その上で以下の実行を許す。これは BigQuery での再現ではない。Flowtract は SQL を実行しておらず、データを読んでいない。形式モデルは、文書化された意味論と契約が除外しないどの振る舞いも許すので、モデルの許す実行が実際のシステムで起こるとは限らない。"),
    -- assumedAnswersText
    ("Assumed, not observed: the answers of external processing that this run uses. Confirmed is only that the contracts permit them and that the result does not depend on any answer that is not listed. The real processing need not answer so. What the counterexample shows is that the proposition does not follow from the contracts.",
     "観測したものではなく、仮定したもの：この実行が使う、外部の処理の答え。確認したのは、契約がそれらを許すことと、ここに挙げていない答えに結果が依存しないことだけである。実際の処理がそう答えるとは限らない。この反例が示すのは、命題が契約からは導かれないことである。"),
    -- runScope
    ("Normal execution is a requirement Flowtract adds to every requirement system (the author neither writes it nor can remove it): on every input that satisfies the declared schemas (every row has exactly the columns of the value model, in each a value of the declared type or NULL, no NULL where the declaration says REQUIRED, no NULL array and no array with a NULL element; that the real tables have the declared schema is an outside premise) and all the assumptions the requirement system states, and for every answer of external processing that the contracts permit, no run of the formal model of the pipeline can meet a run-time error, and so every run succeeds. A failure that a contract permits counts as an error. Where the SQL counts rows or measures lengths, that these numbers fit INT64 is a premise that Flowtract states (see the outside premises). A verification is established only with its proof. It is a statement about the formal model: quotas, other resource limits, permissions and failures of the framework or of the job are outside it, and so is a stop because an assertion of the pipeline failed.",
     "正常実行は、Flowtract がどの要件体系にも加える要件である（作成者は書かず、外すこともできない）。宣言されたスキーマを満たし（どの行もちょうど値のモデルの列を持ち、各列に宣言された型の値か NULL があり、REQUIRED と宣言された場所に NULL が無く、NULL の配列も、NULL の要素を持つ配列も無い。実際のテーブルが宣言されたスキーマを持つことは外部の前提である）、要件体系が述べるすべての前提を満たすどの入力についても、契約が許す外部の処理のどの答えについても、パイプラインの形式モデルのどの実行にも実行時エラーは起こりえず、したがってどの実行も成功する。契約が許す失敗は、エラーに数える。SQL が行を数えたり長さを測ったりするところでは、その数が INT64 に収まることを、Flowtract が前提として述べる（外部の前提を参照）。検証は、この証明があるときにだけ成立する。これは形式モデルについての文である。クォータ、そのほかの資源の制限、権限、フレームワークやジョブの失敗は範囲外であり、パイプラインのアサーションの失敗による停止も範囲外である。"),
    -- runUnprovedText
    ("normal execution is not proved: nothing shows that the pipeline runs without a run-time error under the stated assumptions. Until that is proved, a proved proposition about the output speaks only of runs that succeed in the formal model, and nothing about the output is guaranteed for the SQL itself. If a run-time error is possible, handle it in the SQL, prove from the upstream SQL that it cannot occur, or state the property of the input that excludes it as an assumption in Lean, no stronger than needed. A failure that the contract of external processing permits has to be excluded by the contract, and only if the real processing is known not to fail. A condition such as WHERE does not discharge an error of an expression: the formal model also permits it on a row the condition drops; use IF or CASE around the expression, the `SAFE.` form of the function, or a stated assumption that bounds the input",
     "正常実行は証明されていない。明示された前提のもとで、パイプラインが実行時エラー無しに動くことを示すものが無い。それが証明されるまで、出力についての証明済みの命題は、形式モデルで成功する実行だけを述べ、SQL そのものの出力については何も保証しない。実行時エラーが起こりうるなら、SQL の中で処理するか、起こりえないことを上流の SQL から証明するか、それを除く入力の性質を、必要以上に強くせずに、Lean で前提として述べる。外部の処理の契約が許す失敗は、契約で除かなければならない。それは、実際の処理が失敗しないと分かっているときに限る。WHERE などの条件は、式のエラーを除かない。形式モデルは、条件が落とす行の上でもエラーを許す。式を IF や CASE で囲む、関数の `SAFE.` の形を使う、または入力の範囲を限る前提を述べる"),
    -- noWitnessText
    ("no satisfiability theorem was given (the field `witness` of the evidence is missing): a proof counts only together with a theorem that the stated assumptions can hold together, because assumptions that cannot would prove anything. That none was given does not show that they contradict each other",
     "充足可能性の定理が与えられていない（証拠の欄 `witness` が無い）。証明は、明示された前提が両立しうるという定理と一緒のときにだけ数える。両立しえない前提からは何でも証明できるからである。与えられていないことは、前提が互いに矛盾することを示さない"),
    -- noWitnessTodo
    ("the proof is accepted by the kernel; what is missing is the satisfiability theorem, so the SQL need not change for this. (1) It was forgotten: name it in `witness` (`satGoal_nil` serves where nothing is assumed, `satGoal_of_input` where the SQL measures no size). (2) No method was found: write one concrete input that satisfies every stated assumption and the declared schemas, show that the contracts can be met (Flowtract.GoogleSql.Core.Contract.Realizable), and prove `satGoal` with it. (3) The assumptions cannot hold together: prove that (from all of them, `False`), and tell the owner of the requirements which ones; do not drop or weaken one to get a result. Say which of the three you established: a proof that was not found is not a contradiction",
     "証明はカーネルが受理している。足りないのは充足可能性の定理なので、このために SQL を変える必要は無い。(1) 書き忘れた：`witness` に名前を書く（何も仮定しないなら `satGoal_nil`、SQL が大きさを測らないなら `satGoal_of_input` が使える）。(2) 方法が見つからなかった：明示されたすべての前提と宣言されたスキーマを満たす具体的な入力を 1 つ書き、契約が満たせること（Flowtract.GoogleSql.Core.Contract.Realizable）を示し、それで `satGoal` を証明する。(3) 前提が両立しえない：それを証明し（すべての前提から `False`）、どの前提かを要件の責任者に伝える。結果を得るために前提を落としたり弱めたりしない。3 つのうちどれを確かめたかを述べる。証明が見つからなかったことは、矛盾ではない"),
    -- viewScope
    ("The target is a logical view. What is verified is the view's own query: the rows it yields at a moment of reference, for every input database that satisfies the premises at that moment. A query outside the dependency closure that reads the view is not part of the model: nothing is said about what such a reader returns, and a proposition of the kind success says that the view's own query cannot fail, not that a reader of the view cannot fail (BigQuery may evaluate a reader's expressions also on rows that the filter of the view drops).",
     "対象は論理ビューである。検証するのは、ビュー自身のクエリである。参照した時点で前提を満たすどの入力データベースについても、そのとき得られる行について述べる。依存閉包の外の、ビューを読むクエリは、モデルに含まれない。そのような読み手が何を返すかについては、何も述べない。成功の種類の命題は、ビュー自身のクエリが失敗しえないことを述べるのであり、ビューの読み手が失敗しえないことは述べない（BigQuery は、ビューの条件が落とす行の上でも、読み手の式を評価することがある）。"),
    -- causeScope
    ("This cause is part of what the Lean kernel confirmed: the data of the counterexample state it, and the accepted theorem proves for the model of this run that the stated error is possible at the stated place on the stated row (Flowtract.Verify.Counterexample.CauseHolds, part of Flowtract.Verify.runRefutes). It is ONE cause that exists in the formal model, not the only one: other rows, other places and other nodes may make the run fail as well, and nothing is said about them.",
     "この原因は、Lean のカーネルが確認したことの一部である。反例のデータがそれを述べ、受理された定理が、この実行のモデルについて、述べられたエラーが、述べられた場所の、述べられた行で起こりうることを証明している（Flowtract.Verify.Counterexample.CauseHolds。Flowtract.Verify.runRefutes の一部）。形式モデルに存在する 1 つの原因であり、ただ 1 つの原因ではない。ほかの行、ほかの場所、ほかのノードも実行を失敗させるかもしれず、それらについては何も述べない。"),
    -- noCauseText
    ("The data of this counterexample state no cause. Confirmed is that the formal model permits a run on the input that can meet an error of the stated kind; which node, which place in its query and which row is NOT part of what the kernel confirmed. To have it confirmed, state it in the data (the field `cause` of Flowtract.Verify.Counterexample).",
     "この反例のデータは、原因を述べていない。確認されているのは、述べられた種類のエラーが起こりうる実行を、形式モデルがこの入力の上で許すことである。どのノードの、クエリのどの場所の、どの行かは、カーネルが確認したことに含まれない。確認するには、データに述べる（Flowtract.Verify.Counterexample の欄 `cause`）。"),
    -- referenceText
    ("The same is shown by the run that evaluates every condition where the query has it; it does not rest on an earlier evaluation.",
     "どの条件も問い合わせに書かれた位置で評価する実行も、同じことを示す。条件を早く評価することには頼らない。"),
    ("The run may rest on the rule of the formal model that BigQuery may evaluate a condition or an expression earlier than the query has it, for example an expression on a row that a condition drops. The data do not claim that the evaluation in the written order shows the same. The documentation of BigQuery does not exclude such an evaluation; whether it happens for this SQL is not known.",
     "この実行は、BigQuery が条件や式を、問い合わせに書かれた位置より早く評価しうるという、形式モデルの決まりに頼っていることがある。例えば、条件が除く行の上での式の評価である。書かれた順の評価が同じことを示すとは、データは主張していない。BigQuery の文書は、そのような評価を除いていない。この SQL でそれが起こるかどうかは、分かっていない。"),
    -- realizabilityText
    ("Realizable in the formal model (a theorem of the specification, Flowtract.Verify.confirmed_counterexample_realizable, not a check of this run): for the input printed here complete input tables of the formal model exist — every declared input table with every declared column, also the columns the value model leaves out — that conform to the declared schemas, whose view through the value model is exactly this input, and that satisfy the stated assumptions. The run is one of the formal model; that the resolved statements of this run permit it is not proved. This is a statement about the formal model only. Whether such data exist or can exist in a real environment is NOT confirmed: the cells of the columns outside the value model are abstract in the model (no value of their types is constructed), and every constraint of the real tables other than the declared columns, types and modes is a premise only where it is stated as an assumption in Lean.",
     "形式モデルの中で実現できる（仕様の定理 Flowtract.Verify.confirmed_counterexample_realizable であり、この実行での検査ではない）。ここに印刷した入力について、形式モデルの完全な入力テーブルが存在する。宣言されたどの入力テーブルも、値のモデルが省く列を含む、宣言されたすべての列を持ち、宣言されたスキーマに合い、値のモデルを通して見ると、ちょうどこの入力であり、明示された前提を満たす。実行は形式モデルのものであり、この実行の解決済みの文がそれを許すことは証明していない。これは形式モデルについての文でしかない。そのようなデータが実際の環境に在ること、在りうることは確認していない。値のモデルの外の列の中身は、モデルの中では抽象的である（その型の値は作っていない）。宣言された列、型、モード以外の、実際のテーブルの制約は、Lean で前提として述べられているときにだけ、前提である。"),
    -- executionContextText
    ("Execution context: the result shown depends on no day of the run and on no answer of external processing other than those listed with the data; this is part of what the kernel confirmed. The choices of the engine that lead to it (the order in which rows are seen, the rows computed before a condition drops them) are choices the formal model permits; they are in the proof and are not printed here.",
     "実行時の文脈：示した結果は、データと一緒に挙げたもの以外の、実行日にも、外部の処理の答えにも依存しない。これは、カーネルが確認したことの一部である。この結果に至るエンジンの選択（行を見る順序、条件が落とす前に計算する行）は、形式モデルが許す選択である。それは証明の中にあり、ここには印刷しない。"),
    -- unfitText
    ("The input of the candidate has a value that the declared table cannot hold: a value of another type, a NULL where the declaration says REQUIRED, a NULL array or an array with a NULL element. Such an input is never confirmed as a counterexample (Flowtract.Verify.InputRow). The proof goals do not speak about such an input either. If the real table can hold it, the declared schema is wrong and has to be corrected; an array column of BigQuery never holds NULL and has no NULL element.",
     "候補の入力に、宣言されたテーブルが持ちえない値がある。型の違う値、REQUIRED と宣言された場所の NULL、NULL の配列、NULL の要素を持つ配列のどれかである。そのような入力が反例として確認されることは無い（Flowtract.Verify.InputRow）。証明目標も、そのような入力については述べない。実際のテーブルがそれを持ちうるなら、宣言されたスキーマが誤っており、直さなければならない。BigQuery の配列の列は、NULL にならず、NULL の要素も持たない。"),
    -- expectedRun
    ("no run of the formal model on an admissible input, with any answers the contracts permit, can meet an error",
     "許される入力の上で、契約が許すどの答えについても、形式モデルのどの実行にもエラーが起こりえない"),
    -- expectedPost
    ("the table of every successful run on an admissible input satisfies the statement",
     "許される入力の上で成功したどの実行のテーブルも、文を満たす"),
    -- reasonRun
    ("on the input below the formal model permits a run that can meet a run-time error",
     "以下の入力の上で、形式モデルは、実行時エラーが起こりうる実行を許す"),
    -- statedKindsText
    ("The assumptions an author states are of exactly two kinds. A common assumption (`commonAssumptions` of the requirement system) is a premise of every proposition and of normal execution. An individual assumption (`assumptions` of a proposition) is a premise of that proposition and of normal execution. The goal of a proposition is stated under the common assumptions and its own individual ones; the goal of normal execution under all of them. Every proof needs a satisfiability witness of exactly the set its goal is stated under. Every goal has further premises that nobody writes per proposition: the declared schemas of the input tables, the contracts of the external processing the SQL calls, and, where the SQL measures sizes, the capacity of the execution environment.",
     "作成者が述べる前提は、ちょうど 2 種類である。共通の前提（要件体系の `commonAssumptions`）は、すべての命題と正常実行の前提である。個別の前提（命題の `assumptions`）は、その命題と正常実行の前提である。命題の目標は、共通の前提と自分の個別の前提のもとで述べ、正常実行の目標は、すべての前提のもとで述べる。どの証明にも、その目標に付く前提の集まりちょうどについての、充足可能性の証明が要る。どの目標にも、命題ごとに書くものではない前提がさらにある。入力テーブルの宣言されたスキーマ、SQL が呼ぶ外部の処理の契約、SQL が大きさを測るところでは実行環境の容量である。"),
    -- contractsText
    ("Every result of this report rests on these contracts of external processing. It is no unconditional guarantee: it holds as far as the real processing satisfies them, which is confirmed outside Flowtract.",
     "この報告のどの結果も、これらの外部の処理の契約に頼っている。無条件の保証ではない。実際の処理が契約を満たす限りで成り立ち、そのことは Flowtract の外で確認する。"),
    -- orderingText
    ("These nodes run after an assertion of Dataform. That the assertion holds is no premise of any proof here and replaces none. If it fails, Dataform does not run the node, and its table stays as it was: the proof of normal execution does not exclude this stop.",
     "これらのノードは、Dataform のアサーションの後に実行される。アサーションが成り立つことは、ここのどの証明の前提でもなく、どの証明の代わりにもならない。アサーションが失敗すると、Dataform はノードを実行せず、そのテーブルは前のまま残る。正常実行の証明は、この停止を除外しない。"),
    -- noInterference
    ("Nothing outside the dependency closure writes the tables of the closure during the run.",
     "依存閉包の外のものが、実行の間に、依存閉包のテーブルに書き込むことは無い。"),
    -- standardUpdate
    ("The framework replaces the table of each node as a whole by the result of its query, and creates a logical view with the query of its node.",
     "フレームワークは、各ノードのテーブルの全体をクエリの結果で置き換え、論理ビューをそのノードのクエリで作る。"),
    -- witness
    ("the assumptions are proved to hold together; whether they can when the input tables have rows is not confirmed, because the theorem does not say it",
     "前提が両立することは証明されている。入力テーブルに行があるときにも両立するかは、定理が述べていないので、確認されていない"),
    -- witness
    ("the assumptions are proved to hold together for empty input tables; whether they can hold together when the tables have rows is not confirmed",
     "空の入力テーブルについて、前提が両立することが証明されている。テーブルに行があるときにも両立するかは、確認されていない"),
    -- witness
    ("the assumptions are proved to hold together ONLY when every input table is empty: no input with rows satisfies them, so the result says nothing about real data",
     "前提は、すべての入力テーブルが空のときにしか両立しないことが証明されている。行のある入力は前提を満たさないので、この結果は実際のデータについて何も述べない"),
    -- witness
    ("the assumptions are proved to hold together also for input in which every input table has rows",
     "すべての入力テーブルに行がある入力についても、前提が両立することが証明されている"),
    -- size
    ("Every number of rows that a COUNT gives in this run is within INT64.",
     "この実行で COUNT が返すどの行数も、INT64 に収まる。"),
    -- size
    ("Every number that ROW_NUMBER gives in this run is within INT64.",
     "この実行で ROW_NUMBER が返すどの番号も、INT64 に収まる。"),
    -- size
    ("Every length of a string or an array that this run measures or builds is within INT64.",
     "この実行で測る、または作る文字列や配列のどの長さも、INT64 に収まる。"),
    -- cx.premisesThatHold.text
    ("the input satisfies the declared schemas (every row is one the declared table can hold) and ALL the assumptions the requirement system states (the common ones and the individual ones of every proposition): the set the goal of normal execution is stated under",
     "入力は、宣言されたスキーマ（どの行も、宣言されたテーブルが持ちうるもの）と、要件体系が述べるすべての前提（共通の前提と、すべての命題の個別の前提）を満たす。正常実行の目標に付く前提の集まりである"),
    -- cx.premisesThatHold.text
    ("the input satisfies the declared schemas (every row is one the declared table can hold), the common assumptions of the requirement system and the individual assumptions of this proposition: the set the goal of this proposition is stated under. An individual assumption of another proposition need not hold on it",
     "入力は、宣言されたスキーマ（どの行も、宣言されたテーブルが持ちうるもの）、要件体系の共通の前提、この命題の個別の前提を満たす。この命題の目標に付く前提の集まりである。ほかの命題の個別の前提は、この入力の上で成り立つとは限らない"),
    -- cx.content.outcome.text
    ("a run-time error of the formal SQL semantics is possible: such a run fails and writes no result",
     "形式的な SQL の意味論の実行時エラーが起こりうる。そのような実行は失敗し、結果を書かない"),
    -- cx.content.outcome.error.text
    ("overflow (a result outside the range of its type)",
     "オーバーフロー（結果が型の範囲の外にある）"),
    -- cx.content.outcome.error.text
    ("division by zero",
     "0 による除算"),
    -- cx.content.outcome.error.text
    ("an array position outside the array",
     "配列の範囲の外の位置"),
    -- cx.content.outcome.error.text
    ("a scalar subquery with more than one row",
     "2 行以上を返したスカラーサブクエリ"),
    -- cx.content.outcome.error.text
    ("an array with a NULL element in the result of a statement",
     "文の結果にある、NULL の要素を持つ配列"),
    -- cx.content.outcome.error.text
    ("the failure of an external call",
     "外部の呼び出しの失敗"),
    -- cx.content.outcome.error.text
    ("a row count outside INT64",
     "INT64 に収まらない行数"),
    -- cx.content.outcome.error.text
    ("a row number outside INT64",
     "INT64 に収まらない行番号"),
    -- cx.content.outcome.error.text
    ("a length outside INT64",
     "INT64 に収まらない長さ"),
    -- trust
    ("Only the query of each node was translated. That the framework creates the table of a node by replacing it with the result of that query, and a logical view with the query of its node, is the premise of the standard update statements (outsidePremises); the statements the framework sends are in no compiled artifact.",
     "翻訳されたのは各ノードの問合せだけである。フレームワークがノードの表をその問合せの結果で置き換えて作り、論理ビューをそのノードの問合せで作ることは、標準の更新文という前提（outsidePremises）である。フレームワークが送る文はどのコンパイル済み成果物にも無い。"),
    -- trust
    ("The analyzer module is not compiled when this program starts. Its machine code was compiled from the module when the executable of Flowtract was built, by the compiler of the WebAssembly runtime, for the base instruction set of the architecture of the executable without any optional CPU feature, and is embedded in the executable (identity.analyzer.runtime.machineCode); the program loads only that embedded code, keeps no cache of compiled code and takes compiled code from no file, option, environment variable or network. The product is built without a WebAssembly compiler; that is a property of the build, looked at by a search of the executables for the names of the compiler, not proved and not checked at run time. Trusted, not proved and not checked at run time: that the embedded machine code is the correct compilation of the module (the compiler ran at build time, and its output is native code the program trusts as it trusts its own); that the SHA-256 reported for the module (identity.analyzer.moduleSha256) is the one of the bytes that were compiled (the build computes it from the bytes it compiles; the module itself is not in the executable and is not hashed at run time); that what the compiler recorded in the code about its own settings is true of the instructions; and the build that produced the executable. Checked by the runtime when the code is loaded: that the code records the same major version of the runtime (the runtime compares the major version only: that the compiler and the runtime that loads the code are the same exact release rests on the exact version requirements, the lock file and the build script of the build, not on a check at run time), the architecture and operating system of this program, and the fuel accounting, the WebAssembly features and the memory layout of the engine that runs it; and that the code is recorded as using no optional CPU feature the runtime asks the processor about (the runtime would accept the AArch64 settings sign_return_address, sign_return_address_all, sign_return_address_with_bkey and use_bti without asking). Checked by the program itself before it hands the code to the runtime, and by the build, from the record the compiler wrote into the code: that NaN canonicalization is recorded as on (the runtime does not compare that setting) and that every setting of the architecture, the four named ones included, is recorded as off; what the program reports about NaN canonicalization and CPU features to this translation step is read from that record, not from a constant. Code that fails one of these checks is not run. Not checked at run time: the bytes of the machine code themselves. Their SHA-256 is in no answer of this command, because it differs by target; the operation build-record of the executable prints it, computed from the bytes in the executable, and no expected value per target is pinned. That the answers of the analyzer do not depend on the architecture, on the operating system or on the settings of the compiler is not proved.",
     "解析器のモジュールは、このプログラムが起動するときにはコンパイルされない。その機械語は、Flowtract の実行ファイルがビルドされたときに、WebAssembly の実行環境のコンパイラによって、実行ファイルのアーキテクチャの基本命令セット向けに、任意の CPU 機能を一切使わずにモジュールからコンパイルされ、実行ファイルに埋め込まれている（identity.analyzer.runtime.machineCode）。プログラムはその埋め込まれたコードだけを読み込み、コンパイル済みコードのキャッシュを持たず、コンパイル済みコードをファイル、オプション、環境変数、ネットワークのいずれからも取らない。製品は WebAssembly のコンパイラなしでビルドされる。これはビルドの性質であり、実行ファイルの中をコンパイラの名前で検索して調べたものであって、証明されておらず、実行時に検査もされない。信頼し、証明されず、実行時に検査されないこと：埋め込まれた機械語がモジュールの正しいコンパイル結果であること（コンパイラはビルド時に動き、その出力は、プログラムが自分自身を信頼するのと同じように信頼するネイティブコードである）。モジュールについて報告される SHA-256（identity.analyzer.moduleSha256）がコンパイルされたバイト列のものであること（ビルドはそれをコンパイルするバイト列から計算する。モジュール自体は実行ファイルに含まれず、実行時にハッシュされない）。コンパイラが自分の設定についてコードに記録したことが命令について真であること。そして実行ファイルを作ったビルド。コードが読み込まれるときに実行環境が検査すること：コードが同じ実行環境のメジャーバージョンを記録していること（実行環境はメジャーバージョンだけを比べる。コンパイラとコードを読み込む実行環境がまったく同じリリースであることは、ビルドの厳密なバージョン要求、ロックファイル、ビルドスクリプトに依っており、実行時の検査には依らない）、このプログラムのアーキテクチャとオペレーティングシステム、そしてそれを実行するエンジンの燃料の計上、WebAssembly の機能、メモリ配置。さらに、実行環境がプロセッサに問い合わせる任意の CPU 機能をコードが使わないと記録されていること（実行環境は AArch64 の設定 sign_return_address、sign_return_address_all、sign_return_address_with_bkey、use_bti を問い合わせずに受け入れてしまう）。コードを実行環境に渡す前にプログラム自身が、そしてビルドが、コンパイラがコードに書き込んだ記録から検査すること：NaN の正規化が有効と記録されていること（実行環境はその設定を比べない）、および名前を挙げた 4 つを含むアーキテクチャのすべての設定が無効と記録されていること。プログラムが NaN の正規化と CPU 機能についてこの翻訳ステップに報告することは、定数からではなくその記録から読まれる。これらの検査のいずれかに失敗したコードは実行されない。実行時に検査されないこと：機械語のバイト列そのもの。その SHA-256 はターゲットごとに異なるため、このコマンドのどの回答にも含まれない。実行ファイルの操作 build-record が実行ファイル内のバイト列から計算してそれを表示し、ターゲットごとの期待値は固定されていない。解析器の回答がアーキテクチャ、オペレーティングシステム、コンパイラの設定に依存しないことは証明されていない。"),
    -- trust
    ("The requirement system, the statements, the assumptions, the evidence and the proofs are read from the compiled modules of the Lean project. In every run Flowtract takes the lock of its build area (waiting while another run of the project is going on), then takes a copy of the sources as they are at that time and has lake build that copy, in its own build area inside the project (the directory .flowtract/build; the build directory .lake/build of the user is neither read nor changed). Copied are the files of the project directory and of the directory of every package that the manifest of the project (lake-manifest.json) names by a local path, directly or through another package, without their directories .lake, .flowtract and .git; a package named by a local path is copied wherever its directory lies, also inside the packages directory of the project. Inside these directories no link is followed: a symbolic link or a junction there that leads to a file or a directory ends the run as unusable input, and a link that leads nowhere is left out. Links at or above the paths the caller names (the project directory, every path of a compiled artifact) and above the directory of a package named by a local path are followed: after the run has the lock all these paths are resolved in one step, before anything is read, and for each the entries on the way to it are taken (of a link: which entry it is, its times and its target; of any other entry: which entry it is); they are taken again after everything was read twice and must be the same, and a project path that leads to another directory than when the run began, or a way through a link that Flowtract cannot take itself, ends the run as unusable input. The compiled Dataform or dbt artifacts of the run are read in the same two passes as the sources. Every file, of the sources and of the artifacts, is read a second time after all were read once, and at both readings Flowtract takes what the file system says about the file and about its directory (which file it is, its size, the times of its last change); the run ends as unusable input unless the bytes and these facts agree between the two readings. Shown by this, when it succeeds: every file had the same bytes at two readings, was the same file with the same size and the same times of its last change at both, and all first readings came before all second readings. Not shown: that no program wrote in between. In particular a write through a memory mapping is not seen (on Windows it changes neither time of the file while the mapping is open; on Linux the times are set only when the changed pages are written back): a program that changes a file through a mapping and changes it back between the two readings can make the run take a content that did not exist at one moment. With that limit, what is verified is one consistent content of the sources and of the artifacts together, the one of a moment after the run took the lock: a source that is edited while the run goes on changes nothing of that run, and the identification of the specification in this report is computed from what was compiled of the copy. The copy is built in two phases: first the modules of the specification (the modules flowtract.toml names under [verify] specification, with the modules they import), without the proofs; then the modules of the proofs. Nothing an earlier run compiled of the modules of the project itself or of a package named by a local path is used again: at the start of every run, under a lock that one run holds at a time, the build directory of the area is removed, and these modules are compiled from the copy of their sources in a directory of the run that is new and empty, so that a change of a source, or of a file inside the project or inside such a package that a source reads while it is compiled, is judged by the run that follows it. In every run the goals are generated anew and the kernel is asked about every theorem. The lake processes of the run are given a directory that is new and empty as their artifact cache. Not copied and used as lake finds them: the packages the manifest names at a fixed revision of a repository (Mathlib for example), each in its own directory of the packages directory of the project, and the formal package of Flowtract; lake builds a module of them again only when it finds it out of date. Every loaded module that has the name of a module of the formal package must be, wherever it was read from, the compiled module this tool was built with (compared by the size and a 64-bit hash of the file), and a package that the project names by a local path under the name of the formal package must hold no other module and must not name an output directory of its own; otherwise the run ends as unusable input. The modules flowtract.toml names and the modules that define the requirement systems, the statements, the assumptions and the evidence must be read from the build of the copy of the project, and every other module that is not of the Lean distribution from the directory of the run or from one of the places that are used as found; a run in which a module is read from elsewhere ends as unusable input before anything is judged.",
     "要件体系、言明、前提、証拠、証明は、Lean プロジェクトのコンパイル済みモジュールから読まれる。毎回の実行で Flowtract はそのビルド領域のロックを取り（プロジェクトの別の実行が進行している間は待つ）、その時点のソースのコピーを取り、プロジェクトの中にある自身のビルド領域（ディレクトリ .flowtract/build。利用者のビルドディレクトリ .lake/build は読みも変更もしない）で、lake にそのコピーをビルドさせる。コピーされるのは、プロジェクトのディレクトリのファイルと、プロジェクトのマニフェスト（lake-manifest.json）が直接または別のパッケージを通じてローカルパスで名指すすべてのパッケージのディレクトリのファイルであり、それらのディレクトリ .lake、.flowtract、.git は除く。ローカルパスで名指されるパッケージは、そのディレクトリがどこにあっても、プロジェクトの packages ディレクトリの中にあっても、コピーされる。これらのディレクトリの中ではどのリンクも辿らない。そこにあるシンボリックリンクやジャンクションでファイルやディレクトリに至るものは実行を使えない入力として終わらせ、どこにも至らないリンクは除かれる。呼び出し元が名指すパス（プロジェクトのディレクトリ、コンパイル済み成果物のすべてのパス）の位置またはその上にあるリンク、およびローカルパスで名指されるパッケージのディレクトリの上にあるリンクは辿られる。実行がロックを取った後、何かを読む前に、これらのパスはすべて一度に解決され、それぞれについて、そこに至る途中の項目が記録される（リンクについては、どの項目か、その時刻、その行き先。それ以外の項目については、どの項目か）。それらはすべてが 2 回読まれた後にもう一度記録され、同じでなければならない。実行の開始時とは別のディレクトリに至るプロジェクトのパス、または Flowtract 自身が辿ることのできないリンクを通る経路は、実行を使えない入力として終わらせる。実行の Dataform または dbt のコンパイル済み成果物は、ソースと同じ 2 回の読み取りで読まれる。ソースと成果物のすべてのファイルは、すべてが一度読まれた後に 2 回目に読まれ、両方の読み取りで Flowtract は、ファイルとそのディレクトリについてファイルシステムが示すこと（どのファイルか、その大きさ、最終変更の時刻）を取る。2 回の読み取りの間でバイト列とこれらの事実が一致しなければ、実行は使えない入力として終わる。これが成功したときに示されること：すべてのファイルは 2 回の読み取りで同じバイト列を持ち、両方で同じ大きさと同じ最終変更時刻を持つ同じファイルであり、すべての 1 回目の読み取りはすべての 2 回目の読み取りより前に行われた。示されないこと：その間にどのプログラムも書き込まなかったこと。特にメモリマッピングを通じた書き込みは見えない（Windows ではマッピングが開いている間はファイルのどちらの時刻も変わらず、Linux では変更されたページが書き戻されるときにだけ時刻が設定される）。マッピングを通じてファイルを変え、2 回の読み取りの間に元に戻すプログラムは、どの一時点にも存在しなかった内容を実行に取らせることができる。その限界のもとで、検証されるのは、ソースと成果物を合わせた 1 つの一貫した内容であり、実行がロックを取った後のある時点のものである。実行中に編集されたソースはその実行の何も変えず、この報告の仕様の識別は、コピーからコンパイルされたものから計算される。コピーは 2 つの段階でビルドされる。まず仕様のモジュール（flowtract.toml が [verify] specification の下で名指すモジュールと、それらが import するモジュール）を証明なしでビルドし、次に証明のモジュールをビルドする。プロジェクト自身のモジュール、またはローカルパスで名指されるパッケージのモジュールについて、以前の実行がコンパイルしたものは何も再び使われない。毎回の実行の開始時に、一度に 1 つの実行だけが持つロックのもとで、領域のビルドディレクトリは削除され、これらのモジュールは、新しく空である実行のディレクトリで、ソースのコピーからコンパイルされる。そのため、ソースの変更、またはプロジェクトやそのようなパッケージの中のファイルでソースがコンパイル中に読むものの変更は、その後に続く実行によって判定される。毎回の実行で目標は新たに生成され、カーネルはすべての定理について問われる。実行の lake プロセスには、新しく空のディレクトリが成果物のキャッシュとして与えられる。コピーされず、lake が見つけたとおりに使われるもの：マニフェストがリポジトリの固定されたリビジョンで名指すパッケージ（例えば Mathlib）で、それぞれプロジェクトの packages ディレクトリの中の自身のディレクトリにあるもの、そして Flowtract の形式パッケージ。lake はそれらのモジュールを、古くなっていると判断したときにだけビルドし直す。形式パッケージのモジュールの名前を持つ読み込まれたすべてのモジュールは、どこから読まれたものであっても、このツールがビルドされたときのコンパイル済みモジュールでなければならず（ファイルの大きさと 64 ビットのハッシュで比べる）、プロジェクトが形式パッケージの名前でローカルパスにより名指すパッケージは、ほかのモジュールを持ってはならず、自身の出力ディレクトリを名指してはならない。そうでなければ実行は使えない入力として終わる。flowtract.toml が名指すモジュールと、要件体系、言明、前提、証拠を定義するモジュールは、プロジェクトのコピーのビルドから読まれなければならず、Lean ディストリビューションのものではないほかのすべてのモジュールは、実行のディレクトリから、または見つけたとおりに使われる場所の 1 つから読まれなければならない。モジュールがほかの場所から読まれた実行は、何かが判定される前に使えない入力として終わる。"),
    -- trust
    ("The requirement system, the statements and the assumptions are read only from modules of the first phase: a run ends as unusable input if one of them is defined in a module that was built with the proofs, or if the specification imports a module of the proofs or the generated goals module. What is judged is bound to the first phase by content, inside the program that judges. After the first phase, before any module of the proofs is compiled, the verifier loads the compiled specification and computes an identification (SHA-256) of the declarations it has loaded: the constant of the requirement systems, every statement and assumption the systems name, the definitions of the proof goals and of the semantics, and every declaration of the project, of the formal package and of any other package the project requires that these refer to through types, bodies of definitions and constructors, so that a change of a definition the specification depends on changes the identification (a declaration of the Lean distribution enters with its name, kind and type, not its body). After the proofs were built, the verifier that judges loads the modules into memory of its own, which is not shared with the files (it checks that the Lean runtime says so), computes the same identification from what it has loaded, and ends the run as unusable input unless it is the one of the first phase. The goal terms, the comparison of types, the second check by the kernel and the collection of axioms read that same loaded content, and the run ends as a failure if a constant of the goal terms is outside the identification. So a compiled file of the specification that is changed after the first phase, whether it is left changed or put back, either changes the declarations the judging program has loaded, which ends the run, or does not, and then takes no part. In addition the SHA-256 of every compiled file read as the specification is recorded after the first phase and compared after the proofs were built and after the verifier has answered; this sees a file that is left changed early and is not what the statement above rests on. The evidence only names theorems, and a theorem is checked again by the kernel wherever it is defined. A proof file does not supply or replace the statement it is checked against by what it defines or by changing compiled files of the specification while it is built, except by the means stated next.",
     "要件体系、言明、前提は第 1 段階のモジュールからだけ読まれる。そのいずれかが証明とともにビルドされたモジュールで定義されている場合、または仕様が証明のモジュールや生成された目標のモジュールを import している場合、実行は使えない入力として終わる。判定されるものは、判定するプログラムの中で、内容によって第 1 段階に結び付けられる。第 1 段階の後、証明のどのモジュールもコンパイルされる前に、検証器はコンパイルされた仕様を読み込み、読み込んだ宣言の識別（SHA-256）を計算する。対象は、要件体系の定数、体系が名指すすべての言明と前提、証明目標と意味論の定義、そしてこれらが型、定義の本体、構成子を通じて参照する、プロジェクト、形式パッケージ、プロジェクトが要求するほかのパッケージのすべての宣言である。そのため、仕様が依存する定義の変更は識別を変える（Lean ディストリビューションの宣言は、本体ではなく、名前、種類、型で入る）。証明がビルドされた後、判定する検証器はモジュールを、ファイルと共有されない自身のメモリに読み込み（Lean の実行時環境がそう言うことを検査する）、読み込んだものから同じ識別を計算し、それが第 1 段階のものでなければ実行を使えない入力として終わらせる。目標の項、型の比較、カーネルによる 2 回目の検査、公理の収集はその同じ読み込まれた内容を読み、目標の項の定数が識別の外にあれば実行は失敗として終わる。したがって、第 1 段階の後に変更された仕様のコンパイル済みファイルは、変更されたままであれ元に戻されたのであれ、判定するプログラムが読み込んだ宣言を変えて実行を終わらせるか、変えずに何の役割も果たさないかのいずれかである。加えて、仕様として読まれたすべてのコンパイル済みファイルの SHA-256 が第 1 段階の後に記録され、証明がビルドされた後と検証器が答えた後に比べられる。これは早い時点で変更されて変更されたままのファイルを見るものであり、上の言明が拠り所とするものではない。証拠は定理を名指すだけであり、定理はどこで定義されていてもカーネルによってもう一度検査される。証明ファイルは、次に述べる手段によるほかは、それが定義するものによっても、ビルド中に仕様のコンパイル済みファイルを変えることによっても、それが照らして検査される言明を提供したり置き換えたりしない。"),
    -- trust
    ("Building a Lean project runs code of the project with the rights of the caller: its lakefile, and macros, elaborators and commands such as #eval in its source files, also in a proof file. Flowtract does not restrict what that code does (there is no sandbox; an isolated environment for Lean code that is not trusted is the responsibility of the user). Flowtract presupposes a normal development environment; deliberate tampering by another program, a tampered tool, package or toolchain and malicious code of the project or of a package it requires are a trust boundary. Not excluded, and each able to make a run report a verification that the sources do not support: a program that is already running when the run begins (left by an earlier run, by an earlier build of the project or by anything else) and changes compiled files while the first phase is built or identified, since the identification then describes the changed specification; code of the lakefile or of the specification modules themselves, which runs in the first phase; code that changes the executables of Flowtract, the Lean toolchain with its compiled modules, lake, or the memory of a running program of the run. The identification binds the judgement to what the first phase gave; it does not show that the first phase gave the compilation of the sources.",
     "Lean プロジェクトをビルドすることは、プロジェクトのコードを呼び出し元の権限で実行する。その lakefile、そしてソースファイルの中のマクロ、エラボレータ、#eval のようなコマンドであり、証明ファイルの中のものも含む。Flowtract はそのコードが行うことを制限しない（サンドボックスは無い。信頼されない Lean コードのための隔離された環境は利用者の責任である）。Flowtract は通常の開発環境を前提とする。別のプログラムによる意図的な改竄、改竄されたツール、パッケージ、ツールチェーン、そしてプロジェクトやプロジェクトが要求するパッケージの悪意あるコードは、信頼の境界である。排除されておらず、それぞれが、ソースの裏付けない検証を実行に報告させ得るもの：実行の開始時にすでに動いているプログラム（以前の実行、以前のプロジェクトのビルド、その他の何かが残したもの）で、第 1 段階がビルドまたは識別される間にコンパイル済みファイルを変えるもの。そのとき識別は変更された仕様を記述するからである。第 1 段階で実行される、lakefile や仕様のモジュールそのもののコード。Flowtract の実行ファイル、Lean のツールチェーンとそのコンパイル済みモジュール、lake、または実行の動いているプログラムのメモリを変えるコード。識別は判定を第 1 段階が与えたものに結び付ける。第 1 段階がソースのコンパイル結果を与えたことは示さない。"),
    -- trust
    ("Trusted in addition: the build tool lake and the Lean compiler, that is, that the compiled files of the first phase are the compilation of source files, and of the source files the reader takes for the sources of the project; for the compiled modules of a package at a fixed revision, which is used as found, also that lake builds a module again when its source or what it imports has changed (lake does not see a file that a source of such a package reads while it is compiled). Trusted as program code that is proved nowhere: the copying of the sources and the comparison that shows the copy to be the content of one moment (not seen: a file that is changed and changed back between the two readings through a memory mapping, or by a program that also sets the times of the file back; a link on the way to a named path that is pointed elsewhere and pointed back in quick succession between the two times the way is looked at (on Windows the change time of a junction follows such a change with a lag); a directory on the way to a named path that is no link and is exchanged by renames for another one and exchanged back between the two times the way is looked at; a change on a file system that does not keep which file a file is and when it was changed, or whose clock differs from the clock of this machine), the manifest written for the copy, and the lock. Which files lake compiles is what the lakefile of the project, and of a package it requires, says; in the lakefile.toml of the copy of the project and of a copied package Flowtract takes out the keys of the output directories (buildDir, leanLibDir, nativeLibDir, binDir, irDir) and sets, for the project, the directory of the fetched packages, and changes nothing else. Not covered by the copy: a file outside the project directory and outside the directories of the copied packages that a lakefile names as a source or that a source reads while it is compiled by an absolute path or by a path that leaves its package; such a file is read where it is, at the moment the build reads it. A package named by a local path that is configured by a lakefile written in Lean, or for which the manifest names another configuration file than lakefile.toml, is outside the supported range: the run ends before anything is built.",
     "加えて信頼すること：ビルドツール lake と Lean のコンパイラ、すなわち第 1 段階のコンパイル済みファイルがソースファイルのコンパイル結果であり、それも読み取り側がプロジェクトのソースとして取るソースファイルのコンパイル結果であること。見つけたとおりに使われる、固定されたリビジョンのパッケージのコンパイル済みモジュールについては、さらに、ソースまたはそれが import するものが変わったときに lake がモジュールをビルドし直すこと（そのようなパッケージのソースがコンパイル中に読むファイルを lake は見ない）。どこでも証明されていないプログラムコードとして信頼すること：ソースのコピーと、コピーが 1 つの時点の内容であることを示す比較（見えないもの：2 回の読み取りの間にメモリマッピングを通じて、またはファイルの時刻も戻すプログラムによって、変更されて元に戻されたファイル。名指されたパスに至る途中のリンクで、経路が調べられる 2 回の間に素早く別の場所に向けられて元に戻されたもの（Windows ではジャンクションの変更時刻はそのような変更に遅れて追従する）。名指されたパスに至る途中の、リンクではないディレクトリで、経路が調べられる 2 回の間に名前の変更によって別のものと入れ替えられて元に戻されたもの。どのファイルがどのファイルかといつ変更されたかを保持しないファイルシステム、または時計がこのマシンの時計と異なるファイルシステムでの変更）、コピーのために書かれるマニフェスト、そしてロック。lake がどのファイルをコンパイルするかは、プロジェクトの lakefile と、それが要求するパッケージの lakefile が述べることである。プロジェクトのコピーとコピーされたパッケージの lakefile.toml において、Flowtract は出力ディレクトリのキー（buildDir、leanLibDir、nativeLibDir、binDir、irDir）を取り除き、プロジェクトについては取得されたパッケージのディレクトリを設定し、ほかは何も変えない。コピーが覆わないもの：プロジェクトのディレクトリの外、かつコピーされたパッケージのディレクトリの外にあるファイルで、lakefile がソースとして名指すもの、またはソースがコンパイル中に絶対パスやそのパッケージの外に出るパスで読むもの。そのようなファイルは、ビルドがそれを読む時点で、それがある場所で読まれる。ローカルパスで名指されるパッケージで、Lean で書かれた lakefile で構成されるもの、またはマニフェストが lakefile.toml 以外の構成ファイルを名指すものは、対応範囲の外である。実行は何かがビルドされる前に終わる。"),
    -- trust
    ("The compiled modules of the packages that are used as found — the packages the manifest of the project names at a fixed revision of a repository, Mathlib for example, and the formal package of Flowtract, which is part of the tool and which a project names by a local path — are the files lake resolves for the project: before lake is started, Flowtract reads from the files of the repository of a package at a fixed revision that it is a repository of its own at the revision the manifest names, and asks git, where git can be started, whether the repository it works on there is that one and none above it (local changes in a checkout are not looked for), lake is told where they are and fetches and checks out none (nor does it download the compiled release of a package whose own lakefile asks for one), lake builds their modules in their own directories when it finds them out of date, the run does not build them from nothing, and the bytes of the modules of a package at a fixed revision are compared with nothing. Of the formal package, when the project names it by a local path, every compiled module the project loads must have the size and the 64-bit hash (the hash function of the Lean runtime, which is not a cryptographic hash) of the compiled module this tool was built with, and a module the tool does not have is refused: the name of the package identifies nothing, and a formal package that was changed and compiled again is not used. That comparison is program code of the verifier; it reads the file again after the module was loaded, it does not withstand a file constructed to have the same size and hash, and it is not made for a formal package that a project obtains as a package at a fixed revision. How a package was fetched and built is outside Flowtract. Checked of them: the declarations that the semantics digest covers are compared with the ones of this tool; every declaration a theorem or a goal refers to is checked again by the kernel (which shows that it is well typed, not that it is the compilation of its source), and every axiom a theorem reaches, in whatever package, is collected, so that a proof resting on an axiom other than the permitted three is not accepted; and those of their declarations that the specification and the proof goals refer to are part of the identification described above and of the identification of the requirement system, so that a change of a definition the specification depends on changes them, and a change during the run, after the first phase, ends the run. Not detected: a compiled module of a package at a fixed revision that was altered before the run, unless its declarations covered by these identifications differ. Such a module can change what the source files of the project mean when they are compiled — an added macro, notation, elaborator, instance or coercion can make the compiled requirement another one than its source text says — and it can give a declaration that the identifications do not cover another content than its source.",
     "見つけたとおりに使われるパッケージ ― プロジェクトのマニフェストがリポジトリの固定されたリビジョンで名指すパッケージ（例えば Mathlib）と、ツールの一部でありプロジェクトがローカルパスで名指す Flowtract の形式パッケージ ― のコンパイル済みモジュールは、lake がプロジェクトのために解決するファイルである。Flowtract は、lake を起動する前に、固定されたリビジョンのパッケージがそれ自身のリポジトリであり、マニフェストの名指すリビジョンにあることを、そのリポジトリのファイルから読み、git を起動できるときは、git がそこで操作するリポジトリが、上のディレクトリのものではなく、そのパッケージであることを git に問う（チェックアウトの中のローカルな変更は探さない）。lake は、パッケージの場所を渡されるので、取得もチェックアウトもせず（コンパイル済みの配布物を自分の lakefile で求めるパッケージについても、それをダウンロードしない）、古くなっていると判断したときにそれらのモジュールをそれら自身のディレクトリでビルドする。実行はそれらを一からはビルドせず、固定されたリビジョンのパッケージのモジュールのバイト列は何とも比べられない。形式パッケージについては、プロジェクトがローカルパスで名指すとき、プロジェクトが読み込むすべてのコンパイル済みモジュールは、このツールがビルドされたときのコンパイル済みモジュールの大きさと 64 ビットのハッシュ（Lean の実行時環境のハッシュ関数であり、暗号学的ハッシュではない）を持たなければならず、ツールが持たないモジュールは拒否される。パッケージの名前は何も識別せず、変更されてコンパイルし直された形式パッケージは使われない。その比較は検証器のプログラムコードである。それはモジュールが読み込まれた後にファイルをもう一度読む。同じ大きさとハッシュを持つように作られたファイルには耐えず、プロジェクトが固定されたリビジョンのパッケージとして得る形式パッケージについては行われない。パッケージがどのように取得されビルドされたかは Flowtract の外である。それらについて検査されること：意味論ダイジェストが覆う宣言は、このツールのものと比べられる。定理や目標が参照するすべての宣言はカーネルによってもう一度検査され（これはそれが正しく型付けされていることを示すが、それがソースのコンパイル結果であることは示さない）、定理が到達するすべての公理は、どのパッケージにあっても収集されるので、許された 3 つ以外の公理に拠る証明は受理されない。そして、それらの宣言のうち仕様と証明目標が参照するものは、上で述べた識別と要件体系の識別の一部なので、仕様が依存する定義の変更はそれらを変え、第 1 段階の後、実行中の変更は実行を終わらせる。検出されないこと：実行の前に改変された、固定されたリビジョンのパッケージのコンパイル済みモジュール。ただし、これらの識別が覆うその宣言が異なる場合を除く。そのようなモジュールは、プロジェクトのソースファイルがコンパイルされるときにその意味を変え得る ― 追加されたマクロ、記法、エラボレータ、インスタンス、型強制は、コンパイルされた要件を、そのソースの文面が述べるものとは別のものにし得る ― し、識別が覆わない宣言に、そのソースとは別の内容を与え得る。"),
    -- trust
    ("The Lean distribution is the one the toolchain selection of the project names; the version and the source revision written in its compiled files must be those of the Lean this tool was built with, and its content is not compared with anything.",
     "Lean ディストリビューションは、プロジェクトのツールチェーンの選択が名指すものである。そのコンパイル済みファイルに書かれたバージョンとソースのリビジョンは、このツールがビルドされたときの Lean のものでなければならず、その内容は何とも比べられない。"),
    -- trust
    ("Whether a requirement is the right requirement, and whether its Lean statement says what was intended, is not established by any proof. People judge it.",
     "要件が正しい要件であるかどうか、そしてその Lean の言明が意図したことを述べているかどうかは、どの証明によっても確立されない。それは人が判断する。"),
    -- trust
    ("The verified object is the formal model of the given compiled artifacts. That these artifacts are what production runs, that the compile conditions are exhaustive, that the compiled SQL is valid in the real BigQuery environment, and that nothing outside the dependency closure writes the tables is not established.",
     "検証される対象は、与えられたコンパイル済み成果物の形式モデルである。これらの成果物が本番で実行されるものであること、コンパイル条件が網羅的であること、コンパイルされた SQL が実際の BigQuery 環境で有効であること、そして依存閉包の外の何物もその表に書き込まないことは、確立されていない。"),
    -- trust
    ("The semantics digest identifies the formal semantics the goals are stated in. That the value built into the tool is the digest of the definitions compiled into the tool, the reading of the Lean environment it is computed from, and the hash function, are trusted.",
     "意味論ダイジェストは、目標が述べられている形式的な意味論を識別する。ツールに組み込まれた値がツールにコンパイルされた定義のダイジェストであること、それを計算するもととなる Lean 環境の読み取り、そしてハッシュ関数は信頼する。"),
    -- trust
    ("The identification of the specification, of statements, assumptions and proofs is computed from the compiled project by the verifier; it identifies what was checked and manages no versions. The report is computed from the target, the columns and the declared tables of the named statements and assumptions; their propositional content is read by the Lean kernel only.",
     "仕様、言明、前提、証明の識別は、検証器がコンパイルされたプロジェクトから計算する。それは検査されたものを識別し、バージョンを管理しない。報告は、名指された言明と前提の対象、列、宣言された表から計算される。それらの命題としての内容は Lean のカーネルだけが読む。"),
    -- trust
    ("A file in the output directory is replaced without --overwrite only when it is a file Flowtract generated and nobody has changed since: the first line of the generated goals module, of the work package, of the instruction text and of a saved verification result carries the SHA-256 of all the rest of the file, and a file whose first line is not that line for its present content is left as it is. So a change you make to a generated file is not overwritten unless you ask for it (or write the hash of the changed text into the first line yourself).",
     "出力ディレクトリのファイルが --overwrite なしで置き換えられるのは、それが Flowtract の生成したファイルで、その後だれも変更していない場合だけである。生成された目標のモジュール、作業パッケージ、指示のテキスト、保存された検証結果の 1 行目には、ファイルの残りすべての SHA-256 が書かれており、1 行目が現在の内容に対するその行ではないファイルはそのまま残される。したがって、生成されたファイルに対して行った変更は、求めない限り（あるいは変更したテキストのハッシュを自分で 1 行目に書かない限り）上書きされない。"),
    -- op.noInterference
    ("Nothing outside the dependency closure (other actions, hooks, other projects, manual changes) writes these tables between the statements of the run.",
     "依存閉包の外の何物も（ほかのアクション、フック、ほかのプロジェクト、手作業の変更）、実行の文と文の間にこれらの表に書き込まない。"),
    -- op.standardUpdate
    ("The framework creates and updates each table with its standard statements: the table of a node is replaced as a whole by the result of its query, and a logical view is created with the query of its node.",
     "フレームワークは各表をその標準の文で作成・更新する。ノードの表はその問合せの結果で全体が置き換えられ、論理ビューはそのノードの問合せで作られる。"),
    -- op.sqlValidity
    ("The compiled SQL of every node of the closure is valid in the BigQuery environment in which the pipeline runs (it parses and is analysed without error there). Flowtract ran nothing on BigQuery; that the analyzer module accepted the SQL is not that confirmation. Errors that depend on the input data are not part of this premise: they are part of the formal model.",
     "依存閉包のすべてのノードのコンパイルされた SQL は、パイプラインが実行される BigQuery 環境で有効である（そこでエラーなく構文解析され、解析される）。Flowtract は BigQuery で何も実行していない。解析器のモジュールが SQL を受け入れたことは、その確認ではない。入力データに依存するエラーはこの前提の一部ではない。それらは形式モデルの一部である。"),
    -- op.sqlValidityScope
    ("That the compiled SQL is valid in BigQuery does not include that it runs without an error that depends on the input data (an overflow, a failing function call): that is not a premise but the proposition of normal execution, which is proved or reported as not proved in this report, under the stated assumptions and within the formal SQL semantics. Not covered by that proposition and not confirmed by Flowtract: failures the formal semantics does not have (quotas, resource limits, permissions, failures of the framework or of the job).",
     "コンパイルされた SQL が BigQuery で有効であることは、それが入力データに依存するエラー（オーバーフロー、失敗する関数呼び出し）なしに実行されることを含まない。それは前提ではなく正常実行の命題であり、この報告で、明示された前提のもとで、形式的な SQL 意味論の範囲内で、証明されるか、証明されていないと報告される。その命題が覆わず、Flowtract が確認しないもの：形式的な意味論に無い失敗（クォータ、資源の制限、権限、フレームワークやジョブの失敗）。"),
    -- op.statement
    ("The compiled artifacts are the unmodified output of the official CLI for the project that is run, compiled with the settings of the run.",
     "コンパイル済み成果物は、実行されるプロジェクトについての公式 CLI の無改変の出力であり、実行の設定でコンパイルされている。"),
    -- op.statement
    ("No interference from outside the dependency closure of the verified table: no action, hook or operation outside the closure, no other project and no manual change writes or alters the tables of the closure (the detectable candidates are listed, per target, in target.notAnalysed; they are information, not a rejection).",
     "検証される表の依存閉包の外からの干渉が無いこと。依存閉包の外のアクション、フック、操作、ほかのプロジェクト、手作業の変更のいずれも、依存閉包の表に書き込んだり、それを変えたりしない（検出できる候補は対象ごとに target.notAnalysed に挙げられる。それらは情報であり、拒否ではない）。"),
    -- op.statement
    ("The statements that create and update the tables are the standard ones of the framework for the declared update (creation and full refresh replace the table by the result of the query; append inserts; merge by key updates and inserts). Flowtract verifies the compiled queries under this update model, not the statements the framework generates.",
     "表を作成・更新する文は、宣言された更新についてのフレームワークの標準のものである（作成と全件再作成は表を問合せの結果で置き換え、追加は挿入し、キーによるマージは更新と挿入を行う）。Flowtract はこの更新モデルのもとでコンパイルされた問合せを検証するのであり、フレームワークが生成する文を検証するのではない。"),
    -- ne.requirementTitle
    ("normal execution: on every input that satisfies the stated assumptions, the pipeline runs successfully in the formal model",
     "明示された前提を満たすすべての入力について、形式モデル上でパイプラインが正常に実行される"),
    -- ne.assumptionsText
    ("Normal execution is stated under ALL the assumptions the requirement system states: the common assumptions and the individual assumptions of every proposition, together. An assumption that only normal execution needs (a bound that excludes an overflow, for example) is written as a common assumption. The satisfiability witness of normal execution is for this whole set: assumptions that cannot hold together establish nothing.",
     "正常実行は、要件体系が明示する「すべての」前提のもとで述べられる。共通の前提と、すべての命題の個別の前提を、合わせたものである。正常実行だけが必要とする前提（例えばオーバーフローを排除する上限）は、共通の前提として書く。正常実行の充足可能性の証拠は、この集合全体についてのものである。同時に成り立ち得ない前提は何も確立しない。"),
    -- cx.reason
    ("on the input below the formal model permits a successful run whose table does not satisfy the statement",
     "以下の入力の上で、形式モデルは、その表が言明を満たさない成功する実行を許す"),
    -- cx.confirmed.by
    ("the Lean kernel accepted the theorem as a proof of this proposition for the model of this run and the data printed here; allowed axioms only",
     "Lean のカーネルは、この実行のモデルとここに表示したデータについて、この命題の証明としてその定理を受理した。許された公理だけを使う"),
    -- prop.scope
    ("This is a statement about the runs that succeed in the formal model: whenever such a run succeeds on admissible inputs, the resulting table satisfies the statement. By itself it does not say that a run succeeds. Nor does it say, where a run-time error is possible, what the SQL gives when it does not fail (the real engine may succeed where the model has only the failing run, for example when nothing reads the failing column): beside a possible error the resolved statements may permit a result that the model does not list. Both follow together with normal execution, the proposition that no run meets an error under the stated assumptions, which Flowtract generates and reports apart; a verification is established only when that proposition is proved too.",
     "これは、形式モデルで成功する実行についての文である。許される入力の上で、そのような実行が成功したときは、できあがったテーブルは文を満たす。この文だけでは、実行が成功することは言えない。実行時エラーが起こりうるときは、エラーにならなかった SQL の結果（失敗する列を何も読まないときなど、モデルには失敗しか無いのに、実際のエンジンが成功することがある）についても、この文だけでは言えない。起こりうるエラーのそばに、モデルが挙げない結果を、解決済みの文が許すことがあるからである。どちらも、明示された前提のもとでどの実行もエラーに出会わないという命題（正常実行）と合わせて言える。その命題は Flowtract が生成し、別に報告する。検証が成立するのは、その命題も証明されたときだけである。"),
    -- op.statement
    ("dbt: each compile result was compiled in the state the option names (--compiled: the incremental tables do not exist; --compiled-incremental: they exist; --compiled-full-refresh: with the full-refresh flag), and the SQL does not depend on anything else that differs between compile and run (variables, target, environment, time, results of queries during rendering).",
     "dbt：各コンパイル結果は、オプションが名指す状態でコンパイルされている（--compiled：増分の表は存在しない。--compiled-incremental：それらは存在する。--compiled-full-refresh：全件再作成のフラグ付き）。そして SQL は、コンパイルと実行の間で異なるほかの何物（変数、target、環境、時刻、レンダリング中の問合せの結果）にも依存しない。"),
    -- op.statement
    ("dbt: the SQL of no table, no view and no model declared never to be rebuilt (full_refresh: false) depends on the full-refresh request of a run (flags.FULL_REFRESH reaches the body of every model; the formal model has one query for a table or view and no full-refresh run for a model that is never rebuilt). Without --compiled-full-refresh nothing was compared; with it one rendering under the flag was compared. The models concerned are named in warnings (flag_dependence_not_checked, flag_dependence_one_rendering).",
     "dbt：どの表、どのビュー、決して作り直さないと宣言されたどのモデル（full_refresh: false）の SQL も、実行の全件再作成の要求に依存しない（flags.FULL_REFRESH はすべてのモデルの本体に届く。形式モデルは、表やビューについては 1 つの問合せを持ち、決して作り直されないモデルについては全件再作成の実行を持たない）。--compiled-full-refresh が無ければ、何も比べられていない。それがあれば、フラグのもとでの 1 つのレンダリングが比べられた。関係するモデルは警告（flag_dependence_not_checked、flag_dependence_one_rendering）で名指される。"),
    -- reason of a proposition that is not proved
    ("no evidence was given for this proposition",
     "この命題には証拠が与えられていない"),
    -- reason of a proposition that is not proved
    ("the evidence for this proposition contradicts itself",
     "この命題の証拠が互いに食い違っている"),
    -- reason of a proposition that is not proved
    ("the proof uses an assumption the requirement system does not state for this proposition",
     "証明が、要件体系がこの命題に明示していない前提を使っている"),
    -- reason of a proposition that is not proved
    ("the stated assumptions were shown to be contradictory",
     "明示された前提が矛盾していることが示された"),
    -- reason of a proposition that is not proved
    ("no proof was accepted for the goal of this run together with a satisfiability witness of the stated assumptions",
     "この実行の目標の証明が、明示された前提の充足可能性の証拠と組になったものは、1 つも受理されなかった"),
    -- reason of a proposition that is not proved
    ("the closure or the execution environment is outside the supported range",
     "依存閉包または実行環境が、対応範囲の外にある"),
    -- reason of a proposition that is not proved
    ("the theorem named as the proof is missing, is not a proof of the goal generated in this run, was not accepted by the kernel, or depends on an axiom that is not allowed; or a counterexample candidate given for this proposition was not confirmed (such a candidate is not a counterexample)",
     "証明として挙げた定理が無い、この実行で生成された目標の証明でない、カーネルが受理しなかった、または許されない公理に依存している。あるいは、この命題に与えた反例の候補が確認されなかった（そうした候補は反例ではない）"),
    -- reason of a proposition that is not proved
    ("the input of this proposition cannot be used (the statement is not defined for the target with its columns, or the implementation identity does not check)",
     "この命題の入力が使えない（文が、対象とその列について定義されていない、または実装の識別が確かめられない）"),
    -- reason of a proposition that is not proved
    ("the SQL gives other output columns than the ones this statement is about (their number or their types: see the output columns), so the proposition is not judged; this says nothing about its proof",
     "SQL の出力の列が、この文の述べる列と違う（数か型。出力の列の一覧を参照）ので、この命題は判定されない。証明については何も述べていない"),
    -- reason of a proposition that is not proved
    ("a proof was accepted, but the proposition is not shown as proved: the SQL does not give the final table the output columns the specification states (their names, types and order; letter case counts)",
     "証明は受理されたが、証明済みと示さない。SQL の出力の列が、仕様の述べる最終テーブルの出力の列と一致しない（名前・型・順序。大文字と小文字の違いも区別する）") ]

/-- 意味: 名前などが入る場所のある、定型の文 1 つ。`en` と `ja` は、入る場所で区切った文の部分で、入るものは両方で同じ順に並ぶ。

例: `["The table ", " has …"]` と `["表 ", " は…"]` は、間にテーブルの名前が入る。 -/
structure Template where
  en : List String
  ja : List String

/-- 意味: 区切った文の部分の間に、値を順に入れた文。 -/
def fill : List String → List String → String
  | p :: ps, v :: vs => p ++ v ++ fill ps vs
  | ps, _ => String.join ps

/-- 意味: 文 `s` を、部分の並びで区切って、間にある値を取り出したもの。取り出し方が正しいかは、`ja` が、値を入れ直して比べる。 -/
def holes : List String → String → List String
  | [], _ | [_], _ => []
  | [p, q], s => [((s.drop p.length).dropEnd q.length).toString]
  | p :: q :: ps, s =>
    let rest := (s.drop p.length).toString
    match rest.splitOn q with
    | v :: _ => v :: holes (q :: ps) (rest.drop v.length).toString
    | [] => []

/-- 意味: REQUIRED の列についての文の、列の名前の後に続く部分。 -/
def requiredEn : String :=
  " is a premise of every proof goal Flowtract generates from this model, taken from the declared mode REQUIRED: confirm that the column of the real table has the mode REQUIRED (an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise)."

/-- 意味: `requiredEn` の日本語。 -/
def requiredJa : String :=
  "宣言のモード REQUIRED から来る前提で、Flowtract がこのモデルから生成するどの証明目標にも入る。実際の表の列のモードが REQUIRED であることを確認する（REQUIRED は BigQuery が強制する制約である。PRIMARY KEY のような、強制されない制約は、この前提にならない）。"

/-- 意味: 文の途中に、文 `m` を差し込む。`m` の部分の境目が、名前の入る場所になる。 -/
def insertParts (p : List String) (pre : String) (m : List String) (post : String) : List String :=
  match m with
  | [] => p ++ [pre ++ post]
  | [x] => p ++ [pre ++ x ++ post]
  | x :: xs => p ++ [pre ++ x] ++ xs.dropLast ++ [xs.getLastD "" ++ post]

/-- 意味: 入力テーブルのスキーマについての前提の文。`en`、`ja` は、途中に入る、REQUIRED の列についての文とその日本語。 -/
def schemaTemplate (en ja : List String) : Template where
  en := insertParts ["The table "] " of the environment in which the pipeline runs has exactly the columns listed here, in this order, with these types and modes. A column listed without a collation has none, also not through a default collation of its table or dataset." en
    " If the real table declares constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY), its data do not violate them: by the documentation of BigQuery a query over data that violate them may return incorrect results, which is outside the formal model. Flowtract read no real table: the schema is the one declared in Lean."
  ja := insertParts ["パイプラインが実行される環境の表 "] " は、ちょうどここに挙げた列を、この順序で、これらの型とモードで持つ。照合順序（collation）を書いていない列は、照合順序を持たない。表やデータセットの既定の照合順序によって付くことも無い。" ja
    "実際の表が BigQuery の強制しない制約（PRIMARY KEY、FOREIGN KEY）を宣言している場合、そのデータはそれらに違反しない。BigQuery の文書によれば、それらに違反するデータに対する問合せは誤った結果を返し得るが、それは形式モデルの外である。Flowtract は実際の表を読んでいない。スキーマは Lean で宣言されたものである。"

/-- 意味: 行ごとに呼ぶ表関数の契約について、外部で確認する 3 つのことの日本語。`side` は、新しい列の置き場所（前か後）。 -/
def rowwiseJa (side : String) : String :=
  "この処理は、表の行ごとに別々に呼ばれる。結果のどの行も、すべての列が変わらないその行と、契約の新しい列とからなり、新しい列は、表の列の" ++ side ++
    "に来る。表の 1 行に返る行の数は、契約が述べるとおりである。この 3 つも確認する。BigQuery の文書は、列の順序を述べておらず、入力の 1 行に 1 行が返ると述べているのは ML.PREDICT についてだけである。契約の条項は、契約が名指した列についてだけ述べる。"

/-- 意味: 外部の処理の契約についての前提の文。`en`、`ja` は、続きの文（行ごとに呼ぶ表関数のとき）とその日本語。 -/
def contractTemplate (en ja : String) : Template where
  en := ["The external processing ", " behaves as its contract says (entry ", " of ", ", counted from 0), at every call of a run: its results have the declared types and number of rows and satisfy the clauses of the contract, and it fails only where the contract says that it may. The contract is a declaration of the project. Nothing about the real processing was looked at, and nothing the contract does not say is assumed." ++ en]
  ja := ["外部の処理 ", " は、その契約（0 から数えて ", " 番目の項目。一覧の定数は ", "）のとおりに振る舞う。実行の中のどの呼び出しでも、結果は宣言された型と行数を持ち、契約の条項を満たし、失敗するのは契約が許す場合だけである。契約はプロジェクトの宣言である。実際の処理については何も調べておらず、契約が述べていないことは何も仮定していない。" ++ ja]

/-- **The texts with places for names**: the outside premise of the schema of an input table, and that of a contract.

意味: 名前の入る定型の文。入力テーブルのスキーマについての外部の前提（テーブルの名前）と、外部の処理の契約についての外部の前提
（処理の名前、契約の一覧の中の位置、一覧の定数の名前）。 -/
def templates : List Template :=
  [ schemaTemplate [""] [""],
    schemaTemplate [" That ", " holds no NULL" ++ requiredEn] ["", "に NULL が無いことは、" ++ requiredJa],
    schemaTemplate [" That ", " hold no NULL" ++ requiredEn] ["", "に NULL が無いことは、" ++ requiredJa],
    contractTemplate "" "",
    contractTemplate (Translate.rowwiseStatement .before) (rowwiseJa "前"),
    contractTemplate (Translate.rowwiseStatement .after) (rowwiseJa "後") ]

/-- **The Japanese of a fixed English text**, or none: a text that is exactly one of `fixed`, or
exactly one of `templates` with something in its places.

意味: 定型の英語の文の日本語。`fixed` のどれかと完全に等しい文、または `templates` のどれかに値を入れた文と完全に等しい文だけに
訳がある。 -/
def ja (s : String) : Option String :=
  match fixed.find? (·.1 == s) with
  | some p => some p.2
  | none => (templates.find? fun t => fill t.en (holes t.en s) == s).map fun t => fill t.ja (holes t.en s)

mutual
/-- 意味: JSON の値に含まれる文字列すべて（深さ優先、現れる順）。 -/
def strings : Json → List String
  | .str s => [s]
  | .arr xs => stringsOf xs
  | .obj kvs => stringsIn kvs
  | _ => []

/-- 意味: JSON の値の並びに含まれる文字列すべて。 -/
def stringsOf : List Json → List String
  | [] => []
  | x :: xs => strings x ++ stringsOf xs

/-- 意味: JSON のオブジェクトの値に含まれる文字列すべて。 -/
def stringsIn : List (String × Json) → List String
  | [] => []
  | (_, v) :: kvs => strings v ++ stringsIn kvs
end

/-- **The pairs a saved document needs**: every string of it that has a Japanese, once, with it.

意味: 保存した文書に現れる文字列のうち、訳のあるものと、その訳の組（同じ文字列は 1 回）。 -/
def pairs (content : Json) : List (String × String) :=
  ((strings content).filterMap fun s => (ja s).map (s, ·)).eraseDups

/-- 題名: 文書に付ける訳の組は、どれも、その英語の文の訳そのものである

**Every pair attached to a document is the translation of exactly its English text** (`ja`):
no Japanese is attached to a text it does not belong to.

**文書に付ける訳の組は、どれも、英語の文に `ja` が与える訳そのものである。**

変数:
* `c` — 保存した文書の内容
* `e` — 英語の文
* `j` — 日本語の文 -/
theorem pairs_ja (c : Json) (e j : String) (h : (e, j) ∈ pairs c) : ja e = some j := by
  unfold pairs at h
  obtain ⟨s, -, hs⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 h)
  cases hj : ja s with
  | none => simp [hj] at hs
  | some j' => simp [hj] at hs; obtain ⟨rfl, rfl⟩ := hs; exact hj

/-- 題名: 訳のある英語の文は、定型文のどれかと完全に等しいか、名前の入る定型文のどれかに値を入れたものと完全に等しく、訳には同じ値が入る

**A text has a Japanese only when it is exactly a fixed text, or exactly a template with values in its
places**; the Japanese then has the same values.

変数:
* `s` — 英語の文
* `j` — その訳
* `t` — 名前の入る定型文。例: 入力テーブルのスキーマの前提
* `vs` — 入る値の並び。例: `raw.orders` -/
theorem ja_exact (s j : String) (h : ja s = some j) :
    (s, j) ∈ fixed ∨ ∃ t ∈ templates, ∃ vs, fill t.en vs = s ∧ j = fill t.ja vs := by
  unfold ja at h
  split at h
  · rename_i p hp
    have hm := List.mem_of_find?_eq_some hp
    have he := List.find?_some hp
    simp only [beq_iff_eq] at he
    simp only [Option.some.injEq] at h
    subst h; left; rw [← he]; exact hm
  · right
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨t, List.mem_of_find?_eq_some ht, _, by simpa using List.find?_some ht, rfl⟩

end Flowtract.Verify.ReportJa
