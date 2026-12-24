# Feedback guide: giving feedback safely from a work environment

(日本語版は後半にあります: [フィードバック作成ガイド](#フィードバック作成ガイド-業務環境から安全にフィードバックするために)）

Feedback on Flowtract is welcome: bugs, missing functions, and anything that was hard to
understand or to operate. You may write in English or Japanese.

Flowtract is meant to be used on business data pipelines, so the material you have at
hand when you find a problem (SQL, formal specifications, error output, a generated
catalog) is often confidential. **The issue tracker of this repository is public.**
Everything posted there, including attachments, screenshots and the edit history of a
post, can be read and copied by anyone and should be treated as impossible to take back.
This guide says how to give useful feedback without disclosing anything of your
organization.

## 1. Where feedback goes

| Kind | Where |
|---|---|
| Bug | [Bug report](https://github.com/januaraid/flowtract/issues/new?template=bug_report.yml) |
| A problem Flowtract does not solve yet | [Feature request](https://github.com/januaraid/flowtract/issues/new?template=feature_request.yml) |
| Something hard to understand or operate | [Usability feedback](https://github.com/januaraid/flowtract/issues/new?template=usability_feedback.yml) |
| A security problem that should not be public | [Private vulnerability reporting](https://github.com/januaraid/flowtract/security/advisories/new) (section 7) |

The templates ask for little; most fields are optional.

## 2. Principles

1. **Do not use real business data.** No rows, values, samples, counts or statistics
   taken from real tables.
2. **Do not copy real business SQL or real formal specifications as they are.** Not
   whole files and not excerpts. A Lean specification of a business table states the
   business rules precisely; it is as confidential as the SQL.
3. **Do not include identifying information**: company names, person names, project
   IDs, dataset and table names, column names that reveal the business, internal URLs
   and host names, file paths that contain user or organization names, credentials,
   keys or tokens.
4. **Do not include confidential business logic**, also not under changed names. If the
   shape of a calculation, a threshold or a rule is itself a secret, renaming the
   columns does not make it publishable.
5. **Use fictional data and a minimal reproduction that can be published** (section 3).
6. **If possible, reproduce the problem in a fictional environment** before reporting:
   a small separate project that contains nothing of your organization. A report that
   reproduces there is both safe and far easier to act on.
7. **Check attachments too**: error logs, screenshots and above all catalog pages
   (section 4).
8. **Check your organization's rules and your right to publish.** Whether you may post
   to a public tracker from your work environment or about your work, and who has to
   agree, is decided by your organization, not by this guide. When in doubt, ask first
   and post later.
9. **When you use AI, a person reads the text before it is posted** (section 5).

If you cannot describe a problem without confidential material, a description in words
with fictional names ("a table with a nullable key joined to itself") is still useful.
Post that, and say that no reproduction can be shared.

## 3. Building a minimal fictional reproduction

Work on a copy outside your business repository.

1. **Rename** every table, column, dataset, project, requirement ID and Lean
   identifier to something neutral (`t1`, `orders`, `amount`, `REQ-A`). Check comments
   and documentation strings as well: they often carry the business meaning.
2. **Replace literals**: strings, dates, numbers, thresholds, lists of codes. Keep only
   what the problem needs (for example "a NULL here", "a negative number there").
3. **Shrink the SQL**: remove columns, joins, filters and upstream models one at a
   time and keep the removal whenever the problem is still there. Stop at the smallest
   query that still shows it.
4. **Shrink the Lean specification** the same way: one requirement, one proposition,
   the few definitions it refers to.
5. **Reproduce it again from the reduced files alone**, in a clean directory, and note
   the exact commands, the exit code and the Flowtract commit.
6. **Read the result once more as an outsider would**: would anything in it tell
   someone which organization, system or business it came from?

A starting point is the fictional sample project of this repository,
[`samples/sales`](../samples/sales): a Lean project describing an invented sales data
platform with three final tables (its schema, a hand-written pipeline model, its
requirements, its purpose tree and the words of the readings of its propositions,
`Sales/Words.lean`, which require the formal package of this repository), with an earlier state of the same project in
`samples/sales-baseline` for the comparison view. It contains no real data and no real
business. It was made for reviewing the catalog viewer: it contains no SQL files, and
its requirements are not shown to hold. If your problem can be shown by a small change
to that sample, describing the change is the easiest reproduction to share.

Note the state of the product: today only the catalog commands exist (`flowtract docs`,
`flowtract docs-site`); the verification engine is not implemented (see the
[README](../README.md#current-status)).

## 4. Attachments: logs, screenshots, catalog pages

- **A generated catalog page contains the whole specification.**
  `flowtract-catalog.html` is one self-contained HTML file with the data embedded in
  it: every requirement, condition, proposition and definition, the explanatory texts,
  the Lean source text, source file paths, module names and the revision labels it was
  given, and, when a baseline was named, the same for the baseline. The data is
  compressed inside the page; compression is not concealment, and folded or hidden
  parts of the screen are in the file all the same. **Never attach or link a catalog
  generated from a business specification**, and do not publish the catalog data
  directory (`--out` of `flowtract docs`) either. To show a display problem, generate
  the catalog from a fictional project, or from the sample, and attach that.
- **Screenshots of the catalog** show requirement texts, names and formulas. Take them
  from a fictional project.
- **Error logs and terminal output** contain absolute file paths (often with a user
  name), module and declaration names, and sometimes fragments of the input. Cut them
  down to the relevant lines and replace paths and names before posting.
- **Build output of Lean, Lake or Cargo, and CI logs** carry the same kinds of
  information, plus environment details.
- **Files in general**: check the content and the metadata (author fields, embedded
  paths) before attaching.

## 5. Using AI to draft a report

Using an AI to shorten a reproduction or to write a report is fine. Two points:

- Giving business SQL, specifications or logs to an external AI service is itself a
  transfer of that material to a third party. Whether that is allowed is decided by
  your organization's rules.
- **A person reads the complete text and every attachment before it is posted**, and is
  the one who posts it. An AI may leave a real name in an example or restore a detail
  that was removed. Do not let an agent post to the tracker from a work environment
  without that check.

## 6. No telemetry, no automatic reporting

Flowtract has no telemetry and no automatic reporting, and neither will be added. The
command line itself opens no network connection (the Lean toolchain manager it relies on may try to download a toolchain that a project names and that is not installed): it sends no usage data, no crash reports and
no error reports, and it posts nothing to this tracker. This is also a rule of the
formal specification (Flowtract communicates with nothing outside). Feedback reaches
this project only when a person decides to write and post it.

## 7. Security problems

A security problem that should not be public (for example a way to make the catalog
page run a script from untrusted data, or to make a command write outside the named
output directory) is reported through GitHub's private vulnerability reporting:
<https://github.com/januaraid/flowtract/security/advisories/new> (the button "Report a
vulnerability" on the Security tab of the repository). Such a report is visible only to
the maintainers and to you. The rules of this guide apply there as well: no business
data, a fictional reproduction.

If the "Report a vulnerability" button is not available to you, open a minimal public
issue that only asks for a private contact channel. **Give no details of the problem in
that issue.**

Note what is a stated boundary and not a vulnerability: Flowtract does not sandbox the
Lean code of a project it is given (see the
[reference](reference.md#trust-boundary-of-running-flowtract)).

## 8. If something was posted by mistake

Editing or deleting a post does not reliably remove it: earlier versions, notification
e-mails and copies made by others may remain. Remove the content at once, treat any
exposed credential as compromised and revoke it, and follow your organization's
procedure for incidents. Removal of sensitive data from GitHub itself is requested
from GitHub Support.

## 9. Checklist before posting

- [ ] No real data, no real SQL, no real specification, no confidential logic.
- [ ] No company, person, project, dataset, table or host names; no internal URLs; no
      credentials.
- [ ] The reproduction is fictional, minimal, and reproduces from the posted files alone.
- [ ] Logs, screenshots and attachments were read line by line; no catalog generated
      from a business specification is attached.
- [ ] My organization's rules allow this post, and I have the right to publish it.
- [ ] A person read the final text, also if an AI drafted it.
- [ ] It is not a security problem that should stay private.

---

# フィードバック作成ガイド: 業務環境から安全にフィードバックするために

Flowtract へのフィードバックを歓迎します。不具合、不足している機能、理解や操作が難しかった
箇所のいずれも対象です。英語・日本語のどちらでも投稿できます。

Flowtract は業務のデータパイプラインに対して使うことを想定しているため、問題に気づいたとき
手元にある材料（SQL、形式仕様、エラー出力、生成したカタログ）は機密であることが多くなります。
**このリポジトリの Issue は公開されています。** 添付ファイル、スクリーンショット、投稿の編集履歴を
含め、投稿した内容は誰でも読んで複製でき、取り消せないものとして扱ってください。このガイドは、
所属組織の情報を出さずに役に立つフィードバックを行う方法を述べます。

## 1. 投稿先

| 種類 | 投稿先 |
|---|---|
| 不具合 | [Bug report](https://github.com/januaraid/flowtract/issues/new?template=bug_report.yml) |
| Flowtract がまだ解決していない課題 | [Feature request](https://github.com/januaraid/flowtract/issues/new?template=feature_request.yml) |
| 理解または操作が難しかった箇所 | [Usability feedback](https://github.com/januaraid/flowtract/issues/new?template=usability_feedback.yml) |
| 公開すべきでないセキュリティ上の問題 | [Private vulnerability reporting](https://github.com/januaraid/flowtract/security/advisories/new)（7 節） |

テンプレートの入力項目は少なく、ほとんどが任意です。

## 2. 原則

1. **実際の業務データを使用しない。** 実テーブルから取った行、値、サンプル、件数、統計を
   含めません。
2. **実際の業務 SQL や形式仕様をそのまま転載しない。** ファイル全体も抜粋も同じです。業務
   テーブルの Lean 仕様は業務ルールを厳密に述べたものであり、SQL と同じ機密性を持ちます。
3. **識別につながる情報を含めない。** 企業名、個人名、プロジェクト ID、データセット名・テーブル名、
   業務が分かる列名、内部 URL・ホスト名、利用者名や組織名を含むファイルパス、認証情報・鍵・
   トークン。
4. **機密性のある業務ロジックを含めない。** 名前を変えた場合も同じです。計算の形、閾値、規則
   そのものが秘密であれば、列名を置き換えても公開できるものにはなりません。
5. **公開可能な架空のデータと最小再現コードを使用する**（3 節）。
6. **可能であれば、報告の前に架空の環境でも問題を再現する。** 所属組織のものを何も含まない
   小さな別プロジェクトで再現する報告は、安全であり、対応もはるかに容易です。
7. **添付内容にも注意する。** エラーログ、スクリーンショット、とりわけカタログのページ（4 節）。
8. **所属組織の規程および公開権限を確認する。** 業務環境から、または業務に関して公開の場に
   投稿してよいか、誰の同意が必要かを決めるのは所属組織であり、このガイドではありません。
   迷う場合は、先に確認してから投稿してください。
9. **AI を利用する場合も、公開前に人間が内容を確認する**（5 節）。

機密の材料を使わずに問題を説明できない場合でも、架空の名前を使った言葉による説明（「NULL を
許すキーを持つテーブルを自己結合した場合」など）は役に立ちます。それを投稿し、再現コードは
共有できない旨を書いてください。

## 3. 架空の最小再現コードの作り方

業務リポジトリの外に置いた複製の上で作業します。

1. **名前を置き換える。** テーブル、列、データセット、プロジェクト、要件 ID、Lean の識別子を
   すべて中立的な名前（`t1`、`orders`、`amount`、`REQ-A`）にします。コメントやドキュメント
   文字列も確認してください。業務上の意味が書かれていることが多い箇所です。
2. **リテラルを置き換える。** 文字列、日付、数値、閾値、コードの一覧。問題に必要なもの
   （「ここが NULL」「ここが負の数」など）だけを残します。
3. **SQL を縮める。** 列、結合、絞り込み、上流のモデルを一つずつ取り除き、問題が残る限り
   取り除いたままにします。問題を示す最小のクエリになったところで止めます。
4. **Lean の仕様も同じように縮める。** 要件一つ、命題一つ、それが参照する少数の定義。
5. **縮めたファイルだけから、空のディレクトリでもう一度再現する。** 実行したコマンド、
   終了コード、Flowtract のコミットを控えます。
6. **部外者の目でもう一度読む。** どの組織、システム、業務のものかが分かる記述が残って
   いないかを確認します。

出発点として、このリポジトリの架空のサンプルプロジェクト [`samples/sales`](../samples/sales) が
使えます。架空の営業データ基盤（最終テーブル 3 つ）を記述した Lean プロジェクトで、スキーマ、
手書きのパイプラインのモデル、要件、目的ツリー、命題の読み下しの言葉（`Sales/Words.lean`。
このリポジトリの形式仕様のパッケージを使います）から成ります。差分表示のために、同じプロジェクトの
以前の状態が `samples/sales-baseline` にあります。実在のデータや業務は含みません。カタログ
ビューワーの画面確認のために作られたものであり、SQL ファイルは含まず、要件が成り立つことも
示していません。このサンプルへの小さな変更で問題を示せる場合は、その変更内容を書くのが
最も共有しやすい再現方法です。

製品の現状にも注意してください。現在あるのはカタログのコマンド（`flowtract docs`、
`flowtract docs-site`）だけで、検証エンジンは実装されていません
（[README](../README.md#current-status) 参照）。

## 4. 添付: ログ、スクリーンショット、カタログのページ

- **生成したカタログのページは仕様全体を含みます。** `flowtract-catalog.html` はデータを
  埋め込んだ単一の HTML ファイルで、すべての要件、条件、命題、定義、説明文、Lean のソース
  テキスト、ソースファイルのパス、モジュール名、与えられたリビジョンのラベルを含み、比較対象を
  指定した場合はその分も含みます。データはページ内で圧縮されていますが、圧縮は秘匿ではなく、
  画面上で折りたたまれている部分や表示されていない部分もファイルには入っています。
  **業務の仕様から生成したカタログは、決して添付せず、リンクもしないでください。** カタログの
  データディレクトリ（`flowtract docs` の `--out`）も同様です。表示上の問題を示すときは、
  架空のプロジェクトまたはサンプルからカタログを生成し、それを添付してください。
- **カタログのスクリーンショット**には要件の文章、名前、数式が写ります。架空のプロジェクトで
  撮ってください。
- **エラーログや端末の出力**には、絶対パス（利用者名を含むことが多い）、モジュール名や宣言名、
  場合によっては入力の断片が含まれます。関係する行だけに絞り、パスと名前を置き換えてから
  投稿してください。
- **Lean、Lake、Cargo のビルド出力や CI のログ**にも同じ種類の情報と、環境の詳細が含まれます。
- **ファイル一般**について、添付の前に内容とメタデータ（作成者欄、埋め込まれたパス）を
  確認してください。

## 5. AI を利用して報告を作成する場合

再現コードを縮める作業や報告文の作成に AI を使って構いません。次の 2 点に注意してください。

- 業務の SQL、仕様、ログを外部の AI サービスに渡すこと自体が、その材料を第三者に渡すことです。
  それが許されるかどうかは所属組織の規程によります。
- **投稿の前に、人間が本文と添付のすべてを読み**、人間が投稿します。AI は例の中に実在の名前を
  残したり、取り除いた詳細を元に戻したりすることがあります。この確認なしに、業務環境から
  エージェントに Issue を投稿させないでください。

## 6. テレメトリーと自動投稿はありません

Flowtract にはテレメトリー機能も自動投稿機能もなく、今後も実装しません。コマンドライン自身は
ネットワーク接続を行いません（利用する Lean のツールチェーン管理ツールは、プロジェクトが指定する未導入の版をダウンロードしようとすることがあります）。利用状況、クラッシュ報告、エラー報告を送信せず、この Issue への
投稿も行いません。これは形式仕様の規則でもあります（Flowtract は外部と通信しない）。
フィードバックは、人が書いて投稿すると決めたときにだけ、このプロジェクトに届きます。

## 7. セキュリティ上の問題

公開すべきでないセキュリティ上の問題（たとえば、信頼できないデータからカタログのページに
スクリプトを実行させる方法、指定した出力先の外にコマンドが書き込む方法）は、GitHub の
Private vulnerability reporting で報告してください:
<https://github.com/januaraid/flowtract/security/advisories/new>（リポジトリの Security タブに
ある「Report a vulnerability」ボタン）。この報告はメンテナーと報告者だけに見えます。この
ガイドの規則はそこでも同じです（業務データを含めない、架空の再現コードを使う）。

「Report a vulnerability」ボタンが利用できない場合は、非公開の連絡手段を求めるだけの最小限の
公開 Issue を作成してください。**その Issue に問題の詳細を書かないでください。**

なお、脆弱性ではなく明示された境界であるもの: Flowtract は、与えられたプロジェクトの Lean
コードを隔離しません（[reference](reference.md#trust-boundary-of-running-flowtract) 参照）。

## 8. 誤って投稿してしまった場合

投稿を編集または削除しても、確実に消えるとは限りません。以前の版、通知メール、他者による
複製が残ることがあります。直ちに内容を取り除き、露出した認証情報は漏えいしたものとして
無効化し、所属組織のインシデント対応手順に従ってください。GitHub 上の機微な情報の削除は
GitHub Support に依頼します。

## 9. 投稿前のチェックリスト

- [ ] 実データ、実際の SQL、実際の仕様、機密性のあるロジックを含まない。
- [ ] 企業名、個人名、プロジェクト名、データセット名、テーブル名、ホスト名、内部 URL、
      認証情報を含まない。
- [ ] 再現コードは架空かつ最小で、投稿したファイルだけから再現する。
- [ ] ログ、スクリーンショット、添付を一行ずつ読んだ。業務の仕様から生成したカタログを
      添付していない。
- [ ] 所属組織の規程上この投稿が許されており、公開する権限がある。
- [ ] AI が下書きした場合も含め、最終的な文面を人間が読んだ。
- [ ] 非公開にすべきセキュリティ上の問題ではない。
