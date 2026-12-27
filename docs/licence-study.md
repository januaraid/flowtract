# 配布物のライセンス調査

実装者の調査である。**法的な助言でも、適法・違法の判断でもない。** 条文と配布物から分かる事実と、決着していない問いを分けて書く。

いまの状態は 0 章だけで分かる。1 章から 9 章は、そこに至るまでの調査の記録で(2026-12-17 と 12-18)、対象は公開していた v0.1.0-dev.2 の書庫(Lean のプログラムを静的にリンクしていた)である。

## 0. いまの状態(E5-C3、2026-12-19)

### 決まったこと(オーナーの決定、14 回目の指示)

| 対象 | 決定 |
| --- | --- |
| **GMP** | 書庫に入れない。Lean のプログラムは、利用者が既に入れている Lean のツールチェーンの共有ライブラリを使う。ただし、利用者の手間が増えないことが条件 |
| **Microsoft C ランタイム** | 静的リンクを続ける。先行事例と 9.1 節の調査を踏まえた**リスクの判断**であり、適法であることの証明ではない。具体的な抵触の根拠が新しく見つからない限り、追加の調査や専門家への相談を配布の条件にしない。この問題だけを理由に、GNU 系のターゲットへの移行は調べない |
| **公開** | 新しい書庫の公開、配布用のタグの作成、過去の開発版の再公開は、オーナーの承認の後に行う |

### GMP を外した結果

4 本の Lean のプログラム(`flowtract-read`、`flowtract-translate`、`flowtract-model`、`flowtract-verify`)を、3 つの OS で、ツールチェーンの共有ライブラリにリンクする形にした(`formal/lakefile.toml`)。

| | Windows x86_64 | Linux x86_64 | macOS arm64 |
| --- | --- | --- | --- |
| 4 本の合計(前 → 後) | 257 MB → 38 MB | 756 MB → 43 MB | 621 MB → 34 MB |
| 書庫(圧縮後、前 → 後) | 140 MB → 91 MB | 256 MB → 85 MB | 225 MB → 83 MB |
| GMP・mimalloc・libuv・CaDiCaL | なし | なし | なし |
| 残る第三者のコード | mingw-w64 の起動コード | glibc 2.26 の起動コード(制限しない許可つき) | なし |

- 書庫の「前」は公開していた開発版、Linux の 4 本の「前」は E4 の時点のビルドの値である。「後」は手元で作った試験用の書庫で、公開していない。
- macOS で、静的にリンクした前のプログラム(41dca09)と、`mart.valid_orders` の `read`・`translate`・`verify` の JSON を比べ、Dataform と dbt の 6 つがすべてバイト単位で一致した。
- 「なし」は、実行ファイルの import 表・動的セクション・シンボル・文字列を調べた結果である。`scripts/check_lean_programs.py` が、ビルドのたびと梱包の前後に同じものを探す(文字列の検索で、証明ではない)。
- Windows の mingw-w64 は、実行ファイルのデバッグ情報から、入っているファイルを特定できた: `crt/`、`cfguard/`、`misc/` の起動コードと、`stdio/` の小さな 3 ファイル。gdtoa は無くなった。
- GMP は Flowtract の書庫に入っていない。GMP を含むライブラリを配っているのは Lean の配布物で、利用者は elan で入れる。
- 書庫から、GMP(LGPL)、mimalloc、libuv、CaDiCaL、winpthreads のライセンス文を外した。GPL 3 の文は、Linux の `flowtract` に入る GCC の起動コードの例外規定が参照するので残した。

### 利用者の手間

- `flowtract` が、必要な版のツールチェーンを自分で見つけて、起動するプログラムにだけ場所を渡す(`crates/flowtract-cli/src/toolchain.rs`)。**検索パスの設定は要らない。** Windows でこれまで必要だった、ツールチェーンの `bin` を PATH に置く手順は無くなった。
- まだ取得されていなければ、`verify`・`check`・`instruct`・`translate` は elan に取得させる(プロジェクトのビルドで elan がすることと同じ)。
- **前と違う点**: `read` は、これまで Lean なしで動いた。いまは Lean のツールチェーンが入っている必要がある。無ければ、取得のコマンドを示して終了コード 5 で終わる(`read` は通信しない、という仕様を保つため、自分では取得しない)。オーナーは 2026-12-19 に、この形を認めた。通常のインストール手順に Lean の導入を含める。
- テーブルのメタデータの取り込みも同じである。プログラムを直接起動できなくなったので、`flowtract import-bq-schema` から使う。取得はしない。
- 共有ライブラリは、カレントディレクトリからは読まない。

### 残っている不確実性

- **GMP**: 共有ライブラリとして使うだけの形で、Flowtract の側に何の義務も残らないかは、技術的な調査では決まらない(9.2 節の問い 6)。書庫に入っている場合の問い(同じ節の 1 から 5)は、いまの書庫には当てはまらない。
- **Microsoft C ランタイム**: 静的に入る `libvcruntime.lib`・`libcmt.lib` の部分が、Visual Studio の再頒布の一覧に名指しされていない。「同等以上の保護条件への同意」を Apache-2.0 の配布でどう満たすか、GitHub のランナーでのビルドにどの条項が適用されるかも、分かっていない(9.1 節)。
- **mingw-w64 の版**: Lean のビルドの日付からの推定である(2 章)。
- 法律の専門家は、誰も見ていない。

## 1. 結論(2026-12-17 の記録)

- **確認できた不足が 3 つある。** mimalloc の表示がない、mingw-w64 ランタイムの表示がない(Windows)、GMP の版とソースが特定されていない。
- 最初の 2 つは表示文の追加で埋まる。GMP は、ソースの特定と、再リンク手順の実地確認が要る。
- **新しいバイナリの公開は、この 3 つを直し、所有者が判断するまで止めることを提案する。** 公開済みの 2 つの版をどう扱うか(そのまま、注記、差し替え)は所有者の判断である。
- Microsoft の C ランタイムの静的リンクは、条文だけでは結論が出ない。
- 2026-12-18 の追加調査(9 章): Microsoft の条項と先行事例を読み、静的リンクの維持を提案し、専門家への確認事項を 3 つに絞った。GMP は Windows の版を確かめ、再リンクの仕組みを試し、Windows で GMP を書庫から外す方法を試した。

## 2. 一覧

### 対応が必要(不足を確認した)

| 対象 | 事実 | 対応 |
| --- | --- | --- |
| **mimalloc** 3.4.5(MIT) | Linux と macOS の Lean プログラム 4 本すべてと、Windows の `flowtract-read`・`flowtract-translate` に含まれる。書庫のどこにも表示がない。Lean 自身の `LICENSES` にもない | MIT の全文と著作権表示を追加 |
| **mingw-w64 ランタイム**(Windows) | 4 本すべてに実行時の文字列があり、`flowtract-read` に gdtoa 由来の跡がある。表示文は 1 つも入っていない。上流の文書は、バイナリ配布時に表示が要る部分があると明記する | 使われた版の `COPYING.MinGW-w64-runtime.txt` を全文同梱 |
| **GMP**(LGPL-3.0 以降または GPL-2.0 以降) | 静的リンク。条文 2 つは同梱済み。版、正確なソース、パッチが書かれておらず、再リンク手順は試していない | 3 章 |
| **CaDiCaL** 2.1.2(MIT) | 同梱の表示(Lean の `LICENSES`)は、上流 2.1.2 の `LICENSE` にある著作権行を 1 行欠く(2024 年、フライブルク大学) | 上流の `LICENSE` をそのまま追加 |
| **表示文書の誤りと古い記述** | macOS は「未確認」、LLVM の C++ ランタイムは全 OS で静的、GMP・libuv・CaDiCaL の版は不明、とある | 4 章の事実に直す |

### 未確認(不足とも十分とも言えない)

| 対象 | 分からないこと |
| --- | --- |
| **Microsoft C ランタイム** | 静的リンクされた部分に、どの条件が適用されるか(5 章) |
| **GMP の条件を満たすか** | LGPL 4 条に照らした現状の十分性(3 章) |
| **mingw-w64 の範囲と版** | gdtoa 以外のどの部分が入っているか。版は、Lean 4.36.0 がビルドされた日(2026-11-16)の MSYS2 のレシピから、14.0.0 の後のコミット e3d18511f と推定。ビルドの記録ではない |
| **libuv(macOS)** | 版。Homebrew 由来で、ソース側で固定されていない。ビルド時点のレシピは 1.53.0 だが、実際に使われた版の記録はない |
| **winpthreads(Windows)** | ツールチェーンにありリンク指定もあるが、実行ファイルに痕跡は見つからなかった。入っていない証明ではない |
| **GCC の起動コード(Linux)** | Lean の 4 本には見つからなかった(GCC 5.3.0 と 7.3.0 の文字列はあるが、glibc の部品をコンパイルした版の記録と見られる)。`flowtract` 本体はビルド環境の GCC の起動コードを含むと見られる。例外条項の原文は 8 章で取得した |
| **解析器の「証拠なし」の部品** | BoringSSL、zlib などが実際に残っているか。ライセンス文は同梱済みなので、残っていても表示は足りる |

### 問題は見つからなかった

| 対象 | 根拠 |
| --- | --- |
| Lean 本体(Apache-2.0) | `LICENSE` と `LICENSES` を同梱 |
| libuv(MIT ほか) | Windows 1.52.1、Linux 1.48.0。両版の `LICENSE` と `LICENSE-extra` は、同梱の文と一致 |
| LLVM の libc++・libc++abi・libunwind・compiler-rt | Apache-2.0 WITH LLVM-exception の文を同梱。macOS は libc++ を OS の共有ライブラリとして使う |
| glibc(Linux) | 共有ライブラリとして使用。版は 2.26。静的に入り得る `start.S`、`crti.S`、`elf-init.c`、`pthread_atfork.c` には、リンクしたプログラムの配布を制限しないという許可が 2.26 のソースに書かれている |
| OpenSSL | Lean のツールチェーンには入っているが、どの実行ファイルにもコードは見つからなかった |
| GoogleSQL 2026.12.2 | Apache-2.0。最上位に `NOTICE` はない。ソース内の第三者表示は Abseil と Asylo の著作権行だけで、いずれも Apache-2.0 系のファイル |
| farmhash | GoogleSQL は外部依存に宣言しているが、解析器が使うターゲットの依存閉包には現れない(BUILD ファイルの静的な追跡。リンクマップではない) |
| Abseil、protobuf、utf8_range、ICU、RE2、nlohmann/json、Emscripten、musl ほか | ライセンス文を全文同梱 |
| BoringSSL の追加表示 | 今回読んだ。Go のライセンスは TLS のテスト用で、ライブラリには含まれないと書かれている |
| tzdata 2026f | パブリックドメイン。文を同梱 |
| Rust のクレート | Windows 33、Linux 34、macOS 34。`PACKAGES.md` に一覧、ライセンス文を同梱。文を持たない 4 つは wasmtime のリポジトリのもので、その `LICENSE` は同梱済み |
| Rust 標準ライブラリ | `COPYRIGHT-library.html` と標準の条文を同梱 |

## 3. GMP

### 条文が求めること

GMP 6.3.0 の `README` は、LGPL 3 以降と GPL 2 以降のどちらかを選べると書く。ここでは LGPL 3 を選んだ場合を見る。静的にリンクした配布物は LGPL 3 の 4 条「Combined Works」にあたる形である。

| 4 条の項 | 求められること | 現状 |
| --- | --- | --- |
| (a) | ライブラリの使用と LGPL の適用を目立つ形で知らせる | 表示文書に記載あり |
| (b) | GPL と LGPL の文を添える | 両方を同梱 |
| (c) | 実行時に著作権を表示する場合は GMP も含める | `flowtract --version` は著作権を表示しない |
| (d)(0) | GMP の対応ソースと、再リンクできる形のアプリケーションを、GPL 3 の 6 条の方法で渡す | 下記 |
| (d)(1) | または、適切な共有ライブラリの仕組みを使う | 使っていない |
| (e) | 必要な場合に、導入に要る情報を渡す | 再リンク手順の記述のみ |

(d)(0) の現状は次のとおり。

- アプリケーション側は、タグの完全なソースと手順がある。ただし、**手順を実際に試したことはない**。
- GMP 側は gmplib.org への案内だけで、版もパッチも書かれていない。GPL 3 の 6 条 (d) は、第三者のサーバーに置かれたソースを指すことを認めるが、バイナリの隣に明確な案内を置き、必要な期間入手できるようにする責任は配布者に残る。

### 使われている GMP

| OS | 版と出所 | 確かさ |
| --- | --- | --- |
| Windows | 6.3.0。MSYS2 のパッケージ(静的ライブラリ用のパッチあり) | 版は確認。パッケージの改訂は 6.3.0-2、パッチは `do-not-use-dllimport.diff` と `gmp-staticlib.diff` の 2 つと、ビルド日の時点の MSYS2 のレシピから推定(現在のレシピは 2026-12-09 に変わった別の改訂で、パッチは 1 つ) |
| Linux | 6.3.0 と見られる。Lean の `flake.nix` が nixpkgs(88d3861acdd3)の 6.3.0 のソースから構築 | ソース側の記述による。実行ファイルに版の文字列はない |
| macOS | 6.3.0 以上。Homebrew 由来で版の固定なし。ビルド時点のレシピは 6.3.0、パッチなし | 正確な版は未確認 |

`gmp-6.3.0.tar.xz` の SHA-256 は `a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898`。

### 選択肢

1. **表示とソースを整える(小さい)。** 版、SHA-256、パッチ、入手先を書き、GMP のソース書庫とパッチを同じ Releases に添付する。再リンクを各 OS で 1 回試し、手順を直す。macOS は版の特定が先に要る。
2. **GMP を配布物から外す(中くらい)。** Windows の `flowtract-model` と `flowtract-verify` は、すでに利用者の Lean ツールチェーンの共有ライブラリを使い、GMP を含まない。残りも同じ形にできれば、GMP のほか mimalloc と libuv も減ると見込まれる。3 つの OS で動くか、起動時の探索がどうなるかは**試していない**。

提案は、まず 1 を行い、2 の実現性を別に調べることである。

## 4. 実行ファイルに含まれるもの

import 表、シンボル、文字列を読んだ結果である。

| | Windows x86_64 | Linux x86_64 | macOS arm64 |
| --- | --- | --- | --- |
| GMP・libuv・mimalloc・CaDiCaL | `read`・`translate` のみ | 4 本すべて | 4 本すべて |
| LLVM の C++ ランタイム | `read`・`translate` に静的 | 4 本すべてに静的 | OS の共有ライブラリ |
| C ライブラリ | OS の `ucrtbase.dll`、mingw-w64 の起動コード | OS の glibc、一部の起動コードは静的 | OS の libSystem |
| `flowtract` 本体 | MSVC ランタイムを静的リンク | OS の glibc と libgcc_s | OS のライブラリのみ |

`model` と `verify` は、Windows ではツールチェーンの共有ライブラリを使い、それらは書庫に入っていない。

## 5. Microsoft の C ランタイム

事実:

- Windows の `flowtract.exe` は `vcruntime` も UCRT も import しない。静的にリンクされている(リンカーの版は 14.52)。
- Visual Studio 2026(Enterprise / Professional)の条項の「DISTRIBUTABLE CODE」は、Distributable List に載ったコードのオブジェクト形式の配布を認める。条件には、主要な機能を加えること、利用者に同等の保護条件へ同意させること、一定の補償がある。ソース開示などを条件とするライセンスの対象にすることも禁じている。
- そのリストが挙げる Visual C++ のファイルは、再頒布用のフォルダーとマージモジュールである。**`libcmt.lib` などの静的ライブラリは名指しされていない。**
- Build Tools 単体の条項は、使用に Visual Studio 製品の有効なライセンスを求める。例外は限られる。

未解決の問い:

1. 静的にリンクされたランタイムは「Distributable Code」か。別の許諾で扱われるのか。
2. GitHub のホストランナーで作ったバイナリに、どの版の条項が適用されるか。
3. 「同等の保護条件への同意」を、Apache-2.0 の配布でどう満たすか。

(2026-12-18 の追加調査で、この見方は改めた。動的リンクでも初期化コードは静的に入るので、1 の問いは消えない。9.1 節。)静的リンクをやめれば 1 の問いは消えるが、利用者は Visual C++ の再頒布パッケージを入れることになる。`flowtract.exe` だけを別のツールチェーンで作る道もあるが、調べていない。専門家に確認するか、現状を受け入れるかは所有者の判断である。

## 6. 著作権表示

`LICENSE` は Apache-2.0 の原文のままで、末尾のひな形の行(`Copyright [yyyy] [name of copyright owner]`)も未記入である。権利者を「Flowtract authors」とするなら、条文のファイルは変えず、`NOTICE` か README に `Copyright 2026 Flowtract authors` と書くのが簡単である。`NOTICE` を置くと、Apache-2.0 の 4 条 (d) により、再配布する人もその内容を残すことになる。第三者の表示はそのまま残す。

## 7. 作業の順序(提案)

1. mimalloc、mingw-w64、CaDiCaL の文を追加し、表示文書を 4 章に合わせて直す。
2. `release_check.py` に、必要なライセンス文が OS ごとにそろっているかの検査を加える。
3. GMP の版、ソース、パッチを特定して書き、ソースを添付する。再リンクを試す。
4. Microsoft ランタイムの扱いと、公開済みの版の扱いを所有者が決める。
5. その後に新しい版を公開する。

## 8. リポジトリ側で直したもの(2026-12-17)

次に作る書庫に入る変更である。新しい書庫は公開していない。

| 項目 | 直した内容 |
| --- | --- |
| mimalloc | 3.4.5 の `LICENSE` を追加 |
| CaDiCaL | 2.1.2 の `LICENSE` を追加。欠けていた著作権行を含む |
| mingw-w64 ランタイム | コミット e3d18511f の `COPYING.MinGW-w64-runtime.txt` を全文追加(14.0.0 と同一。13 以前の版は表示が 1 つ少ない) |
| winpthreads | 同じコミットの `COPYING` を追加。痕跡は見つかっていないが、入っていても足りるようにした |
| GCC | `COPYING.RUNTIME` を追加 |
| GMP | LGPL 3 と GPL 3 の文を、GMP 6.3.0 のソース書庫のものに置き換えた(以前の文との差は、URL の表記と空白だけ)。版、ソースの SHA-256、パッチ、入手先を OS ごとに記載 |
| 表示文書 | `distribution/THIRD-PARTY-NOTICES.md` を 4 章の事実に合わせ、各ファイルの出所と SHA-256 の表を付けた。`README.txt` に GMP の使用と LGPL の適用を書いた |
| 著作権表示 | `NOTICE` に `Copyright 2026 Flowtract authors`。`LICENSE` は変えていない |
| 検査 | `release_package.py` は、必要な表示が欠けるか SHA-256 が違えば止まる。`release_check.py` は書庫の側で同じ表を確かめる。公開済みの dev.2(Windows)は、この検査では不合格になる |

残っているもの:

- Microsoft C ランタイムに適用される条件(5 章)
- LGPL 4 条に照らした十分性、再リンク手順の実地確認、GMP のソースを書庫の隣に置くかどうか
- macOS の GMP と libuv の版、Windows の GMP と mingw-w64 の改訂の確証
- mingw-w64 ランタイムのどの部分が入っているか
- 公開済みの 2 つの版の扱い

## 9. 追加調査(E5-C2、2026-12-18)

この章も実装者の調査であり、法的な助言でも適法性の判断でもない。新しいバイナリは作っても公開してもいない。下書きに戻した `v0.1.0-dev.1` と `v0.1.0-dev.2` には触れていない。「他のプロジェクトがそうしている」ことは、許諾があることの根拠として扱わない。

### 9.1 Microsoft C ランタイム

#### 先行事例(事実)

各プロジェクトの公開リポジトリの設定ファイルを 2026-12-18 に読んだ。リリースの書庫そのものは取得していないので、書庫の中身は各プロジェクトの梱包の設定から読んだものである。

| プロジェクト | Windows の配布 | C ランタイム | 書庫に入れるライセンス文(梱包の設定から) |
| --- | --- | --- | --- |
| astral-sh/uv | `*-pc-windows-msvc`(x86_64、i686、aarch64) | `.cargo/config.toml` で MSVC の Windows に `+crt-static`。理由は ruff の issue 11503 を参照 | `dist-workspace.toml` が `auto-includes = false`。README やライセンスを自動では入れない |
| BurntSushi/ripgrep | `*-pc-windows-msvc` と `x86_64-pc-windows-gnu` | `.cargo/config.toml` で MSVC に `+crt-static`(vcruntime の DLL に依存しないため、と注記) | `README.md`、`COPYING`、`UNLICENSE`、`LICENSE-MIT`。Microsoft のランタイムの表示はない |
| sharkdp/fd | `*-pc-windows-msvc`、`x86_64-pc-windows-gnu`、`aarch64-pc-windows-gnullvm` | MSVC に `+crt-static`(issue 1874)。gnullvm にも `+crt-static`(MSYS2 の libunwind の DLL を避けるため) | 未確認 |
| sharkdp/bat | `*-pc-windows-msvc` のみ | MSVC の 3 ターゲットに `+crt-static`(issue 3634) | 未確認 |
| denoland/deno | `*-pc-windows-msvc` | `x86_64-pc-windows-msvc` と `cfg(windows)` に `+crt-static` | 未確認 |
| rust-lang/rustup | `*-pc-windows-msvc`、`*-pc-windows-gnu`、`aarch64-pc-windows-gnullvm` | CI のビルドで `RUSTFLAGS: -Ctarget-feature=+crt-static` | 未確認 |
| starship/starship | MSVC(署名と MSI あり) | `.cargo/config.toml` に指定なし。他の場所は調べていない | 未確認 |

見た限り、MSVC の静的ランタイムを使う配布は広く行われており、書庫に Microsoft のランタイムの表示文を入れている例は見つからなかった。Flowtract の `flowtract.exe` も同じ形(`+crt-static`、`release.yml`)である。

GitHub のホストランナー(`windows-2025` の VS 2026 版の構成表)には Visual Studio Enterprise 2026(18.13)と Windows SDK 10.0.26100.0 が入っている。ランナーのソフトウェアは GitHub が用意したもので、Flowtract の開発者がどの条項で使っていることになるかは、下の問い 3 である。

#### Microsoft の条項と公式文書(事実)

1. **Visual Studio Community 2026 の条項**(英語版、`Visual_Studio_2026-License-Community_ENU-2-1.docx`): 組織は、OSI 承認のオープンソースライセンスで公開するアプリケーションの開発とテストに、人数の制限なく使える。「DISTRIBUTABLE CODE」の節は、Distributable List(https://aka.ms/vs/18/redistribution)に載るコードの**オブジェクト形式**の配布を認め、条件として、主要な機能を加えること、配布先と利用者に Distributable Code を同等以上に保護する条件へ同意させること、Microsoft への補償を挙げる。Excluded License(ソースの開示や改変の権利を条件とするもの)の対象にすることは禁じる。Enterprise / Professional の条項の同じ節は、空白を除いて同じ文である。
2. **Build Tools 2026 の条項**: 使用には Visual Studio 製品のいずれかの有効なライセンスが要る。ライセンスがない場合の例外は、第三者が OSI 承認ライセンスで公開した C++ のコンポーネント(Open Source Dependencies)をビルドすることに限られる。
3. **Distributable List(Visual Studio 2026 以降)**: Visual C++ については、マージモジュール(`Microsoft_VC145_CRT_[arch].msm` ほか)と、`[VisualStudioFolder]\VC\redist` の下のファイル(`debug_nonredist` を除く)を挙げる。**`VC\Tools\MSVC\…\lib` の静的ライブラリ(`libcmt.lib`、`libvcruntime.lib`、`libcpmt.lib`)は名指しされていない。**
4. **Windows SDK の条項と REDIST.TXT の一覧**: SDK の条項(このマシンに入っている 10.0.26100.0 の `sdk_license.rtf`)は、拡張子 `.lib` の Distributable Code については「リンカーに通した結果だけ」を配布するよう定める。SDK の REDIST の一覧(https://learn.microsoft.com/en-us/legal/windows-sdk/redist、2024-10-21 更新)は、`Lib\<version>\ucrt\<arch>` と `Lib\<version>\um\<arch>` の `.lib` を「プログラムの一部としてビルドされたときに配布してよい」と明記する。**UCRT の静的ライブラリ(`libucrt.lib`)は、ここで明示的に配布可能とされている。**
5. **公式文書**(https://learn.microsoft.com/en-us/cpp/c-runtime-library/crt-library-features): `/MT` での静的リンク(`libucrt.lib`、`libvcruntime.lib`、`libcmt.lib`)を通常の選択肢として説明し、「再頒布不可」と注記するのはデバッグ版(`libucrtd.lib` など)だけである。また、CRT の初期化コード(`/MD` なら `msvcrt.lib`)は、**動的リンクの場合でも常に静的にリンクされる**と書く。再頒布の文書(https://learn.microsoft.com/en-us/cpp/windows/redistributing-visual-cpp-files)は、再頒布パッケージ、マージモジュール、個々のバイナリの配布を、ライセンスを持つ Visual Studio の利用者に限る。
6. Build Tools の条項の OSS 向けの例外は、2022-08-18 の Microsoft の C++ チームのブログで告知されたものである(https://devblogs.microsoft.com/cppblog/updates-to-visual-studio-build-tools-license-for-c-and-cpp-open-source-projects/)。

#### 分析(実装者の判断)

- 静的にリンクされる部分は 2 つに分かれる。**UCRT の部分は、Windows SDK の一覧が明示的に配布を認める。** 残るのは MSVC の `libvcruntime.lib`・`libcmt.lib`(使っていれば `libcpmt.lib`)の部分で、Visual Studio の Distributable List に名前がない。
- **動的リンク(`/MD`)に変えても、この問いは消えない。** 公式文書のとおり、初期化コード(`msvcrt.lib`)は動的リンクでも静的に入る。この `msvcrt.lib` も Distributable List に名前がない。違いは、入る量が減ることと、利用者の機械に `vcruntime140.dll` が要るようになることである。
- Distributable Code の条件(主要な機能を加える、同等以上の保護条件への同意、補償)は、DLL を同梱する場合にも同じようにかかる。とくに「同等以上の保護条件への同意」を Apache-2.0 の配布でどう満たすかは、どの方式でも残る。
- 先行事例のいずれも、書庫に Microsoft の表示や利用者の同意の仕組みを入れていない。これは慣行の事実であり、許諾の根拠ではない。

#### 選択肢の比較

| 方式 | 利用者の手間 | Microsoft のコードの配布 | 残る問い | 試したか |
| --- | --- | --- | --- | --- |
| **静的リンク(現状)** | なし | UCRT(明示的に許可)と vcruntime・起動コード(名前なし) | 問い 1〜3 | 公開済みの dev 版で使った形 |
| 動的リンク | 再頒布パッケージを入れるか、DLL を同梱 | 起動コード(名前なし)、DLL を同梱するならその DLL(一覧にあり) | 問い 1(範囲は狭い)、2、3 | 試していない |
| 利用者が公式の再頒布パッケージを入れる | Microsoft の `vc_redist.x64.exe` の導入(管理者権限が要る場合がある。REQ-48 の「できるだけ管理者権限なし」と緊張する) | 起動コードのみ | 問い 1(範囲は狭い)、3 | 試していない |
| 別のツールチェーン(`x86_64-pc-windows-gnu` または `gnullvm`) | なし | Microsoft の静的ライブラリは使わない(OS の DLL とインポートライブラリのみ。インポートライブラリは SDK の一覧にある `um` 相当か mingw-w64 のもの) | mingw-w64 の表示(Lean のプログラムで既に同梱)。解析器の埋め込み(wasmtime の事前コンパイル、`/Brepro` に当たる再現性)がこのターゲットで動くかは**未確認**。Lean のプログラムは既に mingw-w64・clang で作られている | 試していない |

#### 提案(実装者の提案、承認されていない)

**現行の静的リンクを維持し、次の 3 点を専門家への確認事項として所有者に挙げる。** 動的リンクに変えても問いは消えず、利用者の手間だけが増えるからである。専門家の判断で MSVC の静的部分が許されないとなった場合の第一の代替は、`flowtract.exe` を GNU 系のターゲットで作ることであり、その前に解析器の埋め込みがそのターゲットで動くかを試す必要がある。

技術的な調査では決まらない問い:

1. `libvcruntime.lib`・`libcmt.lib`(と `/MD` の `msvcrt.lib`)から実行ファイルに入ったオブジェクトコードの配布は、Visual Studio の条項の何によって認められるのか(Distributable Code か、条項の他の部分か、慣行か)。
2. Distributable Code の条件「配布先と利用者を同等以上の保護条件に同意させる」を、Apache-2.0 で配布する OSS がどう満たすのか、または満たす必要がないのか。
3. GitHub のホストランナーに GitHub が入れた Visual Studio Enterprise でビルドするとき、どの条項(Community の OSS 条項、Enterprise、ランナーの提供条件)が適用されるのか。

### 9.2 GMP

#### OS ごとの事実

| OS | 版 | 確かめ方 | 配布する実行ファイルへの入り方 |
| --- | --- | --- | --- |
| Windows x86_64 | **6.3.0** | Lean 4.36.0 のツールチェーンの `lib/libgmp.a`(1,257,966 バイト、SHA-256 `50c6c0f596274b87a7dce9ab1fb7844c4ace58a1ae0bc9dadce860ec080d77f5`)の版の文字列を、このマシンで読んだ | `flowtract-read` と `flowtract-translate` に静的リンク(`-Wl,-Bstatic -lgmp`。GMP の関数名の文字列が各 506 個)。`flowtract-model` と `flowtract-verify` は GMP の文字列を含まず、利用者のツールチェーンの `libInit_shared.dll`・`libleanshared*.dll` を読み込む。GMP はその `libInit_shared.dll` の中にある(Lean の配布物であり、Flowtract の書庫には入らない) |
| Linux x86_64 | 6.3.0 と見られる(3 章) | 今回は確かめていない | 3・4 章のとおり、4 本すべてに静的 |
| macOS arm64 | 6.3.0 以上(3 章)。正確な版は未確認 | 今回は確かめていない | 3・4 章のとおり、4 本すべてに静的 |

ライセンスは LGPL-3.0 以降か GPL-2.0 以降の選択(3 章)。対応するソースは `gmp-6.3.0.tar.xz`(3 章の SHA-256)と、Windows では MSYS2 のパッチ(推定。3 章)。

#### 再リンクに要るもの(Windows で試した)

Lean のプログラムは、Lean が出力した C をツールチェーンの clang でオブジェクトにし(`.lake/build/ir/**/*.c.o.noexport`)、Lake が書く応答ファイル(`.lake/build/bin/<名前>.exe.rsp`)を `clang -o <exe> @<rsp>` に渡してリンクする。`libgmp.a` は、応答ファイルの `-L <ツールチェーン>/lib` と `-lgmp` で見つかる。

試したこと(このマシンの `flowtract-read`、1 回ずつ):

- 応答ファイルの先頭に `-L <別のディレクトリ>` を足し、そこに**ライブラリでないファイル**を `libgmp.a` の名前で置いた。リンカーはその別のディレクトリのファイルを読みにいき、`unknown file type` で失敗した(終了コード 1)。**利用者が用意した `libgmp.a` が、ツールチェーンのものより先に使われる**ことを示す。
- 同じ場所にツールチェーンの `libgmp.a` の写しを置くと、リンクは終了コード 0 で実行ファイルを作った。ただし、その SHA-256 は元のビルドのものと違った(同じ GMP でも、再リンクの結果はバイト単位で一致しない)。

したがって、再リンクに要るのは次のものである。

1. リリースのタグの完全なソース(公開済み)と、`lean-toolchain` が指す Lean のツールチェーン(公開)。
2. それで `lake build flowtract-read flowtract-translate` を実行すれば、オブジェクトファイルと応答ファイルができる。Flowtract がオブジェクトファイルを別に配る必要は、技術的にはない。ただし、同じオブジェクトが再生成されることは確かめていない。
3. 改変した GMP を、同じ ABI の静的ライブラリとして作ること。**改変した GMP を実際に作ってリンクしたことはない**(今回はライブラリの置き換えが効くことだけを確かめた)。
4. 手順(応答ファイルに `-L` を足す)は、Lake の通常の使い方ではない。`lakefile.toml` の `moreLinkArgs` で同じことができるか(引数の順序)は試していない。

Linux と macOS では試していない。

#### 動的リンク(GMP を書庫から外す)

- Windows では、`flowtract-read` と `flowtract-translate` を `supportInterpreter = true` でビルドすれば、`flowtract-model`・`flowtract-verify` と同じく、ツールチェーンの共有ライブラリを使う形になると見込まれる。その場合、Windows の書庫には GMP が入らない(GMP は利用者が elan で入れた Lean のツールチェーンの一部になる)。実行ファイルも大きく減ると見込まれる(今は 1 本約 112 MB、共有ライブラリ形の 2 本は約 12〜13 MB)。試行の結果は 9.3 節。
- Linux と macOS では、4 章のとおり `supportInterpreter` のプログラムにも GMP が静的に入っている。共有ライブラリで GMP を使う形にできるか(Lean のツールチェーンの共有ライブラリの構成と、起動時の探索)は試していない。

#### 技術的な調査では決まらない問い

1. 静的リンクした配布で、LGPL-3.0 の 4 条 (d)(0) の「Minimal Corresponding Source」と「Corresponding Application Code」は、公開リポジトリのタグのソース(とビルド手順)を指すことで足りるか。オブジェクトファイルの同梱が要るか。
2. 再リンクの手順が Lake の通常の使い方でない(応答ファイルの編集)ことは、4 条 (d)(0) の「再リンクできる形」として足りるか。
3. GMP のソースを、gmplib.org を指すだけでなく、同じリリースに添付する必要があるか(GPL-3.0 の 6 条 (d) の「必要な期間の入手可能性」の責任)。Windows の MSYS2 のパッチ、Linux の nixpkgs のビルドの差分も含め、何を「対応するソース」とするか。
4. 4 条 (e) の「Installation Information」(GPL-3.0 の定義では「User Product」の場合に限られる)が、開発者向けの CLI に要るか。
5. 書庫の大半の部分が Apache-2.0 で、GMP を LGPL-3.0 として選ぶことの表示(今は README.txt と表示文書に記載)で足りるか。
6. Windows で GMP を書庫から外し、利用者のツールチェーンの共有ライブラリを使う形にしたとき、GMP の配布者は Lean の配布(elan)になり、Flowtract の義務が残らないと考えてよいか。

#### 提案(実装者の提案、承認されていない)

- Windows: `flowtract-read` と `flowtract-translate` を共有ライブラリ形にして、書庫から GMP を外す(9.3 節の試行が成立する範囲で)。製品の起動時の条件(ツールチェーンの `bin` が PATH にあること)は、`flowtract-model` と `flowtract-verify` で既に要るので、新しい条件は増えない。
- Linux と macOS: 共有ライブラリ形にできるかを試す。できなければ、3 章の選択肢 1(版・SHA-256・パッチ・入手先の記載、ソースの添付、再リンク手順の記載と実地確認)を行う。
- いずれも、上の問いへの専門家の確認と、所有者の判断の後に、新しい開発版の公開に進む。

### 9.3 Windows で共有ライブラリ形にする試行

開発リポジトリの `formal/` の写し(作業用の一時ディレクトリ。リポジトリは変えていない)で、`lakefile.toml` の `flowtract-read` と `flowtract-translate` に `supportInterpreter = true` を足してビルドした(Windows 1 台、1 回)。

| 項目 | 今の形(静的) | 共有ライブラリ形 |
| --- | --- | --- |
| `flowtract-read.exe` の大きさ | 112,422,912 バイト | 2,542,592 バイト |
| `flowtract-translate.exe` の大きさ | 113,433,600 バイト | 4,408,832 バイト |
| GMP の関数名の文字列 | 各 506 個 | 0 個 |
| 読み込む Lean の共有ライブラリ | なし | `libInit_shared.dll`、`libleanshared.dll`、`libleanshared_1.dll`(利用者のツールチェーンのもの) |

- `scripts/check_read.py` を共有ライブラリ形の `flowtract-read` で実行し、終了コード 0(695 検査、70 の列挙した場合、約 26 秒)。
- `translate` を 1 回(`mart.valid_orders`、Dataform の成果物)、共有ライブラリ形と今の形の `flowtract-translate` で実行し、どちらも終了コード 0、JSON の答えはバイト単位で一致した。`scripts/check_translate.py` の全体は実行していない。
- **新しい条件が 1 つ増える。** ツールチェーンの `bin` が PATH にないと、共有ライブラリ形の `flowtract-read` は起動できない(試した: 共有ライブラリが見つからず終了コード 127)。今の形の `flowtract-read` は PATH に関係なく動く。`translate` は既に `flowtract-model`(共有ライブラリ形)を使うので条件は変わらないが、`read` だけを使う人には、新しい条件になる。製品のシェルは、検証器についてはこの失敗を説明する文を持つが、`read` と `translate` の起動の失敗について同じ説明があるかは確かめていない。
- Linux と macOS では試していない。

**追記(2026-12-26、いまの形)**: 上の表は E5-C2 の試行の時点の値である。Windows で共有ライブラリ形にするのは、いまも `supportInterpreter = true` である。この設定は、もう 1 つ、プログラムの中のすべての関数を外から見える名前として書き出す働きを持つ。Windows の実行ファイルが書き出せる名前は 65,535 個までで、`flowtract-model` は 65,472 個に達していた。Flowtract のプログラムの名前を外から探すものはないので、書き出しだけを `moreLeancArgs` で止めた(`formal/lakefile.toml`)。

- `supportInterpreter = false` にする方法は使えない。共有ライブラリを先に名指ししていても、Lean のデータ(定数など)は静的ライブラリの側から取り込まれる。`flowtract-model`・`flowtract-translate`・`flowtract-verify` は、同じ名前が 2 つあるという誤りでリンクできなかった(`flowtract-read` だけはできた)。
- 4 本が書き出す名前は、それぞれ 116 個になった。どれも `Generator.Sha256` の小さなライブラリのもので、これは Lean が名前で関数を探すので残した。仕様が大きくなっても増えない。
- 読み込む共有ライブラリは変わらず、GMP・mimalloc・libuv・CaDiCaL の文字列はない(`scripts/check_lean_programs.py`)。大きさは 4 本の合計で 185 MB から 65 MB になった(Windows 1 台、1 回)。

## 10. 出典

- 書庫: v0.1.0-dev.2 の 3 つ。実行ファイル、`licenses/`、`THIRD-PARTY-NOTICES.md`
- Lean 4.36.0: `LICENSE`、`LICENSES`、`flake.nix`、`flake.lock`、`CMakeLists.txt`、`src/runtime/`、`script/prepare-llvm-*.sh`、`.github/workflows/`(https://github.com/leanprover/lean4)
- GMP: `gmp-6.3.0.tar.xz` の `README` と `COPYING*`(https://gmplib.org/)、MSYS2 の `mingw-w64-gmp` の PKGBUILD(コミット c9e5b84b9bd7)、Homebrew の `gmp.rb` と `libuv.rb`
- LGPL 3 の 4 条、GPL 3 の 6 条(書庫に同梱の条文)
- mimalloc、CaDiCaL(`rel-2.1.2`)、libuv(`v1.48.0`、`v1.52.1`)、mingw-w64、winpthreads の各リポジトリのライセンス文
- glibc 2.26: `csu/elf-init.c`、`nptl/pthread_atfork.c`、`sysdeps/x86_64/start.S`、`sysdeps/x86_64/crti.S`
- GCC: `COPYING.RUNTIME`(5.3.0、7.3.0、11.4.0 で同一)
- GoogleSQL 2026.12.2 のソース書庫、`analyzer/THIRD-PARTY-NOTICES.md`
- Microsoft: https://visualstudio.microsoft.com/license-terms/ (Community 2026、Enterprise / Professional 2026、Build Tools 2026 の英語版の条項、各 `…_ENU-2-1.docx`。9 章で読んだ)、https://learn.microsoft.com/en-us/visualstudio/releases/2026/redistribution 、https://learn.microsoft.com/en-us/legal/windows-sdk/redist 、Windows SDK 10.0.26100.0 の `Licenses/10.0.26100.0/sdk_license.rtf`、https://learn.microsoft.com/en-us/cpp/c-runtime-library/crt-library-features 、https://learn.microsoft.com/en-us/cpp/windows/redistributing-visual-cpp-files 、https://learn.microsoft.com/en-us/cpp/windows/universal-crt-deployment 、https://devblogs.microsoft.com/cppblog/updates-to-visual-studio-build-tools-license-for-c-and-cpp-open-source-projects/
- GitHub のランナー: https://github.com/actions/runner-images の `images/windows/Windows2025-VS2026-Readme.md`
- 先行事例(9 章): astral-sh/uv の `.cargo/config.toml` と `dist-workspace.toml`、BurntSushi/ripgrep の `.cargo/config.toml` と `.github/workflows/release.yml`、sharkdp/fd と sharkdp/bat の `.cargo/config.toml` と `.github/workflows/CICD.yml`、denoland/deno の `.cargo/config.toml`、rust-lang/rustup の `.github/workflows/ci.yaml`、starship/starship の `.cargo/config.toml` と `.github/workflows/release.yml`。いずれも 2026-12-18 時点の既定のブランチ
