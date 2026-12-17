# 配布物のライセンス調査

2026-12-17 時点の実装者の調査である。**法的な助言でも、適法・違法の判断でもない。** 条文と配布物から分かる事実と、未解決の問いを分けて書く。対象は公開済みの v0.1.0-dev.2 の 3 つの書庫である(SHA-256 は公開値と一致)。v0.1.0-dev.1 は展開していないが、配布・解析器・スクリプト・製品コードの差分は書庫の README の追記だけなので、同じ不足があると見られる。

この文書の判断と提案は実装者のものであり、所有者の承認を得ていない。1 章から 7 章は公開済みの書庫についての記述である。調査の後にリポジトリ側で直したものは 8 章に分けて書く。公開済みの書庫は変えていない。

## 1. 結論

- **確認できた不足が 3 つある。** mimalloc の表示がない、mingw-w64 ランタイムの表示がない(Windows)、GMP の版とソースが特定されていない。
- 最初の 2 つは表示文の追加で埋まる。GMP は、ソースの特定と、再リンク手順の実地確認が要る。
- **新しいバイナリの公開は、この 3 つを直し、所有者が判断するまで止めることを提案する。** 公開済みの 2 つの版をどう扱うか(そのまま、注記、差し替え)は所有者の判断である。
- Microsoft の C ランタイムの静的リンクは、条文だけでは結論が出ない。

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

静的リンクをやめれば 1 の問いは消えるが、利用者は Visual C++ の再頒布パッケージを入れることになる。`flowtract.exe` だけを別のツールチェーンで作る道もあるが、調べていない。専門家に確認するか、現状を受け入れるかは所有者の判断である。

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

## 9. 出典

- 書庫: v0.1.0-dev.2 の 3 つ。実行ファイル、`licenses/`、`THIRD-PARTY-NOTICES.md`
- Lean 4.36.0: `LICENSE`、`LICENSES`、`flake.nix`、`flake.lock`、`CMakeLists.txt`、`src/runtime/`、`script/prepare-llvm-*.sh`、`.github/workflows/`(https://github.com/leanprover/lean4)
- GMP: `gmp-6.3.0.tar.xz` の `README` と `COPYING*`(https://gmplib.org/)、MSYS2 の `mingw-w64-gmp` の PKGBUILD(コミット c9e5b84b9bd7)、Homebrew の `gmp.rb` と `libuv.rb`
- LGPL 3 の 4 条、GPL 3 の 6 条(書庫に同梱の条文)
- mimalloc、CaDiCaL(`rel-2.1.2`)、libuv(`v1.48.0`、`v1.52.1`)、mingw-w64、winpthreads の各リポジトリのライセンス文
- glibc 2.26: `csu/elf-init.c`、`nptl/pthread_atfork.c`、`sysdeps/x86_64/start.S`、`sysdeps/x86_64/crti.S`
- GCC: `COPYING.RUNTIME`(5.3.0、7.3.0、11.4.0 で同一)
- GoogleSQL 2026.12.2 のソース書庫、`analyzer/THIRD-PARTY-NOTICES.md`
- Microsoft: https://visualstudio.microsoft.com/license-terms/ (Enterprise / Professional 2026、Build Tools 2026)、https://learn.microsoft.com/en-us/visualstudio/releases/2026/redistribution
