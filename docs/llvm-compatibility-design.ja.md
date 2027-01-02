# LLVOS の LLVM 互換性と開発体験の設計

> 旧仕様の設計資料です。[当時のソース](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096)と
> [現行の LLO 1 仕様](llo1-llvm.md)を参照してください。

**ワーカーの計算は通常の LLVM 関数で書く。配置・通信・所有権・同期・再生は LLVOS が担う。**
1本の `.llo` で大きさの異なる問題を扱えるようにする。ビットコードは一度だけ生成し、起動ごとに問題サイズ `N` と MPI ランク数を独立に選ぶ。

2026-12-28 時点の [main 57cc43c](https://github.com/MGYamada/llvos-project/commit/57cc43cef1856b9a82f54ab699753d14e896fa06) を基準とする。
[公開済みの v0.1.3](v0.1.3-release-notes.md) に続き、[PR #69](https://github.com/MGYamada/llvos-project/pull/69) で当初の P0 の再現例を修正した。
以下の「現行」は基準コミットでの挙動を指す。現在使える構文は [ツールチェーンガイド](toolchain.md) に従う。

**ABI 9 での進捗**　[固定長の実行例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/window-blocks.llo) では、LLVM の平方根と動的な読み取り窓を組み合わせて下記の計算を実行できる。
[浮動小数点ワーカー](control.md#llvm-workers)、[複数入力と上書き](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/leapfrog.llo)、[領域の残差による停止](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/region-converge.llo) も利用できる。

**ABI 10 での進捗**　[起動時にサイズを選ぶ実行例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/profile.llo)を追加した。
同じビットコードとリンク済み実行ファイルに `--llvos-arg=N=512` などを渡せる。
固定長のプログラムは ABI 9 のまま保存する。

**ABI 11 での進捗**　[PR #86 後の main](https://github.com/MGYamada/llvos-project/commit/5abda6e2101baeb11f965a834e2ab8befc7c2271)
から項目6・7・9と、項目8のうち実機を使わない部分を実装した。
保存形式は引数なしが ABI 9、単一の `i64` が ABI 10、それ以外の型付き引数列が ABI 11。
ABI 8 の入力も読み込んで再検査する。保存済みプログラムの版と起動アダプタの版は独立している。

**反復解法とスライスカーネル**　全ランクの起動アダプタを ABI 12 に揃えて分散実行ファイルを再リンクする。

| 機能 | 実装した契約 | 確認用のプログラム |
| --- | --- | --- |
| 共通レジスタ | `reduce.add` と `window.sum` に `on all` を付けると、`i64`・`f32`・`f64` の値を論理 PID のないランクでも使える。フィールドを解放してもレジスタは残る。`@boot` の係数や許容誤差も浮動小数点で指定できる。 | [残差で停止](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/region-converge.llo) |
| 浮動小数点の加算窓 | 一つの窓では命令の実行順、同一命令内は論理 PID 順に寄与を並べ、`reduce.add` と同じ木で集約する。最後の `close` で借用順に所有者の値へ加える。 | [勾配降下](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/gradient-descent.llo) |
| 引数別の借用 | `define kernel` の各引数を `read`・`write`・`add` で宣言する。入力をスライス内の任意位置から読み、各出力の `%index` に1要素ずつ書き込む。 | [行列積](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/matmul.llo)・[テンソル縮約](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/tensor-contract.llo) |

[スライスカーネル](slice-kernels.md) の CPU 実装では、最初の出力の所有者が計算する。
計算するランクには読み取りスライス全体を用意するため、大きな入力では複製コストが発生する。
出力の配置が異なる場合は計算後に再配布し、`wait` までは所有者ごとに結果を保持する。
範囲外アクセスやゼロ除算は出力を公開する前に全ランクで検知する。
スライスの `add` は出力位置ごとに異なる寄与を受け取る。加算窓の `window.add` は窓全体に同じ集約値を加える。

[Richardson 反復法の例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/richardson.llo) では3機能を組み合わせて `4x + y = 6`、`x + 3y = 7` を解く。
`--llvos-arg=rate=0.25 --llvos-arg=tol=1e-6` を渡すと17回の更新で残差ノルムが約 `5.82e-7` になり、
解は `(1.00000013, 1.99999979)` に近づく。停止条件を満たさない場合の更新上限は100回とした。

**GPU のリリース条件**　v0.1.x の開発・CI・公開試験は CPU 上で行い、ローカル、リモートともに物理 GPU を探索せず、CUDA コンテキストも作らない。
[Issue #42](https://github.com/MGYamada/llvos-project/issues/42) に定めた A100 での実機検証を **v0.2.0 のリリース必須条件** とする。
オフラインでのコード生成・アセンブル・再生は実機合格に数えない。

**Clang ワーカーの進捗**　[PR #85](https://github.com/MGYamada/llvos-project/pull/85) で共通1〜3の #70〜#76 に対応した。
計算1・2では [Clang 23.1.7 の `-O2`・`-O0` で生成した整数関数](control.md#clang-generated-integer-workers)を取り込める。

**可視化の進捗**　[`llvos --inspect`](toolchain.md#inspecting-a-distributed-program) で、
ソースの呼び出し行からランク別の生成関数と JIT のインライン化まで追跡できる。

**導入の進捗**　[`cmake --install` と `llvos doctor`](toolchain.md#installing-and-checking-dependencies) に対応した。
開発用と実行ノード用を選んで配置し、必要な外部ツールやライブラリをホストごとに確認できる。

[実装順](#実装順) · [浮動小数点](#浮動小数点を-llvm-関数で記述する) · [ビット一致の境界](#ビット一致の境界) · [動的な読み取り窓](#動的な読み取り窓) · [起動時のサイズ指定](#起動時のサイズ指定) · [直近の実装単位](#直近の実装単位)

## 目標とする使い方

Haldane 模型の例では、1回の `launch` で65,536要素を計算し、256要素ずつ集約して256個のチャーン数を得る。
[#79](https://github.com/MGYamada/llvos-project/issues/79) ではワーカーの1,197命令のうち680命令を平方根の計算に使い、
[#82](https://github.com/MGYamada/llvos-project/issues/82) では結果を読む4命令を256回、計1,024行に展開している。
次の例は同じ形の処理を平方根で単純化したもの。[実行手順](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#run-one-program-at-several-sizes)では1回のビルドで3種類のサイズを試せる。

```llvm
declare double @llvm.sqrt.f64(double)

define double @sample(i64 %index) {
entry:
  %x = uitofp i64 %index to double
  %y = call double @llvm.sqrt.f64(double %x)
  ret double %y
}

define llo @boot(i64 %N) {
entry:
  %f = alloc f64 %N across all
  %t = launch @sample(i64 %index) write %f
  wait %t
  br label %read
read:
  %first = phi i64 [ 0, %entry ], [ %next, %read ]
  %w = borrow.window read %f from %first count 256 on 0
  %s = window.sum f64 %w
  close %w
  print f64 %s
  release %s
  %next = add i64 %first, 256
  %more = icmp ult i64 %next, %N
  br i1 %more, label %read, label %done
done:
  release %f
  ret void
}
```

上半分は単独で LLVM が検証できる関数。下半分は LLVOS が担当する分散制御である。
`%index` は領域の先頭から数えた絶対要素番号、`%N` は領域の総要素数、`%size` は MPI ランク数、`%nodes` は論理 PID 数を表す。
`on 0` は論理 PID 0 を指す。上の例では `N` を正の256の倍数とし、`N=65536` なら256件、`N=512` なら2件を出力する。
各反復で窓を閉じ、出力したフィールドを解放してから次へ進む。

## 実装順

順位は既存の LLVM ユーザーが分散実行へ移行するときの優先度を表す。規模は当初の相対見積もり。
GPU の実機確認には上記のリリース条件を適用する。

| 順位 | 優先度 | 項目 | 規模 | 現状と次の到達点 |
| ---: | :---: | --- | --- | --- |
| 1 | P0 | 分散実行時のハング防止 | 中 | 起動時の入力欠落に対応済み。ランチャー経由の大きな標準入力に注意点が残る |
| 2 | P0 | CLI の挙動とオプションの一貫性 | 小〜中 | パイプ、別引数、標準入力の別名、読み取り経路の差に対応済み |
| 3 | P1 | Clang 生成 LLVM IR のワーカー対応 | 大 | Clang 23.1.7 の `@twice` を `-O0` と `-O2` で取り込める。通常の LLVM 関数では浮動小数点演算と `llvm.sqrt` にも対応 |
| 4 | P1 | 分散 IR の可読化・デバッグ・最適化結果の表示 | 中〜大 | `--inspect` でワーカーと呼び出し箇所をランク別 IR、JIT の記録に対応付けられる |
| 5 | P1 | インストール・環境診断・SDK 整備 | 中 | 導入先を移した後も `llvos doctor` で依存関係を確認し、検査・JIT・リンク・実行ができる |
| 6 | P2 | `llvos-link` と複数モジュール対応 | 大 | `@boot` を1つ含むソースと複数の LLVM IR・ビットコードを検査し、1つの分散イメージに結合できる |
| 7 | P2 | 最適化パス・ORC キャッシュ・実行時引数 | 大 | ランク別の最適化、明示的に有効にするオブジェクトキャッシュ、複数の領域長と整数引数に対応 |
| 8 | P2 | GPU・クロスターゲット対応 | 特大 | 3種類のホスト向けオブジェクト、PTX、Tile IR を生成できる。借用と完了は CPU 上で検査。A100 実行は v0.2.0 の未完了条件 |
| 9 | P3 | C/C++ API・パスプラグイン・IDE 連携 | 未見積もり | 検査 API v1、標準 `opt` 用プラグイン、LSP の診断配信に対応 |

項目3と項目7の[読み取り窓の位置](#動的な読み取り窓)・[起動時の `N`](#起動時のサイズ指定)を組み合わせ、
冒頭の例を[単一モジュールの統合試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/boot_args.py)にした。
[複数モジュールの試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/link_workers.py)では、通常の LLVM 関数を別ファイルに置いた場合にも同じ検査と実行結果を維持する。

## 互換性を判断する基準

対象は LLVM 23.1.7、MPI 規格 5.0、macOS ARM64 と Linux ARM64。
既定のコマンド名は `llvos-as`、`llvos-dis`、`llvos-opt`、`llvos-lli`、`llvos-link`。既存スクリプトには
[明示的に選ぶ互換名](toolchain.md#llvm-compatibility-aliases)を提供する。

| 利用者の操作 | 維持する挙動 | 確認方法 |
| --- | --- | --- |
| 通常の LLVM IR・ビットコードを処理する | 設定済みの LLVM に引数と入力を渡す。通常の `lli` 実行前に LLVOS が MPI を初期化しない | 同じ入力で終了値、出力バイト列、診断、プログラム引数を比較する。独自名のヘルプなどは文書化した差分を検査する |
| 分散プログラムを保存・交換する | 1つの検査済みイメージを標準 LLVM モジュールに格納する。標準 `llvm-dis`、`llvm-as`、`opt -O2` を通しても内容と既存の JIT 設定を維持する | 往復後に再検査し、同じ配置で参照結果とランク別 IR を比較する |
| 分散計算を最適化する | `llvos-opt -O2` が方針を記録し、実行時にランクごとの計算関数に適用する。`-passes=verify` は方針を維持する | 保存値と実行時の `policy` の両方を確認する。MPI 制御の順序と所有権の検査を維持する |
| 分散プログラムを実行する | ソースとビットコードを `llvos-lli` で実行できる。`llvos job.bc -o worker` で起動用実行ファイルも生成できる | 同じ論理入力を参照実行、ORC、リンク済み実行ファイルで比較し、通信と寿命の記録を再生する |

[格納形式](toolchain.md#bitcode-format)のバージョンは 1。基準コミットの ABI 8 も読み込める。
固定長のプログラムは ABI 9、引数を持つプログラムは宣言に応じて ABI 10 または 11 で保存する。
`@__llvos_program` に入る正規化済みのプログラム、JIT 方針、実行時に決める配置は別々に扱う。
標準 `opt` が操作するのは外側のモジュールで、ワーカーの計算用 IR は特殊化時に生成する。
標準 `lli` 単体での分散実行や、元のソースの完全復元は現行の互換範囲に含めない。

## 1・2　P0 の到達点と残作業

### 起動時の入力欠落

[自動判定](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Run.cpp)では分散入力と判定した後、MPI 初期化から最初の全ランク投票までを既定で5秒に制限する。
`LLVOS_MPI_START_TIMEOUT_SECONDS` で変更できる。検査、JIT、実行中の停止を検出する機能は含まない。
タイムアウト時のジョブ終了値と後処理の出力は MPI ランチャーに依存する。

- 全ランクにファイルがある場合は `--llvos-per-rank` を使う。1ランクだけ入力を欠く試験では、該当ランクとパスを示して終了値2で協調拒否し、計算結果を出さない。
- ランク0だけにファイルがある場合は `--llvos-broadcast` を使う。受信側にファイルがなくても参照結果と一致することを確認する。どちらの明示モードも上記のタイマーを使わない。
- [#83](https://github.com/MGYamada/llvos-project/issues/83) は Linux ゲストの MPICH 5.0.3 で、大きな入力を `mpiexec` の標準入力から渡せないという報告。約64 KiB という観測値を LLVOS の上限にしない。まずファイルをランク0に置いて `--llvos-broadcast job.bc` とする手順を案内し、起動前の転送失敗と起動後の配布失敗を区別する。

### 入力経路と最適化指定

PR #69 でファイル、明示した `-`、入力名省略の間で、当時未対応だった `-O3` や `-passes=instcombine` の拒否を揃えた。
項目7で両方に対応した後も、どの入力経路でも同じ方針を保存する。
`--time-passes=invalid` などの不正な指定では、開いたパイプの終端を待たずに LLVM の診断を返す。プラグインをロードする呼び出しは事前の引数検査を省く。

次の表は `examples/llvm-worker.llo` を `llvos-as` で `job.bc` にした後、macOS ARM64 で確認した結果。
`llvos-opt -O2` に各行の引数を渡し、保存した出力を標準 `llvm-dis` で読み取った。`0` は既定方針、`2` は O2 を表す。

| 引数 | 57cc43c の終了値と保存値 | 修正後に求める結果 |
| --- | --- | --- |
| `job.bc`、`- < job.bc`、`< job.bc` | いずれも成功、`2` | 成功、`2` |
| `-pass-remarks-output=r.yaml job.bc` | 終了1、出力なし | 未対応の指定を示して終了1 |
| `-pass-remarks-output r.yaml job.bc` | 成功、`0` | 上の行と同じ拒否 |
| `/dev/stdin < job.bc`、`/dev/fd/0 < job.bc` | 成功、`0` | `-` と同じく成功、`2` |

**PR #85 で対応した修正単位**

1. [#70](https://github.com/MGYamada/llvos-project/issues/70) と [#71](https://github.com/MGYamada/llvos-project/issues/71) で、[引数解析](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Command.cpp)と[入力判定](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Driver.cpp)を揃える。オプション値を入力ファイルと誤認して通常の LLVM に素通ししない。標準入力を指すパスでは判定用の先読みで本体の読み取り位置を進めない。拒否時に既存の出力を変更しない。
2. [#72](https://github.com/MGYamada/llvos-project/issues/72) と [#73](https://github.com/MGYamada/llvos-project/issues/73) で、[Lean 側の読み取り](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Toolchain.lean)と[ネイティブ側](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Bitcode.cpp)の判定・エラー処理を揃える。通常 IR のコメントのバイト列を保ち、壊れた分散イメージや検査可能な深さを超える入力は診断付きで拒否する。明示した分散起動では結果を出す前に全ランクで拒否する。
3. [#74](https://github.com/MGYamada/llvos-project/issues/74)・[#75](https://github.com/MGYamada/llvos-project/issues/75)・[#76](https://github.com/MGYamada/llvos-project/issues/76) は次のワーカー対応にも使う。修正候補を実際に再検査し、通常ビットコードの `--emit-llvm` から一時パス由来の差を除き、未対応のシフトでは命令・制約・呼び出し位置を併記する。

[CLI 比較](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_cli.py)、[ビットコード](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/distributed_bitcode.py)、[分散起動](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/lli_distributed.py)を回帰試験にする。
通常入力では同じオプションを標準 LLVM と比較する。分散入力では終了値に加えて、保存された方針、JIT 時の方針、出力先の有無と内容を検査する。

## 3　LLVM 関数を計算ワーカーとして取り込む

最初の対象は、同一モジュールに定義された副作用のない `i64 (i64)` の整数関数。
`spawn` と `launch` の双方から呼び出し、既存の[ワーカー検査](control.md#llvm-workers)と再生を通す。
Clang の一般的な C/C++ プログラム、任意のポインタ、外部呼び出し、例外処理はこの段階の対象外とする。

### 最初の受け入れ例

[ネイティブビルド](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime)の後、設定済み LLVM と同じディレクトリに Clang 23.1.7 がある環境で実行する。
同じ C 関数を通常の LLVM モジュールとして検査し、その後で[既存の例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo)から分散エントリーだけを加える。

```sh
(
  set -eu
  export PATH="$PWD/build/native/bin:$PATH"
  llvm_bin=$(head -n 1 build/native/llvos.llvm)
  work=$(mktemp -d)
  printf '%s\n' 'unsigned long twice(unsigned long x) { return x + x; }' > "$work/twice.c"
  sed -n '/^define llo @boot()/,$p' examples/llvm-worker.llo |
    sed 's/@triangular/@twice/g' > "$work/boot.llo"
  for level in 2 0; do
    "$llvm_bin/clang" -S -emit-llvm "-O$level" "$work/twice.c" -o "$work/host.ll"
    grep '^define .*@twice(' "$work/host.ll"
    llvos --check "$work/host.ll" --json
    cat "$work/host.ll" "$work/boot.llo" > "$work/job.llo"
    llvos --check "$work/job.llo" --json
    llvos --run-ref "$work/job.llo" 5
  done
)
```

57cc43c での観測を下表に示す。通常 IR はすべて受理された。Linux 欄は macOS 上で
`--target=aarch64-unknown-linux-gnu` を指定した IR の取り込み結果で、Linux ネイティブ実行は受け入れ試験で別途確認する。

| `@twice` の定義 | macOS ARM64 向け | Linux ARM64 向け |
| --- | --- | --- |
| 手書きの `add i64 %x, %x` | 受理 | 同じターゲット非依存 IR を比較基準にする |
| Clang `-O2` | 戻り値に `range` が付く。診断は `unsupported linkage or return attributes` | 同左 |
| Clang `-O0` | 最初の拒否は `ssp` | 最初の拒否は `"frame-pointer"` |

**計算1の実装結果**　[macOS ARM64 向け](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/macos.ll)と[Linux ARM64 向け](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/linux.ll)の
`-O2` 版 `@twice` はどちらも取り込める。両者は同じ数値 SSA に変換され、片方のトレースをもう一方で再生できる。
[属性検査](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Attributes.lean)は、空でない `range(i64 0, U)` に対し、各戻り値が整数リテラルか
フラグなしの定数左シフトの直接の結果であり、符号なしの上限が `U` 未満だと確認できる場合に限って受理する。
補助関数の `ret` がインライン化で消える前に検査対象を記録し、展開後の SSA 検証を通した上で判定する。
`returnBound_sound` は上限を返せた式について、LLVOS の評価結果がその上限以下であることを Lean で証明する。
LLVM からの変換や実機での結果は、[C の直接実行との比較](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_worker.py)と[分散 JIT の試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/lli_distributed.py)で確認する。

**計算2の実装結果**　[macOS ARM64 向け](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/macos-o0.ll)と[Linux ARM64 向け](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/linux-o0.ll)の
`-O0` 版では、[取り込み時](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Inline.lean)に1個の局所変数に対する保存と読み取りを検査し、読み取った値を元の引数に置き換える。
同じ検査を補助関数にも適用し、変換前の命令数で展開上限を判定する。変換後の `@twice` は手書きの `add` 版と同じ数値 SSA になる。

### 取り込みの設計案

1. **診断と試験を先に固定する。** [混合モジュールの読み取り](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Mixed.lean)で、LLVM 部分全体の検証と、`@boot` から到達する関数の取り込みを分けたままにする。関数名、呼び出し元、拒否した属性または命令を保持する。`--check --json` の既存の `line` は呼び出し位置を維持し、定義位置は対応が取れるときだけ別に示す。正規化後の行番号を元のソース位置として返さない。
2. **まず `-O2` の整数演算に対応する。** [属性と直接呼び出しの処理](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Inline.lean)で、属性グループと引数を構造的に読む。戻り値の `range(i64 0, -1)` は全ビットが1の値を除外する。この例のフラグなし `shl i64 %x, 1` は最下位ビットが常に0なので条件を満たす。すべての戻り経路で成立を確認できる場合に限って取り込む。確認できない `range` は拒否する。範囲外の値は poison になり得るためである。[LLVM の引数・戻り値属性](https://llvm.org/docs/LangRef.html#parameter-attributes)
3. **次に `-O0` の局所変数を扱う。** 最初は単一ブロックの `alloca i64` に引数を1回保存し、その後で同じ場所から読む形に限る。アドレスが外に出ず、型・サイズ・整列が整合し、すべての読み取りが初期化後であることを確認して値に置き換える。別名を介するアクセス、未初期化の読み取り、`volatile`、`atomic` は拒否する。
4. **変換後に再検査する。** `ssp`、`optnone`、ターゲット指定などは個別に扱い、取り込む計算への影響と生成側の扱いを定義できたものだけ許可する。[LLVM の関数属性](https://llvm.org/docs/LangRef.html#function-attributes)を一括で削除しない。未知の属性、意味を扱えない `nsw`・`nuw`、再帰や間接呼び出しは引き続き拒否する。変換後は[数値 SSA の検査](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Check.lean)と保存イメージ読み込み時の再検査を通す。

**完了条件**　両 OS で同じ C ソースから生成した2種類の IR と固定した手書き IR を検査する。
Clang の生成時に指定した最適化レベルと `llvos-opt` の JIT 方針は独立に組み合わせる。

- 5 PID で `spawn` の結果が PID 順に `0, 2, 4, 6, 8`、`launch` 後の Window の合計が `20` になる。元の三角数の例も合計は20なので、合計だけの一致では合格にしない。
- C の直接実行と、参照実行・ORC・リンク済み実行の整数結果を比較する。0、1、最上位ビットだけが立った値、全ビットが1の値を含める。ランク間の表示順に依存せず、論理 PID と出力箇所ごとに照合してトレースを再生する。
- 条件を満たさない属性や局所変数の反例では、通常 LLVM として有効でも分散取り込みを拒否し、対象関数と理由を示す。既存の [ワーカー試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_worker.py) と [診断試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/diagnostics.py) に加える。

### 浮動小数点を LLVM 関数で記述する

[既存の LLO 浮動小数点ワーカー](llo.md#floating-point-values)は互換性のため残す。
新しい演算は通常の LLVM 命令と組み込み関数から取り込む。例えば平方根は `call double @llvm.sqrt.f64(double %x)` と書く。
利用者は対応範囲に収まる LLVM 関数をそのまま `launch` に渡せる。LLO 専用構文への書き換えやループの手動展開を不要にする。

| 担当 | 責務 |
| --- | --- |
| LLVM 関数 | 1要素の計算、分岐、ループ、同一モジュールの純粋な補助関数。`launch` から値を受け取り値を返す |
| LLVOS | 入出力の型、参照できる範囲と借用、絶対インデックス、配置、通信、待機、集約順、結果の公開、再生 |
| 両者の接続 | 対象の関数と呼び出し先を検査し、許可した処理を型付き SSA として保存する。参照実行とランク別 LLVM 生成はこの同じ表現を使う |

最初は `float (float)`、`double (double)` と、`%index` を受ける `float (i64)`、`double (i64)` が対象。
LLVM 側の `float` と `double` をそれぞれ LLO の `f32` と `f64` に対応させる。
単一ブロックの算術と平方根から始め、次に直接呼び出し、`fcmp`、`select`、`phi`、分岐、反復上限を確認できるループに広げる。
ワーカー内の一般のメモリアクセス、外部状態、通信呼び出しは許可しない。

### ビット一致の境界

比較するのは、**同じ入力ビット列に対する LLVOS の参照実行と各実行経路の出力ビット列**である。
宣言精度で最近接・偶数丸めを使い、符号付きゼロと非正規化数を保持する。浮動小数点の例外フラグや `errno` の観測は対象外。
対象命令の名前だけで互換性を判断しない。命令のフラグ、関数属性、実行先の丸めと非正規化数の扱いを検査する。
必要な浮動小数点環境を保証できない実行先では、計算を始める前に理由を示して拒否する。

| 分類 | 初期方針 | 理由と検査 |
| --- | --- | --- |
| 四則演算と明示的な変換 | `fadd`、`fsub`、`fmul`、`fdiv` と既存の `uitofp`、`fpext`、`fptrunc` の型の組を許可 | 丸め位置を変えない。`window.sum` は現在の要素順と加算木を維持する |
| 平方根 | [`llvm.sqrt.f32` と `llvm.sqrt.f64`](https://llvm.org/docs/LangRef.html#llvm-sqrt-intrinsic) を最初の追加対象にする | 指定精度で正しく丸める。`-0` は `-0`、`+∞` は `+∞`、負の非ゼロ値と NaN からの演算結果は規定の quiet NaN とする |
| 移動と選択 | 引数の返却、転送、`phi`、`select` は選んだ値のビットを保つ | コピーした NaN のペイロードと演算で生成した NaN を区別する。LLVM の `fcmp` は `i1` を返す |
| 超越関数 | [`sin`](https://llvm.org/docs/LangRef.html#llvm-sin-intrinsic)・[`exp`](https://llvm.org/docs/LangRef.html#llvm-exp-intrinsic) などの直接呼び出しは初期対象外 | ライブラリや実行先による最終ビットの違いを許容しない。許可済み命令だけで書いた同一モジュールの実装なら、補助関数として検査できる |
| 丸めや特殊値を変える指定 | [fast-math フラグ](https://llvm.org/docs/LangRef.html#fast-math-flags)、近似平方根、再結合、暗黙の積和融合、非正規化数のゼロ化を拒否 | 取り込み時と最適化後の両方で契約を維持する。未対応の演算を別の精度やホストの数学ライブラリに切り替えない |

[参照側](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Floating.lean)と[コード生成側](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Specialize.lean)で、演算由来の NaN は
`f32` で `0x7fc00000`、`f64` で `0x7ff8000000000000` に正規化する。
[#77 の正規化削減](https://github.com/MGYamada/llvos-project/issues/77)は独立した最適化とする。
例えば `select` で片方が入力のコピー、もう片方が演算結果なら、最後に一律正規化するとコピー側のビットが壊れる。
正規化の移動は、全経路でこの違いを維持できる場合に限る。

**完了条件**　[浮動小数点試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/floating.py)に両精度で ±0、最小非正規化数、丸め境界に近い値、負数、±∞、ペイロードの異なる NaN を加える。
平方根の有限な正の入力には、整数演算で隣り合う表現可能な値の中点を二乗して丸め先を判定する独立の期待値を用意する。
期待値と、参照実行、既定・O2 の ORC、リンク済み実行のビット列を照合する。
補助関数と有界ループを含む同じ関数を `spawn` と `launch` で使い、禁止した指定では命令と呼び出し位置を示す。

## 4　分散 IR と最適化の可視化

[`llvos --inspect`](toolchain.md#inspecting-a-distributed-program) はソース、ビットコード、逆アセンブルした IR を受け付ける。
`--json` を付けるとバージョン1のレポートを得られる。保存内容、ランクごとの予測、JIT での観測を分けて表示する。

| 利用者の問い | コマンド | 分かること |
| --- | --- | --- |
| 何を保存したか | `llvos --inspect job.bc` | 形式、ABI、方針、ワーカー、制御フロー、領域と借用。未束縛の長さは `%N` と表示する |
| どのランクがどの計算を持つか | `llvos --inspect job.bc 3 0` | 指定した配置でのランク0の PID、呼び出し位置、生成関数。引数付きのプログラムには `--llvos-arg=N=512` などを渡す |
| JIT で何が変わったか | `llvos --inspect job.bc 3 0 --jit-dump DIR` | [実行時の記録](toolchain.md#inspecting-a-run)から共有メモリのドメイン、パスの適用先、関数別の命令数の変化、インライン化先を得る |

**実装結果**　[検査処理](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Inspect.lean)は検査済みイメージから制御フロー、領域、借用、呼び出し先を取得する。
`!llvos.calls.v1` は名前と行番号を表示するための補助情報で、実行や再生の同一性に含めない。
`LLVOS_JIT_DUMP` の指定時だけ [JIT](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Jit.cpp) がランク別 IR と `rank-N.jit.json` を出力する。
検査時にイメージ、束縛値、起動設定、JIT 方針、ランク数、ランク番号を照合する。

[回帰試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/inspection.py)では `@triangular` が `@range3` にインライン化され、`spawn` 用の `@worker3` が残ることを確認する。
`profile.llo` の `@sample` は `launch` だけで使用するため独立した定義が消える。
判定には `always-inline` 前後の直接呼び出しの差分を使う。全パスの判断理由や実行速度は推定しない。
JIT の記録は実行準備の段階で作る。実際に通った経路や完了は[トレースの再生](control.md#inspection-and-replay)で確認する。

**完了条件**　`llvm-worker.llo` の `@triangular` から生成関数まで追跡でき、インライン化で関数が消えた場合も説明できる。
名前・位置は任意の補助情報として扱い、欠落や削除で ABI 8 のプログラム同一性や再生結果が変わらないようにする。
旧形式から復元できない項目は不明と表示する。補助情報から実行権限や借用を決めない。

## 5　インストール・環境診断・SDK

[導入手順](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#install-and-check-the-tools)に従って `cmake --install build/native --prefix DIR` を実行する。
[CMake](../CMakeLists.txt) は `bin` に LLVOS 名のコマンド、`compat/bin` に互換名を置く。
内部の実行ファイルとリンク用アーカイブは `lib/llvos` にまとめる。
ドライバーの実体と `llvos.link` の場所を基準に LLVOS 自身のファイルを探すため、導入先をディレクトリごと移動できる。
LLVM、MPI、Lean などの外部依存はビルド時に選択した環境に残る。たとえば `build/deps/mpi` を消す予定がある場合は、
先に別の場所に導入した MPI を使ってビルドする。

| 導入単位 | `llvos doctor --profile` | 検査内容 |
| --- | --- | --- |
| 開発環境 | `sdk`（既定） | 公開コマンド、LLVM ツール、MPI ランチャー、C と Lean のコンパイラ、リンク設定とアーカイブ |
| ビットコードを実行するノード | `runtime` | ドライバー、リーダー、ランナー、アダプタ ABI、読み込んだ LLVM と MPI のバージョンと場所 |
| 混合ソースも読むノード | `source` | 実行ノードの検査に加え、ソースの取り込みに使う `llvm-as` と `llvm-dis` |
| リンク済みアプリの実行環境 | `application` | このビルドのランナーを使い、ライブラリの互換性を確認する。アプリ自体は LLVOS や Lean のインストールなしで実行できる |

**実装結果**　実行ノードには `--component Runtime` を選べる。
[診断処理](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Doctor.lean)は MPI を初期化せず、ランナーとリーダーを個別に起動してライブラリ読み込み時の問題を報告する。
`--json` でバージョン1の診断結果を返し、失敗した項目には修復方法を付ける。
実際のアプリの動作や複数ノードの通信は、別途起動して検証する。

`--llvos-broadcast` と `--llvos-per-rank` では、[実行用の2ファイルだけを配置](toolchain.md#running-on-multiple-ranks)できる。
混合ソースを読むランクは、ランナーに記録された LLVM のディレクトリを使う。別の場所に導入した LLVM は `LLVM_CONFIG` で指定する。
配布先でビットコードを受け取るだけのランクには外部の LLVM コマンドを必要としない。

**完了条件**　`llvos doctor --json` で導入単位ごとの不足、実際の解決先、互換性、修復手順を取得できる。
両 OS のクリーンな環境でインストール先を移し、元のビルドツリーを参照せずに検査、JIT、リンク、実行が通る。
[導入試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/installation.py)で標準 LLVM のコマンドの解決先が変わらないことや、依存ツールが欠けた場合の案内も検査する。

## 6　複数モジュールを1つの検査済みプログラムにする

[実行例](toolchain.md#linking-separate-workers)は `llvos-link entry.llo workers.bc -o job.bc`。
入力は `@boot` を1つ含むソースと、通常の LLVM ライブラリに限定する。
すでに検査済みの分散イメージ同士を結合する操作は対象外とする。

1. `entry.llo` から分散の宣言と `@boot` を保持し、通常 LLVM 部分を取り出す。
2. ターゲット、データレイアウト、公開シンボル、型と呼び出し規約を照合し、ワーカー取り込み前に外部定義を解決する。
3. 結合した LLVM を検証し、必要な関数を取り込む。所有権・制御・通信の検査を再実施して1つのイメージを出力する。配布と起動には既存の経路を使う。

**完了条件**　`@triangular` を別ファイルへ移した版が、単一ファイル版と同じ論理結果を返し、各版でトレースを再生できる。
未解決のワーカー、重複定義、複数の `@boot`、型やターゲットの不一致には、入力名と原因を示して出力前に拒否する。

**再生に使う入力**　リンク後のビットコードを実行記録と一緒に保存する。
[平方根の例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/profile.llo)を `define llo` の直前で分けると、動的な窓の行番号が19から9に変わる。
範囲エラーのために保存する行番号もイメージに含まれるので、分割前のソースでの再生は拒否される。
分割後のビットコードを使い、3ランク、`N=65536`、6種類の最適化レベルと3種類のパス指定で、
キャッシュ初回と再利用時の各256件を整数による期待値とビット単位で照合し、通信・窓・寿命の再生を確認した。

## 7　実行時の大きさ N、最適化と ORC キャッシュ

窓の位置は反復ごとに変わる。領域の大きさ `N` はジョブの開始時に一度決める。
この違いを使い、任意の動的メモリ確保を導入せずに1本の `.llo` で異なる問題サイズを扱う。

### 動的な読み取り窓

[#82](https://github.com/MGYamada/llvos-project/issues/82) の最初の対象は
`borrow.window read %f from %first count 256 on 0`。領域の長さと `count` はまだ正のリテラルとし、
`from` だけに全ランクで同じ値と確認できる `i64` レジスタを許す。
この段階では既存の LLO で `%index` を `f64` に変換して返すワーカーを使う。`@boot()` の領域長とループ上限はともに65,536に固定する。
これで浮動小数点の LLVM 関数や起動時引数の取り込みを待たずに、1,024行の読み取りを1つのループに置き換えられる。

1. **静的検査。** [制御グラフ](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Protocol.lean)で全ランクが同じ順で窓に到達し、オフセットが一様であることを確認する。`%rank` に依存する位置は拒否する。検査上は位置にかかわらず、指定されたスライス全体を `close` まで読み取り借用する。重なる書き込みを拒否し、より狭い借用が必要なら先に `split` する。
2. **範囲の確定。** オフセット `o` はスライス先頭からの要素数とする。スライス長 `L`、窓長 `c` に対し、符号なしで `0 < c ≤ L` を確認した後で `o ≤ L - c` を検査する。加算の桁あふれを避け、成功時だけ絶対要素位置とバイト範囲に変換する。現在の[格納単位](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/IR.lean)は `f32` を含め1要素8バイト。
3. **実行と拒否。** [特殊化](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Specialize.lean)ではスライスとオフセットの取得元を保持する。実行時に各ランクが具体的な範囲を検査し、合意してから[該当する分割片](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Memory.lean)を求める。失敗した反復の転送を開始せず、全ランクで停止する。診断には借用行、反復、`o`、`c`、`L` を含める。静的に予約した全範囲を転送したり集計したりしない。
4. **証明と再生。** 具体化した窓が予約したスライスに含まれることを[既存の包含条件](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Verify.lean)につなぐ。反復ごとの動的な窓 ID、領域の世代、実際の位置・長さ、転送片、返却を記録する。[再生](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Replay.lean)では制御の実行から位置を再計算し、記録の取り違えや範囲のずれを拒否する。

**比較基準**　57cc43c で、値を `f64` に変換した絶対インデックスとする簡単な展開版を確認した。
0始まりのブロック `k` について、256要素の和は `65536 × k + 32640` となる。
macOS ARM64 の1・3ランクで、参照実行とビットコードの ORC 実行は全256件がこの式とビット単位で一致し、
通信・窓・寿命の再生も通った。これは平方根を含まない、固定オフセット版の結果である。

**完了条件**　展開版とループ版で各ブロックの出力順とビット列を比較する。展開版の異なる命令とループ版の同一命令の反復は、
それぞれのプログラムに対して再生する。最終有効位置 `L - c`、1要素超過、スライス先頭が0以外の例、
分割境界をまたぐ窓、担当要素のないランク、競合する書き込み、非一様な位置を含める。

### 起動時のサイズ指定

**領域2の実装結果**　`define llo @boot(i64 %N)` で宣言した入力を、起動時に名前で与える。
`%N` は全ランク共通の読み取り専用値。`alloc TYPE %N across all`、制御の整数演算、
[スライスカーネル](slice-kernels.md)の末尾のスカラー引数で直接使える。
この単一の `i64` 形式に加え、引数なしの `@boot()` と複数の型付き引数を宣言する形式も使える。
[構文と制約](control.md#boot-parameters)および[記録と再生の例](toolchain.md#binding-a-boot-parameter)も参照。

```sh
(
  set -eu
  export PATH="$PWD/build/native/bin:$PATH"
  work=$(mktemp -d)
  llvos-as examples/profile.llo -o "$work/profile.bc"
  llvos --check "$work/profile.bc" --json
  llvos --run-ref "$work/profile.bc" 3 --llvos-arg=N=256
  mpiexec -n 3 llvos-lli --llvos-broadcast --llvos-arg=N=512 "$work/profile.bc"
  llvos "$work/profile.bc" -o "$work/profile"
  mpiexec -n 3 "$work/profile" --llvos-arg=N=65536 > "$work/sums.txt"
  wc -l < "$work/sums.txt"
  tail -1 "$work/sums.txt"
)
```

| 時点 | 決めること | 失敗時の扱い |
| --- | --- | --- |
| ソースの検査・保存 | パラメータの名前・型・用途と未束縛のプログラムを保存する。具体的な値に依存する条件を区別する | 未宣言・重複・型違いを拒否する。形だけの検査を特定の `N` での起動保証と表示しない |
| 起動・参照実行 | 同じ規則で値を解析し、領域長として `1 ≤ N ≤ 2^60 − 1` を要求する。MPI 起動時は入力配布方式にかかわらず全ランクで名前・型・値を照合する | 不足、余分な指定、値の不一致、上限超過を割り当て前に拒否する。大きな値を丸めたり切り詰めたりしない |
| 具体化と配置 | `N` を束縛してスライス範囲と所有権を再検査し、配置、要素からバイトへの換算、ランク別・ホスト別の[メモリ予算](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Budget.lean)を検査する | どこかのランクが準備できなければ計算を開始しない。予算不足と範囲外を区別する |
| 記録・再生 | 元のプログラムと束縛値を対にして記録する。実行時の値と配置から同じ具体的な計画を再構成する | 別の `N` のトレースの取り違えを拒否する。特殊化結果が異なる場合はキャッシュを共有しない |

**保存と再検査**　[テンプレート](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Template.lean)は `LLVOS|1|T` で保存する。
名前・型、分割と借用が要求する最小長、固定幅か末尾までかを区別したスライス、制御グラフを持つ。
`--check --json` は値がなければ構造を検査して `unbound` を返す。このとき検査に使う最大長は領域長として保存しない。
`%N` に依存する分岐は値が確定するまで両方の経路を残し、具体化後に所有権とプロトコルを再検査する。
`--check` はループを実行せず、`--run-ref` は実機のメモリ予算を検査しない。
起動時はテンプレート・値・配置方針に全ランクで合意し、配置と予算を確認してから実行する。

**形式の互換性**　固定長の `P` と `C` は ABI 9 で保存し、ABI 8 も読み込める。
ABI 9 の旧リーダーは新しい `T` を `wrong program kind` で拒否する。単一の `i64` 引数を持つ記録には束縛済みの ABI 10 イメージを使う。
トレースの外側の形式はバージョン1を維持する。結果に影響しない引数でも名前や値が異なる記録は拒否する。
Lean では `Parameter.exact`、`Template.View.valid`、`Template.bind_exact` で値とバイト数の範囲、
スライスが有効になる条件、受理したグラフと検査対象の一致を証明する。

**完了条件**　同一の `profile.bc` とリンク済み実行ファイルを再生成せずに、`N=256, 512, 65536` でそれぞれ1、2、256件の結果を得る。
ランク数を変えても同じ `N` の結果が一致する。`N=0`、上限超過、ランク間不一致を拒否する。
この例で `N=257` を渡した場合は2番目の長さ256の窓が範囲外になる。該当する窓を転送する前に全ランクで拒否し、先に出力した結果の巻き戻しは保証しない。端数を黙って捨てたり窓を縮めたりしない。
可変 `count`、書き込み・加算窓、反復中にサイズを変える再確保は別段階とする。

### 統合例の期待値

[冒頭の平方根の例](#目標とする使い方)では、各要素の平方根を `f64` に丸め、窓の先頭から隣り合う2値を足す。
各加算で `f64` に丸め、同じ手順を8段繰り返す。[現在の集約順](llo.md#distributed-regions-and-windows)に従うと次の値になる。

| 0始まりのブロック番号 | 要素番号 | `window.sum f64` の期待値 |
| ---: | --- | --- |
| 0 | 0〜255 | `f0x40a544ec3a9a7344` |
| 1 | 256〜511 | `f0x40b37d82b2245ead` |
| 255 | 65,280〜65,535 | `f0x40eff7f6a828beba` |

macOS ARM64 で `@sample` だけを標準 `lli` で実行し、最適化前と標準 `opt -O2` 後の65,536件を整数演算で求めた期待値と照合した。
集約は別途 Python で行い、整数演算で各加算の丸めを再現した全256件と一致した。
ABI 9 では [統合テスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/control.py) で固定長の実行例を MPI で動かし、全256件をループ展開した参照実行および Python での対ごとの加算と比較する。上表の3件もビット単位で検査する。

ABI 10 の[統合テスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/boot_args.py)は平方根と各段の加算を整数演算で個別に丸め、すべてのブロックの期待値を求める。
1・3ランク × 3種類の `N` × 既定の ORC・O2 の ORC・リンク済み実行の全18通りで、参照実行と出力順・ビット列を比較し、通信・窓・寿命を再生する。
[複数ホスト試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md#distributed-input-delivery)では2台に3ランクを配置し、ビットコードの配布とリンク済み実行で `N=256, 512` を切り替える。

### 最適化と一般の実行時引数

[最適化方針](toolchain.md#choosing-optimizer-passes)には `-O0`、`-O1`、`-O2`、`-O3`、`-Os`、`-Oz` と
`instcombine`、`simplifycfg`、その順での両パスを選べる。明示的な `-O0` は LLVOS の IR 最適化を省く。
既定では一部の計算ループを最適化する。`-passes=verify` と標準 LLVM の往復で既存の方針を保つ。
[回帰試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/policies.py)で保存、実行時の表示、検証、出力、再生を照合する。

[ORC キャッシュ](toolchain.md#reusing-orc-objects)は既定で無効。`LLVOS_JIT_CACHE` で本人のみアクセスできる絶対パスを指定する。
特殊化済みの IR、引数と配置、ランク、対象 CPU と LLVM、生成器、ABI、最適化方針をキーに含める。
再利用時も入力、合意、所有権、予算と IR を毎回検査する。[破損、差し替え、権限違反の試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/jit_cache.py)を行う。

[複数引数の例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/parameters.llo)は `N=5, M=3, seed=7, enabled=true` で 35 と 3 を返す。
`--llvos-arg=NAME=VALUE` を宣言ごとに1回指定する。指定順は自由で、合意と再生には宣言順を使う。
領域長は `i64` の正の値に限り、上限は 2^60 − 1。単一の `i64` も従来の範囲を使う。
その他のスカラーは `i1`〜`i64` の符号なし範囲を使う。`i1` では `true` と `false` も受理する。
`Template.validate_exact` と `Template.bind_exact` で各引数の範囲と検査対象グラフの一致を証明する。
[分散試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/parameters.py)では入力不足、型違い、ランク間不一致と異なる束縛での再生も拒否する。

### キャッシュの計測

[計測スクリプト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/scripts/benchmark_toolchain.py)で、[967 バイトの入力](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo)を
`llvos-opt -O2` でビットコードに変換し、1ホスト3ランクで `llvos-lli` を起動した。
LLVM 23.1.7、Lean 4.36.0、MPICH 5.0.3 を使用。各条件で初回を別に記録し、続く5回の中央値を示す。
全体はランチャーを含む経過時間。各工程は毎回3ランクの最大値を採ってから中央値を求めた。単位は ms。

| ARM64 環境 | キャッシュ | 全体 | MPI 初期化 | 特殊化 | JIT | 計算 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| macOS、共有 LLVM | 無効 | 91.27 | 10.176 | 0.184 | 7.924 | 0.193 |
| macOS、共有 LLVM | 再利用 | 85.98 | 9.889 | 0.170 | 1.388 | 0.195 |
| Linux ゲスト、静的 LLVM | 無効 | 23.72 | 6.269 | 0.116 | 5.864 | 0.260 |
| Linux ゲスト、静的 LLVM | 再利用 | 18.11 | 6.023 | 0.109 | 0.751 | 0.275 |

空キャッシュへの初回は macOS が全体 97.05 ms、JIT 9.631 ms、Linux が全体 23.42 ms、JIT 5.785 ms。
各環境内で再利用の効果を比較する。OS、仮想化、リンク方式が異なるため、環境間の差から優劣は判断できない。
全ランクで初回の生成と後続の再利用を確認した。引数束縛、検索、生成、保存、読み込みの時間は
[計測の JSON](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md#toolchain-measurements) に残す。この小さな計算の処理時間をリリース条件にはしない。

表はライセンス同梱と引数診断の修正を含む最終ビルドで測定した。
修正前に同じ Mac で行った5回の中央値は、無効時が全体 57.24 ms、JIT 4.680 ms、
再利用時が全体 52.93 ms、JIT 0.781 ms だった。測定時の負荷は固定していないため、
2回の測定の差をソース変更の影響とは断定できない。

PR #69 では macOS ARM64 で通常の 2,072 バイトのビットコードを標準入力から渡した。
ウォームアップ後15回の中央値で `llvos-opt -O2` は v0.1.3 の 27.48 ms から 27.45 ms、`-O3` は 15.28 ms から 38.98 ms になった。
後者には引数の事前検査と入力判定が加わる。これは小さな入力でのコマンド全体の測定で、ORC キャッシュの効果とは分けて追跡する。

## 8　GPU とクロスターゲット

### v0.1.x で確認できる範囲

[オフラインの生成と検査](device-codegen.md)では、配置、所有権、特殊化、ホストの ORC と MPI を維持する。
`llvos-lli` の実行先は CPU に限定する。`--llvos-backend=nvptx` と `--llvos-backend=tile` は
デバイスを探索せず全ランクで拒否する。

| 操作 | 出力と検査 |
| --- | --- |
| `--emit-object` | ランク別の `llvos_entry` オブジェクトと引数契約。macOS ARM64 の Mach-O、Linux ARM64 と x86-64 の ELF に対応。ARM64 は両 OS、x86-64 は Linux ARM64 上の QEMU で `spawn` と `wait` を実行 |
| `--emit-device-llvm`、`--emit-ptx` | `i64` 単項関数を使う定数書き込み、絶対位置 `%index`、別領域からの `element` 読み取り。NVPTX 向け LLVM IR を検証し、PTX と引数・権限・幅の記録を出力 |
| `--emit-tile` | 同じ権限と境界条件を使う Tile IR 13.2。通常の LLVM 関数は単一の直線ブロックに限定し、[独立した読み取り試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/tile_ir.py)で各要素の値とアクセスを確認 |
| `--emit-device-plan`、`--check-device-trace` | ランク別の貸し出し範囲、転送、完了待ちを生成し、合成記録と照合。世代違い、完了前の再利用、別配置の記録を拒否 |

[分割例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/device-split.llo)では2ランクで左右の書き込みを別々に待つ。
`N` を513から515へ変えると、6要素を読む Window のローカル分と転送分が3対3から4対2へ変わる。
[回帰試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/device_plan.py)は参照実行と CPU 上の MPI 実行で 768、1292 の出力を照合し、通信、窓、寿命を再生する。

[所有権の証明](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Ownership.lean)は、分割した借用の両立性、要素ごとの一意な書き込み、
空の分割、先頭位置と端数を含むアドレス対応を扱う。[完了の検査](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Contract.lean)は、
ランク・デバイス・コンテキスト・ストリーム・チケット・領域・世代・イベントが一致し、記録、完了、可視性、必要な MPI 操作の完了が
揃ったときに限り、貸し出した権利を一度だけ戻す。ドライバが正しい事実を報告することは前提に残る。

[オフラインのアセンブル試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/scripts/verify_device_codegen.py)では CPU ホスト上で
CUDA 13.4.92 の `ptxas`、`tileirdisasm`、`tileiras` を使用し、`sm_80` 向けの両形式を検査した。

### v0.2.0 のリリース必須条件

[LLO 2 と ABI の移行方針](llo-2.ja.md)に従い、分散ソース、保存形式、実行時 ABI、トレースを第2世代に切り替える。
移植後の CPU 参照実行と NVPTX 実行で、分割後の絶対添字と借用の完了条件を照合する。

[Issue #42](https://github.com/MGYamada/llvos-project/issues/42) で未完了の条件を管理する。
A100 1台で整数計算、空でない端数ブロック、分割と完了を確認する。A100 2台で境界が移動する Window、
空の分割、転送経路と容量不足時の協調停止を確認する。NVPTX で実際に実行した記録、構成、比較結果と再生結果を添付する。
CPU への切り替え、シミュレーション、オフラインの生成、試験のスキップでは条件を満たさない。
[分散 GPU メモリの設計](distributed-gpu-memory.md)と [#43](https://github.com/MGYamada/llvos-project/issues/43) の
行列積と複数 GPU での部分和の統合は別途検証する。

## 9　C/C++ API・パスプラグイン・IDE

[SDK のガイドと最小例](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/sdk.md)に従い、インストール先を移動した後も使える形で提供する。

- **検査 API v1**　CMake の `LLVOS::Check` から C と C++17 でファイルやメモリ上の入力を検査できる。
  明示した `llvos` 実行ファイルの診断 JSON を返す。C はハンドルを解放し、C++ は所有オブジェクトの寿命内で参照する。
- **エディタ**　`llvos-lsp` は標準入出力で未保存の文書も検査する。CLI と同じ診断コード、位置、修正候補を返し、列を UTF-16 単位に変換する。
- **LLVM 23.1.7 用プラグイン**　`llvos-jit-o2` は分散イメージを再検査して JIT 方針を更新する。
  `llvos-kernels` は ABI 12 のランク別 IR でスライスを含む計算関数だけを変換し、`llvos_entry` の MPI 制御を保つ。

[インストール試験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/sdk_clients.py)は SDK だけを使って C/C++ のクライアントをビルドする。
CLI・API・エディタの診断を比較し、プラグインの適用段階と版の不一致、変換後の LLVM 検証と実行記録の再生を検査する。

## 直近の実装単位

下表は冒頭の[統合例](#目標とする使い方)までの実装とレビューの単位を示す。
共通1〜3は PR #85、計算3・4と領域1は ABI 9、計算1・2と領域2・統合は PR #86 で対応した。

| 実装順 | 変更の範囲 | レビューで確認すること |
| --- | --- | --- |
| 共通1 | 別引数と標準入力の別名に関する回帰試験と修正 | `-O2` が黙って失われず、通常 LLVM の引数・診断も変わらない |
| 共通2 | 分散イメージの読み取りと拒否の統一 | 検査・最適化・実行で同じ判定になり、失敗時に計算へ進まない |
| 共通3 | 診断の改善、再現可能な IR、Clang 生成例の固定 | 原因の命令と呼び出し位置を追え、現在の拒否理由を試験で再現できる |
| 計算1 | `-O2` で生成された `@twice` の取り込み | 戻り値の範囲条件が成立する例だけを受理し、手書き版と照合できる |
| 計算2 | `-O0` で生成された `@twice` の取り込み | 局所変数の変換条件と拒否例を検査し、両 OS で実行結果を照合できる |
| 計算3 | 通常の `float`・`double` 関数と `llvm.sqrt` の取り込み | 両精度で特殊値と丸めを検査する。直接の `sin`・`exp` や近似指定には理由を示す |
| 計算4 | 補助関数、比較、選択、分岐、有界ループ | `spawn` と `launch` の双方でビット一致を保ち、コピーした NaN のビットを変えない |
| 領域1 | #82 の読み取り窓と実範囲の再生 | 固定長の展開版とループ版で全256件が一致し、範囲外では全ランクが停止する |
| 領域2 | `N` の宣言、保存、起動時の束縛と再検査 | 同じビットコードと実行ファイルでサイズを切り替え、異なる `N` の記録を取り違えない |
| 統合 | 平方根を計算して256要素ごとに集約する | 1・3ランク、3種類の `N` で参照実行、既定・O2 の ORC、リンク済み実行の出力順とビット列を[期待値](#統合例の期待値)と照合し、実行記録を再生できる |

各変更は[既存の CI](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md)に回帰試験を加え、動作変更と同じ PR で利用ガイドを更新する。
起動・配布・通信に触れる変更は[複数ホストでの実行と再生](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md)も確認する。
Lean で確認した性質、LLVM や MPI に置く前提、実行試験で比較した範囲は区別して記録する。

## ABI 11 のローカル検証記録

2026-12-29 に `5abda6e` からの開発版を検証した。LLVM 23.1.7、Lean 4.36.0、MPICH 5.0.3 を使用した。
Linux の2台は同じ Mac 上の独立した ARM64 仮想マシンである。

| 範囲 | 確認内容 |
| --- | --- |
| [単一ホスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md#native) | macOS ARM64 と Linux ARM64 で各31スイートが成功。スキップなし。SDK とランタイムの移設、ライセンスの同梱を含む |
| [複数ホスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md#distributed-input-delivery) | スイート7の101件を実行し、保存後の再検査にも成功。2ホストの通常実行68件、1ホスト16件、協調拒否10件、障害注入5件、記録なしの比較2件。別途、不整合を加えた記録10件を拒否 |
| [Lean](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean) | 368件の公理依存を監査。検出した公理は `propext`、`Quot.sound`、`Classical.choice` |
| [オフライン生成](device-codegen.md) | 4例の PTX と Tile IR をアセンブル。別の検査で整数幅 `i1`〜`i64` の演算を CPU で評価し、32,896個の値を Clang `-O2` の結果と照合 |

公開前には[同じコミットからのリリース検査](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md)を行う。GPU の実行結果はこの記録に含めない。

## ABI 12 のローカル検証記録

2026-12-29 に同じ `5abda6e` からの開発版で、共通レジスタ、浮動小数点の加算窓、
スライスカーネルを検証した。LLVM 23.1.7、Lean 4.36.0、MPICH 5.0.3 を使用した。

| 範囲 | 確認内容 |
| --- | --- |
| [単一ホスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md#native) | macOS ARM64 の共有リンクと Linux ARM64 の静的リンクで各32スイートが成功。スキップなし。起動・JIT など9項目の時間を両 OS で記録した |
| [計算結果](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/slices.py) | 行列積の全4要素、テンソル縮約と勾配の各4要素を照合。追加試験では両 OS で Richardson 反復法の収束と上限到達、NaN のコピーと変換、負のゼロ、停止しないカーネルの協調拒否を確認した |
| [加算順序](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/floating.py) | 桁落ちを起こす入力と異なる配置で丸めを検査。別途、論理 PID 数を1・2・3・6・7・9・17、ランク数を1・3・4に変えた `f32`・`f64` 計42回の実行で、重なる窓の全462要素が独立した計算とビット単位で一致した |
| [複数ホスト](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md#distributed-input-delivery) | 同じ Mac 上の Linux ARM64 仮想マシン2台でスイート8の104件を実行し、保存後の再検査も成功。2ホストの通常実行71件、1ホスト16件、協調拒否10件、障害注入5件、記録なしの比較2件。別途、不整合を加えた記録10件を拒否した |
| [Lean](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean) | 370件の公理依存を監査。検出した公理は `propext`、`Quot.sound`、`Classical.choice` |

実行先は CPU のみ。公開時にはリリース対象のコミットで検査をやり直す。
