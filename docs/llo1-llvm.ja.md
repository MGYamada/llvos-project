# LLVM 上での LLO 1 の実行

このブランチでは、先頭に `llo 1` を書いた分散ソースを新しい処理系で検査する。
[最初の例](../examples/llo1-step.llo) は論理プロセスを 2 個使い、
カーネルが `[1, 2, 3, 4]` を作る。分散入口が末尾の値を返すので、
コマンドの出力は 1 ランクでも 3 ランクでも `4` が 1 行になる。

## 実行手順

リポジトリのルートで、[ビルド手順](../README.md)に従って LLVM 23.1.7 と
MPI 5.0 を使うネイティブビルドを用意する。
`mpiexec` は CMake に指定した MPI のものを使う。

```sh
cmake --build build/native --parallel 4
build/native/bin/llvos --check examples/llo1-step.llo
build/native/bin/llvos --run-ref examples/llo1-step.llo 3
build/native/bin/llvos --emit-llo-ir examples/llo1-step.llo
build/native/bin/llvos --emit-llvm examples/llo1-step.llo 3 2
build/native/bin/llvos --emit-image examples/llo1-step.llo -o build/step.image
build/native/bin/llvos --check-image build/step.image
mpiexec -n 1 build/native/bin/llvos-image build/step.image -O0
LLVOS_PLACEMENT=2,0 mpiexec -n 3 build/native/bin/llvos-image build/step.image -O2
ctest --test-dir build/native -R '^llo1$' --output-on-failure
```

`LLVOS_PLACEMENT=2,0` は PID 0 をランク 2、PID 1 をランク 0 に置く。
ランク 1 は配列を保持しなくても、起動、待機、読み取りの通信に参加する。
配置を省略すると PID を実ランク数で割った余りのランクを使う。

## 入力と検査

- 分散ソースは `.llo` に限定する。複数の `define llo` があれば
  `--entry=run` のように入口を選択する。標準入力には `-` を使える。
- `--link-llvm=path.ll` または `--link-llvm=path.bc` を指定すると、LLVM で
  検証した単純な `i64 (i64)` 計算関数を取り込む。この段階では関数内から
  別の関数は呼べない。分散操作を含む LLVM モジュールは取り込めない。
- `--emit-llo-ir` は変換途中の標準 LLVM IR を検査用に出力する。
  `--emit-llvm FILE.llo SIZE RANK` では、JIT に渡す直前のランク別 IR を確認できる。
  分散操作を表す関数名や属性は内部用で、実行用の配布形式は Image とする。
- Image は選択した入口と定義を保存し、実行時に Lean で再検査する。
  生成した計算とランタイム呼び出しを LLVM で検証し、既定で
  `-O2` の最適化を行う。全ランクで Image、引数、配置と JIT の準備結果を
  照合してから入口を呼ぶ。結果はランク 0 だけが出力する。
- `system 2`、`system %size`、`system %P` を指定できる。
  `%P` は入口の `i64` 引数で、`--llvos-arg=P=8` を参照実行または
  `llvos-image` に渡す。論理プロセス数の範囲は 1 から 2³¹−1。

## この段階の対応範囲

入口とカーネルは直線的な処理に限る。各命令は 1 行で、関数の開始と
終端の波括弧は例と同じ位置に置く。入口は `alloc i64`、`init`、
`launch`、`wait`、`load`、`release`、`ret i64`、`ret void` を使える。
カーネルは一つの `&mut [i64]` を受け取り、`%index`、スライスの `.len`、
自位置の旧値を使える。演算は `add`、`sub`、`mul`、`and`、`or`、`xor`
と単純な計算関数への呼び出しに対応する。計算結果を一時領域に保持し、
対応する `wait` で公開する。現在の CPU 実装は計算を同期的に進める。

外部配列、分割・結合、分岐、ループ、集約、他の数値型、実行上限、
JIT キャッシュ、埋め込み版と Trace は新しい経路にはまだ実装していない。
従来のコマンド経路は切り替えまで残っている。旧形式からの移行は保証しない。
