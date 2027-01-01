# LLO 1 の言語仕様と ABI 管理

正式な LLO 1 は世代 1 から始まる。v0.1.x で使っていた版宣言のない分散ソースと、その保存物の互換性はここで終了する。
当時の実行を再現するときは当時のタグの処理系を使う。現行の CPU 実行と記録にはソースを更新し、ビットコード、実行ファイル、トレースを作り直す。

## 1. ソースの識別

分散ソースは空行とコメントを除いた先頭行に `llo 1` を一度だけ書く。
宣言の欠落、重複、未知の世代はエラーになる。通常の LLVM モジュールや別の LLVM ライブラリには付けない。
引数は宣言順の型付きリストで、引数なし、単一、複数に同じ規則を適用する。
`@boot(i64 %seed)` の `%seed` を `spawn @identity(i64 %seed) on all` に渡す場合は 0 を許す。
分散領域の長さとして使う値は 1 以上 2⁶⁰ 未満で、分割や読み取りに必要な下限も満たす必要がある。

次の例を `scale.llo` として保存し、`llvos --run-ref scale.llo 3 --llvos-arg=h=0.125` を実行すると、
5 個の論理 PID がそれぞれ 0.875（`f0x3fec000000000000`）を出力する。

```text
llo 1
system @cells = ring 5

define kernel @scale(write double %dst, double %h) {
  %absolute = add i64 %dst.base, %index
  %i = uitofp i64 %absolute to double
  %v = fmul double %i, %h
  store double %v to %dst
  ret void
}

define llo @boot(double %h) {
  %x = alloc double 8 across all
  %t = launch @scale(%x, %h)
  wait %t
  %w = borrow.window read %x on 2
  %maxima, %m = reduce.maximum double %w on all
  close %w
  print double %maxima
  release %maxima
  release %x
  ret void
}
```

## 2. スカラー式

純粋関数、カーネル、`@boot` のスカラー式には共通の型付き SSA 規則を適用する。分散実行で許す演算は [現行の LLVM 取り込み範囲](control.md#llvm-workers)を基点とする。
所有権、通信、停止時の合意は LLVOS が検査する。通常の LLVM モジュール全体にこの制限を課さない。

| 規則 | LLO 1 |
| --- | --- |
| 型 | 整数は `i1` から `i64`、浮動小数点は `float`・`double`。領域とフィールドの要素はまず `i64`・`float`・`double` |
| 比較 | `icmp`・`fcmp` の結果は必ず `i1`。0 と 1 を加算する場合は `zext i1 %p to i64` を書く |
| 平方根 | `call double @llvm.sqrt.f64(double %x)` または単精度の `@llvm.sqrt.f32`。組み込み関数名の接尾辞は維持 |
| シフト | 即値で、0 以上かつオペランドの幅未満 |
| 整数除算 | `udiv i64`・`urem i64` の除数は非ゼロ即値。カーネルでは公開前に検査できる動的除数も許す |

旧型名 `f32`・`f64`、`eq`・`ult` の単独命令、`sqrt` の短縮形を廃止する。
旧 `fcmp olt f64` の機械的な型名置換は危険である。旧ワーカーの結果は `i64`、旧カーネルと `@boot` の結果は `i1` だった。移行時は使用先の型を検査する。
スカラー計算の丸め、コピー時の NaN ペイロード、演算結果の NaN 正規化は [既存の数値規則](llo.md#floating-point-values)を引き継ぐ。

## 3. 起動と借用

`spawn` は論理 PID ごとに純粋関数を呼ぶ。`launch` は出力要素ごとにカーネルを実行する。
カーネルは同じモジュールの検査済みの純粋関数を呼べる。どちらもチケットを返し、対応する `wait` まで借用が続く。

- `launch @kernel(%a, %b, %h)` の実引数は宣言順に渡す。型、借用モード、形状は仮引数に一度だけ書く。
- スライスの後にスカラー引数を並べる。スカラー引数はリテラルまたは全ランクで同じ値の SSA レジスタ。複数の係数を許す。ループでは起動ごとに値を確定し、チケットに対応する実行が終わるまで保持する。
- スライス仮引数は `read`、`write`、`inout`、`add` のいずれか。少なくとも一つの出力が必要で、全出力の長さは等しい。
- `write` は現在位置に1回書く。`inout` は同じ位置の旧値も読める排他的な借用。`add` は既存の加算確定順を使う。各正常終了経路で各出力をちょうど1回定義する。
- 重なる `read` と `write` を同じ起動に渡すことは禁止する。`inout` から隣の旧値を読むことも禁止する。

旧形式の `launch @worker(...) write %x` は廃止する。例えば自分の位置を上書きする処理は次のように宣言する。
呼び出しは `%t = launch @update(%x, %a, %b)` で、`%x` に対する排他的な借用は1件になる。

```text
define kernel @update(inout double %x, double %a, double %b) {
  %old = load double %x, %index
  %scaled = fmul double %a, %old
  %new = fadd double %scaled, %b
  store double %new to %x
  ret void
}
```

### 位置と通信

`%index` は常に出力スライス内の相対位置。`%a.base` は元の領域における先頭位置、`%a.len` は要素数とする。
長さ8の領域の後半では `%index` は 0～3、`%a.base + %index` は 4～7 になる。
旧要素ワーカーの絶対添字は上の例のように明示する。

| カーネル本体の読み方 | 要求するアクセスと実行方法 |
| --- | --- |
| スライスを読まない | 出力の借用だけで実行し、入力の転送を発生させない |
| `load double %a, %index` | 対応する位置が入力範囲内か検査する。同じ所有者ならローカルで完結 |
| `load.offset double %a, -1` または `1` | 出力と同じ長さの `read` スライスを対象に、相対位置に即値を足す。端の外側は正のゼロ。遠隔境界だけを交換 |
| `load double %a, %j` | 任意の相対位置を読む。範囲検査を行い、必要に応じて読み取り用の複製を許す |
| `load double %a, [%r, %c]` | 仮引数に `shape [R, C]` が必要。行、列を別々に検査してから行優先の位置に変換 |

旧 `neighbors` に相当する式は左右の `load.offset` と、同じ精度の加算で書く。
近傍の読み取りを含むだけで全入力を複製する実装は採用しない。
2次元の形状は正の整数定数とし、起動時に長さを照合する。出力座標は `%dst.row` と `%dst.col`。
範囲違反やゼロ除算では全ランクが失敗に合意してから終了し、失敗した起動の出力を公開しない。

## 4. 集約

`reduce.<演算> TYPE %source` の入力は全 PID を覆うフィールドか開いた読み取り窓。
結果は前者では PID 0、後者では窓の借り手が所有するフィールドとする。
`on all` では `%field, %scalar = ... on all` と書き、複製したフィールドと共通スカラーに異なる名前を付ける。
`release %field` の後も `%scalar` は使える。加算書き込みの `window.add` は別の操作として残す。

| 演算と型 | LLO 1 | 結合規則 |
| --- | --- | --- |
| 整数和 | `reduce.add i64` | 2⁶⁴ を法とする加算 |
| 浮動小数点数の和 | `reduce.fadd float`・`reduce.fadd double` | 元の精度で論理順の木に従って加算 |
| 整数の最大値 | `reduce.umax i64` | 符号なし最大値 |
| 浮動小数点数の最大値 | `reduce.maximum float`・`reduce.maximum double` | NaN を伝播して正規化し、±0 の組では +0 を選ぶ |

上の命令は LLVOS の分散演算である。浮動小数点の結合順はフィールドなら論理 PID 順、窓なら要素順とする。
1要素では演算せずビット列を保存し、空ランクから値を補わない。演算種別、型、入力、結果を再生時に照合する。

## 5. 世代と ABI

[Lean の定義](../LLVOS/ABI.lean)を正本とする。言語仕様の後方互換性を失う場合だけ世代を上げる。
世代内の版は次の 3 種類に固定する。製品版、診断 JSON、検査用 C API の版は別に管理する。

| 版 | 初版の識別 | 一致条件と担当範囲 |
| --- | --- | --- |
| Runtime | `0x00010001`、`llvos_entry_v1_1` | 世代と Runtime 版。ランク IR、コールバック、オブジェクトの呼び出し規約 |
| Image | `LLVOS\|IMAGE\|1\|1\|…` | 世代と現行の Image 版。分散ビットコードの保存形式と検査 |
| Trace | `G1 T1 R1 I1` | 世代と Trace 版。全トレースに共通の論理プログラムの識別、イベント形式と再生規則 |

- **演算の追加**　既存の ID と意味を保持し、未対応の処理系が実行前に拒否できる追加では改版しない。
  演算や型には未使用の ID を割り当てる。引数の個数やデバイスに専用の版を作らない。
  既存のデータの意味や配置、呼び出し規約、再生規則が非互換に変わる場合は影響する版だけを上げる。
- **実行**　[CMake](../CMakeLists.txt) が [生成器](../scripts/EmitABI.lean) を使って `generated/LLVOSABI.h` を作る。
  呼び出し側は実行入口に対応可否を返す関数を渡す。ランクオブジェクトは計算前に Runtime 版と必要な演算・型を提示する。
  MPI では JIT キャッシュを使う場合も各ランクが検査し、全ランクの合意後に計算を始める。
- **保存**　[分散ビットコード](toolchain.md#bitcode-format)のヘッダーは
  `LLVOS|IMAGE|1|1|<policy>|<bytes>|<payload>`。版と長さが一致した後、Lean が内容と正規化した符号化を再検査する。
  将来 Image を 2 に上げると、世代 1 のままでも Image 1 のファイルは拒否する。`llvos-as` で再生成する。
- **再生**　[各ランクの記録](../LLVOS/RankTrace.lean)で `R` と `I` は記録時の来歴を示す。
  記録の世代と Trace 版が一致すれば、現行のソースか再生成したビットコードで照合できる。
  関数を解決した論理プログラム、使われなかったものを含む全引数の型・値、実行 ID、配置、通信相手、値、順序を検査する。
  引数の指定順や `05` と `5` の違いは同じ値になる。上の例で `h=0.25` に変えると照合は失敗する。
  v0.1.x の 1 ランク記録の先頭にある `1 1` は新形式の識別子として受理しない。

## 6. CPU 移行の検証

[ABI](../tests/abi.py)、[言語](../tests/language.py)、[スライス](../tests/slices.py)、
[ステンシル](../tests/stencil.py)、[MPI と再生](../tests/native.py)で検査する。
参照実行、リンク済み実行ファイル、分散ビットコードからの実行を照合する。
[PTX と Tile IR](device-codegen.md) の生成と検査はオフラインで行う。
GPU ランタイムと A100 実機試験は [#42](https://github.com/MGYamada/llvos-project/issues/42) で別途扱う。
