# LLVOS v0.2.0 における LLO 2 と ABI の移行方針

> 旧仕様の設計資料です。[当時のソース](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096)と
> [現行の LLO 1 仕様](llo1-llvm.md)を参照してください。

**v0.2.0 で LLO 2 を採用し、LLO 1 との互換性を終了する。** 分散ソース、保存イメージ、実行時 ABI、トレースを同時に切り替える。
旧版の判別と変換を LLO 2 の実行経路から外す。過去の実験の再現には、その実験に使った版の処理系を使う。

この文書は v0.2.0 の実装と受け入れの基準を定める。v0.1.x は引き続き CPU 専用で、[LLO 1](llo.md) を使う。
以下の LLO 2 の例は v0.1.x の処理系では実行できない。v0.2.0 でも CUDA を必要としない CPU ビルドと参照実行を維持する。

## 互換性を終了する理由

[v0.1.4](https://github.com/MGYamada/llvos-project/tree/e8ddb4232b546b31430e1197625f42d1e228263e) では、次の関数に未使用の引数を一つ加えるだけで検査結果が変わる。

```llvm
define llo @boot(i64 %seed) {
  %t = spawn @identity(i64 %seed) on all
  wait %t
  ret void
}
```

| `@boot` の引数 | v0.1.4 の `--check --json` | 原因 |
| --- | --- | --- |
| `i64 %seed` | 2行目で拒否 | ABI 10 の単一引数に対する制限 |
| `i64 %seed, i1 %unused` | 受理 | ABI 11 の通常のスカラー引数として扱う |

[引数の分類](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Boot.lean)、[構文検査](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Parse.lean)、[保存形式](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Template.lean)で同じ例外を扱っている。
LLO 2 では両方で `%seed` を共通値として渡せる。スカラーだけに使う `i64` では 0 も有効で、領域の長さに使う引数だけに正の下限を課す。

v0.1.4 の [examples](../examples) 直下の46件を `--check` と `--inspect --json` に通すと、直列27件と制御グラフ13件が ABI 9、単一引数4件が ABI 10、その他の引数付き2件が ABI 11 だった。LLO 2 ではこの4通りを一つの形式で保存する。

## 1. ソースの識別

分散モジュールはコメントと空行を除いた先頭行に `llo 2` を一度だけ書く。エントリは `define llo @boot(...)` を一つとする。
版宣言のない旧分散ソース、重複した宣言、未知の版は、最初の該当行で診断する。自動で旧パーサーを試さない。
通常の LLVM IR と LLVM ライブラリには版宣言を要求しない。`.llo` という拡張子だけで分散モジュールとは判定しない。

この方針で変更しない命令は [LLO 1](llo.md) と [制御グラフの仕様](control.md)の意味規則を引き継ぐ。
特に、論理 PID の配置、`split` と `merge` による所有権の移動、ウィンドウを閉じる義務、分岐とループでの通信順序の検査を維持する。
旧ソースの受理や旧ファイルの再生を保証するものではない。

次の LLO 2 プログラムは、8要素に絶対添字と係数の積を書き込む。起動時に `--llvos-arg=h=0.125` を渡すと、5個の論理 PID がそれぞれ最大値 0.875 を出力する。

```text
llo 2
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

純粋関数、カーネル、`@boot` は一つの型付き SSA 検査器を使う。分散実行で許す演算は [現行の LLVM 取り込み範囲](control.md#llvm-workers)を基点とする。
所有権、通信、停止時の合意は LLVOS が検査する。通常の LLVM モジュール全体にこの制限を課さない。

| 規則 | LLO 2 |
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
カーネルは検査済みの純粋な LLVM 関数を呼べる。どちらもチケットを返し、対応する `wait` まで借用が続く。

- `launch @kernel(%a, %b, %h)` の実引数は宣言順に渡す。型、借用モード、形状は仮引数に一度だけ書く。
- スカラー引数はリテラルまたは全ランクで同じ値の SSA レジスタ。複数の係数を許す。ループでは起動ごとに値を確定し、チケットに対応する実行が終わるまで保持する。
- スライス仮引数は `read`、`write`、`inout`、`add` のいずれか。少なくとも一つの出力が必要で、全出力の長さは等しい。
- `write` は現在位置に1回書く。`inout` は同じ位置の旧値も読める排他的な借用。`add` は既存の加算確定順を使う。各正常終了経路で各出力をちょうど1回定義する。
- 重なる `read` と `write` を同じ起動に渡すことは禁止する。検査器は競合する引数番号と区間を示す。`inout` から隣の旧値を読むことも禁止する。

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

旧 `neighbors` は左右2回の読み取りと、同じ精度での1回の加算に展開する。左右で借用を共有する。
近傍の読み取りを含むだけで全入力を複製する実装は採用しない。
2次元の形状は正の整数定数とし、起動時に長さを照合する。出力座標は `%dst.row` と `%dst.col`。
範囲違反やゼロ除算では全ランクが失敗に合意してから終了し、失敗した起動の出力を公開しない。

## 4. 集約

`reduce.<演算> TYPE %source` の入力は全 PID を覆うフィールドか開いた読み取り窓。
結果は前者では PID 0、後者では窓の借り手が所有するフィールドとする。
`on all` では `%field, %scalar = ... on all` と書き、複製したフィールドと共通スカラーに異なる名前を付ける。
`release %field` の後も `%scalar` は使える。加算書き込みの `window.add` は別の操作として残す。

| 演算と型 | LLO 2 | 結合規則 |
| --- | --- | --- |
| 整数和 | `reduce.add i64` | 2⁶⁴ を法とする加算 |
| 浮動小数点数の和 | `reduce.fadd float`・`reduce.fadd double` | 元の精度で論理順の木に従って加算 |
| 整数の最大値 | `reduce.umax i64` | 符号なし最大値 |
| 浮動小数点数の最大値 | `reduce.maximum float`・`reduce.maximum double` | NaN を伝播して正規化し、±0 の組では +0 を選ぶ |

上の命令は LLVOS の分散演算である。浮動小数点の結合順はフィールドなら論理 PID 順、窓なら要素順とする。
1要素では演算せずビット列を保存し、空ランクから値を補わない。演算種別、型、入力、結果を再生時に照合する。

## 5. ABI の切り替え

**世代を 2、各形式の初版を 1 とする。** 版を比較するときは必ず世代も含める。製品のパッチ番号と、保存形式や実行時関数の変更を独立して管理する。

| 境界 | 初版の識別方法 | 旧形式を見つけた場合 |
| --- | --- | --- |
| 分散ソース | `llo 2` | 旧構文を診断し、移行方法を表示 |
| 分散ビットコード | コンテナ世代 2、保存形式 1 | 旧コンテナと未知の形式を拒否し、ソースからの再構築を案内 |
| 実行時アダプタ | 世代と版を上位・下位16ビットに格納した `0x00020001`。ランク IR の入口は `llvos_entry_v2_1` | 旧ランク IR、旧オブジェクト、旧ランタイムとの結合を拒否 |
| トレース | 各種別のヘッダーに世代 2、トレース版 1 を明記 | 旧記録や世代の混在を拒否。記録時の処理系で再生 |
| JIT キャッシュ | 世代、実行時 ABI、生成器、対象、ランク、実行条件をキーに含める | 旧エントリは再利用せず、新規に生成 |

分散ビットコードの `@__llvos_program` は次のバイト列を格納する。各ヘッダー項目は ASCII で、`bytes` は末尾の JSON の UTF-8 バイト数を表す。
最適化指定 `policy` はプログラム本体から分離する。ソースの表示名と行番号は補助情報とし、プログラムの同一性判定には使わない。

```text
LLVOS|2|1|<policy>|<bytes>|<image>
```

保存する `image` は型付き引数列、領域長の式、論理配置、検査可能な SSA、カーネルのアクセス宣言、`@boot` の制御グラフを持つ。
引数なしは空の列、直列処理は1ブロックで表現する。単一 `i64` 専用の版、`P`・`C`・`T` の保存形式の分岐、旧ワーカーの数値短縮表現を廃止する。
単一ブロックを直列命令列に変換する最適化は検査後の内部処理に限定する。起動値、物理配置、実際の転送経路は実行記録に保存する。

読み込み時はヘッダーと長さを検査し、復号後に正規形式で再符号化したバイト列が元の入力と一致することを確かめる。SSA、借用、通信順序も再検査する。
起動引数を束縛した後は長さ、形状、メモリ予算も検査する。起動の合意では全ランクが実行時 ABI と実行対象を照合する。
不一致を検出したランクも合意処理には参加し、どのランクも計算を開始しない。旧実行ファイルを同じ MPI ジョブに混在させる運用は対象外とする。

CPU と GPU は同じ論理プログラムを受け取る。カーネルの実行時引数はスライス記述子列、型付きの共通値列、出力範囲とし、単一の係数を渡す専用スロットを廃止する。
保存形式に物理ポインタ、デバイス番号、ホスト上のスロット幅を埋め込まない。実際の割り当てと転送のバイト数は各バックエンドが検査する。

検査用 C API と診断 JSON は独立に版管理する。LLO 2 の導入だけを理由に既存の関数シグネチャを変更しない。パスプラグインは新しいコンテナとランク ABI を検査する。

## 6. 移行と合格条件

1. **比較基準を保存する。** 旧版のリビジョン、実行コマンド、引数、配置、出力と再生結果を記録する。旧ソースの検査に失敗する例も残す。
2. **言語と保存形式を一緒に切り替える。** [入力分類](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Input.lean)、[テンプレート](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Template.lean)、[ビットコード](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Bitcode.cpp)を更新する。引数0個、単一 `i64`、複数型、直列、分岐、ループで保存と再検査を往復させる。
3. **起動と再生を切り替える。** [MPI 起動](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Launch.cpp)、[ランク IR](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Specialize.lean)、[プラグイン](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/PassPlugin.cpp)、[キャッシュ](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/ObjectCache.cpp)、[トレース](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/RankTrace.lean)を更新する。旧版、未知版、版の混在、改変した引数・演算を拒否するテストを置く。
4. **例とテストを移植する。** v0.1.4 の46件のうち28件に旧要素起動が計50か所ある。移植後は各 PID の出力順とビット列、借用範囲、通信量を比較する。コンパイラが割り当てた旧サイト番号は比較対象から外す。新しい実行ごとにトレースを採り直し、同じ版の検査器で再生する。
5. **旧経路を削除する。** 旧イメージの復元、ABI 10 の特例、旧スカラー構文、旧起動の分岐、過去のトレース候補の探索を削除する。旧版を実行する互換モードは提供しない。

## 7. A100 実機試験との対応

v0.2.0 の公開には [#42](https://github.com/MGYamada/llvos-project/issues/42) の [A100 実機試験](distributed-gpu-memory.md#release-boundary)も必要である。
同じ LLO 2 プログラムを参照実行、CPU ネイティブ実行、NVPTX 必須の実機実行で比較する。
GPU でサポートするカーネルの範囲を明記し、必須経路を使えない場合は全ランクが協調して停止する。

移植の基準に [device-split.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/device-split.llo) を使う。右側のスライスは要素255から始まり、
先頭3要素の値は 255、256、257 になる。カーネルに渡す `%dst.base` はスライスの起点であり、ランクの分割境界を動かしても変わらない。
各スレッドの `%index` はスライス先頭からの距離であり、ランクやブロックの先頭で 0 に戻さない。

| 2ランクでの領域長 | 要素254から6要素を読む窓の分割 | 右側の先頭3要素の和 | 境界をまたぐ6要素の和 |
| --- | --- | --- | --- |
| 513 | 3 + 3 | 768 | 1292 |
| 515 | 4 + 2 | 768 | 1292 |

1台では端数ブロック、互いに素な書き込み、対応する `wait`、古いイベントと早すぎる再利用の拒否を確認する。
2台では各 GPU に1ランクを割り当て、上記の境界移動、空の分割、転送経路、容量や経路が不足した場合の協調停止を確認する。
借用を返すには、対象の領域世代とチケットに対応するイベントの完了、データの可視性、必要な MPI 操作の完了がすべて必要である。

リビジョン、コマンド、機器構成、ドライバ・LLVM・PTX の版、選択した経路、転送記録、出力比較と再生結果を #42 に添付する。
CPU 検証やオフラインのコード生成だけでは公開条件を満たさない。
