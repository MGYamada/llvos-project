# LLVOS の設計を MPI 5.0 の全手続きと照合する

> 旧仕様の設計資料です。[当時のソース](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096)と
> [現行の LLO 1 仕様](llo1-llvm.md)を参照してください。

**結論**　`Fin N → LLVM.Module` を初期配置の出力型として残す。特殊化の前に、どの通信をどの相手とどの順で行い、どの資源をいつ返すかを表す共通の中間表現を置く。所有権の対象にはバッファのほか、照合済みのメッセージ、操作の完了を確認する責任、通信に参加する権利と義務、JITコードへの参照を含める。

対象は `.llo → a.out → mpirun -np N ./a.out` という設計案と [最初の実験](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/concept/RankJIT.cpp)。利用者は従来どおり N だけで起動できる。以下は設計レビューであり、実装済み機能や形式証明の一覧ではない。

## 何を数えたか

[全件の対応表](mpi-5.0-procedures.csv) は [MPI Forum が公表する正式版](https://www.mpi-forum.org/docs/) の [MPI 5.0 付録A](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=913) を基準とする。各行に一つの名前、設計上の確認事項、追加条件、言語別の付録掲載位置、公式PDFへのリンクを収めた。付録欄のページは印刷ノンブル、リンクのページは表紙を含むPDF通し番号。空欄はその付録に同名の記載を抽出できなかったことを表す。

| 照合した集合 | 件数 | 数え方 |
|---|---:|---|
| [A.3 C](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=948) | 700 | 定義済みの関数・特別値を含む |
| [A.4 Fortran 2008](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=985) | 440 | 大文字小文字を統一し、同名の多重定義をまとめた |
| [A.5 従来のFortran](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=1074) | 451 | 同上。言語間で重複するため上の2行とは加算しない |
| 三つの和集合 | **710** | 非推奨節を含む。大カウント側の接尾辞 `_c` は別名として保持 |
| 内訳 | 690 + 6 + 14 | 本文のC手続き名、Fortran固有の掲載名、定義済みの関数・特別値 |

本文のC宣言も別に抽出して突合した。A.3の700名から定義済みの14名を分けた686名に、本文とFortran付録に出る [MPI_Aint_add / diff](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=199) と [MPI_Wtime / Wtick](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=519) を足すと690名になる。Fortran側の追加6名は4つの `_CPTR`、`MPI_F_SYNC_REG`、`MPI_SIZEOF`。したがって710は異なる命令の数ではない。機能をまとめるときは接尾辞 `_c` の160名を対応する基底名に寄せた。各言語での呼出し規約の差は残す。

[操作段階の要約 A.2](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=940) と [関数索引](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node632.htm) も照合した。索引には型や [削除済みの10手続き](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=829) も現れ、一部の変換名は載らない。[PMPIの別名](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=765) は元の操作にまとめ、コールバックの型は別途下記で扱う。ベンダー拡張、提案中の機能、定数の網羅、個々のMPI実装の適合性試験は対象外。CSVの規則は共通の処理を持つ手続き群ごとに記した設計チェック項目であり、全引数の仕様を転記したものではない。

## 最初に直すべき前提

### 1. rankに所属先を付ける

`Fin n` が保証するのは添字の範囲。同じ人数、同じ順序のグループでも、`MPI_Comm_dup` が作る新しい通信子には独立した通信文脈がある。元の通信子への送信は複製先の受信に届かない。[通信子の比較と複製](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=370)

- LLVOSの論理PID、MPIプロセスの識別子、グループ内の順位、実行時の通信文脈を別々に表現する。PIDは一つのrankに複数置ける。
- `Rank g` は所属する順序付きグループ g を持つ。別グループへの変換には [明示的な対応表](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=361) を使い、非参加を返せるようにする。同じ人数の二つのグループが型定義の展開で同一にならないよう、識別子を保持する。
- 照合には通信文脈、相手、タグ、順序を使う。[グループ間通信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=403) ではローカル群と相手群の人数が異なり得る。ANY_SOURCE、PROC_NULL、ROOT、UNDEFINED は有効なrankと混在させない。
- あるrank上の複数の論理プロセスが同じ相手とタグを使うと、MPIだけでは届け先PIDを復元できない。LLVOS内のチャネルIDと世代を通信ヘッダに含める案と、通信子を分ける案を比較する。ランタイムの制御通信にも独立の文脈を予約する。

### 2. トポロジーは順序付きの入出力ポートを持つ

Nだけの起動では近傍未指定の初期グループを作る。必要なときに同じプロセス集合の上へ複数の論理グラフを重ねる。MPIのトポロジー付き通信子を生成した場合は、各グラフが利用する通信子とその順位写像を保持する。

| 反例 | 保持する情報 |
|---|---|
| 長さ2の周期格子で左右とも同じ相手になる | 左右2スロットを保持。相手を集合にするとバッファ配置が壊れる |
| 非周期格子の端に隣がいない | PROC_NULL の空スロットを保持。後続の添字を詰めない |
| 有向グラフで入次数1、出次数3 | 送信用3枠と受信用1枠を別管理。単一の近傍関数だけでは列挙順が決まらない |
| `MPI_Cart_create` で順位を変更、または一部を除外 | 新順位と元の順位の写像、COMM_NULL。構築結果が決まるまで折り畳まない |

根拠は [Cartesian構築](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=434)、[多重辺・自己辺](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=437)、[分散グラフ](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=439)、[近傍集合通信の順序](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=458)。複数辺の端点・出現順を残す。トポロジーは経路を計算する情報であり、メモリ権限の発行元は各領域の所有者とする。

**前案の訂正**　`∀ j, ∃! i, next i = some j` は一方向の送り手の一意性を示す。別の方向、別の窓、対象自身によるアクセスはこの式に現れない。N=2で左右の写像がともに置換でも、両方向が同じ対象領域に同時に書けば排他性を証明できない。全経路からの同時アクセスを実バイト範囲に写して検査する。

### 3. ハンドル、操作、借用を独立に管理する

同じ通信に対しても、次の三つの問いの答えは異なる。

| 呼出し | ハンドル | バッファと操作 |
|---|---|---|
| [MPI_Request_free](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=133) を許される進行中の点対点要求に適用 | NULLになる | 通信が継続し得る。再利用の根拠を別に確保する |
| [MPI_Request_get_status](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=142) が完了を報告 | 残る | 完了を観測できる。要求の回収・非活動化は別途必要 |
| [永続要求](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=156) の一回分が完了しWaitで回収 | 非活動で再利用可能 | 一回分のデータ利用と、再起動に必要なアドレス・設定の寿命を分離 |
| [MPI_Cancel](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=153) が戻る | 完了処理が必要 | 取消成功と通常の配達が競合する。完了後に成否を調べる |
| [MPI_Type_free](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=207) が戻る | 利用者の型ハンドルは失効 | 発行済み通信はその型を使い続けられる |

LLVOSの安全な経路では、借用中の操作を利用者が手放してもランタイムが完了を観測できる形で引き受ける。例えば直接Request_freeに変換せず、内部キューで要求を回収する。**すべての種類の活動中要求を解放してよいわけではない。** ハンドルの再利用に備え内部IDには世代を付ける。

[分割通信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=168) では `Start` ごとに区画状態を初期化し、送信側の `Pready` で通知済み区画を凍結する。受信側の [Parrived](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=170) が真ならその区画を先に読める。単一の active ビットでは足りない。分割数の異なる送受信を扱う際は区画番号の一致を仮定しない。

### 4. メモリ検査に通信プロトコルの検査を追加する

次の2列は別々に見るとメモリの借用規則を満たす。Cは同じ通信子、各バッファは適切に確保済みとする。

| 順番 | rank 0 | rank 1 |
|---|---|---|
| 1 | Bcast(C, root=0) | Barrier(C) |
| 2 | Barrier(C) | Bcast(C, root=0) |

[集合通信の順序](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=346) に違反する。ランクごとの最適化で参加者のいないように見える呼出しを消す場合も同じ問題が起きる。空の送信量や近傍数ゼロから不参加を導いてはいけない。

- 通常の集合通信と [非同期集合通信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=302) は同じ通信子上での開始順、操作種別、root、対応する型シグネチャを照合する。待機順の一致は一律に課さない。
- [永続集合通信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=323) は初期化順を対応させる。生成済みの異なる要求を開始する順番はrank間で異なってよい。対応する起動と完了の義務を追う。counts・displacements・datatypesなど入力配列の変更禁止期間が要求解放まで延びる場合もある。
- [点対点通信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=107) では送信モード、非追越し、競合する受信、ワイルドカードを扱う。[Probe](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=147) は観測、[Mprobe](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=150) は照合済みメッセージの確保。後者が返す受信権は一度だけ消費する。
- [Ready送信](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=105) には事前に受信が開始済みという根拠が要る。両端が同期送信を先に行って互いに待つ等の循環は、メモリの排他性や単一通信子の順序だけでは防げない。

前回の実験は各グループのwaitを全rankのBarrierにした。一般化すると一部だけが待つコードで停止する。**ローカルのjoin、対象グループの完了確認、通信子全体のBarrierを別命令にする。**

## Finalizeをライフタイムに組み込む

**各MPIプロセスに一つの終了権を置き、生成したネイティブランチャーが保持する。** 利用者が書く `.llo` のエントリには期間限定の実行権を渡す。あるrankの最後のローカル参照が消えても、他のrankからの受信や集合通信への参加義務が残っている可能性がある。参照カウントだけでデストラクタから集合操作を発行する設計は避ける。

| 状態 | 遷移の条件と動作 |
|---|---|
| 未初期化 → 実行中 | 初期化成功時にWorldの世代と一回限りの終了権を作る。提供されたスレッド水準を確認 |
| 実行中 → 終了準備 | 新規の独立タスクを止める。既存操作に必要な受信、応答、集合通信、進捗処理は引き続き実行 |
| 終了準備 → 終了処理中 | 各参加者が下記の終了条件を満たし、ランチャーが自分の終了権を消費する。初期化スレッドからMPI_Finalizeを呼ぶ（LLVOSの方針） |
| 終了処理中 → 終了済み | MPI_Finalizeから戻った後にWorldに依存する通常の操作を禁止。終了コールバックが最後に参照していたコードを解放 |
| 異常終了 | 全員が協調して閉じられる失敗かを判断する。継続不能時は通常の終了保証と分ける。失敗した一rankだけをFinalizeに入れない |

### 終了権をどう検査するか

次はランタイム内部の遷移規則案。w はそのプロセスのWorldの識別子、Γは未解消の資源と通信義務の集合を表す。実行中のアプリケーションに `close` は公開しない。

```text
init       → Active(w) + CloseRight(w)
drain      : Active(w) → Draining(w)
beginClose : Draining(w) + CloseRight(w) + Ready(w, Γ) → Finalizing(w)
finish     : Finalizing(w) + ReturnedFromMPI(w) → Closed(w)
```

`+` は必要な資源を併せ持つことを表す。Leanの通常の引数は複製できるので、型名を付けるだけでは一回性を保証できない。LLOの検査器が制御フローの各経路で資源の生成と消費を追い、ランタイムは終了開始を一度だけ受理する。分岐の合流、早期return、再入を検査する。既存の借用を全部返すために必要な処理は `Draining` でも実行できるようにする。

`Ready` は新しい集合通信命令を意味しない。静的な計画で照合先を保証できる場合はその証明と各rankの完了記録を使う。実行時生成された仕事がある場合は、生成者と受信者が引き継いだ未完了の仕事も追う。分散終了の判定方法は未決定。各rankのキューを一度見て全て空でも、配送中の仕事があり得る。

### 終了条件

[Worldの規定と反例](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=537) に従い、次の条件を扱う。

1. 自分が開始した操作をローカルに完了し、相手の通信に必要な照合・集合参加を済ませる。送信側だけのローカル完了では足りない。
2. 照合済みの実メッセージを受信する。非同期操作の要求ハンドルを回収し、永続・分割要求は非活動または解放済みにする。
3. LLVOSが所有するファイル、窓、通信子などは依存順と各参加集合に従い明示的に閉じる。これはLLVOSの管理方針。MPI_Finalizeに一般のオブジェクト解放を任せることはできない。借りている既定の通信子を利用者の所有物として解放しない。
4. 集合的な終了範囲は [接続が残るプロセス群](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=591)。固定構成では初期Worldを使える。動的生成やaccept/connect後は接続と切断を追う。別途World Barrierを挿入するだけでは照合漏れや接続漏れを検出できない。

終了権を消費した状態をランタイム自身が記録する理由がもう一つある。[MPI_COMM_SELFの属性削除](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=540) はMPI_Finalizeの内部で実行され、その間の [MPI_Finalized](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=541) は偽を返す。この照会だけでは通常実行中と終了処理中を区別できない。終了コールバックはコードと環境を保持し、再び終了を開始する権限は持たない。

**JITとMPIの解放順を修正する。** 前の擬似コードではJITを破棄してからMPI_Finalizeを呼んでいた。終了コールバックがJIT関数ならこの順序は危険。通常のタスクと通信は先に閉じ、登録中の関数と捕捉データは最後の呼出しが終わるまで保つ。初期実験ではJIT関数をMPIに登録していないため、この経路は未検証。

### 単一の寿命木に収まらないもの

| 対象 | LLVOSが保持する関係 |
|---|---|
| World | 各プロセスが初期化成功後に一度だけ閉じる。[初期化スレッドを使う](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=564) |
| [Session](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=544) | インスタンスごとに終了権を持つ。Worldの終了後も独立に存在し得る。終了に関わる他プロセスとの条件も [個別に扱う](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=545) |
| Datatype、Op、Info、Errhandler | 複数のSessionやWorldから使用され得る。利用している操作とハンドルの依存関係を保持する |
| [MPI_T](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=774) | 独自の初期化回数と終了回数を追跡する。最後の終了と再初期化の条件は [MPI_Tの規定](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=775) に従う |
| JITコード | 登録先と実行中の呼出しが最後の参照を失うまで保持。複数の寿命にまたがる場合は全登録先を確認 |

## そのほかの設計上の穴

### 5. 借用範囲を実アドレスの集合として扱う

`(owner, base, length)` だけでは [ストライド型](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=181)、[構造体](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=189)、[サイズ変更型](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=204) を扱えない。例えば、同じ配列の偶数番目と奇数番目は外接区間が重なっても実際の要素は重ならない。一方、反復間隔を小さくした派生型は同じ領域に二度触れ得る。

- 割当IDと世代、メモリ種別、基本型の順序列、変位、反復幅、個数を保持する。照合は型シグネチャ、別名判定は実アクセス範囲で行う。[型の照合例](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=247)
- 変位の単位を型で区別する。バイト、型のextent、窓のdisp_unit、ファイルのetypeは相互に置き換えられない。大カウントでも乗算とアドレスの表現範囲を検査する。
- [MPI_IN_PLACE](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=242)、MPI_BOTTOM、個数ゼロ、無視される引数を専用規則にする。受信では指定容量と実際に更新した範囲を分ける。共有窓など別アドレスから同一実体を指す場合もある。
- `.llo` から生ポインタを外部LLVM関数に渡すなら、その関数の読書き範囲、保持期間、コールバック登録を宣言して検証する。未知の関数に自動で排他性を仮定しない。

### 6. Windowの由来と完了地点を区別する

| 構築方法 | 返却条件 |
|---|---|
| 既存メモリの公開 | 公開中は元の領域を移動・解放しない。窓の解放後に所有者へ返す |
| [Win_allocate](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=600) | メモリは窓に従属。[Win_free](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=610) でメモリも解放される |
| [Win_allocate_shared](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=602) | 同一記憶域に対する複数rankの直接load/storeもアクセス集合に含める |
| [動的な窓](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=607) | attachした領域ごとに寿命を管理。detach時に古いアドレスによる新規アクセスを止め、既発行のアクセスを完了させる |

**反例**　受動的同期中の `Rput → Wait` は送信元バッファの借用を返せるが、[対象での完了](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=629) は導けない。逆に [窓の同期で転送が完了しても](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=628) 要求ハンドルの回収が残る。`flush_local`、`flush`、`sync` をそれぞれ発行元完了、両端完了、メモリ同期として区別する。[FlushとSync](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=648)

対象が値を読むには、更新が終わったことを対象側のコードが知る順序と、必要なメモリ可視性も要る。たとえば発行側がflush後に通知し、対象が受信した後に必要な窓同期を行う。Win_syncだけでは転送は完了しない。[メモリ同期](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=650)

窓全体のfence、グループ指定のpost/start/complete/wait、受動的なlock/unlockは異なる遷移規則を持つ。複数のRMA操作とローカルな読書きの競合には [窓のメモリモデルの規則](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=654) も適用する。原子的な更新は型・演算と粒度を指定する。領域全体の相互排他には拡張しない。

### 7. 進捗、スレッド、失敗をスケジューラの仕様に入れる

- [弱い進捗保証](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=80) を前提にする。全タスクが完了フラグを待つ場合にもMPIを進める担当が必要。提供水準が [FUNNELED](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=533) なら初期化スレッドがMPI処理に戻れるようにする。ワーカースレッドのjoinで唯一の進捗担当を止めない。
- `Waitsome` で返った要求だけを回収し、[ERR_IN_STATUS](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=137) では個々のエラーと未完了を区別する。取消要求と取消成功も区別する。エラーが返れば常に安全に続行できるとは仮定しない。
- 相手の選択、完了順、[還元の演算順](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=285) は実行結果に影響し得る。再現性を求める場合はワイルドカードの選択を記録し、浮動小数点還元の順序を別途指定する。

### 8. 外部資源と実行環境

- [MPI-IO](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=698) はメモリとは別にファイル領域、ビュー、個別・共有位置、可視性を持つ。[分割集合I/O](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=732) のbeginとendはRequestがなくても対応を記録する。
- [動的プロセス生成](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=568) はLLVOS内のタスク生成と別命令にする。MPIの親子は異なる初期Worldを持ち得る。初期Nは変えず、新たなグループと通信子の有効期間に合わせて必要な関数だけを再特殊化する。
- 名前公開、ポート、属性、設定、エラーハンドラ、ツール登録は外部状態への効果を持つ。設定のヒントを証明済み事実として使わない。[メモリ種別](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=556) と [MPI ABI](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=896) をORCの呼出し境界で確認し、ハンドル表現や定数を一つのMPI実装に固定しない。
- [コールバック型](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=930) と [非推奨型](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=936) のC宣言23名も別枠で確認した。属性のコピー・削除、エラー処理、一般化要求、還元演算、外部データ変換、MPI_Tイベントの各登録に、コードの寿命と呼出し制約を付ける。[MPI_Tのイベント](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report.pdf#page=804) ではコールバック中に可能な処理の水準も必要になる。

## コンパイルと終了の設計案

```text
.llo
  → 通信文脈・参加義務・実アクセス範囲・寿命を含む共通表現
  → 任意のNについて証明できた条件と、起動時・実行時に残す条件を分離
  → a.out
  → MPI初期化、Nとrank取得、必要な通信子とトポロジーを確定
  → 自rankのLLVMモジュールだけを生成・JIT
  → 全参加者の起動可否を確認してから利用者コードを実行
  → 終了準備、MPI_Finalize、残ったJIT参照の解放
```

Leanでは `Γ ⊢ op : Γ′` の環境にメモリ権限と通信上の義務を共に格納する。各rankのコードは共通の計画から射影する。例えば `Fin n → LLVM.Module` という型だけでは、二つの集合通信を片方のrankだけ入れ替えた計画も通る。射影が参加順・照合相手・借用終了条件を保存することを別の性質として検証する。起動時に全rank分のIRを全員が作る必要はない。

最初の検証対象には、終了権の二重消費、Request_free直後の再書込、逆順の集合通信、周期2の左右同一相手、Rputのローカル完了だけでの対象読出し、終了中のJITコールバックを選ぶ。いずれも小規模で、所有権だけで検査できる範囲と通信全体の検査が必要な範囲を切り分けられる。
