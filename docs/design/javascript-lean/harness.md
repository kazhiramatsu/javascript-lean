# 検証ハーネス

[動かし方](../../../README.md) · [仕様の意味](semantics.md) · [集計](kpi.md) · [CI](ci.md)

以下はプロジェクト直下で実行する。Lean は 4.37.1、Rust は 1.93.0、Node は 25.2.1 で検査した。標準出力は JSON 1 個。ビルドとテストは直列で実行する。

## M0 と M1 の区別

| 対象 | 入力と証拠 | 検査 |
| --- | --- | --- |
| M0 `js-lean.seed/1` | [手書きの AST](../../../seed/Core.lean)、プロファイル `bigint-expression-ast` | [検査器](../../../seed/check.mjs)が 8 定理、2 契約、35 観測を照合。期待された反証を含めて終了値 0 |
| M1 `js-lean.report/1` | [原文](../../../examples/guarded.mjs)と[契約](../../../examples/guarded.spec.json)、プロファイル `pure-bigint-v1`、証拠 `lean-full-source` | 23 本の共通監査と入力ごとの 3 定理。3 宣言を検査して反証 1 件のため終了値 1。観測配列は空 |
| M1 `js-lean.suite-report/1` | [マニフェスト](../../../examples/cases.json)と[期待値](../../../examples/guarded.case.json) | [テスト専用の読取り](../../../src/suite.rs)が ID、位置、公開範囲、判定、証人、独立した再検査の一致を要求。期待どおりなら終了値 0 |
| M1 `js-lean.differential/1` | [固定の JS 参照式](../../../tests/reference.mjs)と、原文から復元した[Lean の実行器](../../../lean/Observe.lean) | 2 モジュールの 177 観測。呼出し履歴、戻り値、投げた例外を比較。証明に入力しない |

```sh
node --test --test-concurrency=1 seed/measure.test.mjs
node seed/check.mjs > m0.json
./js-proof verify examples/guarded.mjs --spec examples/guarded.spec.json --bundle proof > verify.json
./js-proof replay proof > replay.json
./js-proof suite --manifest examples/cases.json --json > suite.json
./js-proof diff --suite bigint --seed 17 > observations.json
```

単独検証と再検査は全件成立で 0、反証ありで 1、未判定・対象外・エラーを含む場合は 2。1 と 2 が重なったときは 2 が優先する。上記は各行を個別に実行する。証明書の出力先は未作成のディレクトリを指定する。スイートは期待の不一致で 1、検査不能で 2。差分検査は観測差で 1、比較不能で 2。M0 のテスト、M1 の Rust テスト、スイートと差分検査を通して実行する場合は [scripts/ci.sh](../../../scripts/ci.sh) を使う。

## 原文から判定まで

1. [Rust のドライバー](../../../src/inputs.rs)が明示した原文・仕様を UTF-8 で各 64 KiB まで読み込む。入力は通常ファイルに限る。英数字・点・ハイフン・下線・ドル記号からなるモジュール名と拡張子 `.mjs` または `.js`、仕様の `.json` を要求する。両方とも契約の `mode = strict-module` を確認し、実行先の `package.json` やソースからの推測は行わない。比較対象の内容を固定し、検証中は同一のスナップショットを使う。
2. [Source.lean](../../../lean/Source.lean) が末尾までトークン化して宣言を復元する。宣言位置は先頭の `export` または `function` の 0 始まりバイト位置。[Contract.lean](../../../lean/Contract.lean) は別の全域パーサーで JSON を検査する。重複キーは ASCII エスケープの復号後に拒否する。原文の仮引数順に仕様を束縛し、仕様内の関数順や引数オブジェクトの列挙順に依存しない。
3. [Frontend.lean](../../../lean/Frontend.lean) がすべての本体と両分岐を検査する。宣言と仕様の名前集合の完全一致、両側での重複の不在、復元した宣言列への射影、対応付け、スコープ検査が `Bound` の命題に現れる。未知の宣言数は `null` として残す。
4. [Inspect.lean](../../../lean/Inspect.lean) は引数候補から前提の充足例と反例の候補を探す。ステップ数の上限は呼出しグラフから見積もる。既定の上限は 128、`--budget` で 0〜512 を指定できる。探索は最大 4 引数、512 組。候補が見つからない場合や証明できない場合には未判定を返す。
5. [Instance.lean](../../../lean/Instance.lean) が固定名の入力をデータとして読み、復元した候補を Lean カーネルの簡約で照合する。`ForInputs` は宣言型の引数すべてを量化する。BigInt はゼロ・非ゼロ、boolean は両値に分けて [certify](../../../lean/Certificate.lean) の条件を証明する。前提の全域性、非空性、前提を満たす入力での事後条件の全域性、停止と呼出し先の前提を、反証された関数にも要求する。反証は具体的な完了と事後条件違反から `¬Valid` を示す。
6. [Replay.lean](../../../lean/Replay.lean) は `FromSource` を全宣言に要求する。`Checked.file_result` は全件成立時には `Verified`、反証を含むときには `¬Verified` を示す。未判定の宣言を含む場合、独立に確認できた行は [Individual.lean](../../../lean/Individual.lean) の `Checked.individual` で識別する。この場合にファイル全体の証明書は作らない。

### 仕様言語

`schema = js-lean.contract/1`、`mode = strict-module`、`module` は入力のファイル名。引数型は `bigint` と `boolean`。値は真偽値、十進 BigInt 文字列、束縛済みの `$引数名`。演算は `["ne",a,b]`、`["if",p,yes,no]`、`["truncDiv",a,b]`。条件分岐は選んだ枝だけを評価する。事後条件は `{"return":値}` または `{"throw":"RangeError"}` のどちらか一つ。未知のフィールド、重複、外部参照は受け付けない。仕様のゼロ除算は仕様未定義として扱う。JS のゼロ除算では言語上の例外を記録する。

### 証明書の再検査

`proof/` は入力名が `.js` でも `source.mjs`、`contract.json`、`certificate.json` の 3 ファイルだけを含む。`js-lean.certificate/1` は入力の SHA-256、モデル識別子、ツールチェーン、命題の名前、宣言ごとの位置・公開範囲・前提の証人・上限・主張を記録する。反証には実際の完了を加える。報告書や任意の Lean ソース、プラグイン、キャッシュを証拠として受け付けない。署名や発行者認証は提供しない。

`replay proof` は現在の入力とバンドル内の全バイトを照合する。両入力を作業ディレクトリから相対指定できれば、そのパスを保存する。できないときはバンドルの親ディレクトリを基点に試す。どちらにも収まらない場合は `inputs-required` として停止する。移動後など、照合先を明示するには `replay proof --source path/guarded.mjs --spec path/guarded.spec.json` とする。データから渡されたパスには絶対パス、親参照、シンボリックリンクを許さない。証明書には原文が含まれるので、CI の公開用成果物には含めない。

再検査時は探索を省き、共通モジュールと入力定理をクリーンな一時領域で構築する。型と依存公理の照合、提出データと Lean 側で再出力したデータの照合を通ってから判定を報告する。`--timeout-ms` は子プロセスごとの上限で既定 90 秒。Lean は `-j1 -M1024 -DwarningAsError=true` で起動する。

### 空白 1 バイトの変更を再現する

上の `verify` で作った `proof/` を使う。入力のコピーの末尾に空白を一つだけ加える。構文木が同じでも、再検査の終了値は 2 になり、反例を含めて元の判定は出力されない。

```sh
copy=$(mktemp -d)
cp examples/guarded.mjs "$copy/guarded.mjs"
printf ' ' >> "$copy/guarded.mjs"
code=0
./js-proof replay proof --source "$copy/guarded.mjs" --spec examples/guarded.spec.json \
  > "$copy/rejected.json" || code=$?
test "$code" = 2
jq -e '.errors[0].code == "input-mismatch" and .claims == []' "$copy/rejected.json"
```

### 診断例

| 例 | 理由コード、判定 |
| --- | --- |
| プロパティ・コメント・挿入が必要なセミコロン | `unsupported-token`、`unsupported-syntax`。宣言数不明 |
| 未束縛名・外部呼出し・再帰 | `unbound-name`、`external-call`、`recursive-call` |
| JSON キー重複・仕様の欠落・追加 | `duplicate-key`、`missing-contract`、`extra-contract` |
| 前提が偽・充足例を発見できない | `empty-precondition`、`no-pre-witness` |
| 仕様中の未定義式 | `undefined-pre`、`undefined-post` |
| 到達した呼出しでの前提違反 | `call-precondition`。呼出側が例外を許しても未判定 |
| 実行予算・プロセスの時間切れ・中断・証明未了 | `budget-exhausted`、`timeout`、`interrupted`、`proof-unchecked` |
| 照合先変更・証明書の不一致 | `input-mismatch`、`certificate-mismatch` |
| 期待しない `RangeError` の導出と前提・違反が検査済み | `refuted`。入力と完了を `witness` に保持 |

`run` に版・OS・アーキテクチャ・スレッド数、`inputs` にバイト数とダイジェスト、`claims` に `caseId` と `module:name@byte`、宣言情報・契約・判定を含める。`proofAudit` は目標と推移的公理、`resources` は単調時計の時間と制限値、`errors` は診断。計測していないプロセスツリーのピークは `null` とする。

## 最初の受け入れテスト

| 入力・変異 | 必須の観測 | 検出する問題 |
| --- | --- | --- |
| 例の 3 関数 | 非公開の `quotient` と `guarded` が成立、`eager(0n)` は `RangeError` で反証 | 一部の関数だけ検査して完了する |
| `guarded` の左辺が 0n | 戻り値 0n。右辺への呼出しなし | 短絡を通常の二項演算と扱う |
| `quotient(0n)` を無条件に呼ぶ | 内部呼出しの前提違反。呼出側が `RangeError` を許しても失敗 | 契約の適用対象を取り違える |
| `quotient` の仕様を消す、名前を重複させる | 仕様の棚卸しで拒否。未知の件数を 0 件と報告しない | 空の成功、カバレッジの水増し |
| 前提が常に偽、仕様に無条件のゼロ除算 | 前提の空集合、仕様未定義をそれぞれ診断 | 空虚な証明 |
| `obj.x`、外部関数、到達しない枝の `Date.now()` | 対象外の位置と理由を報告 | getter、外部状態の読み取り、隠れた依存 |
| 予算を 1 にする、証明器を中断する | 未判定。反例も言語の例外も増えない | 計算予算と JS の動作を混同する |
| 原文の空白、仕様、名前、定理型、証明書の入力を一つずつ変える | 元の再検査が失敗 | 古い結果や別の命題の流用 |

仕様の全域性は、前提を宣言型の全入力で、事後条件を前提の成り立つ引数と全完了結果で検査すること。`if` は選択した枝だけを評価する。例の `quotient` は非ゼロ入力だけが対象になる。

## 観測仕様と Test262 対応

`./scripts/test262.sh` が [Test262 専用のハーネス](../../../test262/README.md) を実行する。固定した公式ツリー全体を分母とし、原文全体の必要な変種がすべて Lean の検査を通り、Node.js の実行結果と一致したファイルを [進捗グラフ](../../test262/coverage.md) に数える。生成候補、局所的な操作比較、手書きテストは別集計とする。証明とエンジンの結果が異なるものは[再現条件とともに記録](../../../test262/README.md#engine-disagreements)し、履歴グラフの分子から除外する。[結果別グラフ](../../test262/outcomes.svg) は Lean の証明件数も併記する。構文診断が取得できなかった 4 件は Node.js の処理対象から外し、Lean の証明のみを検査する。

- BigInt は桁落ちしない十進文字列、Number は `NaN`、±0、±∞ を分けたタグか binary64 のビット列、文字列は孤立サロゲートを保持できる UTF-16 単位列とする。オブジェクトは参照 ID と別名関係、効果は時系列、例外は発生段階と種類を記録する。
- 生成器・シード・入力・順序を保存する。同じ差が再現することを確認し、入力と構文を最小化して回帰例に加える。複数エンジンの多数決で証明を変更しない。
- モジュールは[依存ファイルの一覧](../../../test262/module-inputs.json)にある原文と名前も Lean に入力する。入口の解析成功、依存先の読み込みとリンク、実行の各段階を区別し、例外型が同じでも段階が違えば不一致として記録する。依存先を読むだけでは証明済みファイル数は増えない。
- `import()` を含む Script も入口は Script として両モードで起動し、読み込む依存先を同じ Realm の Module として扱う。入口のモードは Test262 の `flags` で決める。読み込み、評価中の Promise、名前空間を各テストの中だけで共有し、自己インポートでは最初の評価が完了するまで待つ。依存先の一覧と実際に開いたファイルを照合する。
- 非同期テストでは [完了監視](../../../test262/jobs.mjs) が `$DONE`、検査関数の失敗、未処理の拒否を追跡する。成功通知の後でも同じテストに未処理の拒否が残れば成功に数えない。理由と順序を再現できたものは[診断](../../../test262/diagnostics.mjs)に分ける。
- Test262 は[固定したコミットの実行規約](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md)を基準とする。メタデータから対象のスクリプト・モジュール、strict / non-strict の変種を展開し、`raw`、`onlyStrict`、`noStrict`、`module`、`includes`、`async`、言語機能を処理する。`_FIXTURE` は独立テストにしない。テストごとに Realm を隔離し、負例は `parse`、`resolution`、`runtime` の段階と例外の種類を両方照合する。
- 必要なハーネス、ホスト機能、モードが未実装なら、ファイルを `pending` に残す。部分式の抜粋は独自ケースとする。M0 と M1 は公式 Test262 の合格数を主張しない。

## TypeScript との接続

[tsc-rs の連携部分](https://github.com/kazhiramatsu/tsc-rs/tree/d90b8b41b5d722b1a6dc27e7a18edabb2723dc3a/proofs/interop) で `--typed` を指定すると、単項の `bigint` 関数に限定して TypeScript 原文と出力 JavaScript を Lean で照合できる。両方で値、例外、ヘルパー呼び出しの履歴が一致することを示し、宣言ごとの仕様または反例を原文に結び付ける。以下は対象を広げる際の方針である。

アダプターは `{sourceTS, emittedJS, options, compilerRevision, exports, suggestedDomains}` を一組で渡す。JS と契約はそれぞれ明示的に束縛し、型由来の条件をレポートに表示する。例えば `x: bigint` は `typeof x === "bigint"` を前提に加える候補になる。型アサーション、宣言ファイル、型消去、オーバーロードだけでは実行時の値域を確定させない。JS で復元した全関数と TS 側の対応を検査できないときは、証明の範囲を JS に限定する。
