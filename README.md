# javascript-lean

小さな JavaScript モジュールと独立した仕様を Lean 4 で読み、非公開関数を含むすべての宣言を検査します。証明の対象は、対応する文法・実行規則と、仕様が指定した個数・型の引数です。

[原文](examples/guarded.mjs) · [仕様](examples/guarded.spec.json) · [検証手順](docs/design/javascript-lean/harness.md) · [意味論](docs/design/javascript-lean/semantics.md) · [KPI](docs/design/javascript-lean/kpi.md) · [CI](docs/design/javascript-lean/ci.md)

## 最初の実行

Lean 4.37.1、Rust 1.93.0 と Cargo を使います。初回は Cargo がロック済み依存物を取得します。実行比較と M0 には Node.js 25.2.1、CI スクリプトには Bash と jq も必要です。Python、tsc-rs、外部 JS パーサーへの依存はありません。

```sh
./js-proof suite --manifest examples/cases.json --json > report.json
jq '{ok, kpi, decidedRate}' report.json
```

| 関数 | 仕様の対象 | Lean で確認した結果 |
| --- | --- | --- |
| 非公開の `quotient(x)` | 非ゼロの BigInt | 成立。ゼロ方向に丸めた `42n / x` を返す |
| `guarded(x)` | 全 BigInt | 成立。ゼロなら呼出しなしで `0n`、それ以外は前提を満たして `quotient(x)` を呼ぶ |
| `eager(x)` | 全 BigInt | 反証。入力 `0n` で仕様は `0n` の正常終了を要求し、実装は `RangeError` を投げる |

**ファイルの判定は反証、スイートの判定は合格**です。期待値はスイートだけが読みます。単独検証と再検査はこの例でどちらも終了値 1 を返します。

```sh
work=$(mktemp -d)
./js-proof verify examples/guarded.mjs --spec examples/guarded.spec.json \
  --bundle "$work/proof" > "$work/verify.json" || test "$?" = 1
./js-proof replay "$work/proof" > "$work/replay.json" || test "$?" = 1
jq '.claims[] | {functionId, verdict, stepBound, witness}' "$work/replay.json"
```

- `verify` と `replay` は全件成立で 0、検査済みの反例ありで 1、未判定・対象外・不一致・ツール失敗で 2 を返します。2 を優先します。
- `--bundle` は新しいディレクトリを作ります。原文と仕様を含むため、非公開入力のバンドルの共有には注意してください。再検査では現在の入力と全バイトを照合します。移動後など、保存した相対パスが使えないときは `--source FILE.mjs --spec FILE.json` で照合先を指定します。
- `--budget 1` で実行ステップを制限できます。未完了の探索から JavaScript の例外や反証を作ることはありません。

## 証明と観測

[Lean の読取り](lean/Frontend.lean)は原文の末尾まで進み、契約側の名前集合との一致、重複の不在、宣言順の引数、スコープと非循環性を検査します。[固定チェッカー](lean/Replay.lean)が、[実行規則](lean/Machine.lean)上の[契約](lean/Certificate.lean)を各宣言に要求します。この例では `Checked.file_result` がファイル全体の契約成立を否定します。[例専用の定理](tests/Guarded.lean)では短絡時の呼出し履歴も証明しています。規格の解釈と対象外の機能は[信頼の境界](docs/design/javascript-lean/semantics.md)に記載しています。

```sh
# M0 は手書き AST。M1 の検証結果とは別集計
node --test --test-concurrency=1 seed/measure.test.mjs
node seed/check.mjs > m0.json

# 固定の Node 参照式との比較。検証対象の JS を起動しない
./js-proof diff --suite bigint --seed 17 > observations.json

# フォーマット、静的検査、負例、クリーン再検査、観測を順番に実行
./scripts/ci.sh
```

通常の検証では Node を使いません。Rust が隔離した一時ディレクトリで Lean を常に `-j1` で起動し、警告をエラーとし、各定理の型と依存公理を監査します。有限の観測は全入力証明の前提に含めません。

対応範囲は ASCII の厳格な単一 ES モジュール、BigInt、boolean、先頭の局所 `const`、末尾の `return`、直接呼出しと一部の演算です。全 ECMAScript と実エンジンとの同値性、TypeScript 変換の保存、Test262 公式合格数は主張しません。[設計と今後の段階](docs/design/javascript-lean/README.md)も参照してください。
