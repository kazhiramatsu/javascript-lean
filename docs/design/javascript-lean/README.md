# JavaScript の実行を Lean で証明する

[実装の入口](../../../README.md) · [最初の依頼](START-HERE.md) · [意味論](semantics.md) · [JSCert との対応](jscert.md) · [ハーネス](harness.md) · [KPI](kpi.md) · [CI](ci.md)

最初に答える問いは、**与えられた JavaScript 関数は、仕様が許す全入力で、外部状態に触れず、指定した結果を返すか**。対象を厳格モードの小さな純粋関数から広げる。定理が扱う入力領域、正常終了と例外、誰がソースを解釈したかを証明書ごとに明記する。

## 実装状況

2026-12-27 にプロジェクト直下で M0 と M1 の最初の受け入れ例を実装・検査した。現在の実行対象は [seed](../../../seed/)、[examples](../../../examples/)、[lean](../../../lean/)、[src](../../../src/) にある。この設計ディレクトリ内の `seed/` と `examples/` は開始時の配布資料で、通常の検証器は参照しない。

| 段階 | 証明の対象 | 証拠 |
| --- | --- | --- |
| M0 | 手で書いた BigInt 式、短絡、除算、例外 | [Core.lean](../../../seed/Core.lean) と [Check.lean](../../../seed/Check.lean)。実行器と導出規則の一致、全入力の正例と検査済みの反例 |
| M1 の最初の範囲 | [guarded.mjs](../../../examples/guarded.mjs) の全バイトと[独立した仕様](../../../examples/guarded.spec.json) | [原文の対応](../../../lean/Frontend.lean)、[入力の全件証明](../../../lean/Replay.lean)、[証明書の再検査](../../../src/inputs.rs) |
| M0 から M1 | 任意の旧式と入力を新しい機械に埋め込む | [Embedding.lean](../../../lean/Embedding.lean) の `simulate`、`iff_exec`、`jscert_and` |

M1 は非公開の `quotient` と `guarded` が成立し、`eager(0n)` が `RangeError` で反証される。[対応規則の表](rules.md)は実行比較と機械検査を分けている。macOS と Ubuntu 24.04 のコンテナで[直列の CI](ci.md)を通し、macOS で作った証明書を Linux で再検査した。GitHub 上の実行は未確認。自動証明の範囲拡大と TypeScript との接続は今後の作業。

## 分離の方針

```text
.js + 入力条件・事後条件 ──────────┐
                                ├─▶ Lean による原文と全宣言の照合
.ts ──▶ tsc-rs ──▶ 出力 JS + 型情報 ┘             │
             任意のアダプター                     ▼
                                   構文木・スコープ・対象判定
                                      │              │
                                      ▼              ▼
                                実行規則 Step  ⇄  実行器 tick
                                      │              │
                                      ▼              ▼
                               全入力の仕様証明    有限の観測比較
                                      │              │
                                      ▼              ▼
                               再検査できる証明書    差分と再現例
```

- 新プロジェクトが所有するのは JS の意味論、原文の読取り、仕様言語、証明、差分テスト。ECMAScript の基準は[第16版・2025年版](https://262.ecma-international.org/16.0/)に固定する。これは再現用の版選択で、対応済み機能の宣言ではない。
- `tsc-rs` は型検査、型レベルの証明、JS 出力とその由来の記録を所有する。JS 単独でも検証できる。型注釈や型アサーションは実行時の入力条件を自動的には保証しない。
- 最初の移植候補は既存の [Step](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaRules.lean)、[実行器](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaInterpreter.lean)、[純粋性](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaPurity.lean)。依存を棚卸しし、TS 固有の構文・型を外に出す。移植単位ごとに同じ目標の再証明と共通の正例・反例を要求する。既存の証明数を新プロジェクトへ転記しない。

## どこまでできたら次へ進むか

| 段階 | 使えるようにするもの | 完了条件 |
| --- | --- | --- |
| M0 実証例 | BigInt、短絡、除算、例外 | 上の二つの主張、健全性、逆向き、決定性、負例検査、依存公理監査が通る |
| M1 最初の公開対象 | 単一の厳格な ES モジュール。BigInt と boolean、引数、局所 `const`、分岐、直接呼出し、戻り値 | [受け入れ例](harness.md)の原文読取り、全関数の列挙、停止性・純粋性・結果の証明、反例の再検査、改変拒否、クリーン CI が通る |
| M2 値の拡張 | UTF-16 文字列、nullish、Number、整礎再帰、TS 型情報の任意入力 | 添字の範囲、NaN、符号付きゼロ、精度境界、型条件外、入力別の停止上限をそれぞれ独立に検査 |
| M3 状態 | 環境、オブジェクト、参照、例外の巻き戻し | getter・setter、継承、private、Proxy、Object.assign の順序と例外直前の状態を規則と照合。純粋な部分では旧定理を保存 |
| M4 中断と再開 | Promise、async/await、generator、async generator | キューと継続を状態に含め、ジョブの順序、拒否、再開、クリーンアップを検査。ホストの公平性は別仮定 |

ガード付きの例を実際の `.mjs` から再構成し、1 バイトの変更で古い証明書が失効するテストが通った。以降は一つの意味規則ごとに、規格の節、規則、実行器、対応定理、正例、反例、未対応例、計測を一緒に追加する。構文の出現数から実装完了率を推定しない。
