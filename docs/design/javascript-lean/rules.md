# 実行規則と観測の対応

[意味論](semantics.md) · [KPI](kpi.md) · [差分検査](../../../src/diff.rs)

規格版は [ECMA-262 第16版](https://262.ecma-international.org/16.0/)。節の選択と規則への翻訳は人がレビューする。機械検査の対象は [Machine.lean](../../../lean/Machine.lean) に定義した規則と計算器の一致、[完了と決定性](../../../lean/Correspondence.lean)、[契約](../../../lean/Certificate.lean)。最後の列は [観測器](../../../lean/Observe.lean) がシード 17 で実際に記録する ID の一例。CI が [規則一覧と実測の照合](../../../tests/coverage.mjs) を行う。

## 1 ステップ

`Step` の 21 規則を `tick` と双方向に照合する。型と依存公理の監査は [Gates.one_step、Gates.unique_step](../../../lean/Audit.lean)。`strict` と `apply` は算術と厳密等価の両方で使う。論理演算は [ToBoolean](https://262.ecma-international.org/16.0/#sec-toboolean) の結果で枝を選び、元のオペランドの値を返す。

| 規則 ID | 規格節 | 実行する処理 | 観測 ID |
| --- | --- | --- | --- |
| `lit` | [13.2.3](https://262.ecma-international.org/16.0/#sec-primary-expression-literals) | リテラルの値を返す | `guarded.mjs:quotient["1n"]` |
| `var` | [13.2.2](https://262.ecma-international.org/16.0/#sec-identifier-reference) | 局所環境から値を読む | `operations.mjs:id["1n"]` |
| `neg` | [13.5.5](https://262.ecma-international.org/16.0/#sec-unary-minus-operator) | 負号のオペランドへ進む | `operations.mjs:choose["1n"]` |
| `bin` | [13.15.4](https://262.ecma-international.org/16.0/#sec-evaluatestringornumericbinaryexpression) | 二項式の左辺へ進む | `guarded.mjs:eager["1n"]` |
| `cond` | [13.14.1](https://262.ecma-international.org/16.0/#sec-conditional-operator-runtime-semantics-evaluation) | 条件を先に読む | `operations.mjs:choose["0n"]` |
| `bind` | [14.3.1.2](https://262.ecma-international.org/16.0/#sec-let-and-const-declarations-runtime-semantics-evaluation) | 局所宣言の初期化式へ進む | `operations.mjs:choose["1n"]` |
| `call` | [13.3.6.2](https://262.ecma-international.org/16.0/#sec-evaluatecall) | 引数なしの関数に入る | `operations.mjs:choose["0n"]` |
| `firstArg` | [13.3.8.1](https://262.ecma-international.org/16.0/#sec-runtime-semantics-argumentlistevaluation) | 内部関数を解決し最初の引数へ進む | `guarded.mjs:guarded["1n"]` |
| `nextArg` | [13.3.8.1](https://262.ecma-international.org/16.0/#sec-runtime-semantics-argumentlistevaluation) | 既評価の値を保持し次の引数へ進む | `operations.mjs:both["1n"]` |
| `enterBody` | [13.3.6.2](https://262.ecma-international.org/16.0/#sec-evaluatecall) | 全引数評価後に履歴を追加し本体へ入る | `guarded.mjs:guarded["1n"]` |
| `localValue` | [14.3.1.2](https://262.ecma-international.org/16.0/#sec-let-and-const-declarations-runtime-semantics-evaluation) | 局所名に値を束縛する | `operations.mjs:choose["1n"]` |
| `negative` | [6.1.6.2.1](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-unaryMinus) | BigInt の符号を反転する | `operations.mjs:choose["1n"]` |
| `yes` | [13.14.1](https://262.ecma-international.org/16.0/#sec-conditional-operator-runtime-semantics-evaluation) | 条件が真の枝へ進む | `operations.mjs:choose["0n"]` |
| `no` | [13.14.1](https://262.ecma-international.org/16.0/#sec-conditional-operator-runtime-semantics-evaluation) | 条件が偽の枝へ進む | `operations.mjs:choose["1n"]` |
| `andSkip` | [13.13.1](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation) | 論理積で偽の左辺を返す | `guarded.mjs:guarded["0n"]` |
| `andNext` | [13.13.1](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation) | 論理積で右辺へ進む | `guarded.mjs:guarded["1n"]` |
| `orSkip` | [13.13.1](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation) | 論理和で真の左辺を返す | `operations.mjs:orElse["1n"]` |
| `orNext` | [13.13.1](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation) | 論理和で右辺へ進む | `operations.mjs:orElse["0n"]` |
| `strict` | [13.15.4](https://262.ecma-international.org/16.0/#sec-evaluatestringornumericbinaryexpression) | 左辺の値を保持して右辺へ進む | `guarded.mjs:quotient["1n"]` |
| `apply` | [13.15.4](https://262.ecma-international.org/16.0/#sec-evaluatestringornumericbinaryexpression) | 両オペランドに演算を適用する | `guarded.mjs:quotient["1n"]` |
| `abrupt` | [6.2.4](https://262.ecma-international.org/16.0/#sec-completion-record-specification-type) | 例外で現在のフレームを破棄し呼出し履歴を保存する | `operations.mjs:firstThrows["0n"]` |

## 二項演算

`Arithmetic` の 6 規則と `calculate` は `Gates.arithmetic` で双方向に監査する。上の `apply` が対応する演算の完了を引き継ぐ。

非ゼロの除数 `b` に対する規則 `div` は、商の絶対値 `m` を `m × |b| ≤ |a| < (m + 1) × |b|` で指定する。被除数 `a` と除数 `b` の符号が異なるときは `-m` を返す。[truncated_iff](../../../lean/Correspondence.lean) は、すべての符号の組合せで、この条件と実行器・仕様が使う `Int.tdiv` の結果が同値であることを示す。監査対象は `Gates.truncate`。

| 規則 ID | 規格節 | 実行する処理 | 観測 ID |
| --- | --- | --- | --- |
| `add` | [6.1.6.2.7](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-add) | BigInt 加算 | `operations.mjs:both["1n"]` |
| `sub` | [6.1.6.2.8](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-subtract) | BigInt 減算 | `operations.mjs:arithmetic["1n"]` |
| `mul` | [6.1.6.2.4](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-multiply) | BigInt 乗算 | `operations.mjs:arithmetic["1n"]` |
| `zero` | [6.1.6.2.5](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-divide) | 分母ゼロで RangeError | `guarded.mjs:eager["0n"]` |
| `div` | [6.1.6.2.5](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-divide) | 非ゼロ除算でゼロ方向の商 | `guarded.mjs:quotient["-5n"]` |
| `eq` | [7.2.14](https://262.ecma-international.org/16.0/#sec-isstrictlyequal) | 2 種のプリミティブの厳密等価 | `operations.mjs:choose["0n"]` |

[正例](../../../tests/operations.mjs)と[反例](../../../examples/guarded.mjs)のほか、[拒否例](../../../tests/Reject.lean)ではコメント、厳格モードで禁止される束縛、混合型、不達枝の外部効果、仕様の重複などを検査する。行使率はこの規則集合に限られる。例えば `eq` を 1 回記録しても、あらゆる値型の組合せを観測したことにはならない。
