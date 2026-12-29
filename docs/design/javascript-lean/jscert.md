# JSCert から何を引き継ぐか

[初期設計](README.md) · [意味論](semantics.md) · [テストと再現手順](harness.md)

[原論文 A Trusted Mechanised JavaScript Specification](https://www.chargueraud.org/research/2013/js/jscert_popl.pdf) と [Coq 実装 891828c](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c) を参照した。対象は ES5 系。今回行ったのは論文とソースの読解で、旧 Coq 環境の再構築や全証明の再検査は行っていない。

JSCert は実行規則を関係として表し、JSRef はその計算を行う参照インタプリタを提供する。論文では両者の対応の証明と Test262 による実行検査を組み合わせている。新プロジェクトでも、規格を正しく読み取ったか、実行器が規則を守るか、特定のプログラムが利用者の仕様を満たすかを別々に確認する。

## 健全性の向き

[JsCorrectness.v の最後の系](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5927-L5943) の中心は次の含意である。

```text
run_javascript (runs n) p = result_out o  →  red_javascript p o
```

実行器が結果を返したとき、関係からその結果を導出できる。たとえば常に予算切れを返す実行器でも、この含意だけは満たし得る。このため新プロジェクトでは有限の導出から十分な予算での実行を示す方向と、全入力で導出が存在することを追加する。決定性を示すと、ある入力で許されない結果を得たことが反証になる。

| Coq で確認した箇所 | Lean で採用する設計 | 誤りを検出する例 |
| --- | --- | --- |
| [相互に定義した導出規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L64-L82) と [中間構文](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyInterm.v#L54-L97) | pretty-big-step の「次に何を評価するか」を独立したスタックフレームにする。M0 は式だけの大ステップ、M1 は 1 ステップを独立に検査 | 左辺が偽の短絡式で、右辺の例外が発生してはいけない |
| [式・文・呼出し等の対応条件](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L62-L152) と [再帰深さに関する証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5893-L5926) | 個々の演算に `Step ↔ tick` を要求。終了した導出に対して予算を増やしても結果は同じ | 予算を 1 減らして未完了、増やしても完了値が不変 |
| [実行器の結果型](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterMonads.v#L61-L83) | JS の完了と、予算切れ・対象外・内部失敗を別の型で表す | ゼロ除算は言語上の例外、時間切れは未判定 |
| [関数呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1012-L1060) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2027) | 呼出し先、参照、引数、呼出しの順を追跡。現代の `this` の決定時点は [EvaluateCall](https://262.ecma-international.org/16.0/#sec-evaluatecall) に合わせる | 使われない実引数が投げた場合も、関数本体には入らない |
| [状態と完了](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L653-L721) と [try/finally](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L685-L728) | 制御の巻き戻し時に保留した完了と現在の状態を分ける。finally 専用フレームを用意 | `try { return 1 } finally { return 2 }` の結果は 2 のみ。[規格の完了処理](https://262.ecma-international.org/16.0/#sec-try-statement-runtime-semantics-evaluation)を独立に検査 |

## 同じ前提を持ち込まない箇所

- [構文解析の公理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1356-L1361)と[抽出時の外部パーサー](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterExtraction.v#L219-L225)がある。原文の証明を名乗る段階では、固定した文法で原文すべてを読めたことと宣言の対応を定理の一部にする。
- [Flocq と数値演算の宣言](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L1-L58)には変換等のパラメーターがある。初版は [BigInt 除算](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-divide) と [ToBoolean](https://262.ecma-international.org/16.0/#sec-toboolean) から始める。Number の導入時は binary64、NaN、符号付きゼロ、文字列変換を明示的に扱う。
- [開発時と証明検査時のビルドの違い](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/README.org#L146-L175)を踏まえ、CI は新しいディレクトリで毎回定理の型と依存公理を検査する。古いコード中の `Admitted` の有無だけでは本来の検査結果を判断しない。
- ES5 にない機能には対象版の根拠を付ける。BigInt と `&&` の組合せは、[論理演算の規則](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation)がどのオペランドを返すかを決め、除算の規則がゼロの場合の例外を決める。

## 設計の確認に使う一例

`x && (42n / x)` を [M0 の規則](seed/Core.lean) で追う。入力がゼロなら `Eval.input` と `Eval.skip` だけで結果がゼロと決まる。非ゼロなら `Eval.proceed` で右辺へ進み、`Eval.quotient` が商を返す。ガードを外すと `Eval.zero` がゼロ入力の例外を導く。仮に別の規則から値も導けるなら `deterministic` の検査で止まる。Node で観測する 11 入力はこの証明の仮定に使っていない。

## 逐語移植をどこまで試したか

[ShortCircuit.lean](seed/ShortCircuit.lean) は [JSCert の 5 規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1455-L1477)に対応する中間段階を残す。原典の [ライセンス](seed/LICENSE-JSCert) を添付した。

| JSCert | Lean の `Red` | 確認する内容 |
| --- | --- | --- |
| `red_expr_binary_op_lazy` | `start` | [演算子の分類](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1156-L1158) と左辺の評価 |
| `red_expr_lazy_op_1` | `convert` | 左辺が返した状態から値を真偽値に変換 |
| `red_expr_lazy_op_2_first` | `first` | 停止条件に合えば左辺の元の値を返す |
| `red_expr_lazy_op_2_second` | `second` | 右辺を左辺評価後の状態で読む |
| `red_expr_lazy_op_2_second_1` | `finish` | 右辺の値と状態を返す |
| [共通の中断規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L743-L747) | `leftThrow` と `rightThrow` | 評価の途中で発生した throw とその時点の状態を保存 |

[JSRef の分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1887-L1900)に対応する `ShortCircuit.run` は直接計算する。左辺と右辺を読む関係と計算が一致するという仮定のもとで、`run_iff` がすべての状態、式、結果について `Red ↔ run = some 結果` を示す。`&&` と `||` の両方が対象。値の参照解決と実行コンテキストは引数にまとめ、真偽値変換は状態を変えない全域関数とした。発散や任意の制御完了はこの定理に含めない。

[Bridge.and_iff](seed/Bridge.lean) は状態を `Unit`、値を整数、例外を 1 種類とした場合に前提を M0 の定理で充足させる。任意の左右の式と結果で `&&` の二つの関係が一致する。BigInt は現代の仕様への拡張である。追加の 10 観測は状態を読み取り順の文字列に替え、両演算子の戻り値、例外、読み取り順を Node と比較する。

**移植の判断。** ES5 の研究や対照実験には原典の規則名と中間構文を残す価値がある。新しいプロジェクトには節ごとにこうした対応表と接続定理を残す方式を採る。古いビルド環境、パーサーの公理、数値の未定義部分まで前提にした一括移植は避ける。ここで機械検査したのは Lean に記述した関係同士である。Coq から Lean への翻訳の正しさは人手で確認した範囲にとどまる。

## M1 への接続

[Embedding.simulate](../../../lean/Embedding.lean) は M0 の導出を任意の継続スタックと既存の内部呼出し履歴の下で M1 の有限ステップ列に移す。`Embedding.iff_exec` はこの方向と M1 の決定性、M0 の全域な評価器から、完了に関する同値を示す。`Embedding.jscert_and` は `JsSeed.Bridge.and_iff` と合成し、JSCert 由来の Lean の短絡規則から M1 の `Exec` に接続する。対象は M0 の埋め込みで表せる両オペランドに限る。新しく導入した関数の呼出し順や前提は [M1 の規則](rules.md) と [個別定理](../../../tests/Guarded.lean) で検査する。

## 意味論で判断に迷ったときの調査手順

1. 最小のプログラムに絞り、読み書きの順序、例外を投げた時点の状態、観測できる値を列挙する。
2. まず上記コミットの JSCert の規則、JSRef の実装、両者の対応補題を順に読む。補題の仮定と証明の終端を確認する。ES5 に該当機能がない場合は、最も近い操作と、そこで説明できない部分を特定する。
3. [ECMAScript 2025](https://tc39.es/ecma262/2025/) の該当手順と突き合わせる。版による相違やホスト依存の動作を区別し、Lean で残す状態と必要な前提を決める。
4. 計算と関係の対応や保存すべき性質を Lean で証明する。成功例に加えて失敗例や境界条件を検査し、独立した実行結果と照合する。対応範囲外の入力は未証明のままにする。

### 作成時の `arguments.caller` と関数の `caller`

[JSCert の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3039-L3073)と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1265-L1282) は strict のとき、`caller` と `callee` の両方に例外を投げるアクセサを定義する。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2966-L2982) は再帰呼出しの正しさを仮定し、参照したファイルでは `Qed` で終わる。

[現行の禁止事項](https://tc39.es/ecma262/2025/multipage/error-handling-and-language-extensions.html#sec-forbidden-extensions)に従い、[unmapped](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-createunmappedargumentsobject) と [mapped](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-createmappedargumentsobject) のどちらにも作成時に固有の `caller` を置かない。[no_caller と HasSlots](../../../lean/Test262ArgumentsCaller.lean) はモデルが扱う任意の長さの引数列について、配列インデックスのキーと `caller` が衝突しないことからこの性質を導く。同じ状態で `callee` と `@@iterator` の記述子も確定する。後続のユーザーコードによるプロパティの追加や継承による読み取りは別の操作となる。

`arguments.callee.caller` の二つ目の読み取りのレシーバは関数である。[JSCert の関数読み取り](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3881-L3893)は通常の読み取り後に[結果が strict 関数かを検査](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L681-L685)する。この手順からアクティブな呼出し元を返す拡張は導けない。[Lean のモデル](../../../lean/Test262LegacyCaller.lean)では [制限付きアクセサ](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-addrestrictedfunctionproperties) での失敗とホストの拡張を分け、後者に依存する原文を `legacyCaller` として集計する。

### 関数の長さと名前

[JSCert](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3100-L3124) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1141-L1164) の関数生成は仮引数リスト全体から `length` を作る。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2756-L2798) の参照ファイルでは証明の検査を省いている。ES5 にはデフォルト引数や Symbol キーからの名前推論を扱う同等の規則がない。

[SetFunctionLength](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-setfunctionlength) と [SetFunctionName](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-setfunctionname) に合わせ、[Lean の補題](../../../lean/Test262FunctionMetadataFacts.lean)は最初の初期値の手前までを数えること、明示名が推論に優先すること、説明のない Symbol と空文字列の説明が異なる名前を与えることを検査する。プロパティ検査ヘルパーによる削除後のヒープも引き継ぐ。ここで対象とする関数本体は空で、呼出しの一般的な意味論は含まない。

### コンストラクタが `arguments` を返す場合

[JSCert の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3180-L3197) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086-L1097) は `prototype` の取得、レシーバの作成、呼出し、結果選択の順に状態を渡す。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2721-L2732) は再帰呼出しの正しさを仮定し、参照版では `Admitted` で終わる。[開発版での検査省略の説明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/README.org#L146-L175)も参照した。

[現行のコンストラクタ規則](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ecmascript-function-objects-construct-argumentslist-newtarget)には派生クラス固有の分岐がある。[finishBase](../../../lean/Test262ArgumentEscapeBase.lean) は通常の関数についてオブジェクトの戻り値を優先し、ほかの正常値ならレシーバを選ぶ。例外も含めて呼出し後のストアを保つ。`null` を返す場合、[派生クラス](../../../lean/Test262ClassReturnConstruct.lean)では TypeError になる。

原文の `this.constructor.prototype.arguments = tag` はプロトタイプを書き換える。`return arguments` はローカルの束縛を返す。[Built.marker と Built.escaped](../../../lean/Test262ArgumentEscapeConstruct.lean) は代入後の同じヒープから、書き込んだオブジェクトと返したオブジェクトを区別する。[削除後の定理](../../../lean/Test262ArgumentEscapeLaws.lean) は最後の読み取り後も対象キーがそのオブジェクトに存在しないことを示す。ここでは空の仮引数リストとオブジェクトである `prototype` を扱う。

### ループで返り値を読む場合

[JSCert](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L351-L425)、[JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2237-L2279)、[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5814-L5840)から、条件判定が本文に先行し、本文から例外が出た場合は増分を実行しない点を引き継ぐ。[ForBodyEvaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-forbodyevaluation)のうち単一の `var` カウンタを 1 ずつ増やす形式に限る。[Iterates.every と Iterates.exits](../../../lean/Test262ArgumentEscapeLoop.lean) は成功時にすべての反復で添字を読み、境界で停止したことを示す。[数値と読み取りの補題](../../../lean/Test262ArgumentEscapeIndex.lean) はカウンタに使う範囲での binary64 の正確さと、引数列の参照が実際のオブジェクト読み取りに一致することを示す。反復間でオブジェクト自体は共有しない。空の反復範囲は検査対象から除く。

### ES5 にない機能での利用

- [仮引数の束縛](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2627-L2654)に初期化式はない。[FunctionDeclarationInstantiation](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-functiondeclarationinstantiation)に従い、初期化式があるときは非 strict でも引数オブジェクトを仮引数から分離する。[初期値の取得](../../../lean/Test262ArgumentDefaultsCall.lean)と[書き込み後の独立性](../../../lean/Test262ArgumentDefaultsEffects.lean)を別に検査する。
- [通常のプロパティ取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1802)はアクセサを呼ぶレシーバを維持する。[ArraySpeciesCreate](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-arrayspeciescreate)の別 Realm の組込み Array の場合は、`Symbol.species` の取得自体を省く。[生成の導出](../../../lean/ObjectArraySpeciesTrace.lean)はこの分岐を個別に扱う。
- [完了と状態](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L667-L715)と[例外伝播](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L674-L728)の扱いを参考に、Promise を正常に返す操作と後の拒否通知を分ける。[IteratorStepValue](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-iteratorstepvalue) では `value` の取得で例外が起きても完了フラグが立つ。[イテレータの補題](../../../lean/Test262AsyncPromiseIterIterator.lean)はその時点の副作用を維持し、値の取得後に別の操作が失敗する場合と終了処理を区別する。

### 直接呼び出した `eval` が失敗する条件

[JSCert の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3282-L3305)は、文字列をプログラムとして解析できなければ SyntaxError に移る。[JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1966-L1977)は直接呼出しかつ呼出し元が strict のときに strict フラグを解析へ渡す。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3070-L3097)は参照版では `Admitted` で終わる。[解析関係と選択可能性](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1360-L1361)自体が公理なので、この手順だけでは特定の文字列に構文違反があることは確認できない。

[PerformEval](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-performeval)と[関数の早期エラー](https://tc39.es/ecma262/2025/multipage/ecmascript-language-functions-and-classes.html#sec-function-definitions-static-semantics-early-errors)に沿い、[外側の構文](../../../lean/Test262EvalErrorsRead.lean)、[評価される文字列](../../../lean/Test262EvalErrorsInner.lean)、[違反の根拠](../../../lean/Test262EvalErrorsRules.lean)を分ける。呼出し元、コールバック、評価文字列、関数本体のどこが strict かを区別する。未消費の入力があれば証明を発行しない。仮引数の重複、制限された識別子の束縛や代入、`with` 文などに対応する必要条件の違反を示す。[例外の伝播](../../../lean/Test262EvalErrors.lean)では、任意のヒープと供給された組込み SyntaxError のプロトタイプに対して新しい例外オブジェクトを作り、後続の文を実行しないことを示す。一般の文字列の評価、間接呼出し、動的コード生成を禁止するホストは対象外。

### 二重の Proxy を配列生成のコンストラクタに指定する場合

空の配列の `constructor[Symbol.species]` に、通常の関数を空のハンドラで二重に包んだ Proxy を指定する。初版の判定では `map` が `TypeError` を送出するという誤った期待値を受理した。V8 では構築に成功する。

[JSCert の new 規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L986-L1012)と [JSRef の判定](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2036-L2046)は内部の構築メソッドの有無を調べる。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3491-L3501)の分岐も参考にした。ES5 には Proxy と `Symbol.species` は登場しない。[現行の ProxyCreate](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-proxycreate) はターゲットが持つ `[[Call]]` と `[[Construct]]` に応じてメソッドを設定する。[ArraySpeciesCreate](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-arrayspeciescreate) では、他のレルムに固有の Array そのものかどうかも別に調べる。

[作成時のメソッド](../../../lean/Test262SpeciesGet.lean)と失効できるターゲット参照を分離した。`nested_constructor` は二重に包んだ場合の構築可能性の保存を示す。失効してもメソッドは残るが、[実際の呼び出しや構築](../../../lean/Test262SpeciesOps.lean)は失敗する。転送の対象は空のハンドラで、関数の `prototype` が自前のデータプロパティかつ本体から `new.target` が観測できない範囲に限定する。[対照例](../../../tests/Test262SpeciesControls.lean)は結果のプロトタイプ、誤った例外、コールバック回数、構築の副作用を検査する。

### 直接 eval で変わる束縛の時点

[JSRef の run_eval](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1966-L2006) はパース結果を受けてレルム内の評価環境を選ぶ。[eval の対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3070-L3097)と[変数宣言の対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2843-L2858)はこの版では `Admitted` で終わる。ES5 にはデフォルト引数の環境や `let` がない。

[関数の宣言インスタンス化](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-functiondeclarationinstantiation)と [EvalDeclarationInstantiation](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-evaldeclarationinstantiation) に合わせて、内側の文字列が単一の `var` 宣言として読めることを[別に証明](../../../lean/Test262ScopeEvalInner.lean)する。非 strict の後続の初期化子が導入した束縛を、先に作られたクロージャも参照できる。strict の場合は eval の中で閉じる。[実行順の補題](../../../lean/Test262ScopeEvalFacts.lean)で観測値の予測と外側の値の保存を示す。関数本体の `let` と衝突した場合は、両方のソースが構文検査に成功しても実行時のインスタンス化が失敗する。[その例外](../../../lean/Test262ScopeEvalConflict.lean)と内側のパース失敗を区別する。

### 拡張の禁止、封印、凍結と Proxy

[JSCert の seal と freeze](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3541-L3621) と [JSRef のループ](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2440-L2528) は ES5 に従い、プロパティを処理したあとで拡張を禁止する。[補助ループの対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L4851-L4917)は前提つきで `Qed` まで進んでいる。[組み込み関数の分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5077-L5134)を含む全体の補題は [Admitted](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5742) で終わる。

[SetIntegrityLevel](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-setintegritylevel) は拡張の禁止を最初に行う。その後でキー一覧を取得し、封印では各キーの定義へ直接進む。凍結では記述子を再取得し、消滅していれば飛ばす。[TestIntegrityLevel](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-testintegritylevel) は拡張可能な場合や条件を満たさないプロパティを見つけた時点で停止する。プリミティブ値への組み込み関数の扱いも ES5 と違う。

[Lean の操作列](../../../lean/ObjectIntegrityTrace.lean)では結果に例外発生時のヒープまで含めた。[通常オブジェクト](../../../lean/ObjectIntegrityOrdinary.lean)では、キーに重複がない場合に限り一括変換と全ヒープが一致することを示した。既存の [Object.assign と配列編集の処理](../../../lean/Test262IntegrityClients.lean)もこの結果を使える。

[Proxy の拡張禁止](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-proxy-object-internal-methods-and-internal-slots-preventextensions) と [プロパティの定義](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-proxy-object-internal-methods-and-internal-slots-defineownproperty-p-desc) は、トラップ実行後にターゲットの状態を検査する。[Lean での対象範囲](../../../lean/ObjectIntegrityProxy.lean)は通常のターゲットを持つ Proxy で、各メソッドの取得と呼び出しの副作用を区別する。[対照例](../../../tests/ObjectIntegrityProxyControls.lean)では二番目のキーで例外が生じた場合に、一番目の変更と拡張禁止が残ることも [Node](../../../tests/proxy-controls.mjs) で確かめる。

### グローバル変数、モジュールの環境と `__proto__`

[JSCert のコード分類](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L754-L757)は関数、グローバル、eval の3種類である。[変数宣言の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2758-L2777) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1293-L1305) は環境にすでに束縛があるかを調べる。[オブジェクト環境の検査](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L676-L696)には継承元も含まれる。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2843-L2858)はこの版では `Admitted` で終わる。

ES2025 の [CreateGlobalVarBinding](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-createglobalvarbinding) はグローバル自身のプロパティを調べる。継承された [`__proto__` アクセサ](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-object.prototype.__proto__) があっても、拡張可能な通常のグローバルに新しいデータプロパティを作成できる。一方、[モジュールの初期化](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-source-text-module-record-initialize-environment)は `var` をモジュールの環境に作り、値を `undefined` にする。[モジュールの this](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-module-environment-records-getthisbinding) も `undefined` である。

[Lean の定理](../../../lean/ObjectGlobalBindingRules.lean) `proto_goals` は両モードの Script と Module で同じ名前に任意の値を書き、変数の読み取り結果、グローバル自身の記述子、プロトタイプを比較する。`own_operations` は継承先にどんなフックがあっても自前のデータプロパティが選ばれることを通常の Get と Set の関係で示す。[モジュールの実行規則](../../../lean/Test262ModuleLocalExec.lean)は各遷移でグローバルが保存されることを証明する。[ローカルな export](../../../lean/Test262ModuleLocal.lean) は名前解決で特定した束縛を観測時に読む。

Node 25.2.1 の通常の `vm.createContext({})` では `var __proto__ = 2` の記述子は値 2 を持つが、識別子を読むと宣言前のオブジェクトが返る場合がある。[同期 Script の対照](../../../test262/controls.test.mjs) と [Module の対照](../../../test262/modules.test.mjs)には [`DONT_CONTEXTIFY`](https://nodejs.org/download/release/v25.2.1/docs/api/vm.html#vmconstantsdont_contextify) を使い、宣言前後の自前プロパティとプロトタイプを別々に比較する。

### モジュール直下の await と制御の再開

[JSCert の while](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L280-L343) は条件の評価と分岐、ループ本体の完了を別の段階に分ける。[try の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L685-L730) と [JSRef の run_stat_try](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2220) は、例外を受け取ったときの状態からハンドラーを実行し、finally の完了が正常なら直前の完了を残す。[run_stat_correct](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3806-L3895) にはこの場合分けが書かれている。固定した版では末尾が `Admitted` になっている。[JSRef の for-in](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2384-L2388) も未実装であり、モジュールや await は ES5 の範囲外になる。

Lean では [ExecuteModule](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-source-text-module-record-execute-module) の完了通知用 Promise と、[Await](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#await) が扱う値を別々に持つ。既存の FIFO に再開ジョブを登録し、対応するジョブだけを [resume](../../../lean/Test262TlaQueue.lean) が取り出す。[一般定理](../../../lean/Test262TlaLaws.lean) は正常に終わった n 個の await が n 回の配送を伴うことを示す。[終了証明](../../../lean/Test262TlaDelivery.lean) は通知された値が同じモジュールの完了から来たことを示す。未処理の拒否や残ったジョブがあれば成功と数えない。

[反復本体の規則](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-runtime-semantics-forin-div-ofbodyevaluation-lhs-stmt-iterator-lhskind-labelset) と [同期から非同期への変換](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-asyncfromsynciteratorcontinuation) に従い、要素が一つの配列の列挙ではキー `"0"` と要素値を区別する。[非同期反復](../../../lean/Test262TlaIterator.lean) では要素を解決して next の結果を作る。next 自体の拒否と本体が投げた例外では close の有無が異なる。[実行順の対照](../../../tests/Test262TlaTrace.lean) で両方を検査する。

### 循環参照と再エクスポート

[JSCert のコード分類](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L754-L757) には Module がない。[JSRef の束縛の読み取り](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L758-L773) では宣言的環境から初期化状態と値を取得する。[値の取得と環境の対応証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L1887-L1908) も確認した。モジュールでは、インポート時に値を読んで保存すると循環参照で初期化前の例外が早く起き、後から行った代入も反映されない。

[Module Environment Record](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-module-environment-records-getbindingvalue-n-s) に従い、[環境](../../../lean/Test262LiveEnv.lean) にモジュール名とローカル名の組を記録する。別名、元の変数、更新前後の値を任意に取っても、更新後の読み取りに新しい値が現れる。名前空間のプロパティの有無と値の取得も[区別する](../../../lean/Test262LiveLaws.lean)。[同期実行順](../../../lean/Test262LiveSchedule.lean) は探索中に訪問済みとし、要求順に依存先の実行を終えてから本体を実行する。探索の上限を含まない判断に対して順序の一意性と十分な探索量での安定性を証明した。

名前空間をインポートしてから公開する場合、[2025 年版](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-parsemodule) ではローカルな公開項目が残る。[現行草案](https://tc39.es/ecma262/multipage/ecmascript-language-scripts-and-modules.html#sec-parsemodule) と固定版の [Test262](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-import-star-as-and-export.js) に従い、直接公開した場合と同じ参照元までたどる。名前空間専用の内部名は識別子として宣言できず、動的なプロパティの取得や存在判定からも隠す。リンク時に Node.js が拒否したものは [別枠](../../../test262/divergences.json) に記録する。

### DataView の切り離しと別名参照

JSCert の ES5 に DataView はない。[呼び出し規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1735) と [JSRef の組み込み関数の分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2970) を照合すると、通常の呼び出しから組み込み関数に制御を移す入口を再利用できる。[対応する正しさの証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5762) には未証明の箇所があるため、この箇所を Lean の前提にはしていない。

[GetViewValue](https://tc39.es/ecma262/2025/multipage/structured-data.html#sec-getviewvalue) と [SetViewValue](https://tc39.es/ecma262/2025/multipage/structured-data.html#sec-setviewvalue) に合わせ、ビューの識別子、参照先バッファ、引数変換の効果を分ける。[切り離しの規則](../../../lean/Test262DataViewDetach.lean) はバッファの状態を変更し、そのバッファを見るすべてのビューで同じ変更を観測できることを示す。インデックス変換の例外は切り離し判定より早く、要素の範囲検査はそれより遅い。別のバッファへの影響がないことも検証する。

Test262 の [ホスト操作](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md#L52) は専用の経路でだけ導入する。Node 側は各 Realm で取得した [transfer](https://tc39.es/ecma262/2025/multipage/structured-data.html#sec-arraybuffer.prototype.transfer) を使い、戻り値を外部に出さない。Lean では対象の同一性と状態遷移を検査する。

### モジュールの束縛と Realm のグローバルオブジェクト

JSCert は [宣言環境とオブジェクト環境の取得規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2461-L2488) と [JSRef の書き込み処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L873-L885) を分けている。[取得の対応証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L1887-L1908) で、宣言環境の未初期化とオブジェクトのプロパティ検索は異なる場合になる。[呼び出し時の this 変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1349-L1362) では非 strict 関数で渡された undefined をグローバルオブジェクトに置き換える。

ES2025 の [モジュール初期化](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-source-text-module-record-initialize-environment) ではグローバル環境を外側に持つモジュール固有の環境を作る。Test262 の [fnGlobalObject.js](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/harness/fnGlobalObject.js) は動的に作成した通常関数を呼び出す。[OrdinaryCallBindThis](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarycallbindthis) は呼び出された関数自身の this モードと Realm を使うため、strict なモジュールからも同じグローバルオブジェクトを得られる。

[Lean の実行規則](../../../lean/Test262ModuleGlobalWorld.lean) は、束縛、グローバルのプロパティ、ヘルパーの呼び出し回数を別に保持する。動的な文字列コンパイルを許可する場合だけ、固定した関数本体 `return this;` を扱う。保存したコールバックの参照先は定義モジュールの束縛であり、インポート側から呼び出しても同じ位置を更新する。[一般定理](../../../lean/Test262ModuleGlobalLaws.lean) はローカル処理列がグローバルのプロパティを保つこと、値 undefined を持つ自身のプロパティと欠如の違い、間接参照への更新の反映を示す。継承した `__proto__` などの固有記述子の不在はホストの前提を照合し、通常の取得や書き込みにはこの前提を転用しない。

### 関数オブジェクトの制限付きプロパティ

JSCert の [規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3061) と JSRef の [strict 関数](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1151-L1158)、[strict arguments オブジェクト](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1271-L1278) は、あらかじめ確保した同じ関数を getter と setter に使う。[呼び出し側の対応証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5737-L5738) は TypeError を投げる動作を検証している。

[ES2025 の規則](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-addrestrictedfunctionproperties) に合わせて、関数ごとの固有プロパティだった配置を Function.prototype から継承する形に変更した。関数を呼び出したときの例外が同じでも、記述子で観測できる関数の同一性は独立した性質になる。[原文に対する証明](../../../test262/ThrowType.lean) は同じ Realm 内で共有する場合の正常完了と、Node 25.2.1 のように五つの識別子が異なる場合の失敗を両方検査する。エンジンがどちらの構成かは [同じ Realm の診断](../../../test262/throw-type.mjs) で照合する。

### 別の Realm とコンストラクターの既定プロトタイプ

JSCert の [既定の構築規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3185) と [実行モデル](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086) は `prototype` の取得、参照かプリミティブかの選択、割当て、呼出しを分ける。[対応する補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2721) は `Admitted` で終わる。ES5 の単一の `prealloc_object_proto` では複数の Realm を区別できない。

Lean では [GetPrototypeFromConstructor](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-getprototypefromconstructor) に従い、実際のオブジェクトならその同一性を維持する。プリミティブなら、対象の組込み関数が選ぶ種類と `newTarget` の Realm の両方から参照を決める。`ProtoRealm.fallback_all` は全プリミティブを対象にし、`foreign_separate` は現在の Realm の同名の組込みオブジェクトとの取り違えを除外する。動的なトラップを含む Proxy はこの範囲に含めない。

### モジュール名前空間の記述子と super

JSCert にモジュールの規則はない。束縛を通じて値が変わる近い例は arguments の [記述子取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5034-L5058) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1373-L1401)、[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2288-L2296) にある。名前空間では [§10.4.6](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-module-namespace-exotic-objects) に従って、名前だけを確認する操作と、その時点で束縛の値を取得する操作を分ける。`in` が真でも初期化前の `Object.hasOwn` は例外を送出する。列挙順は UTF-16 のコード単位で決め、記述子のスナップショットは後の束縛更新で変化しない。

ES5 の [継承した setter の呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1859-L1874) と [object_put_complete](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L823-L870) は setter にレシーバーを渡す。通常のデータ書き込みでは探索開始先と書き込み先の選択が現代の super と異なる。[対応補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L1833) や [object_put_correct](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L1983-L1991) を移植時の仮定には使わない。[MakeSuperPropertyReference](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-makesuperpropertyreference) の base と this を分け、[OrdinarySetWithOwnDescriptor](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarysetwithowndescriptor) のデータ分岐で初めてレシーバーの記述子を取得する。これにより `via_accessor` は公開変数の状態を仮定せず、`via_data_uninitialized` はレシーバーの記述子取得に由来する例外を証明する。

[ES5 の凍結処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2479-L2503) と [規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3579-L3589) も確認した。現在の [SetIntegrityLevel](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-setintegritylevel) は先に拡張を禁止し、各キーの記述子を取得して変更を試みる。既に拡張不能な名前空間の場合、公開名が空なら成功し、先頭の公開名が初期化済みなら書き込み禁止への変更に失敗する。未初期化なら変更前に例外となる。

## Proxy の生成とトラップの戻り後

JSRef の `run_typeof_value`、`object_delete_default`、対応する `JsPrettyRules.v` の
`red_expr_typeof_2` と `red_spec_object_delete_2_undef` を追った。ES5 では呼出し可能性を
調べた後にオブジェクトの種類を決める。削除ではプロパティ検索の返した状態を次に渡し、
削除結果の真偽と参照の strict フラグを分ける。
[Lean の生成規則](../../../lean/Test262ProxyCreate.lean) では生成時に決まる呼出しと構築の
能力を、失効で失われる対象とハンドラーの組とは別に記録する。
[トラップ](../../../lean/Test262ProxyEffectsOperate.lean) が対象の拡張を止めた場合も、
変更後の記述子と対象を使って返り値の整合性を判定する。例外でも実行済みの変更は残る。

## DataView の構築中に実行されるコード

[ES5 の構築規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L4007-L4066) と
[JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1085-L1118) の prototype 取得と例外伝播を調べた。
ES2025 の `Reflect.construct` には独立の newTarget があり、オフセット変換と prototype の
取得によってバッファが変化する。[Lean の手順](../../../lean/ObjectDataViewConstructor.lean)
は初回の範囲検査に使った長さと構築後の状態を分ける。リサイズに必要なメモリが確保できる場合と
拒否される場合の両方を検査する。固定長の共有バッファには競合するエージェントを置かない。

## 静的 Promise 操作と仕様の版差

ES5 の呼出し可能性と構築の規則を参照し、Promise の解決関数、ジョブ、未処理拒否には専用の状態を
加えた。[静的メソッド](../../../lean/Test262PromiseStatic.lean) は同期の検査の後に残る拒否も区別する。
[Promise.try](../../../lean/Test262PromiseTryBoundary.lean) の同一コンストラクターの場合は、
[16 版](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-promise.try) が作る
新しい Promise と、[草案](https://tc39.es/ecma262/multipage/control-abstraction-objects.html#sec-promise.try)
で再利用される元の Promise を比較する。
[DataView の範囲外](../../../lean/Test262DataViewEdition.lean) とともに版差を診断用の欄に置き、
対象原文に対する検査結果と実装が対応する版を同時に表示する。診断は適合率に加算しない。

## import.meta と eval の構文目標

JSCert の [Object.create](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3428-L3454) では
新しい参照の prototype を設定してから記述子を処理する。
[文字列 eval](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3291-L3302) は構文解析の失敗と評価を分ける。
ES5 にはモジュールや import.meta の規則がない。
[ES2025 §13.3.12.1](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-import-meta) に従い、
[Lean の状態](../../../lean/Test262ModuleMetaHeap.lean) はモジュールごとに通常オブジェクトを
遅延割り当てし、同一のアドレスを保存する。ホストはプロパティを追加しない既定動作を採用する。
[呼出し](../../../lean/Test262ModuleMetaWorld.lean) では import の参照元を解決し、
関数を宣言した側のアドレスを得る。直接 eval も [Script の解析](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-performeval) を行う。
[構文違反の証明](../../../lean/Test262ModuleMetaScript.lean) は、文字列の走査が最後まで成功し、
特定した import のセレクターが許可されないことを必要とする。

## モジュールの分割証明

[ES5 のブロックの推論規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L133-L152) は
途中の結果を接続して複合した文の実行を導く。
[Lean の構文解析結果の接続](../../../lean/Test262LiveCertificate.lean) はファイル単位の証明を
リストの累積引数に関する定理で合成する。実行対象は入力全体を解析した結果に等しく、
元の `ModuleLive.Pass` という命題を保つ。

## 文字列の公開名と eval 内の宣言

[ES5 のプロパティ名](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L112-L115) は識別子、文字列、数値の構文を区別する。
モジュールでは [公開する名前](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-module-semantics)
が整形式の UTF-16 であることも確認する。[名前の符号化](../../../lean/Test262ModuleNamesKey.lean)
に復号条件を設け、内部の名前空間の目印と衝突しないこと、公開名の等値性が元の符号単位列の等値性と同値であることを証明した。
名前空間の列挙にはこの符号化を使わない。

[JSRef の eval](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1966-L1975) と
[正当性の議論](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3070-L3093) は、評価に先立って文字列の解析を区別する。
[Lean 側](../../../lean/Test262ModuleMetaScript.lean) は Script 内の静的な import と export の宣言も検出し、
動的 import と区別する。[エラーの定理](../../../lean/Test262ModuleMetaEval.lean) は
不正な宣言を含む処理が評価状態を更新しないことを示す。

## Proxy を経由する with の名前解決

[JSRef の存在確認](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L676-L690) と
[値の取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L758-L773) は別々の操作である。
[ES5 の書き込み](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L874-L887) は通常の object_put に委ねる。
[ES2025 のオブジェクト環境](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records)
では書き込みにも存在確認がある。[Lean の規則](../../../lean/Test262ProxyWithBinding.lean) は
名前解決時だけ Symbol.unscopables を調べ、読み書きには同じ参照を保持する。
存在確認の回数や例外が異なる原文は [比較用の記録](../../../test262/proxy-with.mjs) に分ける。
[呼出し](../../../lean/Test262ProxyCall.lean) と [プロトタイプの取得と設定](../../../lean/Test262ProxyPrototype.lean)
では、転送先の呼出しが起こした副作用を含む状態を使って不変条件を確認する。

## DataView と変換表の反復

[配列の初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L781-L791) と
[関数呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L986-L1057) は反復時に引き継ぐ状態を考える手掛かりになる。
ES5 のモデルには DataView、共有メモリ、BigInt の動作はない。
[共有バッファ](../../../lean/Test262DataViewShared.lean) は単一エージェントでの固定長に限定する。
[変換表の証明](../../../test262/ByteConversionValues.lean) は補助ファイルの全バイトと各列を結びつける。
[反復処理](../../../lean/ObjectDenseForEach.lean) を適用し、各コールバックで
[書き込んだ後の観測値](../../../lean/Test262DataViewConversionStore.lean) が、許可された NaN の表現や
書き込み前のバイトによらないことを確認する。

## 再入する Promise コールバック

[JSRef の通常呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1120-L1132) は本体が終端に達した場合の
undefined と明示的な return を区別して、実行後の状態を呼出し側に戻す。
[executor](../../../lean/Test262PromiseExecutor.lean) は二つの受け取り欄を、
[要素のコールバック](../../../lean/Test262PromiseBarrierGate.lean) は
入力ごとの処理済み印と未処理の件数を保持する。allSettled は同じ位置の成功側と失敗側で印を共有する。
[履歴](../../../lean/Test262PromiseBarrierGateTrace.lean) から、反復が終わるまで配列を渡さず、
呼出しを反復しても最初の値が残ることを導く。この証明は同期的に呼び返す thenable を対象にする。

## 計算したプロパティ名の中での中断

[JSRef のオブジェクト初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1795-L1817) と
[対応する規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L896-L906) では、名前を変換してから記述子を順に定義する。
ES5 の静的な名前を評価する段階を、[Lean の実行規則](../../../lean/Test262ModuleAwaitKeysRun.lean)
では Promise の反応を受け取る箇所まで拡張した。キーの値を使うたびに同じ位置で中断して再開する。
クラス定義中に評価する計算名と、構築後にアクセスする添字は別の操作として扱う。
[キューの不変条件](../../../lean/Test262ModuleAwaitKeysJobs.lean) は、モジュールの完了を通知する
Promise が保留中で、新しい Promise と番号を共有しないことを保証する。
最後の比較で失敗すると、catch でのエラー報告と末尾の完了通知の両方が観測される。

## 非同期ジェネレーターの return と Promise の getter

[JSRef のアクセサ呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1778)
は元の受け手で取得処理を実行する。[Lean の return](../../../lean/Test262AsyncGeneratorGetter.lean)
は PromiseResolve が constructor を読むときの例外を、未開始と完了後では要求の拒否に変える。
yield の途中なら本体の catch がその例外を受け取れる。

## 非同期ジェネレーターの受け手

[JSRef の Function.prototype.call](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2941-L2952) は第1引数を受け手にする。
[非同期ジェネレーター](../../../lean/Test262AsyncGeneratorBrand.lean) は内部状態とブランドを検査する。
呼び出しに失敗すると TypeError を理由とする Promise の拒否が発生する。
複数の呼び出しについてエラーの同一性と反応の順序を確認する。

## 非同期ジェネレーターへの再入

[JSCert の呼び出し規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1012-L1057)
と[実行規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1911-L1926) は、引数の評価で変化した状態を呼出し先に渡す。
[非同期ジェネレーターのモデル](../../../lean/Test262AsyncGeneratorRequests.lean) では、
実行中の本体から next を呼ぶと、新しい要求をキューの末尾に追加する。
応答済みの先頭部分と待機中の要求をつなぐと、発行順を復元できる。
一方、反応の登録が後になれば呼び返す関数の順番は変わる。
クライアントのすべての反応が一度ずつ実行されることと、実際の順序を別々に検証する。

## finally で中断する非同期ジェネレーター

[JSRef の try と finally](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2236)
と[終了理由を伝える規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L685-L733) では、finally が正常に終われば
それまでの終了理由を引き継ぎ、例外や return はその理由を上書きする。
[非同期ジェネレーター](../../../lean/Test262AsyncGeneratorQueue.lean) は
finally の途中に await や yield が現れても、再開するまで元の終了理由を保持する。
先の応答コールバックから次の要求を出す範囲で、任意の長さの要求列について
[実行の存在と検査の同値性](../../../lean/Test262AsyncGeneratorQueueProgram.lean)
を示した。各要求で再開する await は高々 2 回なので、探索に必要なジョブ数の上限を要求数の 4 倍と導ける。

## アクセサーの検索と定義

[JSRef の自分自身のプロパティ取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L218-L234)
と [JSCert の読み出し規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1755-L1780) では、
記述子を取得する操作と getter を呼び出す操作を区別する。
[ES2025 の互換用メソッド](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-object.prototype-legacy-accessor-methods)
は本文にある任意実装の機能で、実装のあるホストを対象にする。
[Lean の探索規則](../../../lean/ObjectLegacyAccessorLookup.lean) は
同名の記述子を発見したところで探索を終える。データプロパティだった場合も、
求めた側のアクセサーが欠ける場合も、さらに上のプロトタイプを調べることはない。
[Proxy 経由の呼び出し](../../../lean/ObjectLegacyAccessorProxy.lean) ではメソッドの取得、
記述子の照会、プロトタイプの取得、定義を別々に記録する。

## ラッパーの型変換で起きる副作用

[JSRef の型変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L313)
と [JSCert の正当性証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L1467-L1527) で、
最初に試したメソッドの副作用が次の呼出しに残ることを確認した。
[Lean 側の規則](../../../lean/Test262WrapperToPrimitive.lean) は
ES2025 の Symbol.toPrimitive を先に取得して、null や undefined なら通常の変換を試す。
[演算子ごとに](../../../lean/Test262WrapperOperators.lean) ヒントを決めるため、
テストの説明文が実際の演算と食い違っても変換順は変わらない。
実装に依存する日付の解析を仮定するケースは集計から除く。

[Symbol の引数の変換](../../../lean/Test262SymbolConversionRun.lean) でも同じ順序を使う。
[二つのヒントの簡約規則](../../../lean/Test262PrimitivePairLaws.lean) と通常のヒープ上の実行が一致することを示した。
引数そのものが undefined の場合は説明を持たず、オブジェクトの変換で undefined が返る場合は文字列 "undefined" を説明とする。

## プリミティブの getter とメソッドの呼び出し

[JSRef の GetValue](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2331-L2338)
は一時オブジェクトでプロパティを探しても元の値を受け手に渡す。
[Invoke の規則](../../../lean/ObjectInvoke.lean) を使い、toLocaleString が取得した関数にも同じ値を渡す。
getter とその戻り値の関数それぞれの厳格性が、内部の this に影響する。

## 借りたメソッドと内部スロット

[JSRef の組み込みメソッド](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2728-L2803)
が見るクラスとプリミティブ値を [Lean の内部スロット検査](../../../lean/Test262BoxedBrand.lean) に置き換えた。
[代入や定義によるメソッドの移動](../../../lean/Test262BoxedTransfer.lean) は属性を変えても対象の内部データを変えない。
呼び出し時に Boolean や Number のデータを持たなければ TypeError が発生する。

## Object.prototype.toString とプロキシ

[JSRef の toString](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3752-L3773)
では内部クラスを読む。ES2025 では [IsArray と内部スロットによる分類](../../../lean/ObjectTag.lean) が
Symbol.toStringTag の取得に先行する。[プロキシを通る取得](../../../lean/ObjectTagProxy.lean)
の途中でプロキシを無効にしても先に決まった配列の分類が残る。実行後のヒープには無効化の効果が残る。

## String のメソッドと例外の所属

[JSRef の Function.prototype.call](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3898-L3907) は呼び出し先へ受け手を渡す。
[文字列のメソッド](../../../lean/Test262StringBorrow.lean) はその受け手の StringData を確認し、
[別の Realm から借りた場合](../../../lean/Test262StringMethodRealm.lean) はメソッド側の TypeError を使う。

## 同期スクリプトから発行する import()

JSCert の ES5 モデルにはこの機構がない。文の完了と、後から返るホストの応答を分ける。[通常の証明](../../../lean/Test262DynamicLeaf.lean) は動的要求を一件発行し、原文の依存モジュールをリンク・評価し、その名前空間で Promise が履行されるところまで扱う。with 文では then と constructor の読み取りも同じ実行に含める。

[独立の診断](../../../lean/Test262DynamicDiagnostic.lean) は空文字列の拒否と、入れ子での Promise の文字列化による二件の拒否を区別する。要求を一度ずつ返すホストに対し、三応答の [全順列](../../../lean/Test262DynamicTiming.lean) で未処理件数が同じになる。[実行時](../../../test262/dynamic-script.mjs) は診断を別プロセスに隔離し、拒否された Promise にハンドラーを接続せずに観測する。拒否理由はホストで生成したオブジェクトの同一性で照合する。

## Unicode 識別子の宣言

[JSCert の宣言列](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L156-L179) は初期化子のない宣言項目で状態を保ち、宣言列全体を空の完了値で終える。識別子の字句処理はこの段階ですでに終わっている。Lean では [字句規則](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html#sec-names-and-keywords) と [Unicode 17.0](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt) を用いて、テストの原文から宣言効果までをつないだ。

[圧縮候補](../../../lean/Test262UnicodeProposal.lean) を作る部分は証明に使わない。カーネルが [文字列の復元](../../../lean/Test262UnicodeSpelling.lean) と原文との等式を検査し、区間内の全コードポイントが所定の集合に含まれることを示す。文字の順序と UTF-16 の復号から同名フィールドの重複を排除する。字句表は外部データなので、固定した入力のハッシュと Node の Unicode プロパティによる全域照合を併用する。

[宣言の実行](../../../lean/Test262UnicodeDeclarations.lean) は新しい大域束縛、インスタンス生成を伴わないクラスとその private フィールドを対象にする。厳格モードでは先頭の指令の値が残る。既存の大域プロパティの再宣言、一般の識別子列、任意のクラス本体はこの証明の対象外である。

## 代入中に環境が変わる場合

[旧版の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2443-L2461) と [現在のオブジェクト環境の書き込み](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records-setmutablebinding-n-v-s) では、プロパティが消えた後の存在確認に差がある。[Lean の代入規則](../../../lean/ObjectCompoundEnv.lean) は最初の名前解決の結果と、その後の読み書きを行う時点のヒープを分ける。getter が対象を削除した場合は再作成と ReferenceError の分岐を検査する。eval の導入した局所変数と、前に確定した外側への書き込みも区別する。

## 複合代入と短絡

[JSCert の代入規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1497-L1531) は左辺の参照を一度だけ作り、GetValue、右辺、演算、PutValue を同じ参照でつなぐ。[実行器](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1887-L1930) も同じ順序を使う。Lean では [参照を扱う機械](../../../lean/ObjectCompound.lean) で GetValue 前後を別の型にし、計算済みのキーを保持できるようにした。論理代入が短絡する場合、右辺も書き込みも行わず、読み取った値が式の結果になる。

[計算されたプロパティ](../../../lean/ObjectCompoundProperty.lean) はキー式の評価、基底の検査、キーの変換を区別する。キー式が投げる例外とキーの toString が投げる例外では、null に対する例外との優先順位が異なる。GetValue が確定したキーは書き込みまで保持する。

[Test262 との接続](../../../lean/Test262Compound.lean) は新しい大域識別子を対象とする。宣言の準備、代入、観測の列を一回の実行に結び付け、値と束縛の両方を照合する。数値演算のうち一般の BigInt 演算と処理系の近似が許されるべき乗は対象外にしている。

## 文字列の位置と区間

[JSCert の組み込み一覧](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L294-L295) では charAt と charCodeAt が未実装である。添字付き文字列アクセスの [規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5067-L5111) と [整数変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L296-L298) を参照した。

[Lean の位置演算](../../../lean/ObjectStringPositionLaws.lean) は UTF-16 符号単位で位置を決め、codePointAt だけが先頭と末尾のサロゲートを組み合わせる。substring は必要なら両端を交換し、slice では逆転した区間を空とする。引数の変換が失敗した場合も、それまでのヒープ更新を保存する。[テストの読み取り](../../../lean/Test262StringPosition.lean) は既知の組み込みと変換の副作用を記録するカウンターに範囲を絞っている。

## 検索引数の RegExp 判定

[JSCert のプロパティ読み取り](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1759-L1775) と [プロパティ定義](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3459-L3490) を参照した。ES5 には @@match がなく、[Lean の判定](../../../lean/Test262StringRegExp.lean) で独自のデータプロパティと getter を区別している。値が undefined の場合は内部のマッチャーを確認し、getter が投げた例外ならその場で伝播する。リテラルはフラグなしの /./ に限定する。

[JSCert のメソッド呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1010-L1059) は参照の基底を受け手として保持する。これを [借用した文字列メソッド](../../../lean/Test262StringCalls.lean) にも適用し、配列の join を経由する変換と、結果が期待値に一致して throw 分岐に入らないところまで検査した。

## 文字列の検索

[JSCert の組み込み一覧](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L291-L296) は検索メソッドの本体を含まない。[型変換の順序](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1588-L1630) を参照しつつ、Lean で [最小・最大の一致位置](../../../lean/ObjectStringOccurrence.lean) と [検索の副作用](../../../lean/ObjectStringSearchLaws.lean) を別々に示した。includes、startsWith、endsWith は検索語の文字列変換より前に @@match を参照する。indexOf と lastIndexOf はこの参照を行わない。2025 年版の [StringLastIndexOf](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-stringlastindexof) には検索開始位置と検索語長の和が対象長以下という前提があり、これが保証できる場合に絞った。

## プリミティブの呼び出しと構築

[JSRef の呼び出しと構築](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2047)
を参照し、引数の評価で発生する例外と、呼出し先が関数やコンストラクタでない場合の TypeError を区別した。
[共通の規則](../../../lean/Test262PrimitiveDispatch.lean) は引数の評価が正常な場合にだけ、
対象に呼び出す手段があるかを調べる。ES5 では Object.getPrototypeOf にプリミティブ値を渡すと例外になる。
[Symbol の検査](../../../lean/Test262SymbolInstanceRun.lean) では現在の ToObject の規則に従い、
一時的なラッパーを作ってプロトタイプを確認する。

## プリミティブの Symbol への書き込み

[JSRef の代入](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L823-L870) は厳格性を内部の書き込み操作に渡す。
[Lean のモデル](../../../lean/Test262SymbolWriteLaws.lean) は ES2025 に従い、プロパティの探索で
ラッパーを使っても、書き込みの受け手として元の Symbol を渡す。
書き込めなかったときは PutValue が厳格性に応じて正常終了と TypeError を選ぶ。

## 未実行の import 式

[JSRef の関数生成](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1929-L1944) は本体と環境を保存する。
[Lean の証明](../../../lean/Test262DynamicDormantProof.lean) では、どのホストを与えても、
未呼び出しの関数に含まれる import 式はその状態を変えない。
宣言が返す空の完了は先頭の strict ディレクティブの値を保つ。非同期アロー関数の式文は関数値を返す。

## 動的 import と拒否の順序

JSRef は [引数の評価と呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2013) と
[finally に渡す完了](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2212) を分離する。
Promise やモジュールは ES5 の範囲外なので、[Lean のジョブ列](../../../lean/Test262ModuleOrderJobs.lean)
で finally が返した値の処理と元の完了の復元を追跡する。
[ES2025](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-async-module-execution-rejected) と
[ES2026](https://tc39.es/ecma262/2026/multipage/ecmascript-language-scripts-and-modules.html#sec-async-module-execution-rejected)
では拒否の再帰と自分の Promise を拒否する順序が逆になる。
[依存関係の鎖の証明](../../../lean/Test262ModuleSettlement.lean) は親の本体が空で各親の未解決依存先が一つという条件のもと、
既存の待ち行列を保ちながら、各 Promise の処理がどの順に追加されるかを示す。

## 非同期のモジュールとテストの完了

[JSRef の try と catch](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2221) は例外の理由を新しい環境に束縛し、
処理後の状態を保持する。[環境からの読み出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L758-L773) は明示的な探索を行う。
[Lean のモデル](../../../lean/Test262ModuleAsyncState.lean) ではオブジェクトの位置を有限リスト内の添字で表し、
確保直後の読み戻しを構造的な帰納法で証明した。

[モジュールの実行](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-execute-async-module)
と [await による中断](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#await)
には Promise が必要になる。呼べる then を見つけた場合は、メソッドの呼出しと再開のジョブを別々に登録する。
[取り出し順](../../../lean/Test262ModuleAsyncQueue.lean) を有限の導出で表し、探索上限に依存しない一意性を示した。
[成功条件](../../../lean/Test262ModuleAsync.lean) はモジュールの完了とハーネスの通知を個別に要求する。

## オブジェクト環境と削除後の列挙

[JSRef の with](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2057-L2069) と [環境の連鎖](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L685-L694) に従い、
[実行中の参照](../../../lean/Test262WithScopeReference.lean) を値と区別する。
for-in の構文は [ES5 の構文木](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L169-L170) にあり、
[JSRef の実行分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2384-L2388) は未実装である。
[現行モデル](../../../lean/Test262WithScopeTail.lean) は変更後のオブジェクトに対して、
[ES2025 の列挙規則](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-enumerate-object-properties)
に従い、生きている未訪問のキーを各一度ずつ処理する全順序を扱う。後続の検査はループ変数の最終値にも依存しない。

## TypedArray の変換と Promise の後処理

[JSRef が扱う通常のプロパティ読み出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L168-L187) に加え、
[TypedArray の要素](../../../lean/ObjectTypedArrayElement.lean) は内部スロットとバイト列を使用する。
[コピーの定理](../../../lean/Test262TypedArrayConversionCopy.lean) は中間の型が Int32 のとき、
対象の剰余の法が 2 の 32 乗を割り切ることを使う。クランプと浮動小数点をこの経路から除外する。

[ES5 の finally](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L719-L729) は保留した完了と後処理の結果を区別する。
[イテレーターの後処理](../../../lean/Test262PromiseFlowClose.lean) では、
return の読出しや呼出しに失敗しても、元の例外を優先する経路がある。
[静的な Promise 操作](../../../lean/Test262PromiseFlow.lean) については、
同期的な検査の成功後にも未処理の拒否が残る原文を診断専用として区別する。

## 条件の再評価と Promise の呼び出し

[ES5 の while 規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L280-L338) は、反復ごとに
その時点の状態で条件を評価する。[非同期モジュール](../../../lean/Test262ModuleJobs.lean)
では条件を評価するたびに、今の束縛とその Promise を待った再開の両方を記録する。
[置換の試験](../../../tests/Test262ModuleJobsBoundary.lean) では、最初のコールバックが
次のコールバックを予約してから最初の Promise を解決する。
そのため条件の再評価時には、すでに三つ目の Promise が同じ名前に格納されている。
別のテストでは、配列の比較を行った時点とキューが空になった時点で内容が変わる。

[JSRef のメソッド呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2941-L2952) と
[既定の構築処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086-L1105) では、受け手と戻り値を区別する。
[Promise のメソッド](../../../lean/Test262PromiseLift.lean) には
[SpeciesConstructor](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-speciesconstructor)
の段階を加えた。then の内部スロット検査、finally でのコンストラクタ選択、ラッパー関数の生成を分けて扱う。

## キー変換と継承

[所有プロパティの判定](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2695-L2716) に対し、
[現行のモデル](../../../lean/Test262OwnCheck.lean) は Symbol と @@toPrimitive を含む。
Object.hasOwn の第1引数の変換はキー変換に先行する。二つのプロトタイプメソッドでは順序が逆になる。
また、[変数宣言の例](../../../tests/Test262WithScopeTests.lean) では、
with の外側に予約済みの束縛と初期化時に参照するプロパティの値、削除可能性を別々に確かめる。

[通常のプロトタイプ検索](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1778) の前に、
[TypedArray の添字](../../../lean/Test262TypedArrayIndex.lean) では
数値の標準的な文字列表現かどうかを判定する。式の -0 はキー "0" になる。
文字列 "-0" は数値キーとして認識されるが有効な添字ではない。
この場合や切り離し後には、同じキーの継承 getter があっても参照しない。

## 記述子から作るオブジェクト

[JSRef の from_prop_descriptor](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1474-L1499) は
内部記述子から観測可能なプロパティを作る。
[対応する補題](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3197-L3230) には Admitted がある。
[Lean の証明](../../../lean/Test262IntrinsicOwnWitness.lean) では、
変更前の組み込みプロパティの形をテスト中の期待値とは独立に求める。
その形を満たす任意の値・getter の同一性について、記述子を表す新規オブジェクトへの変換、
元のスロットの保存、グローバル束縛経由の読み出しを検証する。

## TypedArray の通常のプロパティ

[ES5 の読出しと書込み](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1882) で
プロトタイプをたどる場合にも受け手は維持される。
[現行のプロパティ操作](../../../lean/Test262TypedArrayOrdinary.lean) は、
新しい Symbol キーや数値の標準表記に一致しない文字列にこの経路を適用する。
[バッファとの対応](../../../lean/Test262TypedArrayOrdinaryReplay.lean) では
切り離しによって有効な要素の範囲が変わる一方、通常のプロパティの読書きと削除を追跡できる。

## Promise の組み込みプロパティ

[ES5 の削除規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1895-L1919) を参照し、
[Promise の属性検査](../../../lean/Test262PromiseSurface.lean) では
検査に伴う一時的な値の変更、復元、削除を順番に適用する。
withResolvers の結果から読み出して保存した関数は、元のプロパティを削除した後も
同じ Promise の解決・拒否を共有する。

## 拡張可能性の確認順序

[ES5 の実行分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2612-L2646) と
[ES2025 の TestIntegrityLevel](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-testintegritylevel)
で検査順序が異なる。[現行の検査](../../../lean/Test262IntrinsicIntegrity.lean) は最初に
拡張可能性を確認する。拡張可能な対象については、プロパティを列挙せずに
isSealed と isFrozen の結果が確定する。

## TypedArray の delete

[ES5 の delete 規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1156-L1165) が厳格モードを伝える手順を参考に、
[整数添字の削除](../../../lean/Test262TypedArrayDelete.lean) では削除の成否と
式の評価結果を分ける。範囲内の添字は記述子で configurable が真でも削除できない。
通常の非厳格な式なら false、厳格な式なら TypeError を観測する。

## 非同期の依存先と実行の再開

[ES5 の宣言の準備](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1293-L1338) と
[プログラムの先頭からの評価](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L78-L112)
を分離する方針を、モジュールのリンクと本体の実行に応用した。
この版の JSCert に ES モジュールの依存グラフは含まれていない。
[InnerModuleEvaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-innermoduleevaluation)
のうち、入口から独立した複数の依存先を要求する形と、入口自身の import を扱う。

[実行順の証明](../../../lean/Test262ModuleTreeDrive.lean) では、
兄弟の依存先をソース中の要求順に開始してから、ジョブを先頭から実行する。
ある依存先が中断しても次の依存先は実行を開始できる。
親モジュールが実行可能になったときは、キューの次のジョブに先行して親を実行する。
[検査例](../../../tests/Test262ModuleTreeControls0.lean) には名前を変えた import、
自己参照の初期化前後、export した Promise を受け取った側の catch も含む。
複数のモジュールをまたぐ循環や多段の待機はこの証明の対象外である。

## Promise 構築時の検査順序

[JSRef の関数の開始処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1342-L1362)
にある厳格モードと受け手の規則を、[Promise の executor](../../../lean/Test262PromiseBirth.lean)
に適用する。NewTarget がない、または executor を呼び出せないときは、
コンストラクタの prototype を読む前に失敗する。

### 組み込み値の `typeof` と関数の `length`

[JSCert の run_typeof_value](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1704-L1755) はオブジェクトの呼び出し可能性を調べる。ここでは ES2025 の [typeof](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-typeof-operator) に従い、解決された参照の [[Call]]、Symbol 値、数値を区別する。関数の `length` は自身のデータプロパティを通常の [[Get]] で読む。別名に代入したときも参照先と記述子が保存されることを示す。

`IntrinsicType` の対象は両モードで同じ検査を行う64原文。`Atomics.waitAsync` では呼び出し可能性のみを確認し、スレッド間の同期はモデル化しない。必要なスロットと呼び出し可能性の仮定を満たす任意のヒープについて証明し、その仮定の具体例も構成する。証明に必要なスロットだけを構成するため、完全な Realm の初期化は範囲外である。

### 別 Realm の TypedArray と書き込みの順序

[JSCert の通常の Get](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1778) と [Put](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1829-L1882) でプロトタイプと受け手を区別する。単一の大域オブジェクトを前提とした ES5 のモデルには、別 Realm の TypedArray の内部スロットはない。[ES2025 の整数インデックス付きオブジェクト](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-typedarray-objects) に合わせ、コンストラクタ名と Realm、バッファの同一性、切り離し後の長さを保持する。

`TypedArrayIndexRealm` の12原文では、呼び出し側のホストが作成先のバッファを切り離す。コンストラクタの種類は実際のヘルパー呼び出しから決める。別途 `TypedArrayWrite` の規則では、数値変換がバッファを変更した場合と例外を投げた場合、受け手が異なる場合のそれぞれで有効性判定の順序を追う。原文の証明はスカラー値の書き込みに限定し、並行するエージェントによる変更を仮定しない。

### ユーザーが提供した Promise の解決関数

[JSCert の Function.prototype.call](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2941-L2951) が先頭の引数と残りを分け、[通常の関数呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1120-L1132) に渡す流れを参考にした。ES2025 の [NewPromiseCapability](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-newpromisecapability) が保持する二つの関数を区別し、`Promise.resolve.call` と `Promise.reject.call` が対応する関数を呼び出す過程を追う。

`PromiseFollow` は受け手の補正、引数の個数と先頭の値、呼び出し回数、明示的に返した Promise と暗黙のコンストラクタ結果、送出されたオブジェクトの同一性を扱う。任意の thenable の展開や未観測の arguments オブジェクトの性質は仮定に含めない。

### import() の拒否とホストの境界

[JSCert の run_eval](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1966-L1989) と [対応する規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3282-L3314) で、文字列を解析する段階、実行コンテキスト、異常完了の伝播を確認した。ES5 の eval には Module のリンクも Promise の反応ジョブもない。[EvaluateImportCall](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-evaluateimportcall) と [ContinueDynamicImport](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-ContinueDynamicImport) に合わせ、`ModuleDynamic` は呼び出し側の Script / Module と読み込み先の Module を分離する。

文字列変換中の送出はホスト呼び出しに至らない。指定ファイルが存在しない場合はホストの明示的な仮定を置き、原文一覧にも補助ファイル一覧にも存在しないことを照合する。構文エラー、循環・曖昧な再エクスポートのリンク失敗、評価時に投げたエラーにはそれぞれ別の証拠を要求する。反応ジョブは読み込み失敗の通知がハンドラー登録の前と後のどちらでも、元の拒否理由、検査回数、再開、完了通知、未処理の拒否の有無が一致する。独立した複数の読み込みやホストの経過時間の観測はこの範囲に入らない。

### 組み込みプロパティ検査と TypedArray の書き込み

[JSCert の Put](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L823-L876) と通常の削除を手掛かりに、`IntrinsicVerify` は読み書き、値の復元、削除を同じヒープで追う。組み込み関数の同一性と呼び出し可能性を固定し、`propertyHelper.js` の副作用が想定どおりになることを検査する。

`TypedArrayDirectWrite` では継承先の受け手に書く場合と、同じビューに書く場合で数値変換が起こるかどうかを区別する。バッファの伸長を含む変換は成功する私有メモリ確保を前提に、変換後の容量で添字の有効性を判定する。BigInt の連続書き込みは毎回直前のバイト列を引き継ぎ、両バイト順の値を照合する。

### Promise.resolve と constructor の上書き

[JSCert のプロパティ読み出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L214-L222) が更新後の自身のプロパティを読むことを出発点に、[PromiseResolve](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-promise-resolve) の同一性判定を構成した。カスタム then が設定された Promise をそのまま返す場合と、constructor の値が null であるため別の Promise を作る場合を分離する。後者では同一性の検査を通過した後、ジョブが TypeError を投げる。返した Promise への未処理の拒否として診断に残す。

### 自己インポートと名前空間の解決

[JSCert の通常の関数呼び出しと構築](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086-L1150) が保持する環境に加え、`ModuleThen` はモジュール環境内の束縛への参照を保持する。無名の既定エクスポートの [NamedEvaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-exports-runtime-semantics-evaluation)、明示名、静的 name メソッドを別々に追う。呼び出した関数が自分自身を数値で上書きする場合も、次の名前空間の読み出しは同じアドレスを再度参照する。

[Promise の解決関数](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-promise-resolve-functions) が then を参照するため、名前空間の then が undefined となることを検証する。実行中のモジュールが自分自身を要求するときは、ホスト側で最初の評価の Promise を共有する。VM の実行を同じモジュールについて再度開始すると ERR_VM_MODULE_STATUS が発生する。非同期ジェネレーターの return 時の追加の await と、イテレーターの値の取り出しもジョブ列に含める。

### キー列挙、添字更新と独立した反応

[JSCert のキー一覧](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L352-L367) は順序を特定しない。ES2025 の [EnumerableOwnProperties](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-enumerableownproperties) に合わせ、`Enumerate` は並べたキーと個々の現在の記述子を区別する。`TypedArrayUpdate` は取得済みの記述子を保持しつつ、書き込み後に観測する要素の値を両バイト順の状態に結び付ける。

[JSCert の try](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2225) を手掛かりに、`PromiseTail` は最初の結果と後始末が生む結果を区別する。別の反応が同じ Promise に登録済みなら、先のハンドラーが投げても次のジョブは残る。次の反応から完了が通知された場合も、先の子 Promise の未処理の拒否を診断として残す。

[JSCert の数値変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L287-L294) はプリミティブ化した後の状態を次の計算に引き継ぐ。[整数インデックスへの書き込み](../../../lean/Test262TypedArrayUpdateDetachEffect.lean)では変換の途中でバッファを切り離せる。通常の代入とプロパティ定義では添字の最初の検査と変換の順が異なる。変換後に書き込めなくなっても、変換が残した状態と例外は取り消さない。[Proxy 経由の列挙](../../../lean/ObjectEnumerateProxy.lean)では、列挙対象の絞り込みより先に、返されたキーの列全体を検査する。文字列だけを選ぶ API でも、欠落したシンボルが原因で例外が起きる。

[JSCert の配列・オブジェクトの初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1795-L1846) は作成した参照を固定し、各要素の評価で更新された状態を次に渡す。ES5 にない [非同期ジェネレーターのスプレッド](../../../lean/Test262AsyncSpreadBoundary.lean)では、要素の途中にある `yield` と `next` の対応も保持する。呼出し側のアサーションが正しいという仮定は置かず、検査ジョブに渡される値と順序を証明する。

[JSCert のプリミティブ化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L294) に合わせて、[BigInt の変換](../../../lean/Test262BigIntConversionCast.lean)でも呼出し順と例外を追跡する。ES2025 の `Symbol.toPrimitive` を先に調べ、文字列の場合は UTF-16 の整数文法で値を定める。既に Number に丸められた数と文字列から直接得る整数は、2 の 53 乗付近で異なることがある。

[JSCert の代入](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L892-L926)と[削除](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1725-L1744)は参照の `ref_strict` を内部操作に伝える。ES5 にモジュールはないが、参照を作った側の厳格性を引き継ぐ区別はそのまま使える。[動的インポート後の参照](../../../lean/Test262ModuleImportSpaceAction.lean)では、依存先は常に Module でも、呼び出し側は非厳格な Script の場合がある。名前空間の `[[Set]]` は常に失敗し、`Reflect.set` は偽、非厳格な代入は右辺の値、厳格な代入は TypeError になる。削除対象が存在する場合と存在しない場合も別々に扱う。

通常のプロパティ読取りに追加した [Proxy の二重の観測](../../../lean/Test262EnumerateTrapsLookup.lean)では、ハンドラ自体のメソッド検索と、対象に対する列挙・記述子検査・値の取得を順番に照合する。[BigInt 配列への変換](../../../lean/Test262TypedArrayBigStore.lean)では、オブジェクトのプリミティブ化の後に ToBigInt が要求される。Number を拒否する場合は、具体的な浮動小数点値を仮定する必要がない。

### 再エクスポートと初期化前の参照

[JSCert の typeof](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1745-L1756) は参照先がない場合に文字列 `"undefined"` を返す。[モジュール環境](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-module-environment-records-getbindingvalue-n-s)では、束縛が見つかっても参照先の初期化前には例外になる。[識別子の証明](../../../lean/Test262ModuleBindingsNames.lean)では二つのモジュールで同じ綴りの識別子を別の場所に置き、import の場合だけ元の場所を参照する。再エクスポートだけではローカルの名前は増えない。例外の捕捉後に `typeof` を再評価してから配列を更新するため、初期化前の例外を未解決名の観測結果として記録することもできない。

### Object による変換と整数幅

[JSCert の Object コンストラクター](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1005-L1020)と[valueOf](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2682-L2690)を基に、[変換先の同一性](../../../lean/ObjectBoxingLaws.lean)を検査する。引数が既存のオブジェクトなら同じ参照を保つ。値型のラッパーは呼出しのたびに新しく、文字列の添字には UTF-16 符号単位を置く。現行仕様の NewTarget が異なる分岐は、解決済みのプロトタイプを与えるモデルで扱う。任意のコンストラクターのプロパティ探索はここでは扱わない。

ES5 の[数値への変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L306)からは、変換の順序と途中の例外による打ち切りを参照した。[BigInt の幅指定](../../../lean/Test262BigIntTruncate.lean)は任意幅の剰余で定義し、符号を変えても下位ビットを保存することを示した。幅の変換が失敗すると次の引数の変換は行わない。幅がゼロの場合は次の変換でも例外が起こり得る。

### 非同期反復の委譲

[JSCert の関数呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2021)に合わせて受け手と実引数を保持し、現行の [yield 式](https://tc39.es/ecma262/2025/multipage/ecmascript-language-functions-and-classes.html#sec-generator-function-definitions-runtime-semantics-evaluation)に沿って `next` の取得と `throw`、`return` の再取得を分けた。[非同期委譲](../../../lean/Test262AsyncYieldStar.lean)では同期イテレーターの結果を包む経路と非同期の thenable を処理する経路を追う。対象は一度に一件を要求するクライアントで、最後の応答後も残ったジョブや拒否がないことを確認する。

[BigInt のメソッド](../../../lean/Test262BigIntMethod.lean)では、受け手の内部スロットを基数の変換よりも先に調べる。JSCert の ES5 には BigInt がないため、[基数表現](../../../lean/Test262BigIntRadix.lean)は現行仕様に対応する独立の関係とした。2 から 36 の任意の基数について、表記の一意性と読み戻した値の一致を証明した。

### JSON モジュール

[JSCert の初期ヒープ](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInit.v#L559-L563)には JSON オブジェクトがある。ES モジュールの読込みと [ParseJSONModule](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-parsejsonmodule) は現行仕様から構成した。[データファイルの字句解析](../../../lean/Test262ModuleJSONLex.lean)では JSON に許されるエスケープだけを UTF-16 デコーダーに渡す。JSON の `"__proto__"` はアクセサーを呼ばず、同じ名前が二度あってもデータプロパティを更新する。[配列とオブジェクトの生成](../../../lean/Test262ModuleJSONData.lean)では親を最後に確保して子の参照を保持する。

[HostLoadImportedModule](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-HostLoadImportedModule) は同じ参照元と同等の要求に対して成功時に同じ結果を返すよう定める。異なる参照元からも同じ相対名のファイルを共有する点は、この一階層のテストホストの前提に含めた。[共有キャッシュ](../../../lean/Test262ModuleJSONWorld.lean)は名前付きの default import、名前空間、別モジュールが公開した値、動的な再読込みで同一の参照を返す。動的な読込みは名前空間が then を持たないことを確認し、[ジョブの証明](../../../lean/Test262ModuleJSONJobs.lean)で成功時と失敗時の通知先を区別する。

### プロトタイプ検索と構築の可否

[JSCert の Object.getPrototypeOf](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2583-L2596) は ES5 のためプリミティブを拒否する。現行の [Object.getPrototypeOf](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-object.getprototypeof) ではまずオブジェクトに変換するので、古い動作は [Reflect.getPrototypeOf](https://tc39.es/ecma262/2025/multipage/reflection.html#sec-reflect.getprototypeof) に近い。[二つの探索](../../../lean/ObjectLineage.lean)は通常のオブジェクトについて一致する。組み込みのプロトタイプと `constructor`、`Symbol.toStringTag` の取得にも同じヒープ上の対応を付けた。

[JSCert の構築処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2035-L2047)を参照し、引数の評価と構築可能性の判定、対象の実行を分けた。[BigInt と Symbol](../../../lean/Test262PrimitiveConstructGate.lean) はともに `[[Construct]]` を持つので、別のコンストラクターの NewTarget として指定できる。それ自身を new で呼び出すと、組み込み関数の先頭で NewTarget を検査して例外になる。

### デフォルト引数の direct eval

[JSCert の仮引数の初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1159-L1174)と[arguments オブジェクトの作成](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1305-L1340)を手掛かりに、現行仕様で加わった仮引数の式を[個別の環境](../../../lean/Test262AsyncEvalParamsScope.lean)で評価する。後続の仮引数は初期化前でも存在する。非アロー関数で仮引数に arguments がなく、引数に式があれば本体内の同名宣言にかかわらず暗黙の束縛ができる。直接の eval が `var arguments` を宣言しようとすると、代入より前に衝突する。

非同期関数は拒否された Promise を返し、非同期ジェネレーターはイテレーターを返す前に同期的に例外を投げる。暗黙の束縛に対する Node.js v25.2.1 の差は[独立に記録](../../../test262/eval-arguments.mjs)し、引数を明示した場合の一致件数とは分ける。

同期関数でも [明示した仮引数と暗黙の arguments](../../../lean/Test262SyncEvalParams.lean) を区別する。アロー関数は独自の暗黙の束縛を作らない。生成された 96 本のうち、明示した引数を持つ 32 本とアロー関数の追加 8 本は Node.js で一致し、暗黙の束縛がある 56 本は期待する SyntaxError が出なかった。

### Object.create の記述子変換

[JSCert の記述子収集と適用](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3427-L3558) は先に列挙可能な名前を与える。現行の [Lean 側の定義](../../../lean/ObjectCreate.lean) では自前キーを取得してから、各キーに到達した時点で列挙可能性を調べる。値の読み出しや記述子への変換で起きた作用を次へ渡す。例外が起きた場合もそこまでの変更を保存し、新しいオブジェクトへの定義は開始しない。エンジン固有の Error インスタンスの stack プロパティは仮定していない。

### シンボルの同一性

[ES5 のオブジェクトの生成](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086-L1104) は既存の値との区別を考える出発点になる。シンボルは ES5 以後の機能なので、[新しいシンボル](../../../lean/Test262SymbolPool.lean)、[登録済みのキー](../../../lean/Test262SymbolJournal.lean)、[組み込みのシンボル](../../../lean/Test262SymbolIdentity.lean) を明示的に区別した。同一エージェント内でレジストリを共有する一方、別の Realm のメソッドと例外のコンストラクターを区別する。

### 非同期関数を返すクロージャ

[JSCert の返り値と状態](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L447-L455) と [束縛された呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L4010-L4031) を参照し、関数の生成場所、引数、受け手の扱いを [Lean モデル](../../../lean/Test262AsyncReturned.lean) に取り入れた。アロー関数の外側の arguments と通常の関数が作る arguments の同一性を分ける。Promise の採用、ハンドラーの実行と完了通知を別の遷移に分け、対象プログラムのすべての分岐について停止までのジョブ数を証明する。

### 初期化した変数の読み出し

[JSCert の変数初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L156-L179) に合わせて、変数を登録する段階と値を書き込む段階を分ける。[Lean の実行関係](../../../lean/Test262UnicodeRun.lean) はエスケープを解釈した名前を UTF-16 のキーとして使う。初期化後にその名前を直接書いても、別の表記のエスケープで書いても同一のプロパティを読む。任意の新鮮で拡張可能な大域オブジェクトについて、書き込み履歴の検索が実際の環境からの読み出しに一致することを帰納法で示す。対象は重複のない宣言、小さい非負整数、値の等値検査と不一致時だけ例外を投げる条件文に限る。実行系側でも観測した引数列と大域プロパティの値・属性を調べる。

### private 要素に対する複合代入

[JSCert の代入規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v) の読み取り、右辺、演算、書き込みの順序を維持する。ES5 にない [PrivateGet と PrivateSet](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-privateget) は、インスタンスと宣言元クラスと名前の組でアドレスを決める。[Lean](../../../lean/Test262CompoundPrivate.lean) は代入メソッドと確認用メソッドの両方を解決し、setter が別のフィールドに記録した値まで検査する。

メソッドや setter のない getter に書き込むときは、正常に副作用なくプリミティブを返す任意の演算に置き換えても、同じ TypeError と同じ読み取り後の状態になることを [replace_erased](../../../lean/Test262CompoundPrivateErasure.lean) が示す。標準組込みが変更されず、通常の変換が成功することが前提になる。関数の文字列表現やべき乗の近似値が保存される場合にはこの補題を適用しない。

### 組込みメソッドの属性

[JSCert の new と instanceof](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1344-L1358) と例外処理を参照した。メソッドをその構文上のパスから一意に解決し、テストが期待する値に依存せず属性を取得する。現行仕様では組込みメソッドの length は書き込み不可で削除可能である。[ES5 インタプリタで未実装だった for-in](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2384-L2388) について、列挙可能なキーの任意の有効な列で length が現れないことを示す。自身の非列挙プロパティが同名の継承プロパティを隠す場合も扱う。代入の試行は [別の補助関数付きプロファイル](../../../lean/Test262MethodReadonly.lean) で実際の値と状態が変化しないことを調べる。

### 計算した specifier と動的 import

[JSCert の短絡と複合代入](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1455-L1534) を参照し、左辺参照を保持する段階と代入後に値を返す段階を分ける。動的 import の引数には代入式、短絡、限られたプロトタイプ変更、await と yield による中断も許す。各要求は独立した閉じたモジュールを一つだけ使い、呼び出し側の中断後にホストが応答する。競合する別のジョブはない。

[Lean の証明](../../../lean/Test262DynamicArgument.lean) は要求順で依存ファイルを消費し、自己再エクスポートを含むリンクとライブ束縛の読み取りを行う。最後に全 capability の履行、通知一回、空のキューと未処理拒否なしを確認する。VM は同じモジュールをリンク前に登録し、自己参照したレコードの同一性を検査する。呼び出し元から受けた動的な要求、ロード、評価を区別し、要求順が異なる場合や使われなかった依存がある場合は失敗になる。

### 前置・後置更新と論理代入

[JSCert の更新規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1090-L1118) は値の読み取りと書き込みで同じ参照を使う。現行の [Lean モデル](../../../lean/ObjectUpdateOrder.lean) は ToNumeric の結果に応じて Number と BigInt に分岐する。同じ入力で前置と後置の終状態は一致し、例外の場合には例外自体も一致する。後置が古い値を返すためにも書き込み成功が必要である。論理代入では短絡しなかったときだけ [NamedEvaluation](../../../lean/Test262CompoundName.lean) によって無名の関数やクラスに識別子名を付ける。

### 文字列の変換、getter と不正なサロゲート

[JSCert の通常変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1924-L1964) を参考に、[変換メソッドの検索](../../../lean/Test262StringGetterOrder.lean) と取得した関数の呼び出しを分ける。最初に @@toPrimitive を調べる。通常変換の二番目の取得は最初の呼び出しで更新された状態から始める。途中の getter が投げた場合は以後のアクセスを行わず、実行済みの副作用を維持する。SameValue の第 2 引数が変数なら第 1 引数の評価後にその変数を読む。

文字列データには孤立した UTF-16 サロゲートも許す。[修復の帰納的関係](../../../lean/ObjectStringUnicode.lean) に対して実装との同値性、長さの保存、正しい対の保存、修復後の整形式と冪等性を示す。trim 系は空白と行終端の判定を数値変換と共有し、サロゲートを削除しない。

### import の第 2 引数

[JSCert の引数評価](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1012-L1034) と [プロパティ取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1754-L1775) で状態の受け渡しを確認した。[EvaluateImportCall](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-evaluate-import-call) に従い、引数の評価中に中断したときと Promise を作った後で設定の検査に失敗したときを分ける。どちらもホストを呼ばない。拒否後の処理は複数のプログラム点で同一エラーの参照、集約 Promise のインデックス、通知と全ジョブの消化を確認する。

属性リストの構築では Proxy が返す ownKeys の順に、文字列キーの記述子を取得して列挙可能なものの値だけを読む。[同一ファイルの二つの要求](../../../lean/Test262DynamicOptionPair.lean) は独立の Promise を返すが、評価と名前空間は共有する。二つの解決順と最初の要素のジョブに対する二番目の応答の前後を扱う。JavaScript と JSON の依存名は対象の原文が使う二つに限定し、汎用の相対パス解決は広げない。

## 長い識別子列と Unicode の版

宣言の登録規則を適用する前に、[字句の復元](../../../lean/Test262UnicodeSpelling.lean)で原文と復号後の名前を結びつける。長い列は宣言単位で分け、各断片の文字列が区間の展開結果に一致することを証明する。結合の定理は任意の二つの区間列に成り立つ。宣言全体で順序を検査するため、断片の境界に重複があっても拒否する。ヘッダー、区切り、末尾も含め、断片から再構成した文字列をハーネスが原文と照合する。

Node.js の Unicode 16.0 と Lean 側の 17.0 は、追加された文字で結果が分かれる。8 ファイルで新規の符号位置を確認し、両モードの構文エラーを独立に記録する。この差はエンジンと一致した件数から除く。

## 呼出し直後の例外と既に開始した読込み

[JSCert の呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1012-L1034)が分ける参照、値、引数、呼出し可能性の順序を、[現行の EvaluateCall](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-evaluatecall) に合わせる。[import の結果に対する呼出し](../../../lean/Test262DynamicInvoke.lean) は同期的に TypeError を投げる。既に発行した要求は消えず、ホストが全件に応答すれば各 Promise は解決する。引数には空のスプレッドと、凍結された配列と raw を作るタグ付きテンプレートを含めた。

[複数回の import](../../../lean/Test262DynamicReuse.lean)では、要求ごとに確保する Promise と、評価後に再利用する名前空間とで同一性の条件が異なる。静的 import を含む Module では依存先の初期化を先に行い、同じ環境から動的要求に応答する。ハーネスは比較回数に加え、実際に比較されたオブジェクトの同一性も照合する。

## 文字列と更新式の変換

[JSCert の加算と変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1268-L1281) での変換順を踏まえ、[文字列構築](../../../lean/ObjectStringBuildLaws.lean) と [更新式の ToNumeric](../../../lean/Test262UpdateCoerce.lean) で例外を伝播させる。連結は先行する変換が例外なら後続に進まない。繰返しは空文字列でも長さの検査を行い、補充は目的の長さを満たすと補充文字列の変換を省略する。計算したプロパティの更新では同じ参照を読み書きに使う。

## 計算したキーの再利用

[JSCert の run_expr_access と run_expr_assign](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1902-L1928) は、アクセス時に文字列へ変換し、その参照を代入時に再利用する。現行の [GetValue と PutValue](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-getvalue) では、変換のタイミングが異なる。Lean の [Raw と Location](../../../lean/ObjectCompoundProperty.lean) で変換前後を区別する。単純代入の場合、[右辺の値を得てから](../../../lean/ObjectAssignmentProperty.lean) キーを変換する。複合代入や更新式では最初の読み取りで変換し、そのキーを保持して書き込む。エンジンが再変換した場合は、書き込みの有無を含めて[独立に検査する](../../../test262/key-conversion.mjs)。

## 正規表現の Unicode プロパティ

[JSCert の構文定義](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L631) では正規表現が保留されている。[Warblre の文字集合](https://github.com/LindenRegex/Warblre/blob/d4b0e226464650d6854987f6d64364a301659ea0/mechanization/spec/Semantics.v#L127-L152) と [繰り返し](https://github.com/LindenRegex/Warblre/blob/d4b0e226464650d6854987f6d64364a301659ea0/mechanization/spec/Semantics.v#L465-L534) を参照した。[ECMA-262 の CharacterSetMatcher](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-runtime-semantics-charactersetmatcher-abstract-operation) と [RepeatMatcher](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-runtime-semantics-repeatmatcher-abstract-operation) のうち、前向き、単一の文字集合、両端固定、1 回以上、キャプチャなしの条件では、最後の継続が成功する位置は入力末尾しかない。[Lean の Consume](../../../lean/RegExpProperty.lean) は UTF-16 列から実際に読める符号位置を一つ消費する。残りの長さが必ず減り、空文字列では成功できない。

[区間の証明](../../../lean/RegExpPropertyBlocks.lean) では単独の値と閉区間を列にし、個々の値が集合に属すること、またはすべてが補集合に属することを導く。上位・下位サロゲートが隣接して意図しない対を作る入力は拒否する。各文字の検査と文字列全体での成功を導き、途中の分割位置に関係なく同じ列になることを示す。ヘルパーに渡す各別名、診断用の文字列、配列中の桁と区切りは[原文の復元](../../../lean/RegExpPropertySpelling.lean)に含める。

Unicode 17.0 の表自体は証明の前提である。固定した版の UCD を生成元とし、CI では Node.js の Unicode 16.0 での集合に追加と削除を反映して表を再構成する。文字体系名の未対応と、既存の文字集合が変わった場合を区別する。後者は元のヘルパーが調べる順序で最初の差を取り出し、符号位置を含むエラー全文を照合する。

## 代入先の確定と後始末

[JSCert の run_expr_assign](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1911-L1928) は左辺の参照を得てから右辺を評価し、更新された状態で元の参照に書き込む。[ES2025 の代入](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-assignment-operators-runtime-semantics-evaluation) に従い、[Lean の環境レコード](../../../lean/ObjectAssignmentEnv.lean)でも参照は一度だけ作る。右辺が `with` のプロパティを消す場合や、直接の `eval` が同名の束縛を作る場合に差が出る。[比較用の定理](../../../lean/Test262AssignmentEnvCounter.lean)は同じ右辺の実行直後に名前を解決し直す仮定を置き、異なるヒープと最初の失敗メッセージを導く。V8 内部の実装は仮定していない。

[ES5 の try 文](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2236)では保留中の完了と新しい状態を分けて扱う。[分割代入の IteratorClose](../../../lean/ObjectAssignmentClose.lean) にもこの区別が必要になる。[§7.4.11](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-iteratorclose) では既存の throw を優先するため、`return` の取得で例外が発生しても最初の例外と取得中の副作用が両方残る。[順序の証明](../../../lean/Test262AssignmentOrder.lean)では、代入先の式の評価と最終的なキー変換を別の時点に置き、結果の `done` が真のときに `value` を読まないことも確認する。

## 文字列メソッドの観測

[JSCert の CheckObjectCoercible](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1646-L1653) と [Function.prototype.call](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3894-L3907) の境界を使い、引数の評価が完了した状態から [RequireObjectCoercible](../../../lean/ObjectStringRequire.lean) を実行する。null と undefined の場合は以後の処理を任意にしても同じ TypeError とヒープが得られる。[フックの呼出し](../../../lean/Test262StringHook.lean)は getter での例外、呼出し中の例外、メソッド内の this と arguments、戻り値の同一性を区別する。

[TC39 の変更 3009](https://github.com/tc39/ecma262/pull/3009) と [対応するテスト](https://github.com/tc39/test262/pull/4404) はプリミティブを渡したときのシンボル検索を変更する。[両版の診断](../../../lean/Test262StringEdition.lean)では各規則で何を読んだかを比較する。Boolean.prototype に `Symbol.match` を設置して `matchAll` を呼ぶ例は対象のキーが異なり、[両版で同じ実行](../../../lean/Test262StringProtocolUnrelated.lean)となる。

## 非同期の読込みと公開された Promise

[JSCert の配列要素の評価](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L815-L845)は左から順に状態を渡す。[for-await の検証](../../../lean/Test262DynamicStreams.lean)では配列の構築時に開始した読込みと、ループで結果を受け取った範囲とを区別する。途中で失敗すると、後続の読込みが完了しても要素を消費しない。非同期ジェネレータが二つある場合は要求の順序を各利用者について保ち、利用者間の順序は固定しない。[評価済みの失敗](../../../lean/Test262DynamicErrored.lean)は同じ例外を再利用する。

[ES2025 §8.2.3](https://tc39.es/ecma262/2025/multipage/syntax-directed-operations.html#sec-static-semantics-isconstantdeclaration) に従い、既定エクスポートの式には変更可能な内部束縛を用意する。[初期化の定理](../../../lean/Test262LiveEnv.lean)は、初期化前の ReferenceError、初期化後の読み取りとインポート名への書き込みの TypeError を同じ状態遷移から導く。[既定エクスポートが import 式の場合](../../../lean/Test262DynamicIndirect.lean)は公開された Promise と外側の読込みを区別する。ホストがいつ処理を完了させるかについて、実時間の上限は仮定しない。

## 文字集合と文字列集合

[Warblre の文字集合のコンパイル](https://github.com/LindenRegex/Warblre/blob/d4b0e226464650d6854987f6d64364a301659ea0/mechanization/spec/Semantics.v#L313-L359) を出発点にした。[CompileToCharSet](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-runtime-semantics-compiletocharset) で v フラグの文字列集合を扱うときは、集合演算の要素が符号位置の列になる。例えばキーキャップから数字を引いても、数字を先頭に含むキーキャップは残る。[Lean の集合演算](../../../lean/RegExpClassSet.lean)は単独の文字と [3 符号位置のキーキャップ](https://www.unicode.org/Public/17.0.0/emoji/emoji-sequences.txt) を区別する。[照合の同値性](../../../lean/RegExpClassMatch.lean)は長い候補から試し、後続の照合が失敗すると短い候補に戻る。末尾まで分割できることと照合器が成功することを両方向で証明している。

## getter で消える参照と super の削除

[JSCert の更新式](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1695-L1722)は左辺の参照を保持する。[差の検証](../../../lean/Test262EnvRedirect.lean)では getter が元のプロパティを削除した場合と、直接 eval が新しい束縛を作った場合を扱う。計算直後の状態を共通にし、書き込み前に再び名前を解決する仮定の下で、別の対象への書き込みと最初の観測差を導く。

[ES5 の削除](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L697-L745)を参考に通常オブジェクトと環境の処理を分けた。super は [ES2025 の評価順](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-super-keyword-runtime-semantics-evaluation) を使う。[未初期化の this](../../../lean/ObjectDeleteSuper.lean) で失敗すると、添字式に含まれる親コンストラクタの呼び出しを実行できない。初期化済みの this でも、super 参照の削除時にはオブジェクト化やキー変換より先に ReferenceError が発生する。

## 数値リテラルの表記と丸め

JSCert の [literal_number](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L90) は構文木の段階で数値を受け取る。[評価規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L768)はその値をプリミティブへ写し、[厳密等価の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1428-L1434)が比較を行う。

Test262 では区切り文字や指数記号の位置自体も検査対象になる。そこで [原文の読み取り](../../../lean/Test262NumeralLex.lean)、[区切りの導出](../../../lean/Test262NumeralSeparator.lean)、[基数の選択と丸め](../../../lean/Test262NumeralValue.lean)、[単項演算と比較](../../../lean/Test262NumeralCompare.lean)を分けた。厳格モードの旧式表記は字句の段階で除外する。十進数の係数は末尾のゼロの調整後に20桁以内、指数の絶対値は4096以内とし、超過は証明対象外にする。ゼロの符号は単項演算後の SameValue で観測できる。

## プロパティの探索と受け手

[JSCert のプロパティ参照](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L954-L980)と呼出しの段階を引き継ぎ、[super の環境探索](../../../lean/Test262SuperMethodScope.lean)ではホームオブジェクトと現在の this を別に保持する。アローと直接 eval は外側のメソッド環境に届き、通常の関数境界で止まる。[探索結果](../../../lean/Test262SuperMethodLookup.lean)と [getter やメソッドに渡す this](../../../lean/Test262SuperMethodReceiver.lean) を別々に検証する。派生コンストラクタで未初期化の this を使う場合は [計算キーの評価前に停止](../../../lean/Test262SuperUnbound.lean)する。

[JSCert の for-in](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2384-L2388) は未実装なので、正規表現のフラグが列挙されないことは [プロパティ記述子と列挙の関係](../../../lean/Test262RegexpFlagDescriptorRun.lean) から示した。対象は途中に変更がない通常の列挙に限る。ゲッターを取り出した呼出しは [call の引数の転送](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3895-L3907)を参考にし、内部スロットをもつインスタンスと組み込みプロトタイプとそれ以外を区別する。

[単項演算子の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1121-L1246)に沿って参照の削除と値への delete を分け、[動的 import の要求名](../../../lean/Test262DynamicUnaryOperand.lean)を求める。すべての要求を別々のエラーで拒否するホストでは、[拒否の到着順を任意にしても](../../../lean/Test262DynamicUnaryDelivery.lean)未処理の Promise が8件残る。要求名が同じものはエラーと Promise の同一性で区別する。これはホストの条件に依存する診断である。

## 二項演算子と分割した証明

[JSCert の抽象等価比較と大小比較](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1556-L1655)では、比較の向きとオペランドをプリミティブに変換する順序を分けている。[Lean の比較規則](../../../lean/ObjectRelational.lean)も左の変換が終わったヒープで右を変換する。たとえば `x > y` の判定に `y < x` を使っても、副作用を起こす変換の順序は変わらない。左で例外になれば右を変換しない。双方の式を評価する順序は[別の規則](../../../lean/Test262BinaryEval.lean)で決まる。

ES5 の範囲を越える [Number と BigInt の比較](../../../lean/Test262BinaryOrder.lean)では、有限値を最小の正の非正規化数の整数倍で表して比較する。文字列と BigInt の比較で数値として読めない場合と、変換自体が例外で終わる場合を分ける。NaN を含む大小比較は四つの演算子のいずれでも偽になる。[符号付きビット演算](../../../lean/Test262BinaryBits.lean)は任意の桁について符号拡張も含めて示す。

数百のシフト式を並べた Script の検査では、字句解析後のバイト列と構文解析後のトークン列が、次の区間に渡す入力と一致することを各区間で確認する。次の文の先頭と改行情報を保つため、末尾に `else` があるときに条件文を誤って切り離せない。[結合定理](../../../lean/Test262BinaryFrame.lean)は仮の境界をまたいだ宣言の初期化と実行の履歴を復元する。各区間が同じ初期状態に戻るという仮定をカーネルが検査できる場合に限定し、通常の Script と同じ `BinaryScript.Pass` を得る。

### 同じ長い文字列を比較する場合

JSCert の[厳密等価](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPreliminary.v#L154-L163)は型を比べた後に同じ型同士の比較を呼び、[厳密不等価](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1681-L1685)は結果を反転する。[Lean の証明](../../../lean/Test262LongLiteral.lean)では、二つのリテラルを同じ文字列から復元できることを原文全体の等式で検査する。単一引用符と逆斜線、改行を含まない ASCII 部分は 512 バイトごとに検査し、連結しても字句の値が変わらないことを示す。続く文字と改行の情報は境界を越えて渡す。任意の UTF-16 列を穴に置いても同じ式が構文解析でき、その列を代入後に読み戻すと厳密不等価が偽になることを示す。ハッシュの一致を文字列の等価性の根拠には使わない。

## 継承と例外の優先順位

[束縛されたコンストラクター](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1105-L1113)の引数列を手がかりに、[暗黙の派生コンストラクター](../../../lean/Test262ClassDefault.lean)では最終的な引数と `newTarget` を追跡する。クラスの既定の引数転送では配列のイテレーターを呼ばない。[継承元](../../../lean/ObjectClassHeritage.lean)が構築できない関数であれば、`prototype` の取得まで進まない。通常の代入なら継承した setter に届く状態でも、[メンバーの定義](../../../lean/ObjectClassDefine.lean)は自身のプロパティを作る。

[JSCert の finally](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L690-L731)は後始末に入る前の完了とその時点の状態を保つ。[IteratorClose](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-iteratorclose)には投げられた例外を優先する規則がある。[同期から非同期への変換](../../../lean/Test262AsyncFromSyncAdapter.lean)では `done`、`value` の取得、値の Promise への変換と拒否時の処理を分ける。返る値に対する後続の反応と委譲先の再開は、それぞれ該当するジョブを取り出してから実行する。

[while の処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2079-L2097)に従って、ループから抜けたときにも最後の代入を保持する。[時刻を読むモジュール](../../../lean/Test262DynamicClock.lean)では、読み値が有界かつ単調なとき、正常に終了することと、経過時間がいずれ 100 ミリ秒を超えることの同値を示す。読み値が固定された場合の非終了と、後退した場合に検査が失敗する例も区別する。この証明はホストの時計に条件を置くため、通常の達成件数から外している。

## 関数のソースと変換中の状態

[JSCert の通常の既定値変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L277)では、最初のメソッドの実行後に得た状態から次の候補を探す。Lean の[演算子の変換](../../../lean/Test262BinaryConversion.lean)でも、最初の呼び出しで変更された束縛や投げられたオブジェクトの同一性を保持する。独自の `Symbol.toPrimitive` がプリミティブを返さなければ通常変換に進む前に例外となる。

[ES5 の参照処理系で未実装の関数文字列化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2874-L2877)には、[現在の規定](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-function.prototype.tostring)のうちソースを公開するホストの場合を使う。字句解析で読み取った[元の範囲](../../../lean/Test262BinarySource.lean)を使い、空白と改行を保存する。文字列リテラル、コメントや入れ子の波括弧を含む関数については、この手段で文字列化を証明しない。

[JSCert の Script 開始処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2982-L2987)では、宣言の登録が本文の実行に先行する。関数宣言を含む長い例には[構文までの結合則](../../../lean/Test262BinarySequence.lean)を使う。次の文の先頭が一致する任意の後続入力で、各区間が残す文字列とトークン列をカーネルが検査する。通常と strict の両方で構文を復元した後、各モードでファイル全体に対する宣言の登録と実行を行う。途中でヒープを初期化する必要はない。

## 非同期ジェネレーターの生成と再入

[ES5 の通常の構築](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1086-L1098)で `prototype` がプリミティブなら、あらかじめ用意したプロトタイプが使われる。[複数の Realm を使う構築](../../../lean/Test262AsyncConstructForeign.lean)は [GetPrototypeFromConstructor](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-getprototypefromconstructor) に沿って `newTarget` の Realm を選ぶ。動的な関数生成は文字列のコンパイルを許すホストを仮定する。仮引数の構文エラーと、生成後に本体を実行して生じる完了を区別する。

[代入式の完了値](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1497-L1532)は拒否を扱うハンドラーの戻り値にも影響する。[要求と Promise ジョブ](../../../lean/Test262AsyncReentryQueue.lean)には別の待ち行列を使う。yield の時点で待機していた要求を処理する順序と、ハンドラーのジョブが後から走る順序の両方を検査する。

## 数値演算と文字の変換

[Number の累乗](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-exponentiate)は、符号付きゼロ、無限大、NaN、負の底と非整数の指数など、仕様が結果を固定する場合を扱う。[判定の同値性](../../../lean/Test262NumberExponent.lean)は、結果が得られない入力が仕様の近似処理に渡る領域と一致することを示す。奇数かどうかは有限値の共通分母を用いて判定し、負の奇数も含む。

[文字列への変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1616-L1625)が正常に終わった後の大文字と小文字の写像には [Unicode 17 の既定の変換](https://www.unicode.org/versions/Unicode17.0.0/core-spec/chapter-3/)を使う。ギリシャ語のシグマの形を選ぶときは、[変換前の列](../../../lean/ObjectStringCaseContext.lean)を両側にたどる。写像を与える UCD の内容は前提とし、圧縮区間の整合性、UTF-16 の復元、出力長の条件を Lean 側で検査する。

## 数値への変換と基数

[JSCert の ToNumber](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L287-L294) は、オブジェクトを数値ヒントでプリミティブにした後、[文字列の場合](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPreliminary.v#L87-L94)に [JsNumber.from_string](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L33) を呼ぶ。ここでは [StringNumericLiteral の規則](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-tonumber-applied-to-the-string-type)を [UTF-16 列に対する判定](../../../lean/Test262NumericTextRules.lean)として持ち、[式の評価](../../../lean/Test262BinaryNumericInput.lean)と結び付ける。ソースの `1_000` は区切りを取り除ける。文字列中の U+005F は空白除去、符号、小数点、基数接頭辞、指数部のどれを通っても残る。[変換を拒否する文字の定理](../../../lean/Test262NumericInvalid.lean)により、U+005F や U+180E を含む文字列は数値として解釈できない。1,024 コード単位以内なら、任意の開始ヒープで `Number(s)` と `+s` が NaN になり、`isNaN(s)` は true になる。変換の予算外では判定を保留する。

[JSCert の Number.prototype の証明分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5483-L5498)で `toString` は成功した実行を持たず、`valueOf` は受け手を調べる。[借用メソッドの検証](../../../lean/Test262BoxedTransfer.lean)では、代入または `Object.defineProperty` で関数の参照を移した後、受け手に必要な内部スロットがなければ、任意の後続処理に対して TypeError を示す。

[基数の検証](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html#sec-number.prototype.tostring)は値の表記に先立つ。[数値の一桁表記](../../../lean/Test262RadixDigit.lean)では正の整数が基数より小さいときの最小桁数を示す。[二重ループ](../../../lean/Test262RadixAlphabet.lean)の内側の上限は外側の基数に依存する。基数 11 から 36 に対する英字の全 351 組で、文字列との一致はコード単位に足す差が 87 であることと同値になる。

[ES5 の変換順](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L276)に [Symbol.toPrimitive の検索](../../../lean/ObjectExoticPrimitive.lean)を加えた。[例外を投げる引数](../../../lean/Test262RadixPoison.lean)では値がゼロ、NaN、無限大でも同じ順で `valueOf` に到達する。同じオブジェクトを再利用する列では、成功した各例外検査につきヒープに一つ新しい例外オブジェクトが増え、変換の記録に読み出し二回と呼び出し一回が加わる。前の例外や引数は残り、例外のコンストラクターは継承を通じて読める。

## フィールドと公開プロパティの境界

[JSCert のプロパティ定義](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L404-L446)を起点に、[公開フィールド](../../../lean/ObjectClassProxy.lean)では通常オブジェクトと Proxy に対する定義を分ける。トラップの受け取る記述子、対象の変更、戻り値の検査を順に扱い、途中で投げられた場合も先行する変更を保持する。一方、[非拡張オブジェクトへの private フィールド追加](../../../lean/Test262ClassPrivateClosed.lean)は [ES2025 の PrivateFieldAdd](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-privatefieldadd) に従う。固定した二つの原文は後の提案に対応するため、最初の例外検査が失敗する根拠を記録し、進捗の分子から外す。

## ジェネレーターと Promise 反応の順序

[非同期ジェネレーターの検査](../../../lean/Test262AsyncYieldTicksPost.lean)では、比較する配列を任意に変えても比較反応の直前までの履歴が同じであることを示す。通常の終了と明示した `return undefined`、`yield` と `yield*` で読み取る `then` と `return` の順を検査する。Node.js 側は比較の瞬間と完了通知を観測する。ジョブ数は Lean のキューの実行から導く。

## 文字列の添字と通常のプロパティ

[JSCert の String 用 GetOwnProperty](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1401-L1422) は通常のプロパティを先に調べ、見つからないときに文字列の添字を解釈する。添字には当時の ToInt32 と絶対値を使っていた。[2025 年版の StringGetOwnProperty](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-stringgetownproperty) は [CanonicalNumericIndexString](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-canonicalnumericindexstring) を使う。

[Lean の添字規則](../../../lean/ObjectStringExotic.lean)では、長さが 2³²−1 以下なら範囲内の非負整数の十進表記に一致することと、添字の判定が成功することの同値性を示す。負のゼロの数値をキーに変換すると `"0"` になる。文字列 `"-0"` は添字から外れる。添字が指すのは UTF-16 の 1 符号単位で、読み出した値は列挙可能、書き換えと削除は不可となる。[通常のプロパティと共存する場合の証明](../../../lean/ObjectStringEntries.lean)で、既存のヒープ表現に接続した。

## Temporal の関数とコンストラクター

[JSCert の組み込み関数の初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInit.v#L84-L101)は呼び出し専用の関数と構築可能な関数を分けている。[Temporal の初期表](../../../lean/Test262TemporalAPI.lean)もこの区別を保つ。引数の個数は [TC39 の仕様](https://tc39.es/proposal-temporal/)で最初の任意引数より前にある仮引数から求める。`isConstructor` の内部で行う Reflect.construct と直接の `new` では、どの引数の構築可能性を調べるかが異なる。[証明](../../../lean/Test262TemporalNew.lean)では両方を同じメソッド表に対して個別に解決した。呼び出しと構築のどちらも対象メソッドの本体には入らない。

## Temporal の内部スロットと例外

[JSCert の String.prototype.valueOf の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L4487-L4501)と[実行器](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2728-L2742)は、受け手がプリミティブかオブジェクトかを分け、後者では内部クラスを確認する。Temporal は ES5 より後の機能であり、[TC39 の仕様](https://tc39.es/proposal-temporal/)にある初期化済みの内部スロットを[受け手自身の ID で調べる](../../../lean/ObjectTemporal.lean)。同じ名前の通常のプロパティや親の内部スロットは結果に影響しない。

[仕様の抽出器](../../../test262/temporal-api.mjs)は、2026 年 12 月 21 日版の 193 個の手続きが引数処理より先に受け手を検査し、8 個の `valueOf` が無条件に TypeError を返すことを確認する。仕様本文とモデルを結び付けるこの検査は JavaScript で行う。Lean が証明するのは、[宣言と関数取得](../../../lean/Test262TemporalBrandRealm.lean)から[引数の評価と配列の読み出し](../../../lean/Test262TemporalBrandArgument.lean)を経て、[呼び出し列](../../../lean/Test262TemporalBrandCalls.lean)が定められた順で例外を起こすことである。受け手の検査時点のヒープは保持され、先に作成したオブジェクトが消えない。例外を投げる段階を取り違えないよう、生成時にエラーとなる入力は対象から除く。

## ISO 文字列と RangeError の観測

JSCert の [build_error と run_error](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L79-L88) は、新しいオブジェクトを割り当て、その場所を例外として返す。[プロトタイプへの探索](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L214-L229) は自身のプロパティがないときに続く。Test262 の [assert.throws](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/harness/assert.js#L111-L137) が例外の constructor を比較するため、[例外の証明](../../../lean/Test262TemporalInvalidRealm.lean) は両者をつなぎ、同じ実行環境の RangeError が継承した読み取りで返ることを示す。メッセージとスタックは観測対象に含めない。

ES5 にない日時の変換は [Temporal の文法と ParseISODateTime](https://tc39.es/proposal-temporal/#sec-temporal-parseisodatetime) に従う。注釈の外側で数えた小数桁数、符号、負の拡張年ゼロ、タイムゾーンとカレンダーの注釈、UTC 指示子の許可を[必要条件](../../../lean/ObjectTemporalParse.lean)として表現した。条件違反なら、それ以降の処理を表す任意の継続に対して例外が先に確定する。成功する文字列の十分条件はこの定理からは得られない。

[比較の評価順序](../../../lean/Test262TemporalInvalidOperand.lean) は、引数式の評価と、呼び出し先での左から右への変換を区別する。正常な値が第一引数の場合は、その変換が正常終了した後に第二引数のエラーを検証する。テストの説明文と式が矛盾した場合も実際の式を用いる。補足用の対照例は Test262 の網羅率に加算しない。

## 反復中の記憶域の変更

JSCert では [配列の長さを短くする操作](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L357-L403)が添字プロパティを順に削除する。可変長バッファーには、バイト列と同じバッファーを参照する複数のビューがある。[Lean の反復規則](../../../lean/Test262ForOfResize.lean)は伸縮のたびに残る接頭部とゼロ初期化される範囲を記録し、次の要素を取り出す直前にビューの状態を読み直す。範囲外のビューに対する TypeError と、長さがゼロのまま正常に終了する場合を区別する。

## 反復ごとの環境と解放

JSCert の [環境レコードの読取り](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L758-L771)は宣言済みで未初期化の束縛を区別する。[現在の字句環境](../../../lean/Test262ForOfUsingIteration.lean)では初期化前の読取りは通常の Script でも ReferenceError になる。2026 年 12 月 23 日の草案に基づく [リソースの解放](../../../lean/Test262ForOfUsingDispose.lean)では、各周回で作る新しい束縛、メソッドの呼出しと待機、次の周回への遷移を逐次記録する。[非同期の観測](../../../test262/for-of-using-draft.mjs)で外部から確認できる回数と、Lean の履歴に残る内部の呼出し回数を分ける。

## 列挙と引数の読取り

JSCert の [文の実行規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2384-L2388)では、`stat_for_in` と `stat_for_in_var` は未実装になっている。[Lean の規則](../../../lean/ObjectForInCursor.lean)ではオブジェクトごとの候補キーと訪問済みキーを区別する。列挙不可の own プロパティも訪問済みに入れるため、同じ名前の継承プロパティを隠す。変更のない通常オブジェクトについては、[全体の列挙結果](../../../lean/ObjectForInTotal.lean)を最初に見つかる記述子の属性と照合する。列挙開始後に対象へプロパティを追加した場合は[個別の定理](../../../lean/ObjectForInAddition.lean)で扱う。[列挙順の検証](../../../lean/Test262ForInOrderBridge.lean)では、変更がない場合の各ステップと既存の列挙関係が同値であることを示した。再定義と削除後の再作成を区別し、ループ中に追加したキーがオブジェクトに残ることも検査する。

JSCert の [通常のプロパティ取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L168-L185)は、検索で見つからない場合の undefined と、取得の過程で生じる効果を区別している。[Temporal のオプション](../../../lean/Test262TemporalOptionsObject.lean)では引数のオブジェクトを実際に確保し、継承元に対象プロパティがないという前提の下で、指定した値と省略した値のそれぞれについて Get を導く。[読取りの順序](../../../lean/Test262TemporalOptionsTrace.lean)は、文字列の変換で生じる例外と、変換済みの値の組合せに対する検査を分けて記録する。

### 値の変換とエラーの順序

[JSCert の object_default_value](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L284)では、Get 直後の状態で呼び出し可能性を確認し、メソッドの返り値がプリミティブなら変換を終える。現行の [ToPrimitive](../../../lean/ObjectExoticPrimitive.lean) はその前に `@@toPrimitive` を取得する。[Temporal の先行引数](../../../lean/Test262TemporalTypesOperands.lean)では、オプションを検査する前に必要な変換と、そこで発生し得る例外を記録する。例えば `day` に負数を渡すと値の変換が失敗するため、オプションの型検査へは到達しない。各例外の種類は、生成したオブジェクトの継承された `constructor` からも確認する。

[Temporal の無限大の検査](../../../lean/Test262TemporalInfinityCall.lean)では `valueOf` への呼出しを記録し、例外の後に別のフィールドへ進めないことを示す。一方、[数値を時刻そのものとして渡す場合](../../../lean/ObjectTemporalLike.lean)は、オブジェクトの取得処理と ISO 文字列の解析を継続として渡す。どちらをどう定義しても、すべての Number は同じヒープで TypeError になる。[引数がオブジェクトの場合](../../../lean/Test262TemporalNumericEntry.lean)は、まず `timeZone` を読み UTC を確定し、その後で `plainTime` の値にこの定理を使う。

### ループの停止と例外時の状態

[JSRef の for 文](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2237-L2279)は初期化、条件、本文、更新の順に状態を渡す。参照版の [run_stat_for_loop_correct](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5814-L5840) は `Admitted` で終わる。Lean では[遷移規則](../../../lean/Test262ClassicForMachine.lean)から、[終了に必要な最小ステップ数と結果の一意性](../../../lean/Test262ClassicForCost.lean)を証明する。有限の予算を使い切ったことから非停止を推論することはできない。[非停止を示す十分条件](../../../lean/Test262ClassicForProgress.lean)には、各反復が状態の不変条件を保ちながら次の反復へ進むことを用いる。

[ラベルのある入れ子](../../../lean/Test262ClassicForLabel.lean)では各ジャンプを受け取るループを識別する。[例外を捕捉する場合](../../../lean/Test262ClassicForTrapRun.lean)は [JSRef の catch 処理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2227)と同様に、例外が発生した時点のストアを引き継ぐ。例えば前置インクリメントを評価してから投げたときは、捕捉した値と更新後の変数の両方を検査する。

[反復子の直接取得](../../../lean/ObjectIteratorDirect.lean)でも、プロパティを取得した状態を次の操作へ渡す。`next` の取得と呼出しの間にヘルパーが返る場合がある。[要求された値を取り出す規則](../../../lean/ObjectIteratorDemand.lean)では、読み飛ばす要素の `done` が偽でも `value` を評価しない。これにより両方の getter が異なる例外を投げ得る場合も区別できる。

[可変長バッファ上の for-in](../../../lean/Test262ForInResize.lean) は別途診断として記録する。[ES2025 の EnumerateObjectProperties](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-enumerate-object-properties) は整数添字付き特殊オブジェクトに通常の列挙順を要求しない。原文の期待する順序とは異なる許容例もあるため、実行エンジンの観測が期待値と一致しても証明済み件数には加えない。

### クロージャーが参照する環境と呼び出し時の値

[JSCert の関数式](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1931-L1934)では作成時の環境を保持する。[反復ごとの束縛](../../../lean/Test262ClassicForCellsCell.lean)は同じアドレスを共有する関数から書き込みが見えること、次の反復にコピーされた後は新しいアドレスを更新することを区別する。[CreatePerIterationEnvironment](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-createperiterationenvironment) を実行する位置には [continue と finally](../../../lean/Test262ClassicForContinue.lean) の順序が関係する。

[JSCert の関数への進入](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2585-L2609) は strict とそれ以外を区別する。[置換関数](../../../lean/Test262RegExpThisBinding.lean)には同じ undefined を渡しても、内部で得る `this` が変わる。引数を外部に保存する場合には、[呼び出しごとのオブジェクト](../../../lean/Test262RegExpArgumentsFrame.lean) を追跡する。名前付きキャプチャーを最後に渡す条件は [ECMA-262 の Symbol.replace](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-regexp.prototype-%symbol.replace%) による。

### 時刻の丸め

日付時刻の演算には [Temporal の RoundTime](https://tc39.es/proposal-temporal/#sec-temporal-roundtime) を使う。ES5 の数値演算をそのまま適用すると、ナノ秒単位の座標で整数の精度が失われる。[丸めの証明](../../../lean/ObjectTemporalRoundInterval.lean)では任意の正の刻みに対して入力をはさむ隣接する倍数を求め、絶対時刻と差のそれぞれに適用する。[オプションの読取り](../../../lean/Test262TemporalRoundOptions.lean)は通常オブジェクトに対する取得規則を再利用する。各回で新しい引数オブジェクトを作り、指定しなかったプロパティもプロトタイプまで調べる。

[期間の丸め](../../../lean/ObjectTemporalRoundWindow.lean)では実際の暦から境界を作る。月や年の長さは一定でないため、起点を整数単位ずつ移して得た隣接する二つの日時が目標を挟むことを検査する。[NudgeToCalendarUnit](https://tc39.es/proposal-temporal/#sec-temporal-nudgetocalendarunit) を参照し、起点からの方向と各境界までの距離を分けて証明した。`since` では丸めの向きを反転し、最後に符号を戻す。[表示に使う各フィールド](../../../lean/ObjectTemporalRoundDuration.lean)から元の符号付き量を復元できることも確認する。

### 例外の後に残る状態

JSCert の [throw、catch、finally の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L674-L727) と [処理系](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2227) を参照した。[Lean の規則](../../../lean/Test262ThrowValueControl.lean)では、保留している終了理由とストアの変化を独立に追う。`finally` が正常終了した場合、その中の書き込みは残り、呼び出し元には元の終了理由が届く。[入れ子のループ](../../../lean/Test262TryLoop.lean)では、同名の catch 変数の有効範囲も追う。捕捉された失敗を成功と数えないため、テストの失敗回数は終了理由とは別に検査する。

### Date の内部スロット

JSCert の [初期化](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInit.v#L489-L500) は `Date.prototype` の登録を保留している。[Number の valueOf](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2788-L2803) ではレシーバの検査と内部値の取得が分かれている。これを参考に、[Date の入口](../../../lean/ObjectDate.lean)ではスロットの有無を `Option Epoch` で表した。`none` ならその後の処理が何であっても引数の変換前に TypeError になる。`some .invalid` は NaN を持つ Date なので、その後の手順は各メソッドが決める。

[日付の分解](../../../lean/ObjectDateCalendar.lean)は UTC でのミリ秒を Temporal のナノ秒に変換し、暦の妥当性と逆変換を検査する。月番号は Date が 0 起点、Temporal が 1 起点である。[現在時刻の観測](../../../lean/Test262DateGetter.lean)は各読み取りに有効な任意の値を許す。ローカル時刻の演算について、いまの検証条件は UTC に固定したホストである。

### 引数の変換中に同じ日付が書き換わる場合

JSCert の [object_default_value](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L284) はメソッドを呼んだ後の状態を次の処理に渡す。Date ではこれに加えて、呼び出す前に読み取った時刻をローカル変数に保存する必要がある。[setFullYear](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html#sec-date.prototype.setfullyear) と [setUTCFullYear](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html#sec-date.prototype.setutcfullyear) の双方で、年の引数を数値に変換する前に時刻を取得する。

[Lean の更新規則](../../../lean/ObjectDateUpdate.lean) は、保存した時刻から計算した値を、変換の副作用を反映済みのヒープへ書き込む。外側が書き込まずに終了する分岐では、内側の変更が残る。[同一レシーバへの再入](../../../lean/Test262DateMutation.lean) と [複数の更新の合成](../../../lean/Test262DateSetter.lean) を分けて証明した。[実測](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52217998806)では、Node.js 25.2.1 と 26.15.1 が年の変換中に変更された時刻を採用する例が4件あり、[個別の観測](../../../test262/date-reentry.mjs)で両方のバージョンを追跡する。

### 変換順序とログの観測

日付が無効な場合にも、引数を左から右に数値へ変換する。JSCert の [object_default_value](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L284) に沿って呼び出しの前後を別の状態にし、[引数のオブジェクト](../../../lean/Test262DateOrderHooks.lean)と関数を別々に確保する。同じ変数を繰り返し指定すると同じ関数が複数回呼ばれる。証明では[配列への書き込み](../../../lean/ObjectIteratorAppend.lean)を反映した後に[長さと各添字を読む](../../../lean/Test262DateOrderObserve.lean)。最後に元の日付の内部スロットを読む。配列は初期状態のプロトタイプを持ち、添字に対する継承セッターがない範囲を扱う。

### Error のメッセージ

JSCert の [Error の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L4648-L4664) はメッセージの文字列変換を含む。[参照処理系の build_error](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L79-L84) は `undefined` 以外の変換を保留している。[Lean の実装](../../../lean/Test262TryErrorsAllocate.lean)では変換が副作用を起こさないプリミティブを扱い、作成したオブジェクトから `name` と `message` を順に読む。メッセージにオブジェクトを渡す拡張には、文字列変換中の再入と例外を扱う別の証明が必要になる。

### 正規表現の照合開始位置

JSCert の [文字列の添字アクセス](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5099-L5111) と [配列の構築](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L795-L842) は、照合結果を観測する側の手がかりになる。ES5 より後に加わった Unicode モードでは、照合器への入力と結果に使う UTF-16 の添字を区別する。特に `lastIndex` がサロゲートペアの途中にあるとき、[両規則の計算](../../../lean/Test262RegExpPairEdition.lean) は同じ開始状態から実行し、結果の文字列、照合範囲、終了時の位置を別々に検査する。版による違いは通常の達成率に含めない。

### 年を順に調べるループ

JSCert の [for の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L351-L425) と [参照実装](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2237-L2278) は条件、本文、更新式のそれぞれが残した状態を引き継ぐ。[Lean の回数付きループ](../../../lean/ObjectCountedLoopRun.lean) は、本文がカウンターを書き換えず正常終了する場合に、各回の不変条件と有限区間の検査を停止証明に使う。Script の `var` が作るグローバルプロパティ、数値の比較、加算が正確に表現できる範囲を明示する。

[暦のテスト](../../../lean/Test262TemporalYear.lean) は入力の配列を一度だけ作り、同じ配列に `includes` を繰り返す。各年で新しい引数オブジェクトと日付を作り、継承された getter に日付自身を渡す。日付を返すホストのモデルには [ICU のインド暦](https://github.com/unicode-org/icu/blob/release-78.1/icu4c/source/i18n/indiancal.cpp)、[コプト暦とエチオピア暦の共通部分](https://github.com/unicode-org/icu/blob/release-78.1/icu4c/source/i18n/cecal.cpp)、[ペルシャ暦](https://github.com/unicode-org/icu/blob/release-78.1/icu4c/source/i18n/persncal.cpp)、[イスラム暦の算術方式](https://github.com/unicode-org/icu/blob/release-78.1/icu4c/source/i18n/islamcal.cpp) の式を使う。対象年と地域を限定している。証明したのはこのモデルでの結果で、ICU の各実装自体の正しさは含まない。

### 正規表現のグループ内での大文字小文字の同一視

JSCert の [組み込みコンストラクターの証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L2697-L2704) では RegExp が対象から外れている。ここでは [ECMA-262 の UpdateModifiers](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-updatemodifiers) を使い、グループの内側に渡すフラグと、後続の照合で使うフラグを分けた。[文字の正規化](../../../lean/ObjectRegExpCanonical.lean) は ASCII、長い s、ケルビン記号に限定する。[二つの処理系を使う検査](../../../test262/fold-versions.mjs) ではパターンと入力を入れ替えた場合も調べる。

### 反復の途中でバッファの長さが変わるとき

JSCert の [for 文の正しさ](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3785) と [push の正しさ](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L4933) を参考に、コールバックに渡した状態と配列への追加を実行順に記録する。ES5 の規則からは、バッファの縮小で固定長ビューの先頭まで範囲外になることは導けない。[Lean の反復モデル](../../../lean/Test262IteratorResizeCallback.lean) はメソッド開始時に反復上限を固定し、各添字について現在のバッファからアクセス可否を計算する。たとえば縮小後の `findLastIndex` は欠けた添字を `undefined` として観察し、`reduceRight` は同じ添字を飛ばす。Node 側も元のソースを一度そのまま実行し、別の realm でサイズ変更前後のバイト数と実際のコールバック列を比較する。

### 右辺の実行で削除された変数の書き込み先

JSCert の [変数宣言の三段階の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L172-L189) は、識別子から得た参照を保管し、右辺の評価後に同じ参照で書き込む。[オブジェクト環境の更新](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L874-L884) はその環境のオブジェクトに値を渡す。

現行の [変数宣言](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-variable-statement-runtime-semantics-evaluation) でもこの順序を使う。[Lean の証明](../../../lean/Test262WithCaptureMutation.lean) は `with` のオブジェクトから右辺がプロパティを削除しても、初期値によらず同じオブジェクトに `true` が再作成されることを示す。外側の変数は `undefined` を保つ。

厳格なコールバックが捕捉した環境では、[SetMutableBinding](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records-setmutablebinding-n-v-s) が書き込み時にプロパティの存在を再確認する。[整数添字の判定](../../../lean/Test262WithTypedIndex.lean) で `NaN` は無効なので、プロトタイプの Int32Array から同名のプロパティは継承されない。[実行結果](../../../lean/Test262WithTypedRun.lean) は厳格な関数で ReferenceError、非厳格な文で正常終了になり、どちらのバッファも元の全バイトを保持する。

[GitHub Actions](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52250697479) の Node.js 25.2.1 と 26.15.1 では、前者の変数宣言で外側に `true` が入り、後者の厳格なコールバックで TypeError が発生した。[観測処理](../../../test262/binding-resolution.mjs) は原文と調査用の対照を別の realm で実行する。証明と実装観測の両方が一致した件数にはこの 2 件を含めない。

### すでに例外があるときの AsyncIteratorClose

JSCert の [try 文の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L685-L728) は、実行中の状態と保留中の完了値を分けて持つ。非同期イテレータを閉じる場合も、どの例外を外側へ渡すかを判定するまで元の完了値を保持する。[Array.fromAsync](https://tc39.es/ecma262/2026/multipage/indexed-collections.html#sec-array.fromasync) の変換関数が失敗すると、[AsyncIteratorClose](https://tc39.es/ecma262/2026/multipage/abstract-operations.html#sec-asynciteratorclose) は `return` を呼び、返された値を await する。その結果も拒否なら、呼び出し元に元の例外を伝える。

[keeps_payload](../../../lean/Test262AsyncIteratorCloseReturn.lean) では任意の拒否理由について、結果の Promise と既存の全購読者に渡る値が同じであることを示す。[pending_all](../../../lean/Test262AsyncIteratorWaitSpin.lean) では、外部から解決されるまでの待ち時間を、他の仕事がないキューに対する任意の有限回の中断として表す。二重の拒否を試す [実装観測](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52252221768) は完了しなかった。時間制限に達した事実からプログラムの停止性は判断できない。

### eval の宣言に失敗したときのグローバルオブジェクト

JSRef は [関数を一件ずつ作って束縛を書き込み](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1176-L1210)、[関数宣言をすべて処理してから変数宣言に進む](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1305-L1319)。この順序では、二つ目の関数宣言で失敗したときに一つ目の関数が残り得る。先に書いた `var` が残る現象はこの順序だけでは説明できない。

ES2025 の [EvalDeclarationInstantiation](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-evaldeclarationinstantiation) は、関数と変数の宣言が可能かを先に検査する。標準のグローバルオブジェクトの [NaN](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-value-properties-of-the-global-object-nan) は再定義不可、書き込み不可であり、同名の関数を作れない。[Lean の判定](../../../lean/Test262EvalPreflightGate.lean) はこの規則に従う。検査で失敗すると、先に書いた関数や変数もグローバルオブジェクトに追加されない。この結論は、一般の副作用を例外時に取り消せることを意味しない。

[GitHub Actions の Node.js 25.2.1](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52294659456) では、直接 eval 2 件と間接 eval 2 件の計 6 実行で、先行する関数または値が `undefined` の変数が残った。[観測処理](../../../test262/eval-publication.mjs) は、原文の失敗を確認した後、別の realm で失敗した比較の引数とプロパティ記述子を照合する。後続の宣言が存在せず、NaN の値と属性が変わらないことも要求する。4 件は実装との一致件数から除外する。

## 参照実行器と Promise の対応

[JSRef の正しさ定理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5927-L5947) は、呼び出す実行関数についての仮定を明示し、返された結果の導出を与える。ES5 の範囲に Promise はない。ここでは、実行器と別に導出規則を定義し、呼び出し先に対する証明責任を分離する考え方を使った。

[規則](../../../lean/Test262PromiseSpec.lean) は Promise の番号から状態への部分関数、未処理の拒否を示す述語、順序のある反応待ち行列を使う。[実行器](../../../lean/Test262AsyncEdgeQueue.lean) は更新履歴を含むリストを使う。[表現の対応](../../../lean/Test262PromiseRepresentation.lean) で全番号の参照結果と未処理の有無、重複がないこと、キューの完全一致を示す。最初の決定は待機中の購読者を登録順に起動し、決定後の購読はジョブを末尾へ追加する。再決定で結果は変わらない。仕様上の根拠は [TriggerPromiseReactions](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-triggerpromisereactions) と [PerformPromiseThen](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-performpromisethen) にある。

[一般定理](../../../lean/Test262PromiseSpecTheorems.lean) は成功、比較失敗、未処理の拒否を含む有限の実行結果を対象とする。実行に成功すれば導出があり、有限導出があればジョブ数以上の任意の予算で同じ結果が返る。導出間でジョブ列、コールバックが保持するヒープや観測値、各 Promise の状態が一致する。無限列の停止性や任意の thenable の同化は仮定していない。

[コールバックの条件](../../../lean/Test262PromiseSpecQueue.lean) を別途満たすと、個々の命令列を含む導出が得られる。例は [同期イテレータの変換](../../../lean/Test262AsyncHeadRules.lean)、[途中終了](../../../lean/Test262AsyncNullRules.lean)、[オプショナルチェーン](../../../lean/Test262ChainRejectionClient.lean)。後者は全比較と終了通知が成功しても、元の Promise が未処理のまま残ることを証明する。通常の通過数には含めない。

[HostPromiseRejectionTracker](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-host-promise-rejection-tracker) の報告方法はホストごとに異なる。末尾の要素を空いた位置へ移す削除について、残る番号の同一性と重複のなさを[別途証明](../../../lean/Test262PromiseSpecTracker.lean)した。報告順は変わり得る。ホスト側の索引やメモリ管理、ネイティブコードの実装を検証したという意味はない。

## 非同期ジェネレーターの終了処理

JSRef の ES5 には非同期ジェネレーターがない。ここでは実行関数と独立の導出規則を対応させる設計を受け継ぎ、遷移の根拠には [AsyncGeneratorAwaitReturn](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-asyncgeneratorawaitreturn) と [AsyncGeneratorDrainQueue](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-asyncgeneratordrainqueue) を用いた。[原文ごとの定理](../../../lean/Test262AsyncGeneratorDrainGetter.lean)で、引数の Promise の `constructor` 取得が例外になるとき、開始前と終了後には要求が拒否され、`yield` 停止中には本体の `catch` に届く例を区別する。

[終了後の機械](../../../lean/Test262AsyncGeneratorDrainModel.lean)では、先頭の `return` を残して引数の解決に進む。取得中に `next()` が再入しても後続要求は先を越せない。取得が例外になった場合は先頭を拒否して直ちに後続を処理する。[有限列の対応定理](../../../lean/Test262AsyncGeneratorDrainTrace.lean)は、初期状態からの処理済み要求と未処理要求を順に連結すると入力の番号列が復元できることを示す。

要求の確定順とコールバックを観測する順序には違いがある。再入中の `next()` に先に購読を登録すると、外側の `return()` が先に拒否されても、[後から登録した拒否ハンドラー](../../../lean/Test262AsyncGeneratorDrainObservers.lean)が呼ばれるのは内側の反応より後になる。この接続では新しく相異なる Promise と、thenable にならないイテレーター結果を仮定する。任意の引数の解決が終了するかは扱わない。

## 取得と書き込みを分ける

JSCert の `JsInterpreter.v` は束縛関数の通常呼び出しで束縛済みの this と引数を取り出し、構築では引数を連結して元の関数の構築に進む。現行の [BoundFunction の構築規則](../../../lean/ObjectBoundConstruct.lean) には newTarget の置換も必要になる。[原文からの検証](../../../lean/Test262BoundInvocation.lean) では、束縛時の引数を先に並べ、明示的にオブジェクトを返す場合と受け取った this を返す場合を区別する。

`Object.seal` では ES5 の `run_object_seal` がプロパティを処理した後で拡張を禁止する。現行の [SetIntegrityLevel](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-setintegritylevel) は拡張を禁止した後でキーを取得する。[転送する Proxy の場合](../../../lean/ObjectFreshSealForward.lean) は変更後のヒープを次の検索に渡す。ここで扱うのは空のハンドラーを使う場合に限る。

[TypedArray のコールバック](../../../lean/Test262TypedCallbackChange.lean) では反復開始時に得た範囲と各回に取得する値が別々に必要になる。後続のセルを書き換えると次の読み取りはその値を返す。既に取得した値は同じセルへの書き込みの影響を受けない。[バッファを切り離す場合](../../../lean/Test262TypedCallbackDetach.lean) も同じ反復範囲を使い、後続の整数添字の読み取りが undefined になる。

[Temporal の増分](../../../lean/ObjectTemporalIncrement.lean) では有限な Number を二進の単位で表し、ゼロ方向へ切り捨てた後で上下限を調べる。ES5 の一般の整数化と異なり NaN はここで RangeError になる。[オプションを展開する場合](../../../lean/Test262TemporalIncrementSpread.lean) には列挙、記述子取得、値取得、データプロパティの作成を通じて PlainDate の同一性を保つ。初期化で別の例外が発生した場合や、後続のフィールドで初めて失敗する場合は、この証明の条件を満たさない。

### apply の引数を集める途中で起きる変更

JSCert の [規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3957-L3993) と JSRef の [呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2879-L2898) は、対象を呼べることを確認してから引数リストを読む。[添字を読む再帰](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2531-L2539) は、直前の取得で得た状態を次の取得に渡す。現在の [CreateListFromArrayLike](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-createlistfromarraylike) では長さの変換に ToLength を使う。元の ES5 の実装は ToUint32 を使っている。

たとえば、長さ 3 の入力で添字 0 の getter が印を書き換え、継承した添字 1 の getter がその印を読んで添字 2 を書き換えたとする。最後の引数は更新後の値になる。添字 1 が例外を投げる場合は、最初の書き込みと例外発生までの効果が残り、添字 2 と呼び出し先には到達しない。

Lean の [正常な読み取り](../../../lean/ObjectArgumentReads.lean) と [途中の例外](../../../lean/ObjectArgumentStop.lean) は、引数の値、何番目まで読んだか、各時点のヒープを関係付ける。最初の長さの読み取りと数値変換も失敗する可能性があるので、[三つの失敗点](../../../lean/ObjectArgumentList.lean) を別々に扱う。十分な予算で一度完了すれば、[予算を増やしても結果は変わらない](../../../lean/ObjectArgumentLaws.lean)。固定のデータプロパティからなる引数リストでは [dense_agrees](../../../lean/ObjectArgumentOrdinary.lean) によって以前の読み取り処理と同じ結果が得られる。

[Function.prototype.apply](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-function.prototype.apply) は引数リストが null または undefined のときに空のリストで呼び出す。[Reflect.apply](https://tc39.es/ecma262/2025/multipage/reflection.html#sec-reflect.apply) はここで TypeError を返す。[共通の呼び出し規則](../../../lean/ObjectApplyArguments.lean) は入力がオブジェクトのときに成立する。[原文に対する証明](../../../lean/Test262ApplyEffects.lean) は対象とする getter や関数本体を明示し、[観測](../../../test262/apply-effects.mjs) では元のテストが成功した後、別の Realm で読み取りと呼び出しを記録する。

## オプションの読み取り順と変換

JSRef は [プロパティ取得](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L164-L218) と [プリミティブへの変換](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L292) の間で状態を引き継ぐ。この順序を [Proxy の get トラップ](../../../lean/Test262TemporalObservedTrap.lean) と [ラッパーの変換](../../../lean/Test262TemporalObservedConversions.lean) に適用した。ES5 以降に追加された Symbol.toPrimitive の確認を先に行い、通常の変換に進んだ場合は、呼び出し時の receiver と引数も調べる。

[GetDifferenceSettings](https://tc39.es/proposal-temporal/#sec-temporal-getdifferencesettings) は入力を一つずつ取得して変換したあと、許される単位や大小関係を確認する。[実行定理](../../../lean/Test262TemporalObserved.lean) では、入力から得た期待値と、例外に至るまでの実際の読み取りの記録を最後に比較する。各変換内でしか使われない一時オブジェクトには局所的な識別子を与える。[独立した観測](../../../test262/temporal-observed.mjs) では各ラッパーが新しく、例外が投げられた時点ですべての操作が記録されていることも確認する。

## 変換を何回呼んだか

[JSRef の配列長の定義](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L535-L546) は、同じ記述子の値に `to_uint32` と `to_number` を順に適用する。最初の変換が返した状態を次の変換に渡す。例えば最初の `valueOf` でメソッドを差し替えると、次の変換で別の結果を返せる。Lean の [twice](../../../lean/Test262LengthOperandTwice.lean) は、両方が成功する経路で各変換によって呼び出し履歴が伸び、さらに結果の長さ比較が成立することを示す。現行の手順は [ArraySetLength](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-arraysetlength) を参照する。

一方、Temporal の文字列オプションでプリミティブが得られた後は、次の変換メソッドを探索しない。[JSCert の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1924-L1968) と [JSRef の実行器](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L253-L278) から、メソッドを取得する段階と呼び出す段階を分ける考え方を採用した。[Lean の変換](../../../lean/ObjectTemporalCoerceOptionTrace.lean) は最初の `@@toPrimitive` 探索や、通常のオブジェクトに継承された `toString` が行う `@@toStringTag` の読み取りも扱う。[呼び出し元の状態](../../../lean/Test262TemporalStringOptionInvoke.lean) から変換に必要なプロパティを取り出したモデルを使い、引数として渡された値と得られた文字列を対応付ける。固定したヘルパーの意味と標準組込みの前提は明示し、任意のユーザーコードを含むヒープ全体の同値性までは主張しない。

## 呼び出しとイテレーターの例外

参照版の [引数リスト](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3099-L3113) と [関数呼び出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L3150-L3180) には証明スクリプトと `Admitted` が同居する。規則の順序を比較し、[Lean 側の呼び出し順序](../../../lean/ObjectCallSequence.lean) と途中停止は独立に証明する。

ES5 の対象外である `Object.fromEntries` では、[AddEntriesFromIterable](https://tc39.es/ecma262/2025/multipage/keyed-collections.html#sec-add-entries-from-iterable) が [IteratorStepValue](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-iteratorstepvalue) の失敗をそのまま返す。一方、要素を得た後のキーや値の取得、プロパティキーへの変換が失敗すると `IteratorClose` が必要になる。どちらも同じ例外を投げうるので、[呼び出し回数](../../../lean/Test262EntryFailureRun.lean) と [別の実行環境での観測](../../../test262/entry-close-controls.mjs) で区別する。

## 受け手と変換結果の観測

[JSRef の Get](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L164-L188) はプロトタイプ上で発見した getter を元の受け手と空の引数リストで呼ぶ。この扱いを [Temporal の読み出し](../../../lean/Test262TemporalAccessorGet.lean) に使う。新規インスタンスを受け手にし、内部スロットが合わない呼び出しは値の計算前に拒否する。同じ変数への `typeof` が続く時も、その値を得るために改めて読み出す。[トップレベルの定数](../../../lean/ObjectGlobalConstants.lean) はまとめて宣言し、各初期化の前後で同一の環境を引き継ぐ。

[JSRef の ToObject](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L656-L662) は `null` と `undefined` に対し TypeError を返す。[Object 関数](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2575-L2581) はこの二つの場合に新しいオブジェクトを返す。TypedArray の [配列状の入力](https://tc39.es/ecma262/multipage/indexed-collections.html#sec-settypedarrayfromarraylike) では前者を使い、文字列なら文字ごとの数値化まで観測する。[Mismatch.refutes](../../../lean/Test262TypedSetPrimitive.lean) は誤った結果を主張する原文に対し、値が相違する導出から正しいという仮定を否定する。構文解析が失敗しただけの入力にはこの証明を与えない。

[JSRef の bind](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2902-L2938) からは、ラッパーを割り当ててから長さを読む順序を引き継いだ。現行の [Function.prototype.bind](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-function.prototype.bind) では、対象自身の `length` の有無と数値かどうかを調べる。[Lean の規則](../../../lean/ObjectBoundMetadataRules.lean) は長さの設定後に `name` を取得し、どちらの getter が例外を投げても、その時点のヒープを保存する。

## Temporal の日数差の解釈

[草案の反復](https://github.com/tc39/proposal-temporal/blob/b22a34546251139a9782f1bbd898687660b28f00/spec/calendar.html#L630-L657) で [ISODateSurpasses](https://github.com/tc39/proposal-temporal/blob/b22a34546251139a9782f1bbd898687660b28f00/spec/plaindate.html#L747-L758) が月数 0 で早期に戻ると、年の候補が許容範囲なら、後続の週数や日数は結果に影響しない。[反復の証明](../../../tests/Test262TemporalDraftDays.lean) はこの部分より後の計算を任意の関数として、有限の反復回数すべてで停止条件を満たせないことを示す。日付が初めから等しい場合の早期終了は別の経路である。

ISO の実行規則では [同じ版の参照実装](https://github.com/tc39/proposal-temporal/blob/b22a34546251139a9782f1bbd898687660b28f00/polyfill/lib/calendar.mjs#L205-L241) に合わせ、年月の移動後に月末で日を制限してから通算日の差を取る。[残日数の一意性](../../../lean/ObjectTemporalExactResidual.lean) と、そこからもう一日進めたら行き過ぎることを示した。草案の版はリンクのコミットに固定している。

## ソースを取得する import と束縛の同一性

JSCert の ES5 モデルからは、操作の完了と後続の処理を分けて対応付ける方法を引き継いだ。モジュールの規則は [Source Phase Imports の提案](https://tc39.es/proposal-source-phase-imports/) に従う。通常の import はリンクと評価へ進む。ソース段階の import は、読み込み済みレコードのソース欄からオブジェクトを得るか、欄が空なら SyntaxError で拒否される。[継続の定理](../../../lean/Test262DynamicSourceLoad.lean) はリンクと評価にどの関数を渡しても、この分岐で状態が変わらないことを示す。

[ResolveExport](https://tc39.es/proposal-source-phase-imports/#sec-resolveexport) は転送元が違っても、解決後のモジュールと束縛名がともに一致すれば同じ束縛とする。[Lean の表現](../../../lean/Test262ModuleSourceBinding.lean) ではホストのレコードに専用のキーを設け、公開名と名前空間用のキーから分離した。二つの `export *` が同じソースを公開する場合、通常のリンク規則で結果の一意性を証明できる。エンジンとの差異が出たときもこの規則を保つ。実際に照合するホストは、固定した空の WebAssembly モジュールを一つ供給する。一般の WebAssembly モジュールの実行意味論はこの範囲に含めない。

## 遅延名前空間の読み取りと再評価

[JSCert の評価関係](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L78-L119) から、操作が返す完了と操作後の状態を一緒に扱う方針を採った。ES5 の範囲を超える名前空間の規則には [Deferred Module Evaluation](https://tc39.es/proposal-defer-import-eval/) を使う。

[Lean の評価セル](../../../lean/Test262ModuleDeferred.lean) は初回に本体の実行結果を保存する。任意の状態型について、同じセルをもう一度評価すると、正常終了の場合も例外の場合も本体を再実行せず、前回の状態と完了が保存されることを示した。[操作別の証明](../../../lean/Test262ModuleDeferredLaws.lean) では、直接の代入は失敗する一方、`super` の代入で受け手の記述子を調べると本体の評価が起き得る。成否だけを記録するとこの違いを検出できない。

Promise が名前空間を受け取る際は `then` を読む。提案の [IsSymbolLikeNamespaceKey](https://tc39.es/proposal-defer-import-eval/#sec-issymbollikenamespacekey) は、この文字列を特別扱いする。そこで [動的な取得](../../../lean/Test262DynamicDeferred.lean) では、読み取りの戻り値と評価セルが変化しないことを別々に調べる。エンジンの比較には、同名の関数を公開する小さなモジュールを加えた。評価回数が一致していても、読み取り、存在判定、記述子が異なる場合を区別できる。

## 評価の途中で例外や待機が発生するモジュール

[JSCert の規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L78-L119) では、途中の評価が異常完了した場合の扱いを独立に定義している。ES モジュール固有の判断には [遅延評価の提案](https://tc39.es/proposal-defer-import-eval/) を使う。読み込み、リンク、本体評価、Promise の反応を分離すると、どの段階まで副作用が許されるかを表現できる。

- 依存先を取得できないときは、実際に名前が見つからなかったことを [探索経路](../../../lean/Test262ModuleMissingLoad.lean) に残す。探索予算の不足からリンク失敗を推定することはない。呼び出し前の状態と本体を任意に取っても、評価前に拒否される。
- [同期評価の可否](../../../lean/Test262ModuleSyncReady.lean) は探索中に再訪したモジュールと、呼び出し元のスタックで評価中のモジュールを区別する。自身の評価が終わっていても、所属する強連結成分の根が待機中なら読み出せない。判定は最初の本体を実行する前に依存先をたどる。
- [完了の再利用](../../../lean/Test262ModuleDeferred.lean) は任意の状態と例外型について成り立つ。[例外の観測](../../../lean/Test262ModuleFailureObject.lean) ではヒープ上に確保したオブジェクトの識別子を保持する。構造比較用に別のオブジェクトが作られても、後続の読み出しが送出する識別子は変わらない。動的 import の catch と await の反応は別のジョブとして順に消費する。
- [名前空間の検査](../../../lean/Test262ModuleMirror.lean) では、シンボルを対象にした属性の検査後に評価状態が変わらないこと、列挙後の記述子が評価済みの束縛を読むことを区別する。JSON の既定エクスポートから到達するオブジェクトは、読み込み時に作られたヒープと同一の識別子を使う。

### 循環評価と Promise の購読

JSCert が対象にした ES5 には ES モジュールの状態遷移がない。ここでは完了と状態の組を返す構成を引き継ぎ、[遅延読み込みの提案](https://tc39.es/proposal-defer-import-eval/) に沿って、モジュールの評価状態と所属する強連結成分の状態を区別する。

- [依存先の列挙](../../../lean/Test262ModuleFrontier.lean) と同期評価の可否は同じ頂点の検査を共有する。正常完了だけを扱う範囲では、列挙結果が空であることと同期評価が許されることが同値になる。終了した探索同士は燃料の量によらず結果が一致する。
- [二頂点の例](../../../lean/Test262ModuleComponentCycle.lean) では祖先へ戻る辺により子が親の強連結成分に残る。子の本体が終了していても親が非同期評価中なら、後から来た依存要求は親を待つ。親の再開前に中間モジュールへ進む遷移は存在しない。
- [同一性](../../../lean/Test262ModuleIdentity.lean) は解決後のモジュールと読み込み段階で決まる。再エクスポート先の別名、呼び出し位置、既存の割り当て件数には依存しない。
- [内部購読](../../../lean/Test262ModuleDeliveryQueue.lean) では、利用者が差し替えた then メソッドの呼び出し回数を観測する。任意長の内部購読の成功で回数が保存される。対象コードの動的読み込みでは非同期の依存先を最大一つに限定している。
