# TypeScript のビルド成果物を検証する経路

[English overview](../../../README.md#verifying-compiler-output) · [呼び出し側の責務](callers.md) · [副作用の合成](composition.md)

**対象は配布する JavaScript の実バイト列。** 入口、実行環境、許す入力を固定し、各関数の契約と、呼び出されるたびにその前提が成立することを検証する。TypeScript の型検査と値の解析は、呼び出し先、検証すべき条件、ソース上の位置を見つけるのに使う。変換前の TS や最適化後の機械語にも結論を適用するには、該当する変換を結ぶ証明が要る。

## 現在の到達点

| 経路 | 実装と確認できること | 適用範囲 |
| --- | --- | --- |
| TS → JS → 契約 | [tsc-rs の実証](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/README.md)は、tsc-rs と参照コンパイラの診断と出力バイトを比較し、そのまま [js-proof](../../../src/main.rs) に渡して独立に再検査する。 | 隔離した `.mts` から ESNext の `.mjs` を生成する。出力の一致はそのビルドでの観測。 |
| 複数モジュール | [linked](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/linked-proof.mjs) は指定した入口から名前付き import、別名、限定した `map` まで追う。 [Actions の実績](https://github.com/kazhiramatsu/tsc-rs/actions/runs/52279603953/job/161683710953) には反例と改ざんの検査も含まれる。 | [限定された strict ES module](../../../lean/LinkedSource.lean) の閉じたグラフ。依存先を直接呼ぶ利用者は別の入口になる。 |
| 型消去 | [型付きの実証](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/TypedErasure.lean) は単一モジュールで元の TS と出力プログラムの対応を調べ、契約と反例を結ぶ。 | 明示した単項 `bigint`、単一の return と限られた式。[構文の範囲](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/TypedErasureSyntax.lean) を超えた変換には使えない。 |
| 値と型 | [Touchstone](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/README.md#what-a-proof-rests-on) は TS の各位置に届き得る値を追い、証明書を Lean で検査する。 | 後述の独自の規則と対象の型について成立する。現行の JS 検証器はこの結果を入力にしていない。 |
| 実行 | [Garnet](https://github.com/kazhiramatsu/garnet/blob/278e3fb3e1d348a657d91f54ba85208371b9d290/README.md) の `--untyped` は比較対象にできる。 | 実行結果の比較で差分を発見できる。最適化やコード生成の正しさは別途検証する。 |

以下は設計案。通常のビルド、Touchstone、Garnet を接続する変更や、新しい必須依存はまだない。ほかのコンパイラも、出力 JS と契約だけで最初の段階に参加できる。

```mermaid
flowchart TD
    T["TS ソースと解決済み依存"] --> C["tsc-rs などによる出力"]
    T --> V["Touchstone の値と呼び出し候補"]
    C --> J["配布する JS とモジュールの解決結果"]
    J --> L["javascript-lean のソース検査"]
    S["独立した契約と入口の条件"] --> L
    V -. 候補と未解決箇所 .-> L
    L --> P["入口ごとの JS 証明または反例"]
    J --> B["Garnet などの実行系"]
    P -. 条件を確認して使用 .-> B
```

## 1. 配布物と検証対象を一致させる

最初の対象は、変換後も名前付き関数と相対 import が残る ES モジュール。すでに `.js` と `.mjs` を受け付ける [契約の入口](../../../src/inputs.rs) を使い、モジュールとしてロードする根拠をビルド側から渡す。拡張子だけで実行モードを推定しない。

1. tsc-rs では [EmitArtifact](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/crates/emitter/src/artifact.rs#L254-L302) の `kind()`、`path()`、`source_files()` と `materialized_bytes()` が候補。BOM の有無も出力の一部になる。複数の入力から一つの出力を生成した場合も、対応する入力を全て保持する。
2. 診断と書き込みが確定してから、実際の成果物を読み戻す。増分ビルドで書き込みが省略された依存も含める。バンドル、圧縮、ヘルパー追加などでバイト列が変わったら、その版を改めて検証するか、変換の保存証明を要求する。
3. エントリーポイント、ローダーの条件、モジュールごとの相対パスと解決済み依存、JS と契約の原文を固定する。現在の [linked ドライバ](../../../src/linked.rs) は同一ディレクトリの単純な名前だけを扱う。サブディレクトリを平坦化して同名ファイルや解決先の違いを隠さない。
4. 生成したヘルパー、非公開関数、初期化処理も検査対象になる。解析できない要素が一つでも対象の保証に必要なら、その範囲は未証明とする。現在の契約文法では CommonJS、任意のクラスや非同期コードを網羅できない。
5. 入力 TS、設定、使用したツールの版、オプション、出力対応表は由来の情報として残す。JS の再検査とビルドの再現は別々に判定する。TS のコメントだけが変わり出力が同じなら、JS の証明は同じ本文に再適用できるが、TS 上の位置や値の証拠は再確認する。

## 2. Touchstone で調べるべき呼び出しを絞る

[証明書の内部形式](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/src/ir.ts#L221-L239) は、関数の作成環境を含む文脈 `ctxs` と、呼び出し元の文脈・命令・関数・作成環境・レシーバーから呼び出し先の文脈を求める `enter` を持つ。ここが将来の出力を作る手がかりになる。ただし次の点に注意する。

- [enterAt](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/kernel/Touchstone/Kernel.lean#L246-L247) は個別の行がなくても `outer` などを参照する。命令番号がない外部呼び出し、併合した文脈、ライブラリ内部の呼び出しもある。表を列挙しただけでは、呼び出しの完全な一覧にならない。
- [map の規則](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/src/library.ts#L1619-L1625) は [コールバック](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/src/library.ts#L1484-L1489) に要素、添字、レシーバーを渡す。元の `xs.map(f)` の位置と、内部で `f` が呼ばれる位置を関連付ける必要がある。関数名が一致しても、別のクロージャなら捕捉した値が異なる。
- [現在の JSON レポート](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/src/report.ts#L64-L70) は各目標の判定と理由を表示する。完全な呼び出し集合の証明に使える公開形式は別途必要になる。`open` は反例の候補、`never reached` は選んだ入口から未到達、`in part` は確認した部分だけの保証として扱う。
- [ライブラリ設定](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/README.md#libraries) は外部から型に従って呼ばれ、矛盾する型で同じオブジェクトが渡されないという仮定を置く。未検査の JS からの呼び出しや、型より強い前提は別に扱う。キャストの検査を挿入した版には、検査が実際に入った成果物を使う。

### 必要な情報

| 情報 | 対応付け方 |
| --- | --- |
| 対象の版 | TS と JS のファイル ID、原文のダイジェスト、設定、解析の入口、実行環境の仮定。 |
| 位置 | TS は元ファイルの UTF-16 コード単位、JS は UTF-8 バイトで、いずれも 0 起点の半開区間を提案する。結合した内部位置を元ファイルに戻す。ソースマップは候補の発見に使い、JS の構文と束縛を再検査する。 |
| 呼び出し | 呼び出し元、直接・メソッド・コールバックの区別、組み込み操作と引数番号、関数定義と作成環境、`this`、実引数の由来と候補集合。変換で増えた呼び出しにも JS 側で個別の ID を振る。 |
| 欠落と仮定 | 外部に渡った関数、未知の呼び先、未処理の構文、型のうち確認済みの部分、既知の効果、一時的な仮定が失効する書き込み。未観測と、到達不能が証明された場合を分ける。 |

最初は候補を証明探索の順序にだけ使う。候補が空でも JS の検査を省略しない。余分な候補を除くには、該当経路に到達しない理由を示す。Touchstone が使えなくても、既存の JS 単独の保証は保つ。

### 将来、値の解析結果を証明に使うための条件

[Touchstone の covered](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/kernel/Touchstone/Sound.lean#L3296) は規則上の `May` を証明書が覆うことを示す。[呼び出しの場合](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/kernel/Touchstone/Sound.lean#L822-L823) は `callOk` が成立する。[proved_sound](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/kernel/Touchstone/Sound.lean#L6226-L6233) は指定位置で生じ得る値について `HasTy` を保証する。ここから実際の JS の契約に進むため、次の三つを別々に示す。

1. **実行の対応**。対象 JS の実行で生じる各呼び出しに、同じ値、環境、受け手、引数を表す Touchstone の `May` がある。TS から内部表現への変換、型の対応、生成された JS との対応も対象になる。
2. **候補の網羅性**。その `May` が示す呼び先が、受け取った候補の中に含まれる。未知の外部呼び出しも明示する。証明できなければ JS 側で独立に追跡する。
3. **前提の導出**。各到達可能な呼び先について、その時点のパス条件、型の事実、ヒープの状態から、契約の前提を導く。型が正しいだけでは足りない場合、追加のガードや呼び出し元の契約を使う。後続処理は呼び出し後の状態を受け取る。

例えば、`A` のインスタンスである事実と、今この時点で `a.x` を副作用なしで読める事実は異なる。途中で別名経由の書き込み、getter、Proxy、未知の関数呼び出しがあれば、残る性質を [状態を含む契約](composition.md) で示す。確認できなければその読み取りを省略できない。

## 3. 最初の受け入れ例

[実際の TS 例](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/linked/batch.mts) を起点にする。下記は対応する JS の要点を一つにまとめたもの。実証では各関数が別ファイルにあり、名前付き import を使う。

```js
function quotient(x) { return 42n / x; }
function guarded(x) { return x && quotient(x); }
function quotients(xs) {
  const selected = guarded;
  return xs.map(selected);
}
```

`quotient` の契約が許すのは 0 以外の BigInt。Touchstone は `selected` を通る関数値を追い、JS 側は元の import と束縛を確認する。`x === 0n` なら `&&` の右側を評価せず、`guarded` は `0n` を返す。ほかの BigInt では呼び出し条件が成立する。[配列の定理](../../../lean/LinkedMapLaws.lean) の対象は標準の `map` と既定の species を持つ通常の密な配列である。

| 変更 | 期待する判定 |
| --- | --- |
| 上記の入力領域で `xs.map(selected)` | 全要素に対する結果と呼び出し条件を証明する。 |
| [直接 `xs.map(quotient)` を使う](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/linked/unsafe-batch.mts) | `[0n]` の添字 0 で前提違反。型検査を通っても、検査済みの反例がある。 |
| 候補一覧から `quotient` を取り除く | JS 単独で同じ違反を見つけるか、候補の網羅性が検査できず未証明になる。 |
| `map` を上書きする、穴や getter を許す | 上の定理の範囲を外れる。対応する実行規則と前提を追加するまで保証を拡大しない。 |
| 依存先を外部から直接呼ぶ | その入口で前提を証明するか、実行時に検査する。別の入口で得た保証を流用しない。 |
| 同名の依存、古いソースマップ、変更された契約、別の出力 JS を渡す | 証拠を再使用する前に不一致を検出する。 |

最初の二行は既存の [連携テスト](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/check-linked.mjs) にある。残りは通常ビルドや値解析と接続するときの受け入れ条件。

## 4. Garnet で利用する場合

[Touchstone の利用構想](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/DESIGN.md#what-garnet-will-do-with-it) にあるフィールドアクセスを最初の最適化候補とする。実際の位置で期待するオブジェクト表現が保たれ、通常の JS のプロパティ検索と直接読み出しが同じ値・副作用・例外を与えることが条件になる。条件を確認できない場合は通常の検索を残すか、実行時に確認してから分岐する。型の証明、操作一つの置換の証明、バックエンド全体の正しさはそれぞれ別に記録する。

## 5. 進捗と性能をどう測るか

Test262 は言語規則の回帰を測る。実プログラムについては、同じ入力集合と入口を固定して別の指標を使う。

- **関数**。全宣言に対する全入力で契約を証明した数。非公開関数と生成ヘルパーを含め、仕様なし、反例、未対応を分ける。
- **呼び出し**。対象の呼び出し位置のうち、全候補を覆い各前提を示せた数。外部に渡った関数と未解決の位置を併記する。候補を多く出すだけでは加点しない。
- **成果物**。指定した全入口で証明が閉じ、現在の JS と契約に対して再検査が通ったビルドの数。依存や仮定の変更で古い証拠を受理した数はゼロを要求する。
- **性能**。通常のビルド、解析、証明探索、Lean による再検査の時間とピークメモリを分ける。クリーンビルドと単一ファイル変更で中央値と p95 を比較する。候補を使う場合と使わない場合で、保証範囲と反例が一致することも確認する。

順番は **配布 JS の独立再検査 → Touchstone による候補提示 → 限定した構文で対応と網羅性を証明 → 個別最適化の検証**。Test262 全件の完了を待たず、各段階を同じ小さな入力で比較できる。
