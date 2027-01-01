# JSCert in Lean

This directory carries the pinned ES5 port and a separately named execution
relation. See [verification status](STATUS.md), [rule review](risks.md)
and [the composition API](JComposition.lean). The original Japanese design
notes are preserved below for provenance.

Import `JSequence` and open `JsProof.JSCert.Typed.Execution`. An
`Open cfg need goal` proof may use judgments from the interface `need`.
`Open.plug` replaces each use with a proof that may have its own interface.
`Open.discharge` requires actual derivations for all remaining holes.
The resulting `Derives cfg goal` witnesses one finite execution in this
relation. Neither termination for arbitrary JavaScript nor uniqueness is
implied. See `nestedCleanup` for a composition that preserves an exception
when the outer finalizer completes normally.

Use the [GitHub workflow](../.github/workflows/jscert.yml) for a fresh
replay. With the pinned source trees available the equivalent command is
`bash jscert/replay.sh /path/to/javascript-lean /path/to/jscert`. It
regenerates declarations and ledgers in an isolated directory, compares
them byte for byte, checks the supplied and repaired relations separately,
and tests the audits against deliberately corrupted inputs.

## Original port notes

> **第24章を追加**　補助操作1,020組を照合し、型付き関数1,019件について定義域上の安全性と全域性を証明した。124件に追加条件があり、旧APIの無条件の成功には反例がある。

> **第23章を追加**　938規則すべてを型付き判断に移行し、同数の導入定理をコンパイルした。型付き版の入口は `import JTBridge`。第23.3節に元の規則との相違点、第23.4節に `true;` の導出例を掲載した。

> **第22章を追加**　補助操作を具体化し、938件の導入定理に具体モデルを指定して型検査した。1,020組の呼出し検査、28件の期待値検査と eval の入力範囲を記載した。

## 21. JSCert 938規則の Lean 移植とコンパイル結果

### 21.1 今回の到達点

第18章で抽出した **938件すべてを、補助操作の解釈を引数に取る Lean の推論規則として生成し、全件をコンパイルした**。規則ごとに、前提の証明を渡すと結論の導出を構成する同名の導入定理も検査した。成果物は `jscert-lean-port.zip`。第17章の ZIP と台帳は変更していない。

**今回の合格基準は Lean のコンパイル**。規則の移植と、すべての型・補助操作を具体的に定義した JS 実行器の完成は区別する。たとえば、演算を表す記号をどの JS 数値関数で解釈するかは Model の実装側に残る。導入定理は前提から規則が使えることを保証する。各前提が実際の JS 状態で成立することや、元の Coq の型付け・暗黙変換をすべて再現したことまでは保証しない。Coq 側の再ビルド、双方向の意味保存、JSRef 全体の移植、Test262 再生は対象外とした。

| 元の判断 | Lean の Goal | 規則数 | コンパイル済み導入定理 |
|---|---|---:|---:|
| red_javascript | javascript | 1 | 1 |
| red_prog | prog | 7 | 7 |
| red_stat | stat | 120 | 120 |
| red_expr | expr | 707 | 707 |
| red_spec | spec | 103 | 103 |
| **合計** | | **938** | **938** |

元の外側の前提1,635件を、子の評価判断1,020件と側条件615件に分解した。子が0件の規則は226件、1件は404件、2件は308件。側条件を含む葉もある。第17章の登録数とは集計単位が異なる。

### 21.2 共通化した実装

| ファイル | 内容 |
|---|---|
| JBase.lean | Model.D、sort、op、holds と五種類の Goal。B はモデルの型条件を満たす部分型 |
| JRules.lean | 全938規則の帰納的なコンストラクタ。24件ごとに Family00〜39 に分け、Applies で統合。最後の群は2件 |
| JKernel.lean | Derives、子が0〜2個の場合の導入補題、閉包の最小性 least、深さ上限との同値 finite_iff、別モデルへの transport |
| JIntro.lean | JsProof.JSCert.Derives 以下に Coq と同名の938導入定理。全規則で同じ導出機構を使う |
| JOrdinary.lean | javascript-lean の Heap、ObjectId、Key、Value、Descriptor、Search、Read、Get と生成規則の接続 |
| CoreSlice.lean、JExamples.lean | 第20章の実装と readSlice、既存の取得関数を使った具体例 |
| JFinally.lean | 例外を投げる try 本体と finally に対し、移植した規則を使う二本の導出 |
| JAudit.lean、JChecks.lean | 各導入定理と追加の共通定理・接続例に対する依存公理検査 |

単一の巨大な帰納定義ではこの環境でコンパイルが強制終了した。規則の一回の適用と、子判断を再帰的に証明する操作を分離した。群番号は生成順の識別子で、機能分類としては使わない。各コンストラクタは結論 g と必要な子判断列 xs の組を指定する。Derives.infer は Applies m g xs に加え xs の全要素の導出を要求する。子の記載順を保存し、中間状態は規則中の同じ束縛変数で受け渡す。リストの所属証明そのものは副作用の発生順を決めない。

例として [red_expr_assign_2_compound_get_value](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1512-L1516) では、右辺の spec_expr_get_value の結果 y1 が後続の expr_assign_3 の引数になる。二つの導出を同名の導入定理に渡す。旧値、参照、演算子、状態を別々に再選択できないよう、生成した型では同じ項を使う。

finite_iff の右辺は「ある有限の高さの導出が存在する」。Bounded 自体は Prop であり、探索アルゴリズムでも JSRef の燃料付き実行関数でもない。transport は一規則の写像と子判断列の写像がすべての適用について保たれると仮定した条件付きの定理である。

### 21.3 既存実装への接続

**通常オブジェクトの読取り**。JOrdinary.lean は生成した17個の導入定理を直接使う。別のプロトタイプ探索器を作らず、既存 [ObjectRules.lean](https://github.com/kazhiramatsu/javascript-lean/blob/b6190ca89fc64a0b6438decc74430b5400bb9298/lean/ObjectRules.lean#L13-L64) の Search の導出を帰納法で移す。

1. own_of_node は既存ノードの own を取り出し、属性の有無を GetOwnProperty の導出へ移す。
2. liftSearch は自分に属性がある場合、末端まで属性がない場合、親へ進む場合を区別する。親を探索するときも最初の receiver は別に保持する。
3. liftRead はデータ属性、属性なし、getter なし、getter ありを扱う。最後の枝では CallsOK が実際の spec_call の導出を要求する。未知の関数本体を正常終了させる既定値を使わない。
4. liftGet は通常取得で receiver が対象自身のときに上の導出を合成する。fromExecutable は既存 get_iff を通して Objects.get の成功から JSGet を導く。readSlice で第20章の read とも接続した。

JExamples.lean では継承したデータ属性、属性不存在、getter のないアクセサについて導出をコンパイルした。不在例は既存 Key の Symbol を検索に使う拡張例で、ES5 の Symbol 対応を意味しない。これらは片方向の構成例である。モデルは型タグを消去しており、任意の導出から既存の Get を復元できるとは限らない。

**try/finally**。第20章の抽象例から進め、JFinally.lean では生成した10個の導入定理を直接使った。入力は真を throw する本体と偽を throw する cleanup を構文項にしたもの。bypass は本体の例外を伝播し、cleanup は finally を経由して別の例外を返す。overlap は固定状態の限定解釈で二つの結果が異なることを示す。ここでの abort_intercepted_stat 等は必要な場合だけを実装した。元の Coq 全体に対する反例の証明ではない。参照用の規則を保ちつつ、製品側の処理は第19章の排他的な routeExit に分ける。

### 21.4 変換で残る検証事項

- **型**。元ファイルの明示型、Implicit Type、JsSyntax と JsPrettyInterm のコンストラクタ署名を参照し、残る曖昧な箇所に infer.py の補正を使った。型ラベルは Coq の elaboration 結果ではない。特に specret T、関数値の適用、数値・値・完了の暗黙変換を先に確認する。
- **項と側条件**。等号、否定、論理積・和、量化は Lean の論理へ移した。let は置換し、4箇所の match は分岐条件に展開した。演算の意味と述語の真偽は op と holds が与える。symbols.csv の1,020行は記号と引数個数の組で、子判断1,020件と数が一致するのは偶然である。文字列リテラル等も含む。
- **名前の重複**。元の [2170行](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2170-L2173) で o が二度束縛されているため、この一箇所は出現先を一つにまとめた。ソースの正規化された宣言を rules.csv に残した。
- **限定モデルの限界**。Ordinary.model と Finally.M は sort を常に真とし、未解釈の項には記号表現を残し、未対応の述語は偽としている。否定された条件が余分に通る場合がある。これらを汎用 JS 判定器として呼び出さない。次段階では全演算の定義域を決め、未対応と偽を分け、型適合性を証明してから逆向きを検討する。
- **レビュー順**。review.csv の direct_use ありから始め、次に否定、量化、条件式、部分適用、暗黙変換を含む規則を確認する。規則名、Coq 固定版行、JRules の行、JIntro の行、前提の並びを収録した。compiled=yes と coq_equivalence=unchecked は独立の列である。今回 full_core の既存値は変更していない。

### 21.5 再実行

[JavaScript 側 b6190ca](https://github.com/kazhiramatsu/javascript-lean/tree/b6190ca89fc64a0b6438decc74430b5400bb9298) と [JSCert 側 891828c](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c) を指定する。ZIP のルートで Lean 4.37.1、Python 3、Bash を使用する。Coq は生成処理に使わない。

```bash
bash replay.sh /path/to/javascript-lean /path/to/jscert
```

初めに生成した規則、導入定理、監査コードと CSV を同梱版と比較する。新規出力ディレクトリに既存の依存15モジュール（第22章の追加分を含む）をビルドし、追加の Lean ファイルを警告エラー化してコンパイルする。空の出力先からの実行で導入定理938件、追加監査18件を確認した。検査した定理に sorryAx はなく、依存は propext、Classical.choice、Quot.sound の範囲。検査ログは intro.audit、checks.audit、依存の SHA-256 は dependencies.log に置く。レビュー用 CSV は同梱の index.py で作成できる。元の両リポジトリには変更を加えていない。


JSCert からの生成物の再配布にあたっては LICENSE-JSCert を参照。

## 22. 938規則に対する補助操作の具体化

### 22.1 実装と検査の範囲

第21章の `Model` に `JsProof.JSCert.Concrete.model cfg` を渡した。通常の初期値は `cfg = {}` である。規則に現れる **記号名と引数個数の組を1,020件すべて分類**し、各組に対して Lean の計算、データ構築、文字列化、事前割当てのいずれかを実装した。既存の規則と導入定理を共用し、従来の限定モデルも比較用に残した。

| 検査対象 | 結果 | 検査方法 |
|---|---:|---|
| 推論規則の導入定理 | 938 / 938 | 元の定理をコンパイルし、各定理に具体モデルを指定して `#check`。名前集合を `rules.csv` と照合 |
| 記号と引数個数 | 1,020 / 1,020 | 全組に試験入力を与え、戻り値が `fault` を含まないことを確認 |
| 期待値付きの回帰検査 | 28 / 28 | `JRegression.lean` の `regress` を Lean で実行 |
| 追加の証明 | 3 / 3 | `literalStep`、`literalTrue`、`Checked.erase` をコンパイルして依存公理を検査 |

第21章の「子の評価判断1,020件」は規則の前提にある評価判断の延べ件数である。本章の1,020件は `symbols.csv` の重複を除いた組数で、偶然一致した。全件呼び出しではデータ構築子の引数にダミー値も使う。述語が偽を返しても呼び出しは成功と数える。したがって、各規則に充足可能な前提があるか、任意の入力で Coq と等しいかは、この集計から結論できない。

### 22.2 記号の分類と追加ファイル

| 経路 | 組数 | 実装 |
|---|---:|---|
| 計算と判定 | 243 | 下表の5ファイル。分岐がなければ `fault` |
| 構築子・列挙値・射影名・関数名 | 692 | `T.node`。評価途中の式や文は次の推論規則が分解する |
| 事前割当て済みの参照 | 49 | `pre` で初期ヒープ内のオブジェクトIDへ変換 |
| 引用符付き文字列 | 36 | 引用符を外し、UTF-16コード単位列に変換 |

| ファイル | 計算の組数 | 主な責務 |
|---|---:|---|
| JControl.lean | 82 | 完了、異常伝播、リスト、引数補完、演算子分類、関数適用 |
| JStore.lean | 65 | ヒープ、内部スロット、参照、環境レコード、実行コンテキスト |
| JFields.lean | 43 | 記述子の生成、属性の変更、変更禁止条件 |
| JNumbers.lean | 35 | 数値・文字列変換、比較、整数化、ビット演算の補助関数 |
| JSyntaxOps.lean | 18 | 初期状態、宣言収集、strict とラベルの伝播、構文解析の判定 |

`operations.csv` で記号と引数個数を検索する。計算の行は分岐のファイルと行番号、構築子の行は結果の分類を示す。例えば `object_class_` の引数0個は射影名、1個は実際のクラス取得である。`apply` は2引数と3引数を区別する。`tables.py` は未分類の組、重複、件数の変化を検出して停止する。変更時は生成済みの表を直接編集せず、実装と生成器を修正して再生成する。

### 22.3 既存コードとの共有

1. **値と文字列**　`JData.lean` の `T.val` が `Objects.Value` を保持する。プリミティブには `Values.Datum` を使い、真偽変換は `Datum.truth` に委譲する。文字列は UTF-16 コード単位で扱い、補助平面の文字は2単位に分ける。JSCert の整数添字には `T.z` を使う。
2. **数値**　`Number.ofInt`、`finiteUnits`、`strictEqual`、`lessThan` と `Test262.Decimal.ofRatio` を再利用した。十進文字列を有理数に分解し、二進64ビット値に丸める。逆方向は短い十進候補から再変換を試す。加減乗除は Lean の `Float` とビット列を往復する。剰余は有限値の共通単位で計算し、被除数の符号を保存する。数値の厳密等価では正負のゼロを等しく扱い、NaN 同士は偽とする。記述子の変更判定では正負のゼロを区別する。
3. **属性**　完全な属性は `Objects.Descriptor`、部分記述子は `Objects.Properties.Fields` とする。`getter = none` は指定なし、`getter = some none` は明示的な undefined、`getter = some (some i)` はオブジェクトIDである。`full`、`complete`、`merge` を共有し、JSCert の規則が別々に検査する変更禁止条件を独立の述語として残す。
4. **オブジェクト**　`Objects.Object` の prototype、extensible、properties と `own`、`put`、`erase` を再利用する。クラス名と内部メソッド類は別に記録する。通常の取得方法を既定とし、関数、配列、arguments、文字列ラッパーの差分を保持する。アクセサの呼出しは規則側で導出する。
5. **状態**　状態の3項はオブジェクト表、環境表、次の割当て番号である。事前割当てIDは0〜73、動的オブジェクトは65,536に割当て番号を加えたID、環境は別表で0をグローバル環境とする。番号は1から開始し、環境とオブジェクトで消費順を共有する。更新は新しい状態を返す。`object_set_property S l x A S'` は実際に更新して結果が S' と一致するかを判定する。状態の比較には表の並び順も含まれる。

### 22.4 初期化と異常伝播

`JInitial.lean` は固定版の `JsInit.v` の初期ヒープ書込みと各ビルトイン定義から生成した。初期オブジェクト74個を作り、全IDが検索できることを検査した。規則から直接参照されない初期オブジェクトも含むため、表の49組とは一致しない。Coq でパラメーターになっているグローバルオブジェクトのプロトタイプには Object.prototype、クラス名には Global を選択した。初期化コードの生成は対象版専用であり、全プロパティの一致は未証明である。

`JOut.lean` は `JsPrettyInterm.v` の `out_of_ext_*` から、結果を取り出せる303種類のタグに対して、引数位置と `specret` を開く必要の有無を記録する。結果を持たない段階では `None` を返す。`caught` はループのラベル、switch、try、関数復帰、eval の場合を区別する。例えば catch のある `stat_try_1` に throw が届くと、`abort` と `abort_intercepted_stat` の両方が真になり、汎用の伝播規則は使えない。原典で構築子のない `abort_intercepted_spec` と `implementation_prealloc` は常に偽である。第21章の finally の競合については原典の規則を維持した。

### 22.5 使用方法と入力境界

以下の式は `JConcrete` を import し、`JsProof.JSCert.Concrete` を open した状態で使う。1個目は初期ヒープにある eval の呼出し可能性、2個目は32ビット符号付き変換を検査する。

```lean
import JConcrete
open JsProof.JSCert.Concrete

#eval op {} "is_callable" [initial, pre "prealloc_global_eval"] == yes
#eval op {} "JsNumber.to_int32" [num (.ofNat 4294967295)] == T.z (-1)
```

JRegression.lean で検査した定理の完全名は `JsProof.JSCert.Concrete.literalTrue` である。任意の型付き状態とコンテキストに対し、真のリテラルから正常な真の結果を導出する。具体モデルでリテラルの型と変換を簡約し、既存の `red_expr_literal` を適用した。

**eval の入力**　固定版の `JsCommon.v` で `parse` と `parse_pickable` は公理である。今回の実装は空文字列、null、真偽値、先頭に余分な0のない非負十進整数を直接扱う。それ以外は `Input.parses` に `(文字列, strict フラグ, Option AST)` を登録する。先頭の一致を優先し、`some p` は成功、`none` は明示的な構文エラーである。登録済みのASTと入力文字列の対応は呼出し側の責任となる。一般のES5パーサーは含まない。

**未登録入力の扱い**　生の `Derives` では未登録時の `parse` が偽となり、否定を前提とする構文エラー規則が使えてしまう。外部入力には `Checked` を使う。原規則が strict の値を独立に量化しているため、文字列の eval では両方のフラグで結果が既知であることを要求する。入力が未登録なら導出を止める。`Checked.erase` は検査済み導出を元の導出へ移す片方向の定理である。

### 22.6 再現と残る検証

ZIP を展開し、Lean 4.37.1 で第21.5節と同じ2リポジトリを指定する。

```bash
bash replay.sh /path/to/javascript-lean /path/to/jscert
```

新しい出力ディレクトリで既存の依存15モジュールをビルドし、生成結果を同梱版と比較する。移植側の Lean ファイルには警告のエラー化を適用する。`compile.log` に集計を、`JRegression.log` に追加3定理の依存公理を収録した。追加3定理で報告された依存は `propext`、`Classical.choice`、`Quot.sound` である。

Codex で次に検証する単位は以下の通りである。

- `sortOK` は主に外側の型、タグ、引数個数を確認する。リスト要素、option の中身、関数の定義域、暗黙変換、ヒープの整合性までを保証する依存型ではない。高階引数は規則群で使う有限の関数名に限った。
- `Checked` は判断に残った `fault` を拒否する。側条件の途中だけで生じた失敗が否定で隠れる場合を排除するには、各操作の入力型に対する全域性を証明する必要がある。
- 初期ヒープの全フィールド、表の順序に依存しない状態の同値性、割当ての対応、数値の境界、文字列の表現、eval の入力対応を Coq 側と比較する。今回の状態は割当て列をカウンタで表し、イベント履歴を保持しない。
- 938件の個別の導出可能性と Coq との双方向対応、規則の決定性、全JavaScript処理系の正しさは未証明である。第17章の `full_core` 件数は変更していない。


## 23. JSCert 全938規則の型付き意味論

### 23.1 到達点と入口

全938規則を `JsProof.JSCert.Typed` 名前空間に再生成し、Lean 4.37.1 でコンパイルした。新しい証明は `import JTBridge` から開始する。第21〜22章の定義は再生成・比較・既存の証明との互換性のために残した。配布物は更新した `jscert-lean-port.zip` である。

| 判断 | 型付き規則 | 型付き導入定理 | 型で区別する主な項 |
|---|---:|---:|---|
| javascript | 1 | 1 | プログラム、実行結果 |
| prog | 7 | 7 | プログラムとその中間状態 |
| stat | 120 | 120 | 文とその中間状態 |
| expr | 707 | 707 | 式とその中間状態 |
| spec | 103 | 103 | 結果型を共有する要求と応答 |
| **合計** | **938** | **938** | 子の判断1,020件、側条件615件 |

第22章では共通の値を受け取る規則に具体モデルを指定した。今回は各規則の束縛変数、演算の入力と出力、子の判断、結論をすべて型付きで記述した。各規則の名前、判断の種類と前提数、導入定理の位置、依存公理を照合した。旧版との対応は `typed-rules.csv` の constructor をキーに `rules.csv` と結合して調べる。

### 23.2 型の表現と再利用

`Ty` は基本型に加え、列、オプション、組、内部スロット、述語、要求、応答の型を構成する。例えば `E (.seq (.opt .t_expr))` は配列リテラルで省略された要素も表現できる。型引数は Lean の帰納型の値であり、文字列で型を指定する必要はない。

本実装は **既存の具象表現に型付けの証拠を付ける方式**を選択した。式と文のデータを別々の帰納型として複製する代わりに、共通の `Concrete.T` に対して次の部分型を使う。

`abbrev E (t : Ty) := {x : T // Has t x}`

1. `Signature k ts t` は操作名、順序付きの引数型列、結果型の組を閉じた規則集合で指定する。Lean の処理量を抑えるため最大32件ずつ分割した。
2. `Args ts xs` は各引数に対応する `Has` の証拠を要求する。引数個数だけを確認する経路はない。
3. `Has.apply` は上記2つから、既存の `Concrete.op` の計算結果に対する型付けを構成する。新しい型付き関数群 `F` はこの構成を共通化する。値、属性、記述子には `Objects.Value`、`Values.Number`、`Objects.Properties.Fields` 等を直接使う。ヒープ操作、文字列、数値計算は第22章の実装に委譲する。
4. 式から式文、数値からプリミティブ、プリミティブから値、値から完了など、規則が使う変換を Lean の `Coe` で定義した。式を式文に変換できても、既に構築済みの式のリストを文のリストとして使うことはできない。
5. `Judgment.spec` は同じ型変数を両側で共有する。例えば `spec_to_int32` は整数の応答を要求するため、記述子の応答を与えると型検査で失敗する。異常伝播の `red_spec_abort` とエラー生成の `red_spec_error_spec` は結果型について多相である。

`typed-ops.csv` は元の1,020組を網羅する。関数適用と連結を入力型別に分けたため、表は1,024行となる。うち1,019行が型付き関数、5行が型注釈や明示的な型引数を生成時に処理する項目である。数値演算、変換関数、内部メソッドの選択には型別の有限な名前集合を使う。

### 23.3 移行時に修正した箇所

| 位置 | 変更内容 | 理由 |
|---|---|---|
| JsPrettyRules.v 3520〜3530行付近の defineProperties | 処理途中の項を `(string × descriptor)` の列とし、第5段階の応答を `reply descriptor` とした。第6段階では取得した記述子を直接渡す | `spec_to_descriptor` は部分記述子を返す。完全属性への早期変換で未指定の情報が失われるのを防ぐ |
| 同3526行 | `xAs ++ (x,A) :: nil` を末尾への1要素追加として生成 | 旧変換では列と組を先に連結する形になっていた |
| 同5250〜5251行の apply | `lv` を `seq value` とした | 旧推定は object_loc。実際には `v :: lv` の末尾である |
| 同3291行付近の eval | 解析失敗の前提を `parseEntry cfg s b = some none` に限定 | 対応表にない入力から構文エラーを導くことを防ぐ |
| 比較演算、暗黙の this、属性生成 | 条件分岐の合流型を prim、value、attributes に明示 | 先頭の枝だけから型を推定すると後続の枝が入らない |
| return と throw | 受け取る値の型を resvalue に統一 | 完了から取り出した値を再び完了に格納する規則に合わせる |

特に defineProperties と eval は型付き版での設計判断を含む。旧版の導出をそのまま保存するという主張には使えない。原典の構文と規則は旧版の生成物で引き続き確認できる。

### 23.4 最小の合成例

次の例では、任意の型付き状態と実行コンテキストに対して JavaScript の `true;` を評価する。結論には文の導出と、入力状態が内部エラーを含まない場合の結果の等式が含まれる。ここでは `Concrete.yes` が JavaScript の真、`result "normal"` が正常完了を表す。

```lean
import JTBridge
open JsProof.JSCert.Concrete JsProof.JSCert.Typed

example (cfg : Input) (s : State) (c : Context) (h : s.val.ok = true) :
    ∃ o : Outcome, JsProof.JSCert.Typed.Derives cfg
        (.stat s c (literalStmt (boolLiteral true)) o) ∧
      o.val = T.node "out_ter" [s.val, result "normal" yes] := by
  obtain ⟨o, d, unchanged⟩ := trueStatement cfg s c
  exact ⟨o, d, unchanged h⟩
```

`literalStatement` が使う6個の導入定理は、リテラルの評価、参照でない値の取得、式の評価後の値取得、式全体の値取得、式文の完了、式文全体の順に合成される。`trueLiteralValue` は値を具体的に簡約し、`trueStatement` は状態を含む結果の等式まで証明する。空プログラムの導出例も `emptyProgram` として収録した。

### 23.5 実装ファイルと検査手順

| ファイル | 役割 |
|---|---|
| typed.py | Coq の構築子署名、補助操作の型表、旧規則から型付きコードと索引を生成 |
| JTypes.lean | Ty、Signature、Has、Args、E |
| JFunctions.lean | 型付き操作、暗黙変換、Judgment、旧表現への射影 erase |
| JTyped.lean | 40群に分けた938個の規則、Applies、Derives |
| JTIntro.lean、JTAudit.lean | 全導入定理と依存公理検査 |
| JTChecks.lean | 型別名、合成例、帰納法、Checked、型エラーの検査、実行検査 |
| JTBridge.lean | 真のリテラルと式文の具体的な結果の証明 |
| typed-rules.csv、typed-ops.csv | 原典と新しい規則の位置、引数型、演算結果型の索引 |
| typed.audit、typed-checks.audit、compile.log | 定理の依存公理と検査結果 |

第21.5節で指定した固定版の2リポジトリ、Lean 4.37.1、Python 3、Bash を使い、ZIP展開先で実行する。

```bash
bash replay.sh /path/to/javascript-lean /path/to/jscert
```

新規ディレクトリで生成コードとCSVを同梱版と比較し、依存15モジュールと移植コードをビルドする。移植側は警告をエラーとして扱う。型付き導入定理938件と追加7定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内だった。型の不一致を拒否する `#check_failure` 10件と期待値付き実行検査8件が成功した。前章の1,020組の呼出しと28件の回帰検査も再実行した。

### 23.6 保証の境界

- `Has` は型付きの構築手順を記録する。補助操作がすべての入力で正常な値を生成するという証明は別途必要になる。`Typed.Checked` は導出木の各判断に残る `fault` を拒否する。途中の側条件で消えた失敗までは検査しない。
- `erase` は型付き判断から元のデータを取り出す関数である。旧 `Derives` との双方向対応や Coq との同値性は未証明である。特に第23.3節の変更をそれぞれ独立して照合する必要がある。
- 938件はコンパイルと導入定理の件数である。全規則に具体的な適用例があること、導出の決定性、ヒープの整合性、完全なES5構文解析は今回の保証に含まれない。第17章の個別モデルの統合件数も変更していない。

## 24. 補助操作の型安全性と定義域上の全域性

### 24.1 結論と反例

**旧APIの型だけから全操作の成功を証明することはできない。** 例えば、真偽値の `true` を JavaScript の値に持ち上げて getter と setter の両方に指定すると、入力に内部エラーがなくても `attributes_accessor_intro` が内部エラーを返す。`JBoundary.lean` の `invalidAccessor` は型の付いた実際の入力を構成し、結果が `.fault "attributes_accessor_intro"` に等しいと証明する。`JUse.lean` の `unrestricted_false` は、これを使って無条件の成功命題を否定する。この反例だけから、正しい JavaScript プログラムがこの入力を生成できるとは結論できない。

そこで各操作の十分条件を明示し、条件を満たす入力に対して結果が宣言型を持ち、内部エラーを含まないことを証明した。第23章の関数をそのまま呼ぶ `JChecked.lean` を追加した。結果に対する検査を呼び出し側の前提に置かず、実装を展開して証明する。

| 実装 | 型付き関数 | 入力の型とエラー不在だけで十分 | 追加条件あり |
|---|---:|---:|---:|
| JStatic | 775 | 775 | 0 |
| JProofNumbers | 35 | 10 | 25 |
| JProofFields | 43 | 4 | 39 |
| JProofControl | 83 | 67 | 16 |
| JProofStore | 65 | 33 | 32 |
| JProofSyntaxOps | 18 | 6 | 12 |
| **合計** | **1,019** | **895** | **124** |

名前と引数の数で重複を除くと1,020組。`apply` と `++` の多重定義で4行増え、型の展開時に処理する5行を含めて台帳は1,024行になる。124件の追加条件は証明に使った十分条件であり、最弱条件とは限らない。

### 24.2 何を型と全域性と呼ぶか

`JsProof.JSCert.Typed.Total` 内で次のように定義する。

```lean
def Safe {s : Ty} (x : E s) := Has s x.val ∧ x.val.ok = true
def Clean (s : Ty) := {x : E s // x.val.ok = true}
```

- `E s` は第23章の `Has` による構築証拠を保持する。`Has.apply` はシグネチャと引数の型から結果の型を与えるため、この部分は既存の証拠を再利用する。生の出力に独立の表現判定を行って型を再構築したわけではない。
- `T.ok` は `.fault` で偽、ノードでは全子要素を再帰的に検査し、それ以外で真になる。内部エラーを含むノードも除外する。JavaScript で仕様上許される例外終了は表現できる。
- `accept_iff` と `rejected_iff` は既存の結果を `Clean` に変換できる条件を両側から示す。`success_unique` は `Safe x` から、変換が元の生データと型を持つ唯一の結果を返すことを示す。一意性の対象はこの変換である。
- `Checked` の各関数は `Clean` の引数と必要な証拠を取り、`Clean` を直接返す。Lean の停止性検査に加えて、指定した定義域内で内部エラーが起きないことを保証する。異なる操作をつなぐとき、次の関数が要求する追加条件はその都度証明する。

### 24.3 証明の分解と既存実装の再利用

1. `JRoute0` から `JRoute5` までの1,020定理で、実際の `catalog.find?` が指定された行を返すことをカーネルで検査する。節点692、事前割当49、文字列36、計算243の各経路を区別する。事前割当の位置と文字列の存在は別に示す。
2. `JTotal.lean` の `calcOp` で計算経路を実際の `compute` に帰着させる。順に試す各実装がすべて失敗した場合の `.fault` も証明対象に含める。第22章の `ObjectDescriptor`、`NumberOrder`、`Test262Decimal` とその依存先を引き続き使う。証明専用の数値演算や別ヒープへの差し替えは行わない。
3. `JValid` と `JCommonProof` に添字、数値演算、変換、比較、終了結果の補題を集約した。`JStoreProof` と `JMoreProof` では `IsObj` によってオブジェクト本体と補助データの配置を、`Mapped` によって表の各要素から値を取り出せることを表す。領域割当では次の番号が整数であることも要求する。
4. `JInitialProof` で初期オブジェクト74個を個別に検査する。生成した表と実装の `initialObjects` の定義上の等しさを `rfl` で確認し、`initial_ok` で初期状態全体の内部エラー不在を示す。
5. `JSyntaxProof` では構文木の再帰を追って注釈付けと宣言収集を検証する。`VarShape` は変数宣言の各要素から先頭の項を読めることを要求する。`F` の計算は既定設定 `{}` を使う。`parseAny` は任意の設定で構文解析表の照合結果が真偽値になることを示す。表に記録された構文木の正しさは別の課題である。

型展開の5行は `JBoundary.lean` で別に扱う。`int` と `value` は対応する型トークンとの等式、`@nil` は空リストとの等式と内部エラー不在、`@specret_out` は型付き異常終了との対応と安全性、`asType` は生の演算の内部エラー不在を証明した。型付きコード上の `asType` は Lean の `show` で型検査される。任意の型へのキャストを正当化する定理は導入しない。

### 24.4 利用例と残る証明義務

`JUse.lean` から、条件なしで合成できる例と、追加の証拠を使う例を抜き出す。

```lean
def boolValue : Clean .t_value := value_prim_1 (prim_bool_1 true_0)
def descriptorExample : Clean .t_attributes_accessor :=
  makeAccessor absentAccessor absentAccessor true_0 true_0
#check_failure makeAccessor boolValue absentAccessor true_0 true_0
#check_failure value_prim_1 true_0
```

`absentAccessor` は `undefined` に対して `acc? = some none` を証明して構成する。`AccessorArg` は `undefined` またはオブジェクト参照を受け付ける。参照先が呼び出し可能かどうかの検証はこの表現検査の範囲外である。`boolValueClean` は、合成結果の生データが実際に `yes` と一致することも示す。

既存の938規則は互換性を維持するため従来の `F` を呼ぶ。今回の証明を規則単位の安全性へ引き上げるには、各出現箇所について次の作業が残る。

1. 規則の入力に対する状態、構文木、値の表現不変条件を定める。特に `Has.apply` だけからは内部エラーを排除できない。
2. 子判断の帰納法の仮定と先行する側条件から、`totality.csv` の当該シグネチャが必要とする証拠を導く。例えば getter が不適切な場合は、記述子生成に到達する前に例外経路へ移ることを示す。
3. 各操作の結果に対して次の操作が要求する形とヒープ整合性が保存されることを示す。現段階では全規則の進行・保存、全プログラムの停止、Coq 版との意味論的同値性は未証明である。

### 24.5 検査の再現

第23.5節と同じ固定版を用い、ZIP 展開先で `bash replay.sh /path/to/javascript-lean /path/to/jscert` を実行する。第24章だけを再検査する場合は、前章のビルドを終えた作業ディレクトリで `LEAN_PATH` をその `out` の絶対パスに設定し、展開先の `proofs.sh` を Bash で実行してから `python3 verify.py` を実行する。

- `routes.py`、`initialproof.py`、`computations.py`（`total.py` を読み込む）が証明と台帳を生成する。`totality.csv` は関数名、引数型、結果型、定義域の分類、ファイル、行番号、定理名と命題を記録する。`clean`、`shape`、`elaboration` がそれぞれ895、124、5行に対応する。
- Lean 4.37.1 で第24章のモジュールを警告もエラーとしてコンパイルした。`JUse` の2件の型不一致は `#check_failure` による期待した拒否である。
- `totality.audit` は1,024件と補助6件、`checked.audit` は1,019関数と補助6件の `#print axioms` 出力を収録する。`verify.py` で宣言名と件数を照合し、依存する公理が `propext`、`Classical.choice`、`Quot.sound` の範囲内であることを確認した。監査の件数には同じ証明を利用する関数も含む。

