# Primitive values and short-circuit evaluation

[Quick start](../../../README.md) · [Milestones](README.md) · [Test driver](../../../tests/values.mjs)

The M2 reader accepts one strict ES module of unary functions. Each function consists of a single `return expression;`. Every nonconstant leaf refers to its parameter. The expression language supports primitive literals, `!`, `&&`, `||`, `??`, `?:`, selected comparisons, `Number.isNaN`, `Number.isFinite`, `Object.is` against signed zero, and direct or optional reads of `length` and indices 0 through 7. The reader rejects mixing `??` with unparenthesized `&&` or `||`, a line break after `return`, shadowing an intrinsic, and unconsumed input. Source locations count UTF-8 bytes.

The model assumes a strict module with ordinary primitive arguments, the standard global bindings and unmodified intrinsics used by the supported expressions. It makes no blanket assumption about inherited numeric properties. It excludes object coercion, fractions and exponent syntax in source literals, calls to user functions, stores, and dynamic keys. The numeric input type still covers all binary64 values. M1 continues to handle the separate BigInt and direct-call fragment.

## What Lean proves

For any supported expression `e` and argument `x`, [exec_exact](../../../lean/ValueModel.lean) characterizes the outcomes reachable by the [step relation](../../../lean/ValueMachine.lean). Evaluate the tree once for the shape of `x`, then instantiate its symbolic result with `x`. The result is exactly the one obtained by the concrete machine.

The [partition](../../../lean/ValueDomain.lean) has 20 cases. Two account for nullish values, two for booleans, two for BigInts, five for Numbers, and nine for string lengths. `covers` proves membership for every value. The last string class includes every length of at least eight. The bound comes from the largest index in the grammar. The symbolic result keeps the argument, the full length, the selected UTF-16 code unit, or an exact constant. A proof for the last class thus covers arbitrarily many distinct strings up to the specification's length limit.

The [control-flow theorem](../../../lean/ValueLogic.lean) proves by structural induction that replacing each symbolic payload with its concrete value preserves branch selection. `read_exact` discharges the leaf obligations. `tick_iff` connects one executable step to the ten step rules. `deterministic` rules out a second successor. `terminates` proves that the structural step bound suffices and every larger budget gives the same result. The bound counts machine transitions. It excludes parsing, BigInt costs, and other host resource limits.

| Feature | Specification in ECMA-262, 16th edition | Implementation and evidence |
| --- | --- | --- |
| Binary64 values and comparison | [Number](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-number-type) and [strict equality](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-isstrictlyequal) | [NumberValue](../../../lean/NumberValue.lean) and [NumberBoundary](../../../lean/NumberBoundary.lean) preserve all non-NaN encodings, distinguish the signs of zero for SameValue, and identify NaN payloads. |
| Integer conversion | [Number rounding](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-number-type) | [NumberPrecision](../../../lean/NumberPrecision.lean) proves nearest-even rounding and exact integers up to absolute value 2⁵³. The next positive integer rounds back to 2⁵³. [NumberOverflow](../../../lean/NumberOverflow.lean) proves the first magnitude rounded to infinity is 2¹⁰²⁴ − 2⁹⁷⁰. |
| Numeric order | [Number::lessThan](https://262.ecma-international.org/16.0/#sec-numeric-types-number-lessthan) | [NumberOrder](../../../lean/NumberOrder.lean) proves comparisons on finite values using exact integer multiples of 2⁻¹⁰⁷⁴. NaN makes all four operators false. For an index below 2⁵³ the Number comparison on a string's length agrees with the natural number comparison. |
| UTF-16 and literals | [String](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-string-type) and [string literals](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html#sec-literals-string-literals) | [TextValue](../../../lean/TextValue.lean) relates the string scanner to an inductive reading relation. The two share the one-chunk decoder. `codePointAt` combines a valid surrogate pair. An indexed read returns one code unit, including a lone surrogate. |
| Property access | [StringGetOwnProperty](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-stringgetownproperty) and [optional chains](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-optional-chains-runtime-semantics-evaluation) | [ValueModel](../../../lean/ValueModel.lean) distinguishes an own value, an optional nullish read, a TypeError, and a lookup that needs the prototype. |
| Logical and conditional expressions | [ToBoolean](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-toboolean), [short-circuit evaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-binary-logical-operators-runtime-semantics-evaluation), and [conditionals](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-conditional-operator-runtime-semantics-evaluation) | [ValueLogic](../../../lean/ValueLogic.lean) separates truthiness from nullishness. `neg` and `invert` implement negation, `bin`, `skip`, and `take` implement logical operators, and `cond`, `yes`, `no`, and `abrupt` handle conditional expressions. `leaf` reads a value. |

## Reading the source and preserving M1 behavior

[Source.parseAll_sound](../../../lean/ValueSource.lean) gives an inventory of every successfully parsed module. The lexer consumes the entire byte sequence. The declaration parser consumes the token stream, accepts at least one function, and returns unique names in strictly increasing byte-offset order. Each offset points to the first keyword of its declaration. The proof also checks binding names, index bounds, and UTF-16 code units. The length of each literal is bounded by the file size in bytes. [SourceFacts](../../../lean/SourceFacts.lean) lifts the execution theorem to every declaration of a parsed file of at most 2⁵³ − 1 bytes. These statements use the lexical and expression rules in this project.

For BigInt and boolean literals, bound variables, `&&`, `||`, and conditional expressions, the [machine correspondence](../../../lean/ValueBridge.lean) relates every reachable state and preserves the original call history. For each step budget both machines finish or both exhaust their budgets. The [two translations](../../../lean/ValueBridgeRoundtrip.lean) are inverses on the shared fragment. [PrimitiveBridge](../../../lean/PrimitiveBridge.lean) connects that result to M2 concrete and symbolic evaluation. The translation checks every arm, including skipped branches. It excludes calls, arithmetic, and all new M2 operations.

## Why an inherited read suspends verification

```js
function safe(s) { return s.length > 0 ? s[0] : undefined; }
function risky(s) { return s?.[0]; }
```

For a string argument, the guard in `safe` justifies every indexed read. The empty string skips the read. The optional chain in `risky` only guards against nullish receivers. On the empty string, a getter on `String.prototype` could run. The model reports a prototype lookup and propagates it through the enclosing expression. It cannot certify that path as an isolated return or exception. [Kernel examples](../../../tests/ValueExamples.lean) cover guarded reads, skipped lookups, exceptions and signed zero. [Parser tests](../../../tests/ValueSourceTests.lean) include unsupported and malformed inputs.

## Reproducing the measurements

```sh
mkdir -p artifacts
node tests/values.mjs > artifacts/values.json
jq '{audit: (.audit | length), syntax, numbers, order, text, controls, timingsMs}' artifacts/values.json
```

The driver starts in a clean temporary directory, compiles dependencies in order with `lean -j1`, and rejects warnings or unapproved axioms. It records wall time in milliseconds per invocation. The [CI gate](../../../scripts/ci.sh) fixes the denominators and checks that each audit entry uses at most `propext`. Axioms are checked for the named definitions and theorems. This count includes executable definitions and examples.

| Suite | Denominator | Oracle |
| --- | ---: | --- |
| [Numbers](../../../tests/compare-numbers.mjs) | 52,220 | DataView, JavaScript comparisons and conversion from BigInt |
| [Order](../../../tests/compare-order.mjs) | 26,275 | Four relational operators, strict equality, and SameValue across exact, rounded, and unordered inputs |
| [Text](../../../tests/compare-text.mjs) | 891 | Own indexed values, code points, literal decoding, rejected syntax and malformed UTF-8 |
| [Control flow](../../../tests/compare-controls.mjs) | 675 | 25 fixed functions × 27 arguments. Throwing prototype getters expose 123 inherited reads. Another 12 evaluations throw TypeError. |
| [Reader](../../../tests/ValueSourceTests.lean) | 216 | Kernel reductions to the expected AST or a parser rejection |

The control driver checks both concrete and symbolic outcomes against the [fixed functions](../../../tests/controls.mjs). It records an example for every step constructor and checks the inventory against the Lean definition. The differential suites are independent diagnostics. None of their observations enter the proof assumptions. These results do not establish parser equivalence to ECMAScript, conformance of an engine, or coverage of the entire language.
