# Test262 engine disagreements

[Proof coverage](coverage.md) · [Method and reproduction](../../test262/README.md#engine-disagreements)

All listed files stay pending. The CI checks the Lean proofs for every entry and replays each known engine disagreement.

## Runtime

| Upstream source | Mode | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`assign-to-global-undefined.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/identifier-resolution/assign-to-global-undefined.js) | strict | ReferenceError | Normal completion with value 5 |

## Module resolution

The test requires the host to load the dependency and detect its syntax error during resolution. The pinned Node.js version rejects the entry module at parse time.

| Upstream source | Mode | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`import-defer-of-syntax-error-fails.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/import/import-defer/errors/syntax-error/import-defer-of-syntax-error-fails.js) | module | SyntaxError during resolution | SyntaxError during parsing |

## Namespace as a super assignment receiver

In [this module](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/namespace/internals/super-access-to-tdz-binding.js), `super.foo = 14` starts at a prototype without a setter. [OrdinarySetWithOwnDescriptor](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarysetwithowndescriptor) reads the receiver's own descriptor. Lean derives the expected ReferenceError because the export is still uninitialized. The pinned Node.js runtime links successfully and fails the assertion with `Expected a ReferenceError but got a TypeError`.

## Re-exported bindings

Lean resolves these imports to a single binding. Node.js throws a SyntaxError while linking. The namespace cases follow the [current ParseModule rules](https://tc39.es/ecma262/multipage/ecmascript-language-scripts-and-modules.html#sec-parsemodule).

| Upstream source | Modes | Expected and proved | Node.js diagnostic |
| --- | --- | --- | --- |
| [`namespace-unambiguous-if-export-star-as-from-and-import-star-as-and-export.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-export-star-as-from-and-import-star-as-and-export.js) | module | Normal completion | `The requested module './namespace-unambiguous-if-export-star-as-from-and-import-star-as-and-export.js' contains conflicting star exports for name 'foo'` |
| [`namespace-unambiguous-if-export-star-as-from.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-export-star-as-from.js) | module | Normal completion | `The requested module './namespace-unambiguous-if-export-star-as-from.js' contains conflicting star exports for name 'foo'` |
| [`namespace-unambiguous-if-import-star-as-and-export.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-import-star-as-and-export.js) | module | Normal completion | `The requested module './namespace-unambiguous-if-import-star-as-and-export.js' contains conflicting star exports for name 'foo'` |
| [`instn-star-iee-multi-cycle-same-name.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/instn-star-iee-multi-cycle-same-name.js) | module | Normal completion | `Detected cycle while resolving name 'foo' in './instn-star-iee-multi-cycle-same-name-a_FIXTURE.js'` |

## Restricted function properties

The [restricted properties](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-addrestrictedfunctionproperties) share one `%ThrowTypeError%` per realm. The four accessors on this Node.js build have different identities. Both modes reach the expected failed comparison.

| Upstream source | Modes | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`arguments/prop-desc.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Function/prototype/arguments/prop-desc.js) | sloppy, strict | Normal completion with a shared intrinsic | Test262Error from assert.sameValue |
| [`caller-arguments/accessor-properties.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Function/prototype/caller-arguments/accessor-properties.js) | sloppy, strict | Normal completion with a shared intrinsic | Test262Error from assert.sameValue |
| [`caller/prop-desc.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Function/prototype/caller/prop-desc.js) | sloppy, strict | Normal completion with a shared intrinsic | Test262Error from assert.sameValue |

## Object environment records

These Scripts use `with`. The [object environment rules](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records) check the property both when resolving the name and when reading or writing its value. The runner checks the error identity, message and state at the failed assertion.

| Upstream source | Mode | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`get-binding-value-call-with-proxy-env.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/get-binding-value-call-with-proxy-env.js) | sloppy | Normal completion | Test262Error. Missing second has trap |
| [`get-binding-value-idref-with-proxy-env.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/get-binding-value-idref-with-proxy-env.js) | sloppy | Normal completion | Test262Error. Missing second has trap |
| [`get-mutable-binding-binding-deleted-in-get-unscopables-strict-mode.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/get-mutable-binding-binding-deleted-in-get-unscopables-strict-mode.js) | sloppy | Normal completion | Test262Error. Missing ReferenceError |
| [`set-mutable-binding-binding-deleted-in-get-unscopables-strict-mode.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/set-mutable-binding-binding-deleted-in-get-unscopables-strict-mode.js) | sloppy | Normal completion | Test262Error. Missing ReferenceError |
| [`set-mutable-binding-idref-compound-assign-with-proxy-env.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/set-mutable-binding-idref-compound-assign-with-proxy-env.js) | sloppy | Normal completion | Test262Error. Changed has and unscopables order |
| [`set-mutable-binding-idref-with-proxy-env.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/set-mutable-binding-idref-with-proxy-env.js) | sloppy | Normal completion | Test262Error. Missing second has trap |
| [`unscopables-inc-dec.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/with/unscopables-inc-dec.js) | sloppy | Normal completion | Test262Error. Two reads instead of one |

## Array concatenation

At the safe-integer limit, reading the first indexed getter should throw. The pinned Node.js build completes the call and the harness assertion fails.

| Upstream source | Modes | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`arg-length-near-integer-limit.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Array/prototype/concat/arg-length-near-integer-limit.js) | sloppy, strict | Normal completion after catching the getter exception | Test262Error from assert.throws |

## Class fields

Test262 expects an escaped field name followed by another class element. Lean proves normal completion. Node.js rejects the source during parsing.

| Upstream source | Modes | Expected and proved | Node.js |
| --- | --- | --- | --- |
| [`expressions/class/elements/escaped-get-field-asi-before-comment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-get-field-asi-before-comment.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-get-field-asi-before-computed-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-get-field-asi-before-computed-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-get-field-asi-before-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-get-field-asi-before-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-get-field-asi-before-method.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-get-field-asi-before-method.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-get-field-asi-before-private-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-get-field-asi-before-private-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-set-field-asi-before-comment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-set-field-asi-before-comment.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-set-field-asi-before-computed-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-set-field-asi-before-computed-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-set-field-asi-before-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-set-field-asi-before-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-set-field-asi-before-method.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-set-field-asi-before-method.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`expressions/class/elements/escaped-set-field-asi-before-private-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/class/elements/escaped-set-field-asi-before-private-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-get-field-asi-before-comment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-get-field-asi-before-comment.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-get-field-asi-before-computed-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-get-field-asi-before-computed-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-get-field-asi-before-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-get-field-asi-before-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-get-field-asi-before-method.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-get-field-asi-before-method.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-get-field-asi-before-private-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-get-field-asi-before-private-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-set-field-asi-before-comment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-set-field-asi-before-comment.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-set-field-asi-before-computed-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-set-field-asi-before-computed-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-set-field-asi-before-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-set-field-asi-before-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-set-field-asi-before-method.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-set-field-asi-before-method.js) | sloppy, strict | Normal completion | SyntaxError during parsing |
| [`statements/class/elements/escaped-set-field-asi-before-private-field.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements/escaped-set-field-asi-before-private-field.js) | sloppy, strict | Normal completion | SyntaxError during parsing |

## Parser

The Lean proof expects a syntax error during parsing. Node.js accepts these Scripts. The harness never executes them.

| Upstream source | Syntax | Modes |
| --- | --- | --- |
| [`direct-callexpression-as-for-in-lhs.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression-as-for-in-lhs.js) | Call expression as assignment target | strict |
| [`direct-callexpression-as-for-of-lhs.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression-as-for-of-lhs.js) | Call expression as assignment target | strict |
| [`direct-callexpression-in-compound-assignment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression-in-compound-assignment.js) | Call expression as assignment target | strict |
| [`direct-callexpression-in-postfix-update.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression-in-postfix-update.js) | Call expression as assignment target | strict |
| [`direct-callexpression-in-prefix-update.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression-in-prefix-update.js) | Call expression as assignment target | strict |
| [`direct-callexpression.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/direct-callexpression.js) | Call expression as assignment target | strict |
| [`parenthesized-callexpression-in-compound-assignment.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/parenthesized-callexpression-in-compound-assignment.js) | Call expression as assignment target | strict |
| [`parenthesized-callexpression.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/assignmenttargettype/parenthesized-callexpression.js) | Call expression as assignment target | strict |
| [`nested-arrow-assignment-expression-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-arrow-assignment-expression-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-arrow-assignment-expression-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-arrow-assignment-expression-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-arrow-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-arrow-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-arrow-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-arrow-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-arrow-function-await-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-arrow-function-await-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-arrow-function-await-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-arrow-function-await-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-arrow-function-return-await-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-arrow-function-return-await-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-arrow-function-return-await-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-arrow-function-return-await-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-function-await-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-await-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-function-await-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-await-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-function-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-function-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-function-return-await-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-return-await-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-function-return-await-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-function-return-await-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-async-gen-await-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-gen-await-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-async-gen-await-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-async-gen-await-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-block-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-block-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-block-labeled-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-block-labeled-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-block-labeled-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-block-labeled-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-block-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-block-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-do-while-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-do-while-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-do-while-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-do-while-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-else-braceless-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-else-braceless-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-else-braceless-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-else-braceless-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-else-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-else-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-else-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-else-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-function-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-function-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-function-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-function-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-function-return-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-function-return-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-function-return-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-function-return-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-if-braceless-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-if-braceless-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-if-braceless-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-if-braceless-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-if-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-if-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-if-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-if-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-while-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-while-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`nested-while-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-while-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`nested-with-expression-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-with-expression-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy |
| [`nested-with-expression-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-with-expression-no-new-call-expression-prop-access.js) | Dynamic import | sloppy |
| [`nested-with-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-with-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy |
| [`nested-with-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/nested-with-no-new-call-expression-prop-access.js) | Dynamic import | sloppy |
| [`top-level-import-source-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/top-level-import-source-no-new-call-expression-prop-access.js) | Source-phase import | sloppy, strict |
| [`top-level-no-new-call-expression-prop-access.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/top-level-no-new-call-expression-prop-access.js) | Dynamic import | sloppy, strict |
| [`await-using/syntax/escaped-await.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/await-using/syntax/escaped-await.js) | Escaped resource keyword | sloppy, strict |
| [`await-using/syntax/escaped-using.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/await-using/syntax/escaped-using.js) | Escaped resource keyword | sloppy, strict |
| [`for-of/head-using-escaped.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/for-of/head-using-escaped.js) | Escaped using | sloppy, strict |
| [`for/head-using-escaped.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/for/head-using-escaped.js) | Escaped using | sloppy, strict |
| [`using/syntax/escaped-using.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/using/syntax/escaped-using.js) | Escaped resource keyword | sloppy, strict |

## No engine result

The isolated parser checks for these resource declarations returned no usable diagnostic. CI checks the Lean proof only. These entries do not count as engine disagreements.

| Upstream source | Expected and proved | Modes |
| --- | --- | --- |
| [`await-using-invalid-arraybindingpattern-after-bindingidentifier.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/await-using/syntax/await-using-invalid-arraybindingpattern-after-bindingidentifier.js) | SyntaxError | sloppy, strict |
| [`await-using-invalid-objectbindingpattern-after-bindingidentifier.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/await-using/syntax/await-using-invalid-objectbindingpattern-after-bindingidentifier.js) | SyntaxError | sloppy, strict |
| [`using-invalid-arraybindingpattern-after-bindingidentifier.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/using/syntax/using-invalid-arraybindingpattern-after-bindingidentifier.js) | SyntaxError | sloppy, strict |
| [`using-invalid-objectbindingpattern-after-bindingidentifier.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/using/syntax/using-invalid-objectbindingpattern-after-bindingidentifier.js) | SyntaxError | sloppy, strict |

## Separate diagnostics

These proofs explain an observation outside the set of conformance claims. They contribute to neither proof coverage nor the count of engine disagreements. See [the assumptions and comparison procedure](../../test262/README.md#separate-diagnostics).

| Upstream source | Reason | Observed in both Script modes |
| --- | --- | --- |
| [`DataView/prototype/byteLength/detached-buffer.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteLength/detached-buffer.js) | Edition difference | TypeError after detachment, buffer identity preserved |
| [`DataView/prototype/byteLength/resizable-array-buffer-auto.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteLength/resizable-array-buffer-auto.js) | Edition difference | TypeError on an attached, out-of-bounds view |
| [`DataView/prototype/byteLength/resizable-array-buffer-fixed.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteLength/resizable-array-buffer-fixed.js) | Edition difference | TypeError on an attached, out-of-bounds view |
| [`DataView/prototype/byteOffset/detached-buffer.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteOffset/detached-buffer.js) | Edition difference | TypeError after detachment, buffer identity preserved |
| [`DataView/prototype/byteOffset/resizable-array-buffer-auto.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteOffset/resizable-array-buffer-auto.js) | Edition difference | TypeError on an attached, out-of-bounds view |
| [`DataView/prototype/byteOffset/resizable-array-buffer-fixed.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype/byteOffset/resizable-array-buffer-fixed.js) | Edition difference | TypeError on an attached, out-of-bounds view |
| [`Promise/all/capability-resolve-throws-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/capability-resolve-throws-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/invoke-resolve-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/invoke-resolve-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/invoke-resolve-get-once-multiple-calls.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/invoke-resolve-get-once-multiple-calls.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/invoke-then-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/invoke-then-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/invoke-then-get-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/invoke-then-get-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/iter-next-val-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/iter-next-val-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/all/iter-step-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/all/iter-step-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/capability-resolve-throws-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/capability-resolve-throws-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/invoke-resolve-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/invoke-resolve-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/invoke-then-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/invoke-then-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/invoke-then-get-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/invoke-then-get-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/iter-next-val-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/iter-next-val-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/allSettled/iter-step-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/allSettled/iter-step-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/any/ctx-ctor.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/any/ctx-ctor.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/any/returns-promise.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/any/returns-promise.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/prototype/finally/subclass-species-constructor-reject-count.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/prototype/finally/subclass-species-constructor-reject-count.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/prototype/then/rxn-handler-fulfilled-next-abrupt.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/prototype/then/rxn-handler-fulfilled-next-abrupt.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/prototype/then/rxn-handler-rejected-next-abrupt.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/prototype/then/rxn-handler-rejected-next-abrupt.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/race/invoke-resolve-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/race/invoke-resolve-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/race/invoke-then-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/race/invoke-then-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/race/invoke-then-get-error-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/race/invoke-then-get-error-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/race/iter-next-val-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/race/iter-next-val-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/race/iter-step-err-no-close.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/race/iter-step-err-no-close.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/reject/ctx-ctor.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/reject/ctx-ctor.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/resolve/arg-uniq-ctor.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/resolve/arg-uniq-ctor.js) | Unhandled rejection | One unhandled rejection remains |
| [`Promise/try/avoids-wrap-for-subclass.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/try/avoids-wrap-for-subclass.js) | Edition difference | A new promise wraps the callback result |
| [`Promise/try/avoids-wrap.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Promise/try/avoids-wrap.js) | Edition difference | A new promise wraps the callback result |
