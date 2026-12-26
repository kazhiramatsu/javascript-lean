# Test262 proof harness

[Progress by section and milestone](../docs/test262/coverage.md) · [Pinned inputs](pin.json) · [Selected files](targets.json) · [Lean tests](../tests/Test262Tests.lean)

The goal is a proof of the expected outcome for every file in [TC39 Test262](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test). The current profiles cover a small part of the language. A proof concerns the supplied script in a specified model. Even complete test coverage would leave general ECMAScript conformance and arbitrary application contracts as separate questions.

## Reproduce the graph

Use Node.js 25.2.1, npm, Lean 4.37.1, Bash, curl, tar and jq from the repository root.

```sh
./scripts/test262.sh
```

The script installs the locked YAML reader without package scripts. It downloads the [pinned archive](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7) into an ignored directory under `target/` and checks its SHA-256 before extracting the tests, harness and license. Set `TEST262_ROOT` to an existing checkout to skip the download. With dependencies installed, `node test262/run.mjs` works offline. It checks the complete test and harness trees, including fixtures and line endings, on every run. The repository does not vendor the upstream tests.

Open `artifacts/test262/index.html` locally to browse all files by path, feature, section, expected outcome or proof status. The page works offline and links to the exact upstream sources. The same directory contains `files.json` with metadata and source digests, and `proofs.json` with audited theorems, engine counts and timing measurements. The [CI workflow](../.github/workflows/proof.yml) uploads this directory as a separate `test262-…` artifact. In CI, four isolated workers split the Test262 proof batches. Each worker runs Lean with `-j1`. The independent core proof job uses the same thread limit.

## How a file earns credit

1. [Inventory](inventory.mjs) follows the [pinned interpretation rules](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md). Every non-fixture file in `test/` is included, regardless of extension. The only excluded names contain `_FIXTURE`. Only the copy of the metadata read by the YAML parser gets normalized line endings.
2. The [runner](check.mjs) checks the selected profile against the metadata. A normal Script needs both the original text and the variant with `"use strict";` and a newline prepended. The flags `onlyStrict`, `noStrict`, `raw` and `module` change the required set. A raw module keeps its module goal and original bytes without the harness.
3. Lean imports freshly built modules from a private directory, one process at a time with `-j1`. Fixed templates read source files as data. The kernel checks all proposed intermediates. The [closed equality tactic](../lean/Test262Reflexivity.lean) submits `Eq.refl` through Lean's auxiliary theorem mechanism. This avoids reducing large inputs twice and works for data without a decidable equality instance. The [negative controls](../tests/Test262ReflexivityTests.lean) include an unterminated header that the kernel must reject. The driver checks the full source echo and every expected theorem name, rejects warnings or extra output and accepts only empty axiom sets or `[propext]`.
4. Only after the proofs succeed, Node.js replays the reviewed tests in fresh realms with the pinned harness. Parse errors must arise while constructing the Script. A runtime exception cannot satisfy a parse-error expectation. An unexpected engine result fails this gate. [Known parser disagreements](#parser-disagreements) have their own replay and stay pending. No engine observation is input to Lean.
5. [Coverage](coverage.mjs) requires a unique checked record for each credited file and its exact set of required modes. An unselected file remains pending. An invalid selected file stops publication. Derived data, the [history](history.json), [breakdown](../docs/test262/coverage.md) and [graph](../docs/test262/progress.svg) must agree with the current replay. Synthetic examples, operation-level comparisons and partial scripts never increase coverage.

The two denominators answer different questions. File coverage counts a test once after all required modes pass. Variant coverage counts each required mode separately. The pending groups assign a file to the first applicable category for planning. A file can depend on other missing features as well.

## What Lean proves

- [Positive scripts](../lean/Test262Positive.lean) start in a fresh realm with standard, unchanged intrinsic and assertion bindings. [Header checking](../lean/Test262Source.lean) allows only whitespace and closed comments before the tokenized body. [Parsing](../lean/Test262Syntax.lean) consumes the entire nonempty list of assertions. The grammar supports primitive literals including decimal fractions and exponents, selected Number properties and predicates, `Boolean`, `void`, logical negation, `Object.is` and string messages. The theorem proves normal completion in both modes. Each statement must succeed under the evaluation rules.
- [Assertions](../lean/Test262Assert.lean) model the synchronous contract of [assert.js](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/harness/assert.js). On primitive inputs, the strict equality, zero-sign and NaN branches of the harness agree with equality in the canonical value domain. The [Number predicates](../lean/Test262Number.lean) characterize integer and safe-integer tests using exact signed multiples of 2⁻¹⁰⁷⁴. [Decimal conversion](../lean/Test262Decimal.lean) proves nearest rounding with ties to an even significand over the binary64 grid, with a separate endpoint for overflow. This profile admits decimal coefficients below 10²⁰ and adjusted decimal exponents from −4096 through 4096. [Lexer checks](../lean/Test262LexFacts.lean) account for every recovered decimal slot and token position. No native floating-point result enters a proof.
- [Property scripts](../lean/Test262Properties.lean) contain one complete `verifyProperty` call using the [pinned property helper](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/harness/propertyHelper.js). Each lookup selects a standard method, its `name` or its `length` by path alone. The expected descriptor from the source must match. The [probe](../lean/Test262PropertyHelper.lean) models an ordinary, non-enumerable, configurable own data property. It reads, attempts a write, checks the readback, restores on success and finally deletes the property. [The result](../lean/Test262PropertyResults.lean) determines the unique final state with the property absent for every modeled heap with the specified entry. The bindings and initial intrinsic signatures are assumptions. These tests make no claim about calling the methods themselves.
- [Global descriptors](../lean/Test262Globals.lean) include the name and length of standard functions and constructors. [Constant descriptors](../lean/Test262Constants.lean) use a separate [probe](../lean/Test262ConstantProbe.lean) for protected properties. These checks distinguish writing and deleting a property from observing its initial descriptor.
- [Class scripts](../lean/Test262Class.lean) track allocations, the chain of base classes, instance and static fields, the lexical owner of private names, receiver checks, calls and getters or setters. The [grammar](../lean/Test262ClassSyntax.lean) restricts method bodies to a possible effect and a final expression. Each observation uses the preceding state. A failed lookup or exhausted bound cannot pass an assertion. [Class property scripts](../lean/Test262ClassProperties.lean) interleave these operations with checked descriptor probes. A successful deletion by the harness is visible to later operations.
- [Constructor probes](../lean/Test262Constructors.lean) cover complete scripts using `isConstructor.js` and one or more `assert.throws(TypeError, ...)` assertions. Each `new` expression gets [its own lookup](../lean/Test262ConstructorCalls.lean) in the method family selected by the first global. The [argument semantics](../lean/Test262ConstructorValues.lean) cover small closed initializers and allocations, assuming the standard realm and sufficient resources. A clock read may produce any modeled Number. The proof checks arguments and the missing `[[Construct]]` internal method. An unrelated exception cannot satisfy this assertion.
- [Negative scripts](../lean/TestNegative.lean) require a specific contradiction with [necessary grammar conditions](../lean/TestNegativeGrammar.lean) for a complete isolated statement. These include illegal mixtures of logical and coalescing operators, unary bases of exponentiation and invalid logical assignment targets. [Assignment and update rules](../lean/TestNegativeTargetsGrammar.lean) also cover forbidden left-hand sides, including parenthesized computations and optional chains. [Identifier checks](../lean/TestNegativeNames.lean) decode supported escapes and distinguish reserved words, strict-only restrictions and forbidden writes. [Numeric checks](../lean/TestNegativeNumerics.lean) cover digit separators, leading zeros, fractional BigInt forms and adjoining identifiers. The [string profile](../lean/TestNegativeStrings.lean) checks line boundaries and escapes in quoted strings, directive prologues and untagged templates. It leaves malformed escapes in tagged templates undecided. A [strict-mode theorem](../lean/TestNegativeTargetsStrict.lean) transports a witnessed violation to the prefixed source. Strict-only violations still require a check on the prefixed source. The model deliberately leaves legacy call targets of ordinary assignments and updates undecided. A lexical or parser failure alone gives no evidence. The [exclusion theorem](../lean/TestNegative.lean) rules out acceptance by any larger grammar satisfying these conditions. See [ECMA-262, 16th edition](https://262.ecma-international.org/16.0/).
- [Binding errors](../lean/TestNegativeBindings.lean) use an anchored lexical observation and the binding or parameter context. A delimiter must fix the observation independently of the remaining source. [RegExp errors](../lean/TestNegativeRegExp.lean) arise from necessary conditions on an isolated literal, including its flags. [Dynamic import errors](../lean/TestNegativeImports.lean) use a [grammar](../lean/TestNegativeImportGrammar.lean) that admits both [source-phase imports](https://tc39.es/proposal-source-phase-imports/) and [deferred module evaluation](https://tc39.es/proposal-defer-import-eval/). Missing support for a proposal alone cannot supply the contradiction.

The [Test262 rules](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md#test262-defined-bindings) allow harness overrides. Lean models the relevant binding behavior. It does not verify the entire JavaScript implementation of the harness. The correspondence of the grammar, intrinsics and assumptions with the standard still needs human review. File discovery, metadata interpretation, tooling and the counting logic sit outside the kernel. Modules, raw tests, other helper includes, host features, asynchronous completion, resolution errors and runtime-negative cases are inventoried but remain outside these initial proof profiles. Node's VM is only used for selected pinned inputs and provides no security boundary for untrusted scripts.

## Parser disagreements

[These cases](../docs/test262/differences.md) have an audited Lean rejection and a Test262 expectation of a parse-time `SyntaxError`. The pinned Node.js parser accepts the same source. All affected files remain **pending**. Both the rejection and the unexpected parse success have to reproduce in every listed mode. Any change fails the check and requires review of [the list](divergences.json).

For example, the [original test](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/dynamic-import/syntax/invalid/top-level-no-new-call-expression-prop-access.js) uses `new import('').prop`. The [ECMAScript grammar](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#prod-ImportCall) allows an `ImportCall` as a `CallExpression`. An unparenthesized chain on that call cannot supply the constructor operand here. Parentheses around the call can change the parse. Node.js 25.2.1 accepts the following smaller example. This command parses without executing any code from the string.

```sh
node --input-type=module -e 'import { Script } from "node:vm"; new Script("new import(\"\").prop"); console.log(process.versions.v8)'
```

## Parallel replay

Local runs check the entire suite serially. In CI each worker gets a disjoint set of whole batches, each with up to eight files. The [collector](parts.mjs) recomputes the inventory and assignments and checks the implementation digest, tools, module list, case numbers, proof names, allowed axioms, paths, input digests and required modes. It replays the engine checks centrally. This relies on trusted CI workers and their artifact transport. The receipts are audit records. A fresh serial run is required to record a point.

For a local check of the same partitioned path, start with the dependencies and corpus installed, and run each part in turn.

```sh
set -e
parts=$(mktemp -d)
for i in 0 1 2 3; do
  TEST262_OUT="$parts" node test262/run.mjs --worker "$i" 4
done
node test262/run.mjs --collect "$parts" 4
```

In a partitioned report, `replayMs` sums batch times across the workers. `totalMs` estimates elapsed processing time using the longest worker plus the controller. Workflow scheduling, downloads and artifact transfers have their own overhead.

## Ordinary objects and intrinsic metadata

The [object model](../lean/ObjectModel.lean) distinguishes own and inherited descriptors, receiver identity, accessor calls, thrown completions and the resulting heap. [Execution](../lean/ObjectAccess.lean) uses bounded prototype search. [Rules](../lean/ObjectRules.lean) and [bounds](../lean/ObjectBounds.lean) relate the search to the ordinary-object semantics. A search that exhausts its budget has no answer. [Effects](../lean/ObjectEffects.lean) and [frame properties](../lean/ObjectFrame.lean) describe which data writes change the heap and which unrelated lookups survive. Accessor calls are parameters that can return a value or throw and carry an updated state.

[Method signatures](../lean/Test262Methods.lean) come from [ECMA-262, 16th edition, §18](https://262.ecma-international.org/16.0/index.html#sec-ecmascript-standard-built-in-objects) and selected clauses in §§20–28. The [generator](derive.mjs) uses the published HTML with an exact digest. It counts required parameters, accounts for explicit length overrides, and recognizes the `Set.prototype.keys` alias of `values`. The [Reflect table](../lean/Test262Properties.lean) is written separately. The table is reviewable input to the model. Neither engine results nor descriptor expectations from the tests generate the table.

```sh
curl -fsSL https://262.ecma-international.org/16.0/index.html -o /tmp/ecma262-16.html
node test262/derive.mjs /tmp/ecma262-16.html | diff - lean/Test262Methods.lean
```

[Object comparisons](../tests/compare-objects.mjs) exercise reads, writes, strict assignments and key order. They also compare individual Reflect operations from [separately pinned scripts](../tests/object-test262.json) in both modes. These script runs and instrumented observations appear only under `objectChecks` in the report. They cannot add a file to the graph.

## Extend the series

After a semantic change, `node test262/run.mjs --suggest` scans supported normal and parse-error scripts and groups proposals by proof profile. Review any additions to [targets.json](targets.json). The proposal has no effect on the graph. Add regression controls for newly supported syntax and altered expectations. With an updated manifest, record a distinct milestone and check it again.

```sh
node test262/run.mjs --record "New proof profile"
node test262/run.mjs
```

Each point hashes the sorted tuples of path, source SHA-256, proof profile and modes. Rerunning the same set leaves the series unchanged. CI replays the current point and rejects stale generated files. Historical runs are preserved by Git. Changing the upstream revision requires a new series and an explicit review of the denominators and CI thresholds. The times in the artifact separate inventory, replay by profile, engine comparison and module builds. They vary by machine and never change the tracked graph.
