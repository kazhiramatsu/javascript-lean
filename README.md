# javascript-lean

Verify every function in a small JavaScript module, a dependency-free npm package or a single bundled file against separate contracts in Lean 4. The verifier reads the source and the contract, checks every declaration including private helpers, and proves a result for **every input allowed by each contract**. When it can disprove a claim, it reports an input and a checked result or exception.

[Example module](examples/guarded.mjs) · [Contract](examples/guarded.spec.json) · [Design and roadmap](docs/design/javascript-lean/README.md) · [CI workflow](.github/workflows/proof.yml)

Choose the command that matches your module. Each profile checks every declaration, including unexported helpers.

| Command | Supported code | Example |
| --- | --- | --- |
| `js-proof verify` | BigInt arithmetic, booleans, local constants and acyclic calls | [Division by zero](examples/guarded.mjs) |
| `js-proof artifact verify` | A self-contained ES module, including supported TypeScript compiler and bundler output | [An emitted arrow function](examples/npm/emitted/share.mjs) |
| `js-proof package verify` | All declared public routes and private functions of a small ESM package | [A package with two public paths](examples/npm/guarded/package.json) |
| `js-proof package verify --emitted` | A package and a corresponding single-file output checked against the same contracts | [Compare source and output](examples/npm/README.md#compare-the-package-with-its-emitted-file) |
| `js-proof linked verify` | BigInt and Boolean contracts across named imports | [A guarded import](examples/esm/contracts/entry.mjs) |
| `js-proof values verify` | Unary expressions over Numbers, UTF-16 strings, BigInts, booleans, `null` and `undefined` | [Nullish defaults and signed zero](examples/values.mjs) |
| `js-proof descent verify` | A recursive BigInt sum over an arithmetic progression | [Stride of three](examples/stride.mjs) |
| `js-proof flow infer` | BigInt functions with local assignments, branches, acyclic calls and exceptions | [Short-circuit division](examples/flow/README.md#infer-bigint-expression-behavior) |
| `js-proof flow check` | Trusted Lean proofs over a strict module with mutable state, loops and calls through values | [A callback with a guarded precondition](examples/flow/quotient.mjs) |
| `js-proof flow partial` | Every reached call and every completion, allowing nontermination | [Two mutually recursive modules](examples/flow/README.md#prove-partial-correctness) |
| `js-proof flow refute` | Checked counterexamples for exported calls, including linked modules | [A failed call through a function value](examples/flow/README.md#check-a-counterexample) |

## Find the failing expression

```sh
./js-proof artifact verify examples/npm/failing/calls.mjs \
  examples/npm/failing/calls.contract.json --human
```

```text
error[call-precondition]  divide(0n) violates the argument contract
  --> examples/npm/failing/calls.mjs:6:23
   |
 6 |   return divide(1n) + divide(x);
   |                       ~~~~~~~~~  requires x !== 0n
```

Only the second call fails. The complete diagnostic links to the [required
condition](examples/npm/failing/calls.contract.json#L9), shows the input
`total(0n)` and suggests how to handle zero. A checked counterexample
exits with 1. An incomplete proof exits with 2. [Read the full example
and repair](examples/npm/README.md#read-a-counterexample) or
[show the ranges in VS Code](editors/vscode/README.md).

Use `--json` for structured diagnostics and `--lean-details` for internal
proof failures. Interactive verification defaults to English source
excerpts. For nested calls, follow the source locations from the entry
point to the failing call. Redirected output defaults to JSON.

## Test262 proof coverage

The long-term goal is to prove the expected outcome of every [TC39 Test262](https://github.com/tc39/test262) file in Lean. A file counts only when the complete source has a proof for **every required mode** under the supported semantics. Every credited mode also has to match the pinned Node.js observation. [Engine disagreements and missing diagnostics](docs/test262/differences.md) stay pending. The tests cover concrete cases. The contract commands above quantify over all admitted inputs.

The graph shows every milestone since the [first Test262 run](https://github.com/kazhiramatsu/javascript-lean/commit/91e0993d95abdcd6e54548f98126c94c911d80c8) on December 27, 2026 (JST). The horizontal axis gives each milestone equal space. Day boundaries use Japan Standard Time. The [full history](docs/test262/coverage.md#history) lists the date and counts for every point.

[![Test262 files proved from the starting baseline through the latest milestone, with remaining counts by section](docs/test262/progress.svg)](docs/test262/coverage.md)

[![Lean proofs and matching engine results for each outcome](docs/test262/outcomes.svg)](docs/test262/coverage.md#expected-outcomes)

[Coverage by expected outcome](docs/test262/coverage.md#expected-outcomes) · [Module evidence](docs/test262/coverage.md#module-evidence) · [Breakdown and proved sources](docs/test262/coverage.md) · [Run the harness and explore all files](test262/README.md) · [Machine-readable counts](docs/test262/summary.json)

How many of those files can also run on the same abstract machine? The [Flow proofs](examples/flow/README.md#test262-script-agreement) connect each supported script to an execution on that machine. The graph tracks the overlap from the first Test262 baseline. It includes module resolution and excludes parse rejections. [Milestone data and counting rules](test262/README.md#composed-executions)

[![Proved Test262 files with a second derivation on the Flow machine](docs/test262/composition.svg)](docs/test262/coverage.md#composed-executions)

[Argument list proofs](test262/README.md#observable-argument-lists) track getter effects and the first exception before a call. [Typed array proofs](test262/README.md#typed-arrays-callbacks-and-result-construction) track reads and writes across callbacks, resizing and buffer detachment. [Temporal proofs](test262/README.md#temporal-option-access-order) distinguish the first invalid option from failures that occur only after the full option list has been read.

Every script registered for [native Promise queue proofs](test262/README.md#promise-queue-semantics) needs both a queue derivation and independently specified callback behavior. The [coverage report](docs/test262/coverage.md#promise-queue-semantics) also tracks how an async generator handles a throwing `constructor` getter during `return()`. Each file counts once.

During a [local replay](test262/README.md), open `artifacts/test262/replay.svg` to track checked batches. A successful run replaces that view with throughput, median and P95 batch times, and a breakdown of the most expensive profiles. The CI artifact includes the same performance graph.

[Coverage by area and milestone](docs/benchmarks/areas.md) tracks 24 areas, with counts for each milestone and the remaining files in each area. [CI performance by commit](docs/benchmarks/README.md) compares throughput, worker counts, batch times and peak memory across measured runs.

## Verifying compiler output

The proof target is the JavaScript that will run. [Check a standalone build or a small package](examples/npm/README.md) with the shipped examples.

```sh
./js-proof artifact verify examples/npm/emitted/share.mjs examples/npm/emitted/share.contract.json
./js-proof package verify examples/npm/guarded --emitted examples/npm/emitted/ratio.mjs
```

The first command reads the emitted bytes and their own contract. The second also checks a correspondence between the original package and the emitted program, including renamed functions, resolved calls and the public API. The [execution theorem](lean/PackageRenameExec.lean) preserves completions and call histories under that correspondence. Optimization passes such as inlining can put a build outside this comparison.

A [tsc-rs example](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/README.md) checks the emitted bytes, including [calls through an imported callback](https://github.com/kazhiramatsu/tsc-rs/blob/86b744f976371748c23aa5ea24a3970cb3d5cec1/proofs/interop/linked/batch.mts). The separate type-erasure theorem covers a smaller single-module language.

The [integration plan](docs/design/javascript-lean/compiler-output.md) explains how [Touchstone](https://github.com/kazhiramatsu/touchstone/blob/7c1ca5a050dfb92cc7c9816fac5439ef501e80f1/README.md) could identify possible callees and how Lean would check their preconditions against the emitted code. For example, knowing that an argument is a BigInt still leaves the obligation to exclude zero before division. Using the resulting facts in [Garnet](https://github.com/kazhiramatsu/garnet/blob/278e3fb3e1d348a657d91f54ba85208371b9d290/README.md) would also require proving that the optimization preserves the observable behavior. Neither tool is required to run the verifier.

## Composing proofs across statements

Use [Flow](examples/flow/README.md) to prove a contract for every function in
one source file. Its [verification conditions](examples/flow/README.md#derive-conditions-from-the-parsed-program)
can expand a call or reuse a proved contract. The [exception example](examples/flow/Conditions.lean)
tracks an allocation through `finally` for every input value.
The [recursive example](examples/flow/Unwind.lean) proves both the
result and the exact request depth for every nonnegative BigInt.

If a program can run forever, [`flow partial`](examples/flow/README.md#prove-partial-correctness)
checks the call conditions and every completed result. It rejects any
reachable instruction that lacks semantics. A [cyclic import example](examples/flow/PingPong.lean)
also proves which inputs return and which keep running in the model.

The [example proof](examples/flow/Quotient.lean) establishes
a nonzero divisor across an indirect call for every BigInt input.
Its `fromUnknown` entry point takes any argument list, checks the first
value at runtime, and returns `null` for a missing or non-BigInt value.
The [sparse array example](examples/flow/Map.lean) proves the same
divisor condition at every callback in [`xs.map(quotient)`](examples/flow/map.mjs).
It accounts for inherited data, holes and the newly allocated result.
[Forward.lean](examples/flow/Forward.lean) proves the same obligation
through [`call`, `apply` and `Reflect.apply`](examples/flow/forward.mjs).
The check uses the argument values and heap at entry to the target.
In [bound.mjs](examples/flow/bound.mjs), `defer(0n)` successfully
creates a function. [The proof](examples/flow/Bound.lean) shows that
calling it would violate the contract even if the caller changed
`this` or passed more arguments. For every nonzero BigInt, calling the
returned function computes the quotient and preserves the new heap.
In [construct.mjs](examples/flow/construct.mjs) a plain call to `Box`
returns its argument. Construction stores the argument on a fresh receiver.
[The two proofs](examples/flow/Construct.lean) distinguish these outcomes
using `new.target`. They show that `unpack(x)` returns the original value
and describe the exact new heap for every admitted input.

[Inherited.lean](examples/flow/Inherited.lean) checks an [entire class
example](examples/flow/inherited.mjs) with symbolic arguments. In the
initial realm, `super()` initializes the derived field and
`super.copy()` reads it from the new receiver. The result is the first
argument, or `undefined` for an empty list. The proof also identifies
the new property and its descriptor.

The [private field example](examples/flow/privateitem.mjs) stores the
first argument through a private setter. A private method reads it back
through a getter. The [proof](examples/flow/PrivateItem.lean) covers
all argument lists in the initial realm, including an omitted argument.
It checks the internal field and the absence of an ordinary property
named `"#item"` on the receiver.

In [relay](examples/flow/relay.mjs), a revocable proxy forwards both
a write and a read through `Reflect`. The [contract](examples/flow/Relay.lean)
proves that both traps receive the proxy, the target retains the first
argument, and the link is revoked before the function returns that value.
It covers every receiver and argument list in the initial realm.

In [dispatch](examples/flow/dispatch.mjs), a callable proxy invokes its
own constructor through a second trap. The [proof](examples/flow/Dispatch.lean)
checks both argument arrays, the identity of `new.target`, the prototype of
the new instance and its stored value for every argument list in the initial realm.

In [inheritedTraps](examples/flow/inheritedtraps.mjs), `Child` extends a
proxy. A write followed by a read would return the same value if the
engine skipped the handler and created an own property on `Child`.
The [proof](examples/flow/InheritedTraps.lean) rules out that execution by
checking both recorded receivers, the handler's store and the absence of
an own property on `Child`.

The [throughBound example](examples/flow/throughbound.mjs) runs `instanceof`
against a bound class. Its [proof](examples/flow/ThroughBound.lean) checks
that the class receives the original subject in its custom
`Symbol.hasInstance` method, even when the subject is a primitive.
It covers every receiver and argument list in the initial realm.

The [wrapFailure example](examples/flow/wrapfailure.mjs) catches a native
`TypeError`, wraps it as the cause of a second error, then throws and
catches the wrapper. Its [proof](examples/flow/WrapFailure.lean) checks
both identities, both error brands, the cause descriptor and the original
argument. It makes no assumption about an engine's diagnostic text.

In [keyedInput](examples/flow/keyedinput.mjs), a user-defined
`Symbol.toPrimitive` hook observes a right-hand-side write. The
[proof](examples/flow/KeyedInput.lean) shows that the conversion runs
after that write and preserves the symbol it returns as a property key.
It covers every argument list in the initial realm.

[Bits](examples/flow/bits.mjs) has [proofs](examples/flow/Bits.lean) for
every BigInt input. Two complements recover the input, a right shift by
one rounds down, and an unsigned shift by zero throws `TypeError`.
All three leave the caller's heap unchanged.

[Power](examples/flow/power.mjs) checks `(-1n) ** n` for every BigInt
exponent, including the `RangeError` for negative inputs. Its
[second contract](examples/flow/Power.lean) checks `x **= 2n` for BigInts
with at most 4,096 magnitude bits. Both functions preserve the caller's heap.

[Maybe](examples/flow/maybe.mjs) calls `obj?.f?.()`. The
[proof](examples/flow/Maybe.lean) covers a nullish object or an ordinary
object with its own data property `f` holding a nullish value or the
module's `owner` function. It proves both short circuits and the receiver
on the method path. All three paths preserve the heap.

[Fallback](examples/flow/fallback.mjs) combines `??` with a Number property,
a global name and a parameter called `undefined`. [The proof](examples/flow/Fallback.lean)
covers all three functions for arbitrary arguments, including omitted values.

[Detached](examples/flow/detached.mjs) shows why a compiler emits
`(0, obj.f)()` for an unbound call. [The proof](examples/flow/Detached.lean)
compares it with `(obj.f)()` and checks the receiver and final heap.

The [exact proof](examples/flow/Exact.lean) covers every input to
[a guarded BigInt conversion](examples/flow/exact.mjs). A Number equal
to an integer in the safe range returns that integer as a BigInt. All
other inputs return `null` without invoking a user conversion hook.

The [present proof](examples/flow/Present.lean) covers every input to
[`x != null`](examples/flow/present.mjs) in any modeled heap, including
revoked proxies. The comparison cannot run a conversion hook.

In [roundedKey](examples/flow/roundedkey.mjs) a Number literal rounds down
while the corresponding BigInt stays exact. The
[proof](examples/flow/RoundedKey.lean) recovers the input for every argument
list and checks the stored values, including a negative zero.

The [counter proof](examples/flow/Counter.lean) follows an escaping
[arrow function](examples/flow/counter.mjs). Starting at any BigInt, each
call returns the next value. The result covers any finite sequence of
receivers and arguments and includes the final shared binding.

```sh
./js-proof flow check examples/flow/quotient.mjs \
  --trusted-proof examples/flow/Quotient.lean
```

**Only supply trusted Lean code.** It runs with your permissions and has no
sandbox. `flow init` writes an incomplete draft. `flow batch` shares a model
build across independent checks. See the [scope and proof rules](examples/flow/README.md#scope)
and the [JSCert audit](jscert/STATUS.md) for the boundaries of these results.

The [JSCert replay example](jscert/JFlowPrograms.lean) checks a source
string containing three exported functions. For every admitted input,
a Test262 expression trace yields the result of the original function.
The [file proof](jscert/STATUS.md#from-function-source-to-a-module-theorem)
also checks that all three contracts are present. This translation covers
single-return numeric functions with scalar inputs.

[The source comparison proof](jscert/source-mutable.md) accepts any
finite sequence of Boolean writes and reset loops over one parameter
followed by a return. It proves equivalent results for every input or
produces a call that distinguishes the two functions in both models.

[Lean contract rules](docs/design/javascript-lean/composition.md) connect operations through their intermediate state, including effects before an exception. For example, deleting a mapped argument breaks its link to a parameter. Defining the index again cannot restore that link. Every accepted argument-map script has a [proof for each split of its statement list](lean/Test262ArgumentSequence.lean). The same rules cover ordinary property access, argument evaluation and cleanup for computations with normal or throwing exits.

## A guard that changes the result

```js
function quotient(x) {
  return 42n / x;
}

export function guarded(x) {
  return x && quotient(x);
}

export function eager(x) {
  return 42n / x;
}
```

The two exported functions have the same contract. Both must return `0n` at zero and the integer quotient of `42n / x` elsewhere.

| Function | Admitted inputs | Checked verdict |
| --- | --- | --- |
| `quotient(x)` | Nonzero BigInts | **Proved**. Division truncates toward zero. |
| `guarded(x)` | All BigInts | **Proved**. Zero skips the call. Every call meets the helper's precondition. |
| `eager(x)` | All BigInts | **Refuted**. At `0n` the function throws `RangeError` instead of returning `0n`. |

## Run the example

Use Lean 4.37.1 and Rust 1.93.0 with Cargo. The first run fetches the dependencies pinned in `Cargo.lock`. Verification and replay run without Node.js, Python, TypeScript, or an external JavaScript parser. The commands below use `jq` to select fields from the JSON reports.

```sh
./js-proof suite --manifest examples/cases.json --json > report.json
jq '{ok, kpi, decidedRate}' report.json
```

The **suite passes** because it expects two proofs and a counterexample. The **file is refuted** because one function violates its contract. Only the suite reads the expected verdicts.

## Choose the module goal

All contract profiles accept `.mjs` and `.js`. The contract must name the file exactly and specify `"mode": "strict-module"`. Lean checks both fields. The report records the module name and mode. The verifier does not execute the source or infer how an application loads it.

```sh
./js-proof verify examples/esm/choice.js --spec examples/esm/choice.spec.json
```

The [example](examples/esm/choice.js) selects one of two BigInts. Its [contract](examples/esm/choice.spec.json) covers every Boolean selector and both BigInt arguments. Its [package metadata](examples/esm/package.json) also selects ES modules for [Node.js](https://nodejs.org/download/release/v25.2.1/docs/api/packages.html#determining-module-system). In a browser, [a module script](https://html.spec.whatwg.org/multipage/scripting.html#the-script-element) uses `<script type="module">`. Check that the host uses the same goal as the proof. Use `linked verify` for named imports between modules. The other contract profiles cover one module. All exclude CommonJS and classic scripts.

The [Test262 runner](test262/README.md) selects the [Module goal](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html#sec-parsemodule) from [the test's module flag](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md#L323). Its pinned module tests use the `.js` suffix. The [module models](test262/README.md#module-graphs) cover selected linking and evaluation outcomes, [live imports and synchronous cycles](lean/Test262LiveRun.lean), local module bindings, top-level `this`, [`import.meta`](lean/Test262ModuleMetaPass.lean) and [top-level `await`](lean/Test262TlaPass.lean). These models check conformance tests. Each contract profile has its own source grammar.

## Check contracts across imports

`linked verify` proves each function's contract across a closed set of strict ES modules. Pass the entry module and its contract first, then one source and contract pair per dependency. All files must be in one directory.

```sh
work=$(mktemp -d)
dir=examples/esm/contracts
./js-proof linked verify "$dir/entry.mjs" "$dir/entry.spec.json" \
  "$dir/math.mjs" "$dir/math.spec.json" --bundle "$work/proof"
./js-proof linked replay "$work/proof" --source "$dir/entry.mjs" "$dir/entry.spec.json" \
  "$dir/math.mjs" "$dir/math.spec.json"
```

The [entry](examples/esm/contracts/entry.mjs) imports [`quotient`](examples/esm/contracts/math.mjs) as `divide`. Its [contract](examples/esm/contracts/entry.spec.json) accepts every BigInt. The [dependency's contract](examples/esm/contracts/math.spec.json) excludes zero. In `x && divide(x)`, JavaScript skips the call when `x` is zero. Lean proves the result and the precondition of every call that actually occurs, for every BigInt.

```sh
# Exit 1 with a checked precondition violation
./js-proof linked verify "$dir/unsafe.mjs" "$dir/unsafe.spec.json" \
  "$dir/math.mjs" "$dir/math.spec.json"
```

The [second entry](examples/esm/contracts/unsafe.mjs) calls `quotient(0n)`. The [specified exception](examples/esm/contracts/unsafe.spec.json) is correct. The call still breaks the dependency's contract. The report identifies the function where execution started, its arguments, the violated target and the actual arguments at that call. A trace can pass through intermediate functions. `violationFromEntry` tells you whether the trace started at a public entry point.

**Scope.** The [entry theorem](lean/LinkedLaws.lean) assumes callers supply the declared arity and primitive argument kinds. Every entry export must have `"pre": true`. Private helpers and dependency exports may require stronger conditions. Lean checks every declaration, even one never called from the entry. An unrelated consumer that imports a dependency directly must establish its own obligations. A library can also keep a restricted function private and export a checked wrapper.

The [reader](lean/LinkedSource.lean) accepts leading named imports such as `import { quotient as divide } from "./math.mjs";` and the M1 function fragment below. The [linker](lean/LinkedGraph.lean) resolves direct calls from source. Unknown or private imports, missing or unrelated files, recursive calls and arbitrary function values leave the claim unproved (exit 2). A dedicated entry form supports one imported callback as described below. See [caller obligations](docs/design/javascript-lean/callers.md).

The bundle contains only `linked.json`. Replay reconstructs the proof from the snapshot. With `--source`, replay also compares the module names, order, sources and contracts byte for byte. A successful proof exits 0. A checked violation or a refuted postcondition exits 1. Unsupported code, invalid evidence and exhausted budgets exit 2.

### Prove an imported callback for a dense array

For a single exported function of the form `return xs.map(callback);`, use
a [map contract](examples/esm/contracts/batch.spec.json) at the entry and
ordinary contracts for its dependencies. You can copy the callback with
`const f = callback;` and call `xs.map(f)`. The [alias proof](lean/LinkedAliases.lean)
checks that each initializer reads an existing binding and that the final
reference denotes the same function. The report lists the byte offsets of
these bindings and reads.

```sh
dir=examples/esm/contracts
./js-proof linked verify "$dir/batch.mjs" "$dir/batch.spec.json" \
  "$dir/entry.mjs" "$dir/entry.spec.json" "$dir/math.mjs" "$dir/math.spec.json"

# Exit 1. The single input array [0n] reaches quotient with element 0n.
./js-proof linked verify "$dir/unsafe-batch.mjs" "$dir/unsafe-batch.spec.json" \
  "$dir/math.mjs" "$dir/math.spec.json"
```

The [first entry](examples/esm/contracts/batch.mjs) maps `guarded`. The
[second](examples/esm/contracts/unsafe-batch.mjs) maps `quotient` directly.
`post.map` specifies the result for each `$element`. Lean proves the
[pointwise equivalence](lean/LinkedMapLaws.lean) for arbitrary lengths,
including zero. The report describes arrays at the entry, with a proof
budget per element. A callback failure on one element gives a singleton
input array. The recorded `actual` values correspond to the target's formal
parameters. A nested call can be the first one to violate a contract.

The [model](lean/LinkedMap.lean) assumes an ordinary dense array of BigInts
or booleans, data elements, the standard
[`Array.prototype.map`](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.map)
and default result construction. The array length is below 2³². The callback
is a single named import with one simple parameter. Its grammar excludes
`arguments`, `this`, mutation and rest parameters. The model supplies the
index and array and proves that only the element is bound. The guarantee covers
the sequence of results, visit order and call contracts. Sparse arrays,
accessors, proxies, custom species and overridden methods are outside the
assumptions. The verifier cannot inspect the runtime objects a host supplies.

## Verify a synchronous module graph

Use `modules verify` for a closed program that runs once. It proves normal completion of every reachable module body and the top-level Test262 assertions in that execution. Function calls are checked with the arguments in the program. Use the contract profiles for all-input claims.

```sh
work=$(mktemp -d)
./js-proof modules verify examples/esm/live/entry.js \
  examples/esm/live/public.mjs examples/esm/live/store.js --bundle "$work/graph"
./js-proof modules replay "$work/graph" --source examples/esm/live/entry.js \
  examples/esm/live/public.mjs examples/esm/live/store.js
```

The [entry module](examples/esm/live/entry.js) imports through a [re-export](examples/esm/live/public.mjs). The [store](examples/esm/live/store.js) imports back from the entry. It reads the entry's `var` before initialization, so that first read returns `undefined`. After `update()`, both the imported name and the namespace show the new balance. Assignment through the imported name raises `TypeError`.

The [kernel claim](lean/Test262LiveReport.lean) checks the order `store.js → public.mjs → entry.js` and eight assertions. The Rust driver embeds the Lean model, supplies source files as data, and checks the echoed UTF-8 text. Each invocation rebuilds its imports in a fresh directory. A bundle contains only `graph.json`. Replay without `--source` checks the embedded graph. Supplying `--source` also compares names and file contents, byte for byte.

For namespace objects, use the same commands with the [namespace example](examples/esm/namespace/entry.mjs).

```sh
./js-proof modules verify examples/esm/namespace/entry.mjs \
  examples/esm/namespace/store.js --bundle "$work/namespace"
./js-proof modules replay "$work/namespace" --source \
  examples/esm/namespace/entry.mjs examples/esm/namespace/store.js
```

The [store](examples/esm/namespace/store.js) exports a binding named `__proto__` whose value is `7`. Its namespace still has a null prototype. A saved property descriptor retains its value while the live binding changes. The example checks that assignment and repeated freeze attempts throw. The [namespace claim](lean/Test262ModuleNamespaceReport.lean) counts twelve completed checks, including two checks in the first loop and three in the second. Changing the loop bound changes the count and invalidates that certificate. The verifier loads this extension only when the first profile cannot propose an execution. Each bundle identifies the model used for replay. The model for default export expressions now uses a mutable internal binding that source assignments cannot name. This change affects the model identifier for all module profiles. To replay a bundle made with an older model, use its original revision or run `modules verify` again on the original inputs to create a new bundle.

The [metadata example](examples/esm/meta/entry.mjs) checks which module owns an `import.meta` object, how property writes behave, and which strings fail to parse inside `eval`.

```sh
work=$(mktemp -d)
./js-proof modules verify examples/esm/meta/entry.mjs examples/esm/meta/owner.js \
  --bundle "$work/meta"
./js-proof modules replay "$work/meta" --source \
  examples/esm/meta/entry.mjs examples/esm/meta/owner.js
```

The [metadata claim](lean/Test262ModuleMetaReport.lean) counts ten completed assertions across the two modules. It requires at least one executed assertion, even when the source contains conditional checks. The model uses the default host hooks. Each module has its own initially empty object with a null prototype. Properties added by specific hosts, such as Node's `url`, are outside that model. The example avoids those properties. A direct call to `eval` in a module still parses a Script.

The [JSON example](examples/esm/json/entry.js) imports a [catalog](examples/esm/json/catalog.json) directly and through two other modules. The [first module](examples/esm/json/warm.js) is requested twice. Evaluation visits it once, before [the second module](examples/esm/json/cache.mjs). All three readers share one object. A price update through the default import is visible through both the namespace and the saved reference. The catalog's own `"__proto__"` field contains `42` and its prototype remains `Object.prototype`.

```sh
work=$(mktemp -d)
./js-proof modules verify examples/esm/json/entry.js examples/esm/json/cache.mjs \
  examples/esm/json/catalog.json examples/esm/json/warm.js --bundle "$work/json"
./js-proof modules replay "$work/json" --source examples/esm/json/entry.js \
  examples/esm/json/warm.js examples/esm/json/catalog.json examples/esm/json/cache.mjs
```

The [JSON claim](lean/Test262ModuleJSONCliReport.lean) proves the order `catalog.json → warm.js → cache.mjs → entry.js` and twelve completed assertions. Each JSON import needs `with { type: "json" }`. The supported synchronous graph has a JavaScript entry and may include JavaScript dependencies that import JSON and save a reference on a fresh global property. The checker accepts direct, aliased default and namespace imports, data reads, selected writes, and checks of object identity, own-name counts, arrays and prototypes. It requires at least one observation and excludes custom loaders, dynamic imports and awaits.

List the entry first, followed by every dependency in any order. This explicit host accepts regular files in one directory with simple ASCII names starting with a letter, `_` or `$` and ending in `.js` or `.mjs` for source text, or `.json` for data dependencies. The limit is 64 KiB per file and 1 MiB for the encoded bundle. JavaScript files use the Module goal and the modeled Test262 `assert` binding. JSON files use the [JSON grammar](lean/Test262ModuleJSONLex.lean). The [supported grammar](test262/README.md#module-graphs) includes synchronous cycles, live imports, selected declarations and simple nullary calls. The profile performs no package lookup or JavaScript execution. Unsupported syntax, missing or extra dependencies and failed assertions leave the claim unproved and exit with code 2.

## Verify a file and replay the proof

```sh
work=$(mktemp -d)
./js-proof verify examples/guarded.mjs --spec examples/guarded.spec.json \
  --bundle "$work/proof" > "$work/verify.json" || test "$?" = 1
./js-proof replay "$work/proof" > "$work/replay.json" || test "$?" = 1
jq '.claims[] | {functionId, verdict, stepBound, witness}' "$work/replay.json"
```

Both commands return `1` for this example. A bundle must use a new directory. **It contains the source and contract**, so share it only with people who may read those files. Replay compares every byte with the current inputs and rechecks the evidence in Lean. If you move the files, pass `--source FILE.mjs --spec FILE.json` to `replay`.

| Exit code | Meaning for `verify` and `replay` |
| --- | --- |
| `0` | Every function satisfies its contract. |
| `1` | Lean checked a counterexample. |
| `2` | An input is unsupported, a claim is undecided, evidence mismatched, or a tool failed. This takes precedence over `1`. |

Use `--budget 1` with `verify` to try a small step limit. Exhausting a budget leaves the result undecided.

## What the M1 proof covers

The default profile supports a single strict ASCII ES module, BigInts, booleans, parameters, leading local `const` declarations, a final `return`, conditional expressions, selected operators, and direct acyclic calls. Guarantees assume the declared argument count, types, and preconditions.

The [Lean frontend](lean/Frontend.lean) consumes the entire source, checks that function names and contract entries match exactly, and validates parameter order, scopes, and the call graph. The [replay checker](lean/Replay.lean) requires a [claim](lean/Certificate.lean) for each declaration under the [execution rules](lean/Machine.lean). For the example, `Checked.file_result` rules out a proof of all the contracts together. A [separate theorem](tests/Guarded.lean) checks the calls skipped by short-circuit evaluation.

Rust starts Lean with `-j1` in an isolated directory, treats warnings as errors, and checks theorem types and axiom dependencies. The audit allows only propositional extensionality (`propext`). The guarantee is relative to the modeled semantics. Equivalence to a production engine, preservation by a TypeScript compiler, and full ECMAScript conformance remain outside this result.

## Verify primitive values

```sh
./js-proof values suite --manifest examples/value-cases.json | jq '.kpi'
work=$(mktemp -d)
./js-proof values verify examples/values.mjs --spec examples/values.spec.json \
  --bundle "$work/proof" > "$work/check.json" || test "$?" = 1
./js-proof values replay "$work/proof" > "$work/replay.json" || test "$?" = 1
jq '.claims[] | select(.verdict == "refuted") | {name, witness}' "$work/replay.json"
```

In [values.mjs](examples/values.mjs), `x ?? "missing"` satisfies the [contract](examples/values.spec.json) to replace only `null` and `undefined`. The implementation using `||` also replaces the empty string. Another counterexample shows that `x === 0 ? 0 : x` changes `-0` to `+0`. The report preserves all 64 bits of each zero.

[guarded-values.mjs](examples/guarded-values.mjs) passes all six [contracts](examples/guarded-values.spec.json), including a conditional `TypeError`. The [blocked example](examples/blocked-values.mjs) shows why an unguarded string index can invoke an inherited getter. A possible prototype lookup and an empty input domain each produce `unknown` with a distinct reason.

The [M2 guide](docs/design/javascript-lean/values.md) explains the grammar, proof of coverage, assumption of standard intrinsics, and minimum step budget. The guarantee covers the selected fragment. General objects, mutation and asynchronous execution are outside both commands.

## Recursion over an arithmetic progression

The [stride example](examples/stride.mjs) returns `5n` at `2n`. Otherwise it adds its argument and recurses on the argument minus `3n`. For all inputs of the form `2 + 3k` with natural `k`, Lean proves that it returns `y` with `6y = x² + 3x + 20` in exactly `18k + 8` machine transitions. The semantics assumes unbounded stack and BigInt capacity.

```sh
./js-proof descent verify examples/stride.mjs --spec examples/stride.descent.json
./js-proof descent suite --manifest examples/descent-cases.json
```

The [alternative contract](examples/stride.bad.descent.json) agrees at the first two inputs. Its first failure is at `8n`. The [recursion guide](docs/design/javascript-lean/descent.md) explains the proof of minimality, the domain of termination and the limits of this profile.

## Reproduce the checks

The seed and differential tests use Node.js 25.2.1. The [Test262 harness](test262/README.md#reproduce-the-graph) also uses Node.js 26.15.1 for Temporal and the Map and WeakMap insertion methods. The full CI script also uses Bash, `jq`, rustfmt, and Clippy.

```sh
# M0 checks a handwritten AST and reports its results separately.
node --test --test-concurrency=1 seed/measure.test.mjs
node seed/check.mjs > m0.json

# Compare with fixed Node.js expressions without executing submitted JavaScript.
./js-proof diff --suite bigint --seed 17 > observations.json

# Check primitive operations, parser cases and transition counts.
node tests/values.mjs | jq '{syntax, numbers, order, text, controls, source, steps: .steps.comparedTraces}'

# Run formatting, linting, negative tests, proofs, clean replay, and comparisons in order.
./scripts/ci.sh

# Rebuild Test262 proofs, verify the graph and save a searchable inventory.
./scripts/test262.sh
```

Finite comparisons help find modeling mistakes. The universal proofs do not depend on them. The design notes in Japanese cover the [semantics and trust boundary](docs/design/javascript-lean/semantics.md), [harness](docs/design/javascript-lean/harness.md), [metrics](docs/design/javascript-lean/kpi.md), and [CI gates](docs/design/javascript-lean/ci.md).
