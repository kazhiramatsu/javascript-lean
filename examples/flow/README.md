# Prove a JavaScript module with Lean

Flow verifies strict JavaScript modules. It can infer BigInt expression
behavior or check a proof you supply. Each function has
a precondition on its incoming heap, receiver and argument list. Its
postcondition sees the completion and the outgoing heap as well. A proof
covers **every** call satisfying the precondition. It includes private helpers.

**Use only reviewed, trusted Lean files.** Lean imports, macros, elaborators and
commands can run code with your permissions. The driver provides no sandbox.
Review the contract itself, too. A weak postcondition can be provable and
still say very little about the result.

## Find an input error

Start with the same reader used for proof checking. This command builds
the parser and linker without the full execution model. It accepts
JavaScript files only and never loads a supplied Lean proof.

```sh
./js-proof flow parse examples/flow/quotient.mjs --human
./js-proof flow parse examples/flow/linked.mjs \
  --with examples/flow/ratio.mjs --with examples/flow/invoke.mjs --json
```

A `parsed` report counts all top-level functions including private
helpers. For a group of files, the [reader theorem](../../lean/FlowParseReport.lean)
relates acceptance to the linked graph. Exit 0 means that this reader
accepted the sources. Whether the functions meet their contracts is a
separate question. A `rejected` report can describe valid JavaScript
outside the supported subset.

Use `--human` to see an English diagnostic on the JavaScript source.
For example, a missing initializer can produce this excerpt.

```text
unsupported[flow-syntax]  Flow could not parse this JavaScript
  --> identity.mjs:3:10
   |
 3 |   const y;
   |          ~  const needs an initializer
```

The underline marks where the parser stopped. It can be in a module
listed with `--with`. An unclosed block comment or a block missing its
closing brace can point to the end of the file. For a scope error without
a token, the [reader](../../lean/FlowParseReport.lean) identifies the first
rejected module in input order. The CLI prints its path and the JSON
diagnostic provides `sourceModule`, without inventing a range. A failure
during linking after every file parsed cannot be assigned to a parser
token or to one rejected file. A failed read leaves the proof open and
exits with 2.

In `--json` output, `diagnostics[].primary` gives the byte range and
the editor position. For `flow batch`, `caseIndex` is the zero-based
index into `cases`. Use `--lean-details` for the internal error.

A failure while compiling a trusted proof has a different meaning. When
Lean identifies the failing step, `not proved[flow-proof]` points to the
`.lean` file passed with `--trusted-proof`. Its range has `origin: "proof"`.
The input JavaScript remains unverified. The driver reads the diagnostic
from the original compilation and never runs the proof again to locate
the error.

## Infer BigInt expression behavior

Run the built-in proof on [arithmetic.mjs](arithmetic.mjs) with no user
Lean code. The report lists every declaration, including the local helper.

```sh
./js-proof flow infer examples/flow/arithmetic.mjs --json
./js-proof flow infer examples/flow/helpers.mjs --json
./js-proof flow infer examples/flow/guarded-locals.mjs --json
./js-proof flow infer examples/flow/writes.mjs --json
./js-proof flow infer examples/flow/updates.mjs --json
./js-proof flow infer examples/flow/action-values.mjs --json
./js-proof flow infer examples/flow/blocks.mjs --json
```

The goal `InferredFlow.module_result` binds the whole source to an inferred
contract for every function in order. It covers all BigInt values for all
declared parameters. Extra values do not bind any parameters. A call preserves the heap
and either returns the exact value of the expression or throws the specified
JavaScript exception. For example, `d && n / d` returns `0n` when `d` is zero.
The right operand is skipped. A direct division by zero throws a `RangeError`.

[helpers.mjs](helpers.mjs) uses private functions declared after their
callers. All argument expressions run in order until the first failure.
For `first(x, divide(0n))`, the extra argument throws a `RangeError`
before `first` can run. For `first(+x, divide(0n))`, the first argument
throws a `TypeError` for every BigInt and the division is skipped. The
[all-input proofs](../../jscert/JFlowLinkedExamples.lean) also show
that `guard(0n)` returns `0n` without calling `quotient`.

[locals.mjs](locals.mjs) declares local values and calls a helper twice.
[guarded-locals.mjs](guarded-locals.mjs) checks a divisor before initializing
a local, computes an absolute value with a conditional expression and skips a
call when the left side of a comma expression throws. The report shows
`expression` for a single return or `body` for a sequence of statements.
Both are normalized displays of the parsed code. The Lean
[integer semantics](../../jscert/JFlowIntegers.lean) give each operator its
meaning, including evaluation order, abrupt exits and short-circuiting.
The proof connects those results to the Test262 expression evaluator and the
source call semantics. `inference.checkedUserSpecification` is false because
this command derives behavior directly from the submitted source.

To check a separate requirement, use the same inferred expressions with a
trusted Lean proof. [Arithmetic.lean](Arithmetic.lean) checks five named
contracts. Replacing `&&` with `||` produces a different inferable behavior
and fails the independent check at a zero divisor.

```sh
./js-proof flow check --integers examples/flow/arithmetic.mjs \
  --trusted-proof examples/flow/Arithmetic.lean
```

For a linked example, [domains.mjs](domains.mjs) allows every BigInt at
the public entry point and requires a nonzero argument at the private
`divide` helper. [Domains.lean](Domains.lean) proves that the guard
excludes zero before the call. It also checks a call skipped because
an earlier argument throws.

```sh
./js-proof flow check --integers examples/flow/domains.mjs \
  --trusted-proof examples/flow/Domains.lean
./js-proof flow check --integers examples/flow/guarded-locals.mjs \
  --trusted-proof examples/flow/GuardedLocals.lean
```

[GuardedWrites](GuardedWrites.lean) proves that `x ||= 1n` makes the
argument to `divide(x)` nonzero for every BigInt. In the same
[module](guarded-writes.mjs), `const y = 0n` makes both `y &&= divide(0n)`
and `y ??= divide(0n)` skip the call and the write. Change the first
`||=` to `&&=` and the call with zero violates the contract.

```sh
./js-proof flow check --integers examples/flow/guarded-writes.mjs \
  --trusted-proof examples/flow/GuardedWrites.lean
```

Use `FlowLinkedInput.verified` with `Obligations.All` to prove a
`Verified` goal from the entry conditions of reached calls and equations
for results. [The equivalence theorem](../../jscert/JFlowObligations.lean)
covers contracts whose preconditions supply BigInt values for every
declared parameter. They may impose further restrictions, including
conditions on the heap. [A counterexample](../../jscert/JFlowReached.lean)
proves that an exact public result can still violate a helper's contract.

The call-free interface `FlowIntegerInput.verified` remains available
for arithmetic proofs using `Require.All`. You can use `--integers` with
`flow batch` to share its build across independent single-module proofs.
Each proof uses a fresh source binding. Graph inputs with `--with` and
ordinary Flow checks use the standard model without this extension.

All paths must return a BigInt or throw. Inference handles initialized
`const` and `let` bindings, early returns and nested blocks in `if` and
`else` arms. A block that finishes normally passes outer writes to the
following statement. In [blocks.mjs](blocks.mjs), the inner `y` shadows
the outer one. The update to `z` survives the inner block, so `nested(x)`
returns `x + 7n`. [The proofs](../../jscert/JFlowBlockExamples.lean)
also cover a return inside a conditional and a write to an inner constant. The tests can compare BigInts and combine predicates with
`!`, `&&` and `||`. Supported expressions include parameter and local
references, BigInt literals, unary `+`, `-` and `~`, binary arithmetic,
bitwise operations, short-circuiting, comma and conditional expressions.
An expression can assign a parameter or a visible local with
`=`, arithmetic or bitwise compound operators, `&&=`, `||=`, `??=`,
or a prefix or postfix update. A failed right operand takes precedence
over a write to a constant. In [writes.mjs](writes.mjs) the assignment
`y = 12n / x` to `const y` throws a `RangeError` at zero and a `TypeError`
otherwise. The [proof](../../jscert/JFlowWriteExamples.lean) also covers
a mutable binding shadowing an outer constant. [updates.mjs](updates.mjs)
shows a discarded expression whose exception still reaches the caller.
[action-values.mjs](action-values.mjs) uses these operations as values.
The [all-input proofs](../../jscert/JFlowActionExamples.lean) account for
the complete sequence of writes inside each expression.

| Expression | Consequence for every BigInt `x` |
| --- | --- |
| `subtract(x++, ++x)` | The arguments are the initial value and that value plus two. The difference is always `-2n`. |
| `(x += (x = 5n)) + x` | The compound assignment saves the old left operand. Both summands equal the initial value plus five. |
| `if (x++ < 0n) return x` | The test uses the old value. The selected arm sees the increment. |
| `return y = 5n / x` for a constant `y` | Zero raises `RangeError`. Otherwise the assignment raises `TypeError`. |

A binding read before initialization requires a separate proof.
Inference also supports direct calls to
functions in the same module. The call graph must be acyclic. Each call
must provide at least the declared arguments and resolve to an unshadowed
function name. Signed shifts require a literal count
with magnitude at most 4,096. Exponentiation requires a statically negative
exponent. A positive exponent, a dynamic shift count, a Number literal,
a free variable, an unresolved call or a property write prevents inference.
A translation budget of 256 limits expression depth and statement traversal. These limits do not
constrain input values or count execution steps. Use the ordinary Flow
rules for effects outside direct local bindings or for other input domains.

### Check a call inside a changing expression

[GuardedArguments.lean](GuardedArguments.lean) specifies all five functions
in [guarded-arguments.mjs](guarded-arguments.mjs). The public input may be
any BigInt. The helper `divide` requires a nonzero BigInt.

```sh
./js-proof flow check examples/flow/guarded-arguments.mjs --integers \
  --trusted-proof examples/flow/GuardedArguments.lean
```

The value of `x ||= 1n` is always nonzero. A skipped assignment to the
constant `y` never evaluates its right operand. If the first argument
throws, the proof verifies that execution stops before the second one.

Changing `||=` to `&&=` in the two-function
[unsafe example](unsafe-arguments.mjs) makes zero reach the helper. Two
different sets of specifications expose two different failures on the
same input. Both commands produce a checked refutation and exit with 1.

```sh
./js-proof flow refute examples/flow/unsafe-arguments.mjs --integers \
  --trusted-proof examples/flow/DeniedArgument.lean
./js-proof flow refute examples/flow/unsafe-arguments.mjs --integers \
  --trusted-proof examples/flow/WrongAnswer.lean
```

* [DeniedArgument](DeniedArgument.lean) allows the public RangeError but
  requires a nonzero divisor. The call violates that precondition.
* [WrongAnswer](WrongAnswer.lean) permits a zero divisor and specifies the
  helper's error. The caller incorrectly promises success.

`CallPolicy.Unary.dispute` takes a declaration index starting at zero, an
input and a proof of the failed condition. The external entry slot is the
index plus one. Each specification includes a live input. The theorem
derives a counterexample from the compiled row, without an inspection
depth. Choosing the candidate input is still the proof author's job.
The [general interface](../../jscert/JFlowChallenges.lean) also accepts
custom heaps, receivers, argument lists and logical conditions with a
proved Boolean decision procedure.

## Start with one function

Run these commands from the repository root using the pinned Lean toolchain.

```sh
./js-proof flow check examples/flow/identity.mjs \
  --trusted-proof examples/flow/Identity.lean
```

[The source](identity.mjs) returns its one argument. [Its proof](Identity.lean)
accepts any single value and promises exactly that value and an unchanged
heap. It treats objects by identity. A symbol, an unpaired UTF-16 surrogate,
NaN and negative zero all fit this contract.

For a new module, generate a draft in a fresh file.

```sh
./js-proof flow init examples/flow/quotient.mjs --out MyProof.lean
```

Fill every `?_` in the draft. The driver refuses to overwrite a file and reports
`initialized` for a new draft. Unfilled holes cannot pass `flow check`.

## Derive conditions from the parsed program

```sh
./js-proof flow check examples/flow/conditions.mjs \
  --trusted-proof examples/flow/Conditions.lean
```

[This module](conditions.mjs) accepts any single JavaScript value. The
helper throws the argument, catches it and returns it. A `finally` clause
reassigns the parameter and allocates a fresh object. The proof shows
that the caller gets the original value and the exact enlarged heap.
The last function throws its argument from `finally`, overriding a pending
return. [Conditions.lean](Conditions.lean) uses the helper's contract at
the call site without expanding its implementation again.

The [condition generator](../../lean/FlowConditions.lean) follows Flow
reads, writes and requests. It substitutes the current state at each read
and carries writes into the continuation. A blocked operation produces a
false obligation. A JavaScript exception follows the program's handlers.

- `Conditions.bounded n` permits up to `n` nested request expansions. A
  sequence of ordinary local operations can use zero. A depth that is
  too small leaves a proof obligation unsatisfied.
- `Conditions.obligation` lets the depth depend on the heap, receiver
  and arguments. There is no fixed bound for the entire module.
- `Conditions.with_summary` can stop expansion at selected requests.
  Use `Conditions.call` with an established contract, its entry
  precondition and a proof for the rest of the program.

For every module accepted by the Flow parser,
[`Conditions.module_iff`](../../lean/FlowConditionFile.lean) proves that
the generated file conditions are necessary and sufficient for
`ModuleResult`. This includes a live witness for every contract and
the preconditions of all reached calls and constructions. The theorem
ranges over finite executions in this model. The user supplies contracts
and proofs, including any invariants needed to establish termination.

### How much expansion is enough?

```sh
./js-proof flow check examples/flow/unwind.mjs \
  --trusted-proof examples/flow/Unwind.lean
```

[Unwind.lean](Unwind.lean) proves that `unwind(n)` returns the input and
preserves its caller's heap for every nonnegative BigInt. The body needs
exactly `n` nested requests. The proof starts at zero and uses one extra
request each time the input increases by one. A single fixed depth would
fail on a larger input. Replacing the recursive expression with `n`
preserves the answer but invalidates the depth theorem.

[`Conditions.Depth`](../../lean/FlowDepth.lean) characterizes the least
sufficient budget of any finite Flow execution, for every postcondition.
Sequencing takes the maximum of the two budgets because the first action
returns before the next starts. Entering a request adds one to the budget
of the callee. This measures model requests, including loop iterations.
It does not estimate a JavaScript engine's stack capacity or runtime.

## Prove partial correctness

Use `flow partial` when some admitted calls can run forever. The driver
requires a proof of `Partial.Checked FlowInput.program UserProof.contracts`
named `UserProof.checked`. It checks every declaration in source order,
including private helpers. Each precondition needs an admissible witness.

```sh
./js-proof flow partial examples/flow/partial.mjs \
  --trusted-proof examples/flow/Partial.lean
./js-proof flow partial examples/flow/ping.mjs --with examples/flow/pong.mjs \
  --trusted-proof examples/flow/PingPong.lean
```

A successful report has status `partial-correctness`, exit code 0,
`prefixSafetyProved: true` and `terminationProved: false`. The last field
indicates that the requested theorem does not establish termination for
all admitted calls. A successful `flow check` or `flow batch` row requires
termination and reports both fields as true. A failed proof yields
`unknown`. The driver never falls back to a weaker goal.

| Certificate | Every reached call meets its precondition | Every reached instruction has semantics | Every completion satisfies the postcondition | All admitted calls terminate |
| --- | --- | --- | --- | --- |
| `flow partial` | Yes | Yes | Yes | No guarantee |
| `flow check` | Yes | Yes | Yes | Yes |

In [partial.mjs](partial.mjs), `retry(0n)` calls itself and `wait(0n)`
enters a loop. [Partial.lean](Partial.lean) proves that both functions
preserve the heap, return `120n / x` on nonzero BigInts and keep running
at zero. The private helper `quotient` requires a nonzero divisor. The
proof checks this on every path that reaches the helper. The zero case
also supplies a checked counterexample to total correctness for `wait`.

```sh
./js-proof flow refute examples/flow/partial.mjs \
  --trusted-proof examples/flow/Partial.lean
```

This command reports a divergence witness for entry 3 and exits with 1.
It does not execute the infinite loop on the host.

[ping.mjs](ping.mjs) and [pong.mjs](pong.mjs) import each other as
`next`. The [linked proof](PingPong.lean) uses an invariant shared across
the cycle. On every return the original input was nonnegative. The
additional `returns_iff` and `spins_iff` theorems identify the exact
domains. Either entry returns `0n` with the original world for every
nonnegative BigInt. A negative input keeps decreasing. These conclusions
use unbounded mathematical execution. An engine may exhaust stack or
memory. The partial command audits the common partial contract. The
stronger termination claims are separate theorems in the example.

### How to compose a partial proof

1. Choose a [summary](../../lean/FlowPartial.lean) with an entry predicate
   and a result relation for each request. The relation can mention both
   the initial and final state. [Rows](../../lean/FlowPartialCalls.lean)
   supplies these summaries from the declarations and contracts.
2. Prove each body once with `Partial.Local`. Each call must show its
   precondition in the current state. The continuation receives only the
   promised result and effects. [Sequential composition](../../lean/FlowPartialSequence.lean)
   checks the continuation whenever the first component returns.
3. Use `Rows.checked` for ordinary calls or `Rows.withInvariant` to include
   loop back edges and other request kinds. The [machine theorem](../../lean/FlowPartialMachine.lean)
   proves equivalence with checking every reachable configuration. It
   excludes a blocked instruction even if the program never returns.
4. To recover the total certificate, prove termination separately.
   [Partial.verified_iff](../../lean/FlowPartialFile.lean) and its source
   and graph versions prove both directions. A timeout never proves
   divergence.

## Check a counterexample

The [unguarded module](unguarded.mjs) passes the function `quotient`
to `apply` and accepts any BigInt. Calling `unguarded(0n)` raises the
promised `RangeError`. The inner call `quotient(0n)` violates the helper's
nonzero precondition. Checking only the final exception would miss it.

```sh
./js-proof flow refute examples/flow/unguarded.mjs \
  --trusted-proof examples/flow/Unguarded.lean
```

The [proof](Unguarded.lean) identifies the exported declaration at slot
3. Two expansions reach the indirect call. The third proves that its
input is forbidden. The same proof also checks the actual exception with
contract checks erased. Use only trusted Lean code with this command.

| Exit | Status | Meaning |
| --- | --- | --- |
| 1 | `refuted` | Lean checked a counterexample. The report gives the one-based declaration slot and reason. |
| 2 | `unknown` | The driver could not certify the claim. This includes missing evidence and unsupported inputs. |

The proof defines `UserProof.contracts`, `entry`, `issue` and a theorem
`counterexample` of type
`Conditions.Counterexample FlowInput.program contracts entry issue`.
The driver checks the reported slot and issue as literal indices in the
final source-bound theorem. Its audit includes the source binding and
the refutation. Running `flow check` requires a separate positive proof.

Every [counterexample](../../lean/FlowRefutation.lean) must name an export
and supply an admissible heap, receiver and argument list satisfying the
entry precondition. Contracts must match the declarations in order and
each must have at least one admissible input. There are three reasons.

- `precondition` requires an actual call or construction that violates
  its contract. [Gate](../../lean/FlowGate.lean) connects executable
  checks to logical predicates. A direct proof can also use predicates
  without a decision procedure.
- `postcondition` requires a finite run with a result or heap outside
  the specified relation. [Mistaken.lean](Mistaken.lean) claims the
  identity for the linked example. Its result at `1n` is `120n`.
- `divergence` requires an infinite path through the stack machine.
  [Loop.lean](Loop.lean) supplies one for a loop with an empty body.
  Exhausting a finite budget cannot establish divergence.

```sh
./js-proof flow refute examples/flow/linked.mjs \
  --with examples/flow/ratio.mjs --with examples/flow/invoke.mjs \
  --trusted-proof examples/flow/Mistaken.lean
./js-proof flow refute examples/flow/loop.mjs \
  --trusted-proof examples/flow/Loop.lean
```

Use `--human` to read a counterexample in the terminal. For example,
the last command above reports an infinite execution.

```text
error[flow-divergence]  An allowed call to loop does not terminate
  --> examples/flow/loop.mjs:1:17
   |
 1 | export function loop() {
   |                 ~~~~  Execution starts here
   = entry  #1 in declaration order
   = help  Check how loops and recursive calls make progress on every allowed input.
```

The entry can call several helpers or change the heap before a violation.
An underline on its name identifies the start of the execution. For
a postcondition with a single explicit return statement the diagnostic
can highlight the returned expression. The counterexample may also
concern the heap. If the [reader](../../lean/FlowIssueSite.lean) cannot
associate a precise range with the original bytes, the report retains
the checked entry number and reason. In JSON, the original
`counterexample` and the display-only `diagnostics` are separate.

The [inspection procedure](../../lean/FlowInspect.lean) distinguishes a
returned completion, an unresolved request at the depth limit, and the
first fault. An unsupported instruction carries its exact location in the
machine trace and the world at that point. It cannot by itself establish
a contract violation. The conditions and the inspection procedure agree
at each depth when the Boolean guard implements the policy.

## Examples

| Source | Proof | All-input claim |
|---|---|---|
| [conditions](conditions.mjs) | [Conditions](Conditions.lean) | The helper returns its input with one allocation. An abrupt `finally` overrides a pending return. |
| [identity](identity.mjs) | [Identity](Identity.lean) | The result is the input, with the same heap. |
| [quotient](quotient.mjs) | [Quotient](Quotient.lean) | For every BigInt, `safe` returns zero at zero and the truncated quotient of 120 otherwise. The callback accepts nonzero BigInts. |
| [replace](replace.mjs) | [Replace](Replace.lean) | An own writable data property receives the argument. Its flags, the other keys, other objects, prototype and extensibility are preserved. |
| [count](count.mjs) | [Count](Count.lean) | Starting at a nonnegative BigInt, the loop terminates and returns the original input. The proof decreases a natural number while preserving the sum. |
| [accessors](accessors.mjs) | [Accessors](Accessors.lean) | Given a lookup path to the specified getter and setter, the getter throws its receiver and the assignment returns its right-hand side even when the setter returns false. |
| [bump](bump.mjs) | [Bump](Bump.lean) | In `box.x++` the getter increments `this.n`, then the setter adds its argument to that **updated** value. Starting at any BigInt `n`, the result is `n` and storage becomes `2n * (n + 1n)`. All other keys and identities are preserved. |
| [assign](assign.mjs) | [Assign](Assign.lean) | A single enumerable data property copies into an own writable slot, preserving the flags and returning the target. If a second enumerable property encounters a read-only slot, the first write survives the TypeError. Both input shapes have witnesses and determine the entire resulting heap. |
| [install](install.mjs) | [Install](Install.lean) | Given an extensible ordinary object without an own `x`, install a getter and setter from a literal. Reading `box.x` returns the receiver. Assigning `box.x.x = value` then throws the exact argument. The descriptor stays installed and other keys survive. |
| [map](map.mjs) | [Map](Map.lean) | Each present value `x` yields `120n / x` at its original index. Holes remain holes, the output is fresh and all old objects are unchanged. |
| [counter](counter.mjs) | [Counter](Counter.lean) | For any initial BigInt and any finite list of calls to the returned arrow, the values are consecutive and the shared binding holds the last result. |
| [sum](sum.mjs) | [Sum](Sum.lean) | The factory returns a self-recursive closure. For any nonnegative BigInt `n`, the client terminates and returns a value `v` satisfying `2n * v === n * (n + 1n)`. |
| [receiver](receiver.mjs) | [Receiver](Receiver.lean) | For any subsequent call, the arrow retains its creator's `this`. An ordinary function or concise method returns the supplied receiver. |
| [forward](forward.mjs) | [Forward](Forward.lean) | For every nonzero BigInt, `viaCall` returns the truncated quotient of 120. Both list entries do the same for a single argument read from own or inherited data. All four functions preserve the heap. |
| [bound](bound.mjs) | [Bound](Bound.lean) | A saved zero violates the invocation precondition. Every nonzero BigInt yields the specified quotient. |
| [construct](construct.mjs) | [Construct](Construct.lean) | Construction returns a fresh object containing the argument. `unpack` returns that value. |
| [inherited](inherited.mjs) | [Inherited](Inherited.lean) | For any list of arguments in the initial realm, `super.copy()` returns the first value or `undefined` and leaves that value on the new instance. |
| [privateitem](privateitem.mjs) | [PrivateItem](PrivateItem.lean) | A setter, a brand check, a private method and a getter preserve the first argument in the initial realm. The receiver has no public `"#item"` key. |
| [relay](relay.mjs) | [Relay](Relay.lean) | A revocable proxy forwards a value through both traps and preserves the receiver on each operation. |
| [parity](parity.mjs) | [Parity](Parity.lean) | `even` and `odd` call one another. Both terminate for every nonnegative BigInt and classify the input by the remainder modulo two. |
| [unwind](unwind.mjs) | [Unwind](Unwind.lean) | The exact depth depends on the input. Recursive calls restore the calling context before addition. |

In `quotient`, the contract for `apply` takes a reference to the first
declaration, `quotient`. It deliberately requires a nonzero argument.
The proof uses this fact at the call through `fn` and proves it at the call
to `apply`. A caller outside the module is responsible for the entry
precondition. A TypeScript annotation of `bigint` alone cannot discharge
that obligation.

The fourth function, `fromUnknown`, has the precondition `True`. It accepts
an arbitrary argument list, receiver and heap. [The narrowing
rules](../../lean/FlowDynamic.lean) prove that a runtime `typeof` check
supplies the BigInt required by `safe`. Missing and non-BigInt inputs
return `null`, extra arguments are ignored, and the heap is unchanged.
The proof does not need a TypeScript annotation or a caller-side type test.

[Ranking](../../lean/FlowRanking.lean) lets a recursive group use each
other's contracts at strictly smaller measures. The measure sees the
callee, heap, receiver and argument list. The result is the same
`Verified` judgment used by nonrecursive declarations. The evaluator
models an unbounded stack. A particular JavaScript engine can run out
of physical stack or memory even when termination holds in the model.

## Link a set of modules

[linked.mjs](linked.mjs) imports `quotient` from [ratio.mjs](ratio.mjs)
under the local name `inverse` and passes it to [invoke.mjs](invoke.mjs).
[Linked.lean](Linked.lean) proves that the indirect call meets the nonzero
precondition for every BigInt passed to `safe`.

```sh
./js-proof flow check examples/flow/linked.mjs \
  --with examples/flow/ratio.mjs --with examples/flow/invoke.mjs \
  --trusted-proof examples/flow/Linked.lean
```

The same `--with` arguments work with `flow init` and within a batch.
List each sibling file once. The driver reads only the named inputs and
records every source digest in `sources`. The declarations follow input
order, starting with the first file. Each file contributes all its
functions, including unused helpers, named `file.mjs:function` in the
contract list. Preserve that order when replaying a proof.

[Graph.link_exact](../../lean/FlowLink.lean) checks each input and
resolves named imports to exported function identities. Put imports
before the declarations and use relative specifiers such as
`"./ratio.mjs"`. Cycles are allowed in this fragment. No top-level
initializer or assignment can replace a function. The linker reserves
the identities first and installs immutable references on entry to each
function. [Graph.body_iff](../../lean/FlowGraph.lean) removes those
steps from a proof, preserving the heap and receiver. Every function
body then runs with the same shared heap and guarded calls as in a single
module. The driver's checked goal is `CheckedFlow.graph_result` for the
entire input list.

## Check a batch

Check several independent modules with one fresh model build.

```sh
./js-proof flow batch \
  examples/flow/identity.mjs --trusted-proof examples/flow/Identity.lean \
  examples/flow/count.mjs --trusted-proof examples/flow/Count.lean
```

Each pair gets a separate working directory, source snapshot and proof audit.
The report includes individual timings, hashes and results. A batch succeeds
only if every case succeeds. Each case links only its own explicit dependencies.

## What the total checker establishes

1. [FlowInput](../../lean/FlowInput.lean) reifies a proposed syntax tree and
   proves `parse source = .ok program` by kernel reduction on the included
   source. The file extension selects the command's strict module profile
   for both `.js` and `.mjs`.
2. [Verified](../../lean/FlowContract.lean) checks a nonempty list of distinct
   declarations against the contracts in order. Each function must have an
   admissible witness for its precondition. Its behavior proof quantifies
   over the entire specified domain.
3. [ModuleResult](../../lean/FlowResult.lean) combines those facts. For every
   permitted call the evaluator eventually completes and all completed
   evaluations agree with the contract. Every dynamically reached call to
   a declared function satisfies that function's precondition. A JavaScript
   throw is a completion with its own post-state and payload.
4. [FlowCheck](../../lean/FlowCheck.lean) constructs that exact goal in a
   separate Lean module. The driver checks the complete model inventory
   and audits both the input binding and the file theorem. Flow accepts
   no dependencies beyond `propext`. A failed audit or rejected input yields
   `unknown` and exit code 2.

[Plan](../../lean/FlowPlan.lean) separates local reads and writes from calls
and loop iterations. The [execution relation](../../lean/FlowRun.lean) has no
fuel parameter. A separate executable evaluator uses a bound on derivation
height. [The stack machine](../../lean/FlowMachine.lean) gives a small-step
interpretation of a completed run. [Progress](../../lean/FlowProgress.lean)
also proves divergence of an empty infinite loop. Running out of fuel alone
proves neither divergence nor a failed postcondition.

## Functions that escape their creator

```js
export function makeCounter(n) {
  return () => ++n;
}
```

[Counter.lean](Counter.lean) proves the factory contract and a client that
uses its result. Each call can supply a different receiver and argument
list. For a starting BigInt `n` and any finite number `k` of calls,
the result list contains `n + 1n` through `n + BigInt(k)` and the location
still holds `n + BigInt(k)`. Zero calls leave the initial value intact.
The induction covers all finite call lists. It has no execution fuel bound.

[CallableMeets](../../lean/FlowCallable.lean) requires a proof at the
function's identity in the current heap. A module declaration can use its
checked contract. A dynamic function can discharge the obligation by
entering its captured environment and proving the actual body. The
factory supplies a live state for the first call and each call establishes
the next precondition. Calls to named functions inside the arrow still
have to satisfy their contracts.

[Capture](../../lean/FlowCapture.lean) preserves the lexical receiver
and shares writable locations with the surrounding scope and sibling
closures. Returning and throwing both restore the caller's frames while
retaining heap updates. A `for (let i = …)` header creates a fresh binding
before each update, including after `continue`. Immutable initialized
bindings can be captured directly.

[A lexical reservation](../../lean/FlowLexical.lean) makes the location
available before the initializer runs. A self-recursive arrow can refer
to itself once initialized. An earlier call that actually reads that
location gets a `ReferenceError`. This includes reads by `typeof` and
shadowing declarations named `Array`, `Object` or `Reflect`. [The proof rules](../../lean/FlowLexicalFacts.lean)
distinguish the uninitialized state from a binding containing `undefined`.
[Sum.lean](Sum.lean) uses this rule to reserve `sum`, allocate its arrow,
initialize its own captured location, and call the result from another
function. Induction over the input proves termination and the arithmetic
identity for every nonnegative BigInt. The model has unbounded logical
call depth. A host engine may hit its physical stack limit.

[Ordinary functions](../../lean/FlowOrdinaryFunction.lean) take their
receiver from each call. A named expression adds an immutable private
binding. Its prototype initially points back to the function through
`constructor`. A concise method records its home object and has no own
`prototype`. A getter or setter can call other functions and perform
writes. Both halves of an accessor pair survive either definition order.

[Super property references](../../lean/FlowSuperReference.lean) in these
methods and their nested arrows distinguish the home object from the
receiver. In `super[k()]`, the method obtains `this`, evaluates `k()` and
then looks up the home object's current prototype. A subsequent assignment
keeps that base throughout evaluation of its right-hand side. This follows
[SuperProperty evaluation](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-super-keyword)
and [OrdinarySetWithOwnDescriptor](https://tc39.es/ecma262/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ordinarysetwithowndescriptor).
For example, a writable data property on the base can update the receiver's
own writable data property. An own setter on that receiver instead makes
the strict assignment fail. A setter found on the base receives `this`.

The [agreement proof](../../lean/FlowSuperAgreement.lean) relates these
references to the Test262 operators for a corresponding key computation
on the same input heap. It covers deletion before conversion and failure
of a write through a null base after the right-hand side. Some exotic
receivers remain outside this model.

Two [regressions](../../tests/FlowSuperTests.lean) change the home
prototype during the right-hand side. In `rhs_base` Flow uses the
original setter and records 1. Node 25.2.1 uses the new setter and
records 2. In `resolver_store` Flow completes the compound assignment
with 4. Node throws TypeError after the prototype becomes null. The
[differential harness](../../tests/flow.mjs) checks the precise sources
and records those observations separately from matches.

One [constructor regression](../../tests/FlowHeritageParentTests.lean) changes
the parent during argument evaluation. The [SuperCall steps](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-super-keyword-runtime-semantics-evaluation)
read the parent before the arguments. Flow records 12, encoding the old
parent on the first call and the new parent on the second. Node 25.2.1
records 22. Only this exact source and result qualify for that discrepancy.

A closure with a known name has real own `length` and `name` descriptors.
Both start non-writable, non-enumerable and configurable. [Field
proofs](../../lean/FlowFunctionData.lean) cover reads, redefinition and
preservation of the executable. Replacing the length descriptor changes
the reported property while parameter binding still uses the original
list. Own accessors can invoke other functions and retain their effects.

[Strict deletion](../../lean/FlowDeleteRules.lean) takes the reference
without reading the target. An indexed delete evaluates the base and
then the key. The getter for the deleted key never runs. On success all
aliases see the change. Removing a fixed property throws TypeError.
Deleting an unqualified name is an early error.

For an arrow with its original prototype, after `delete f.name`, `Object.hasOwn(f, "name")` is false and `f.name`
reads the empty string from Function.prototype. The analogous inherited
length is zero. [The proof](../../lean/FlowDeletedFunction.lean) retains
the executable, including its captured bindings. This follows the
[delete operator](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-delete-operator)
and the [function prototype](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-properties-of-the-function-prototype-object).

The derived constructor chain can expose Function.prototype. Ordinary
closures still use a compact internal representation and block direct
prototype inspection. Symbol descriptions and caller-injected closures
are outside this profile. A missing virtual descriptor blocks execution.

## Calls made by array methods

```sh
./js-proof flow check examples/flow/map.mjs \
  --trusted-proof examples/flow/Map.lean
```

For `ratios(xs)`, the precondition describes the [input heap](../../lean/FlowMapShape.lean).
The receiver must resolve `map` to the standard method, have an integral
length in the array range, and use the default allocation path. At each
index the prototype chain either supplies a nonzero BigInt data property
or has no property there. The proof quantifies over the length, the
indices, the values, the receiver and the rest of the heap. It uses the
actual callback arguments `(value, index, xs)`. A separate
[construction](../../lean/FlowArrayBuilt.lean) supplies valid inputs,
including `[2n, , -3n]`. Three additional theorems show that for `[0n]`
the callback is reached, the contract rejects that invocation, and
unguarded execution ends in a RangeError after allocating the result.

The [callback implementation](../../lean/FlowCallback.lean) covers
`map`, `filter`, `forEach`, `some`, `every`, `find`, `findIndex`,
`findLast`, `findLastIndex`, `reduce` and `reduceRight`. These are function
values on the modeled Array.prototype. Reading the length, probing the
current heap and invoking getters and callbacks are distinct steps.
[Array updates](../../lean/FlowArrayStore.lean) include partial deletion
on a failed length reduction. An inherited writable method can be
shadowed even if the inherited value is opaque. A constructor getter
runs before the first element is visited. Custom species, unmodeled built-ins
and effectful conversion of an array length still block execution.

[`Callback.execute_iff`](../../lean/FlowCallbackAgreement.lean) compares
finite executions with the Test262 array callback model in both
directions. Its operation table evaluates individual effects using Flow.
It compares the result, post-state and restoration of the caller, for
normal completion, explicit throws and TypeError. The [event proof](../../lean/FlowCallbackEvents.lean)
identifies the same sequence of probes and calls across successful
evaluation budgets. The reference completion type has no RangeError
case. The comparison concerns the shared algorithm and these operations.
A new JavaScript source still needs a proof of its contract.

The converse integration uses the [same Flow algorithm](../../lean/FlowCallbackProgram.lean)
with a Test262 profile's primitive operations. [`Profile.executes_iff`](../../lean/FlowProfileAgreement.lean)
is an equivalence for every profile state and every operation table.
The Flow execution records the result of each probe before calling the
function. Its result, complete heap and event log determine the original
Test262 trail exactly. [`Profile.bounded_iff`](../../lean/FlowProfileAgreement.lean)
recovers the file checker's budget convention, including calls that
finish early. Neither statement makes a claim about arbitrary host hooks
outside the supplied operation table.

## Test262 script agreement

The `arrayCallback`, `callbackBranch` and `arrayAccessor` profiles
each require two Lean judgments for the same source. The first uses the
profile's existing reader, function table and semantic checks. The second
requires a finite [stack machine execution](../../lean/FlowMachine.lean)
of the [translated statements](../../lean/FlowCallbackStatements.lean).
The two proofs share the exact source binding, mode and initial realm.

* [Call and expression rules](../../lean/FlowCallbackScript.lean) evaluate
  the receiver and arguments before entering the common array algorithm.
  Both operands of an assertion use the latest heap.
* [File equivalence](../../lean/FlowCallbackFile.lean) relates each
  intermediate state and the final heap. It also proves how to append
  statement sequences using a common function table.
* [Two additional readers](../../lean/FlowCallbackVariants.lean) retain
  the original requirements for a conditional callback or an accessor.

Four direct-eval profiles use the same approach. [Each request](../../lean/FlowCompletionStep.lean)
evaluates a nested script with the selected profile's evaluator and
the current lexical and global bindings. The returned observation
includes the raw completion, the comparison value, the assertion message
and the complete event list. [The file proof](../../lean/FlowCompletionFile.lean)
keeps these observations in order and preserves the final bindings of
the calling script. Its split and append laws describe the intermediate
bindings at any cut between assertions. It covers `completionFlow`,
`completionFlowSloppy`, `completionDeclarations` and `completionUsingDraft`.

The three synchronous binding profiles, `binding`, `bindingCompare`
and `bindingProperties`, use a [recursive stack machine](../../lean/FlowBindingMachine.lean).
The [pattern rules](../../lean/FlowBindingPattern.lean) distinguish a
failed iterator step from a failed initialization. Only the latter closes
an open iterator. Cleanup writes survive a second throw and the initial
error takes precedence. [File equivalence](../../lean/FlowBindingFile.lean)
preserves the final heap, bindings, assertion count and event order.
This includes setup, the holder for a method, suspension before the
generator body, a possible exception assertion and subsequent tests.

The four `write` profiles preserve the [assignment reference](../../lean/FlowWriteReference.lean)
before advancing the iterator. For example, in `[obj[key()] = fallback()] = xs`,
the call to `key` precedes the step, and the initializer only runs when
the element is missing or undefined. A reference failure closes a live
iterator. A failed step skips cleanup. The [pattern proof](../../lean/FlowWritePattern.lean)
returns the original right-hand value, including its identity. The
[file proof](../../lean/FlowWriteFile.lean) checks every required mode
through the loop body, exception handler and final observations.

The `functionMetadata` profile replays [each property probe](../../lean/FlowMetadataProbe.lean)
as a read, attempted assignment, readback, conditional restoration and
delete. Its [file theorem](../../lean/FlowMetadataFile.lean) equates
machine traces with the original command relation in both directions.
The final heap and event sequence agree for every call handler. A
[separate comparison](../../jscert/JModelFunctions.lean) relates these
descriptors to strict-module arrows with simple parameters.

The ten delete profiles share a [reference operator](../../lean/FlowDeleteOperator.lean).
Each [statement](../../lean/FlowDeleteScriptFile.lean) passes its final heap
to the next. A successful [arguments deletion](../../lean/FlowDeleteArguments.lean)
also cuts the corresponding link to a parameter. A
[loop over own names](../../lean/FlowDeleteLoop.lean) preserves both the
enumeration snapshot and the excluded property, even when a deletion
is caught. The extra proof for the uninitialized `super` case is checked
in the separate engine differences lane.

The `assignmentVariable` profile [hoists declarations](../../lean/FlowVariableSteps.lean)
before the first statement. Its [assignment chain](../../lean/FlowVariableTarget.lean)
resolves outer references first and writes inner references first. An
unresolvable base raises a ReferenceError before [any right-hand side](../../lean/FlowVariableFile.lean)
can execute.

For `asyncBinding`, `asyncBindingCompare` and `asyncBindingProperties`,
a [single machine](../../lean/FlowAsyncBinding.lean) executes generator
parameter initialization, the body, and each reaction. It distinguishes
a synchronous exception before suspension from rejection of the promise
returned by the first request. A [passing trace](../../lean/FlowBindingAsyncFile.lean)
has exactly the comparison and reporting jobs in that order, an empty
queue and one successful host report. The proof preserves the number
of jobs needed for [bounded replay](../../lean/FlowBindingLifecycle.lean)
for every budget, including insufficient budgets.

The `asyncForBinding` and `asyncForBindingProperties` profiles run
[for-await](../../lean/FlowIterationFile.lean) on a queue whose handlers
can enter arbitrary subprograms. Direct and delegated resumes check
the result identity and done flag before passing the actual reference
to the recursive pattern machine. The proof retains the post-binding
state and the later observer state separately, including the effects
of closing an iterator after a throw or return. Each profile supplies
its own promise protocol and host rules.

The [component theorem](../../lean/FlowComponent.lean) applies to any
two Flow machines with matching expansion and permission rules. Each
finite lifted execution is equivalent to a source execution, with
exactly the final local state written back into the enclosing state.
The [FIFO theorem](../../lean/FlowQueue.lean) applies to any Test262
reaction engine. A handler sees the state after dequeuing its own job.
The remaining queue can grow, shrink or become empty during that call.

The Test262 report counts these files once. Its separate composition
table requires both theorem names and the same source echo. The file
proof uses the Test262 grammar and primitive hooks for that profile.
The CLI reads closed modules with a different reader. This comparison
does not expand the CLI grammar to the whole Test262 language.

## Function forwarding

The [forwarding algorithm](../../lean/FlowForwardProgram.lean) follows
[call](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-function.prototype.call),
[apply](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-function.prototype.apply)
and [Reflect.apply](https://tc39.es/ecma262/multipage/reflection.html#sec-reflect.apply).
Once argument expressions finish, the target has to be callable.
An array-like object supplies its length once. Indexed getters run in
order and can change later values. An exception preserves prior effects
and prevents the final target call. Only the function method accepts
`null` or `undefined` as an empty list.

[CallableMeets.applyMethod](../../lean/FlowForwardContracts.lean)
uses the post-collection heap for the callee's contract. In the
[example](Forward.lean), `One` restricts the list to an ordinary
non-callable object with data descriptors for `length` and index 0.
The result covers every nonzero BigInt there. The `zero_refused`
theorem rules out a guarded call when the element is zero. An actual
unguarded execution can still throw a RangeError.

[Agreement](../../lean/FlowForwardExact.lean) covers the exits that
the reference profile can represent, including TypeErrors and explicitly
thrown values. The [Test262 file proof](../../lean/FlowApplyFile.lean)
preserves the profile's realm, mode and dynamic compilation flag. The
[method grammar](https://tc39.es/ecma262/multipage/ecmascript-language-functions-and-classes.html#sec-method-definitions)
requires one formal parameter in a setter. Node 25.2.1 also accepts
`set x(a,) {}`. The differential harness reports that case separately.

## Bound functions

[bound.mjs](bound.mjs) separates a call to
[Function.prototype.bind](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-function.prototype.bind)
from invocation of its result. The [proof](Bound.lean) admits every BigInt
when creating the wrapper. Calling the result of `defer(0n)` violates the
target contract. In an unguarded JavaScript call the division throws
`RangeError`. The two judgments answer different questions.

* [Source execution](../../lean/FlowBindStages.lean) allocates before
  reading metadata. It reads an own length if present, defines the new
  length, then reads the name. An exception retains every preceding effect.
* [The static case](../../lean/FlowBindStatic.lean) preserves all old heap
  nodes and cells and creates a callable object with configurable, non-enumerable,
  read-only own properties for its length and name.
* [Bound calls](../../lean/FlowBindContracts.lean) use fixed internal slots
  independently of those descriptors. For any finite chain of wrappers,
  the original receiver and the accumulated arguments reach the target
  with the current heap. The contract must hold there.
* [Profile equivalence](../../lean/FlowBindProfile.lean) relates both
  successful and throwing metadata construction to the ordinary Test262
  object model. The profile stores the public descriptors. Source execution
  also records the internal call slots.

## Base constructors

[construct.mjs](construct.mjs) calls `new Box(value)` and reads back
`value`. [Construct.lean](Construct.lean) proves that `unpack` returns
the argument itself. The final heap appends one ordinary object with
the original value and a link to `Box.prototype`. The input may be any
valid value in any admitted extension of the initial heap.

* [Construction paths](../../lean/FlowConstructionPath.lean) prepend
  bound arguments in order. At each link the wrapper is replaced as
  `new.target` only on identity. The bound receiver is ignored. The
  address decreases on a well-ordered chain, and installing a link to
  an older address preserves this property.
* [Expression evaluation](../../lean/FlowConstructionRun.lean) performs
  GetValue on the target before evaluating arguments. [EvaluateNew](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-evaluatenew)
  checks constructibility after those expressions. [Reflect.construct](https://tc39.es/ecma262/multipage/reflection.html#sec-reflect.construct)
  validates the target and any supplied new target before reading the
  array-like argument list. A missing new target defaults to the target.
  Explicit `undefined` causes a TypeError.
* The [entry rule](../../lean/FlowConstructionEntry.lean) checks the
  declared precondition on the allocated instance and the arguments
  reaching the body. The caller uses a separate constructor postcondition
  proved with `Construction.Meets.static`. Returning an object replaces the
  instance. Primitive returns keep it. An abrupt exit preserves prior writes.
* [Lexical capture](../../lean/FlowConstructionTarget.lean) preserves
  `new.target` in escaping arrows. A nested plain call starts with
  `undefined`. The [field rule](../../lean/FlowConstructionFields.lean)
  requires a search of the prototype chain before it can prove a fresh
  assignment creates an own data property.

The supported constructors are module declarations, ordinary function
expressions, local classes and bound wrappers of these constructors. Arrow functions, methods and the
modeled native methods reject construction. A callable used as the
instance prototype remains outside the current heap model. Static
declarations expose their writable `prototype` and the initial back
reference through `prototype.constructor`. Other descriptor operations
on those declarations remain restricted.

## Class construction and symbolic inputs

```sh
./js-proof flow check examples/flow/inherited.mjs \
  --trusted-proof examples/flow/Inherited.lean
```

[Inherited.lean](Inherited.lean) checks an equality of two functions of a
receiver and an arbitrary value. Lean reduces the program with the value
still symbolic. The proof then handles every argument list, including an
empty list and lists with extra arguments. The postcondition records the
return value, six new objects for the two classes and their methods, and
a seventh object with an own writable, enumerable, configurable field.
The precondition fixes the starting heap to the initial module realm.

[Screen](../../lean/FlowScreen.lean) checks a Boolean policy before each
request, including nested requests. A proof of `Admissible` connects
every accepted request to the original contract. The example uses
`localOnly`, which refuses calls or construction directed at declared
module functions. `Screen.observed` requires a completed execution and a
proof that the selected observations imply the postcondition. Running
out of fuel or reaching a blocked operation produces no such evidence.
The final result is a derivation in the unbounded guarded semantics.

[Class definition](../../lean/FlowDefineClass.lean) follows
[ClassDefinitionEvaluation](https://tc39.es/ecma262/multipage/ecmascript-language-functions-and-classes.html#sec-runtime-semantics-classdefinitionevaluation).
A local class can have a name, a heritage expression, methods, paired
accessors, public and private fields on either side, and static blocks. Computed names run in source
order. A named class has an immutable inner binding that remains
uninitialized until the computed names have run. Static initializers
can then use it. The outer declaration is mutable.

The instance and constructor prototype chains are distinct. Changing the
constructor's parent affects a subsequent `super()`. The [binding
rules](../../lean/FlowHeritageRules.lean) keep a shared cell for `this`
in a derived constructor. They cover arrows created before the parent
returns, a replacement object from the parent, a second call that fails
after the parent's effects, and abrupt field initialization. Class
constructors reject ordinary calls.

Two agreement theorems compare entire finite executions in the source
model to the Test262 algorithms instantiated with Flow operations.
[Explicit super calls](../../lean/FlowHeritageAgreement.lean) preserve
the outcome and final world through [SuperCall](../../lean/SuperCall.lean).
[Implicit forwarding](../../lean/FlowHeritageDefault.lean) uses
[DefaultDerived](../../lean/ObjectDefaultDerived.lean) with the incoming
argument list. These statements cover the stage order and use the same
underlying operations for each stage. They do not certify an external
engine or a transpiler.

## Private elements and static blocks

```sh
./js-proof flow check examples/flow/privateitem.mjs \
  --trusted-proof examples/flow/PrivateItem.lean
```

[PrivateItem.lean](PrivateItem.lean) checks the whole [module](privateitem.mjs)
for an arbitrary receiver and argument list in the initial realm. Its
setter stores the first argument or `undefined`. A brand test selects a
private method, which reads that same value through a getter. The proof
checks the result, the hidden slot, the receiver's public surface and
the number of allocations. No comparison or conversion of the input is
required.

Each evaluation of a class expression reserves a fresh constructor identity.
[Private storage](../../lean/FlowPrivate.lean) uses the receiver, this identity
and the private spelling. Changing a prototype cannot confer access.
A derived constructor can install private elements on an object returned by
its parent, even a non-extensible object. The model uses the default host
policy for [private elements](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-privateelementfind).
It lets `#name in obj` check membership without invoking a getter.

[Reference rules](../../lean/FlowPrivateAccess.lean) place the access check
at GetValue or PutValue, as required by
[MakePrivateReference](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-makeprivatereference).
In `obj.#x = rhs()` the call can install the field before the write checks
it. In `obj.#x += rhs()` an invalid receiver prevents that call.
[Initialization rules](../../lean/FlowPrivateFields.lean) install private
methods and paired accessors before fields. A repeated installation of
a field fails **after** evaluating its initializer. Static blocks have
their own lexical scopes and run in order among the static fields.

The [store relation](../../lean/FlowPrivateStore.lean) preserves all public
nodes and the full sequence of private entries from the
[Test262 class model](../../lean/Test262ClassPrivate.lean). The
[read and write](../../lean/FlowPrivateAgreement.lean) and
[call](../../lean/FlowPrivateCall.lean) theorems require a live receiver
and agreement on any invoked callback. For a result represented by that
profile they give a Flow execution with the corresponding normal or abrupt
outcome and related final store. The small profile has primitive field
values and supplies a single primitive method argument. Its missing
results confer no proof. The [source regressions](../../tests/FlowPrivateTests.lean)
and [initialization cases](../../tests/FlowPrivateInstallTests.lean)
also exercise object-valued fields, closures, shadowing and early errors.

## Proxies and reflection

```sh
./js-proof flow check examples/flow/relay.mjs \
  --trusted-proof examples/flow/Relay.lean
```

[Relay.lean](Relay.lean) checks [one complete function](relay.mjs) with a
symbolic first argument. Both traps record their receiver on the target.
The postcondition checks both identities, the stored value, the returned
value and the revoked link. It assumes the initial realm. Extra arguments
and an arbitrary call receiver are permitted.

A proxy stores its own identity separately from its target. The
[route theorem](../../lean/FlowProxyRoute.lean) connects Flow to the
[Test262 forwarding relation](../../lean/ObjectProxyForward.lean) whenever
the handler reads actually used by a route agree. [Ordinary handler
rules](../../lean/FlowProxyHandler.lean) discharge this for data, missing
properties and accessors with a matching getter call. A getter that
revokes the proxy still leaves the current operation with its captured
target and handler. [Revocation](../../lean/FlowProxyRevocation.lean)
clears that slot, preserves the others and prevents further dispatch.

The [trap checks](../../lean/FlowProxyInvariants.lean) use the post-call
descriptor for reads and writes. A descriptor report instead observes the
target before converting the report fields. Those conversions can invoke
more user code. The [key-list proof](../../lean/FlowProxyKeyRules.lean)
recovers the ordinary target invariant for arbitrary property lists.
The evaluator checks each returned key's type as it reads it, then checks
the full list for duplicates and queries target descriptors in order.
`Object.assign` uses the same operations at every step.

The [lookup](../../tests/FlowProxyTests.lean),
[write](../../tests/FlowProxyWriteTests.lean),
[enumeration](../../tests/FlowProxyKeyTests.lean) and
[prototype](../../tests/FlowProxyProtoTests.lean) controls cover
`new Proxy`, `Proxy.revocable`, non-callable targets, the `in` operator,
array brands and the corresponding `Reflect` methods. A reflective
rejection can return false. An exception in the trap propagates. A strict
assignment or deletion turns a false internal result into a TypeError.

### Callable and constructible proxies

[dispatch.mjs](dispatch.mjs) calls a proxy whose `apply` trap constructs
through the same proxy. The `construct` trap calls `Reflect.construct` with
the captured new target. [Dispatch.lean](Dispatch.lean) fixes the initial
module heap and quantifies over every receiver and argument list. On
return, the handler has stored two distinct array identities. The fresh
object inherits from `Product.prototype`, contains the first argument
(or `undefined`) and identifies the proxy as its builder.

[Method slots](../../lean/FlowProxyInvokeRules.lean) survive revocation.
The next request sees a cleared link and raises a TypeError. A selected
trap keeps the handler and target captured during lookup. It receives a
fresh array with ordinary element descriptors and a writable length.
A constructor trap returning a primitive throws after the callback's
effects. [The correspondence](../../lean/FlowProxyInvokeMatch.lean)
with [ObjectProxyInvoke](../../lean/ObjectProxyInvoke.lean) assumes
agreement for the lookups and the one base operation or trap reached
by that dispatch. It adds the array brand at trap entry and preserves
the typed constructor result, thrown values and post-heap.

The [call](../../tests/FlowProxyCallTests.lean),
[construction](../../tests/FlowProxyConstructTests.lean) and
[bind](../../tests/FlowProxyBindTests.lean) controls check those cases.
Binding consults the target's prototype before the own length descriptor,
reads length only when present and reads the name last.

### Proxies on the prototype chain

[InheritedTraps.lean](InheritedTraps.lean) proves that an inherited static
assignment and the following read both reach the proxy in the parent
position. The original receiver is `Child` on both calls. The contract
also checks that `Child` has no own `item` and that the handler kept the
first argument. This distinguishes two executions with the same return
value. The [source](inheritedtraps.mjs) accepts any argument list in
the initial realm.

[First](../../lean/FlowProxyInheritance.lean) characterizes the first
proxy reached by an ordinary lookup. Each earlier object must lack
the key. An own descriptor stops that walk, even if a revoked proxy
follows it. A read, write or membership test that reaches the proxy
uses its internal method, including the original receiver for reads
and writes. Getter and setter contracts that use an ordinary search
must establish that this part of the path is clear. An own property
or a heap with no proxy links suffices. The [frame proof](../../lean/FlowFrames.lean)
preserves this fact when a getter changes a different data property.

The [lookup](../../tests/FlowProxyParentTests.lean),
[write](../../tests/FlowProxyParentWriteTests.lean) and
[inheritance](../../tests/FlowProxyParentClassTests.lean) controls include
`super`, descriptor fields, sparse arrays and a prototype replacement
between a membership test and a read.

In `getter_rechecks`, the descriptor inherits a proxy whose `has` trap
replaces that prototype while checking `value`.
[ToPropertyDescriptor](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-topropertydescriptor)
then reads the property from the original descriptor. Flow finds 8 on
the replacement prototype. Node 25.2.1 calls the old proxy's `get` trap
with the descriptor as receiver and obtains 9. The test checks the exact
source, key order, receiver and result, and excludes the discrepancy from
the count of matching observations.

### Custom instance checks and prototype walks

In [throughBound](throughbound.mjs), a class defines its own
`Symbol.hasInstance`. Its bound function delegates to the class before
testing whether the subject is an object. The [proof](ThroughBound.lean)
checks the result, the recorded subject, the method receiver and the
bound target for all receivers and argument lists in the initial realm.
An omitted argument gives the method `undefined`.

[Method selection](../../lean/FlowInstance.lean) can run an accessor
or a proxy trap. Each prototype lookup starts with the heap left by
the previous step. The [walk equivalence](../../lean/FlowInstanceWalk.lean)
and [ordinary check](../../lean/FlowInstanceMatch.lean) relate execution
in both directions to the Test262 object model. They assume agreement
on the operations reached by the check, including their effects and
abrupt completions. The [controls](../../tests/FlowInstanceTrapTests.lean)
include a trap that changes the next link and one that throws.

An extensible proxy can report itself as its own prototype.
The [cycle example](../../lean/FlowInstanceCycle.lean) parses the source,
shows that execution reaches the cycle in 28 steps and proves that the
machine keeps stepping forever. Every finite execution budget runs out.
The divergence proof uses the [repeated transition](../../lean/FlowInstanceSpin.lean)
through the trap.

### Native errors and catch bindings

[wrapFailure](wrapfailure.mjs) triggers a `TypeError` by reading a property
of `null`. It saves the caught exception as the cause of a new error, adds
the input as a public property and throws the wrapper. The next catch
returns that same wrapper. [WrapFailure.lean](WrapFailure.lean) proves
this for every receiver and argument list in the initial realm, checking
both prototype links, both internal brands and all three descriptors on
the returned object.

The [handler rules](../../lean/FlowErrorRules.lean) distinguish an explicit
throw from an implicit `TypeError`, `ReferenceError` or `RangeError`. The latter
stays a tagged completion until a catch binds it. That binding materializes
a fresh object in the heap left by the protected statement. A parameterless
catch needs no observable object. An explicit throw carries its value through
the next catch without allocation. The [constructor lookup](../../lean/FlowErrorIdentity.lean)
relates the caller's TypeError and ReferenceError identities to the
[Test262 realm distinction](../../lean/ObjectErrorRealm.lean). Flow has a single
realm and does not execute code in the other realm.

The six native [error constructors](https://tc39.es/ecma262/multipage/fundamental-objects.html#sec-nativeerror-constructors)
and `Error` support function calls, construction, subclassing and explicit
`new.target`. The [cause proof](../../lean/FlowErrorCause.lean) preserves the
separate presence test and property read in the current heap, including
abrupt exits. The [toString proof](../../lean/FlowErrorString.lean) reads and
converts `name` before touching `message`. These correspondences require
agreement with the relevant Test262 operations at the states actually
reached. `Error.isError` reads the internal brand. Neither prototype changes
nor a proxy wrapper transfer it.

The [surface controls](../../tests/FlowErrorSurfaceTests.lean) block an
observation of an implicit diagnostic message, a host stack or the full
key set of an error. This includes lookup through another object's
prototype. Message conversion can run a user hook, install a cause or
throw before the options lookup. `AggregateError` and `SuppressedError`
need separate constructors.

## User-defined conversion

[KeyedInput](keyedinput.mjs) evaluates a computed assignment whose right
side updates `record.order`. The [proof](KeyedInput.lean) checks the
final order string and two distinct property slots for every receiver
and argument list in the initial realm. The symbol slot contains the
unchanged input. There is no string slot named `Symbol(Symbol.toStringTag)`.

[ToPrimitive](../../lean/FlowCoercion.lean) obtains the well-known hook
before it tries the ordinary methods. The hook receives one of
`"default"`, `"string"` and `"number"`. An object returned by the hook
raises a TypeError. In the ordinary fallback an object result advances
to the other method in the heap left by the call. A string hint tries
`toString` first. The other hints try `valueOf` first.

The [agreement theorem](../../lean/FlowCoercionMatch.lean) connects the
machine with [the Test262 conversion relation](../../lean/ObjectExoticPrimitive.lean)
for matching observations of lookup, callability and invocation. A
separate [invariant](../../lean/FlowCoercionInvariant.lean) excludes
an object result for every finite normal conversion without assuming
anything about the return values of user functions.
The [direct comparison](../../jscert/JFlowConversion.lean) also relates
the source machine and the heap-level Test262 machine to each other.
It checks both directions and restoration of the receiver and frames.

The [arithmetic proof](../../lean/FlowCoercionArithmetic.lean) compares
addition and the other supported arithmetic operators on object inputs
under matching conversion observations and primitive calculations.
For `+`, the right primitive conversion can run before a left symbol
causes a TypeError. For `*`, the failed left numeric conversion ends the
operation first. Both operand expressions have already been evaluated.

A [property key](../../lean/FlowCoercionKey.lean) preserves symbol identity.
A simple assignment delays conversion until after the right side. An update
or compound assignment keeps the [converted reference](../../lean/FlowCoercionReference.lean)
for the write. The engine comparison records a second conversion separately
for three exact programs, including a key that changes on each call.

The source reader resolves `Object.prototype`, `Array.prototype`,
`Symbol.toPrimitive`, `Symbol.toStringTag` and `Symbol.hasInstance` after
checking for shadowing and uninitialized local bindings. The
[object tag](../../lean/FlowObjectTagMatch.lean) checks the array brand
before the observable tag lookup. A revoked proxy fails at that first step.
A string-valued getter can override the tag. A different value leaves the
original tag in place.

## Bitwise expressions and updates

[Bits](bits.mjs) covers every BigInt input. Its [three contracts](Bits.lean)
prove that `~~x` returns the input, `x >>= 1n` returns the floor of half
the input, and `x >>> 0n` throws `TypeError`. In particular, `-3n >> 1n`
is `-2n` even though BigInt division by two would yield `-1n`.

The [rules](../../lean/FlowBitValue.lean) use the same
[infinite sign extension](../../lean/Test262BinaryBits.lean) as Test262.
For `&`, `^` and `|` the proof identifies one result and covers every bit
of that result, including positions above the input magnitudes.
Signed BigInt shifts accept counts from −4,096 through 4,096. A larger
absolute count blocks verification. Unsigned BigInt shifts always throw.
[Number operations](../../lean/NumberArithmetic.lean) use 32 bits and
reduce the converted shift count modulo 32. Both the eager expressions
and their compound assignments use the [same conversion order](../../lean/FlowCoercionArithmetic.lean).

## Exponentiation and assignment

[Power](power.mjs) has two functions. The [contracts](Power.lean) prove that
`(-1n) ** n` raises `RangeError` for every negative BigInt exponent and
returns the integer power for all nonnegative BigInt exponents. The other
function returns the value of `x **= 2n`. The changed parameter is local
and the heap remains unchanged.

The reader groups `a ** b ** c` as `a ** (b ** c)`. A unary expression
on the left needs parentheses under [ECMA-262 §13.6](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-exp-operator).
The [evaluation rules](../../lean/FlowEagerRules.lean) include both directions
of the correspondence. Compound assignment saves its reference before the
read. It evaluates the right side, converts the operands in order and
performs the write only on success. Each failure keeps that stage's heap.

[BigInt powers](../../lean/FlowPowerValue.lean) use the same bound as the
Test262 BigInt profile. For a base other than `0n`, `1n` or `-1n`,
the magnitude bit count times the exponent must be at most 8,192.
For the square this admits every magnitude of at most 4,096 bits.
A negative exponent raises `RangeError` before any size check. The
[Number model](../../lean/Test262NumberExponent.lean) covers the specified
boundary cases, including signed zero, NaN and infinity. Ordinary finite
powers such as `2 ** 3` still need an implementation-specific approximation
rule. A missing rule or an exceeded budget blocks verification.

## Optional chains

[Maybe](maybe.mjs) checks `obj?.f?.()`. The [contracts](Maybe.lean)
admit a nullish argument, including an omitted one, or a plain object
whose own data property `f` contains `null`, `undefined` or the module's
`owner` function. The return value is `undefined` on either short circuit.
On the method path it is exactly the original object, even if the
outer caller supplies a different receiver. The proof supplies a
concrete heap where this invocation happens and checks all three
descriptor flags universally.

The [source rules](../../lean/FlowChainRules.lean) cover more than this
contract. In `x?.[key()].f(arg())`, a nullish `x` skips the entire suffix.
In `(x?.[key()]).f(arg())`, the same input skips the key and then fails
on the ordinary access to `f`. A chain can yield a reference, so
`(obj?.f)()` retains its receiver and `delete obj?.x` can delete a property
without calling its getter. A short-circuited delete returns true.
The reader checks assignment targets, private names and ungrouped
constructor restrictions even when a guard will short-circuit.

[Aligned.runs_iff](../../lean/FlowChainCons.lean) compares continuous
public chains with the [Test262 machine](../../lean/Test262ChainFlowRun.lean).
Supply the shared view of the heap and match the reads, keys, arguments
and calls that are reached. The theorem transports the completion and
projected heap in both directions. [Special cases](../../lean/FlowChainWitness.lean)
cover a nullish literal with an arbitrary skipped suffix and a method
obtained before argument effects. The Test262 machine has public keys
and calls. Private names use the source class model separately.

## Global values and local names

[Fallback](fallback.mjs) checks three ways of choosing a fallback for
`null` or `undefined`. The [contracts](Fallback.lean) preserve every other
value, including `false`, negative zero and NaN. The alternatives are
`Number.MAX_SAFE_INTEGER`, the global `Infinity` and the second argument,
a parameter named `undefined`. All three functions leave the heap intact.
[Short-circuit rules](../../lean/FlowShortRules.lean) require a proof of
the right operand only on the path that evaluates it.

The [global rules](../../lean/FlowGlobalRules.lean) cover `undefined`,
`Infinity` and `NaN` as immutable global values. Local, captured and
module bindings take precedence. A lexical binding hides the global even
before initialization. Attempting to assign to an immutable global in a
strict module throws after evaluating the right side. Reading a property
of an uninitialized base throws before the right side runs.

The [numeric bridge](../../jscert/JFlowNumeric.lean) compares eight
Number constants and eight Math constants with their Test262 models.
For Math, rounding is proved for the decimal approximations used in the
reference profile. The proof makes no claim about the error between
those decimal inputs and transcendental real numbers.

## Preserving or dropping a method receiver

[Detached](detached.mjs) calls the same strict function in two ways.
`(obj.f)()` passes `obj` as the receiver. `(0, obj.f)()` passes
`undefined`. The [proof](Detached.lean) covers any caller and any extra
arguments when `obj` has an ordinary own data property `f` containing
the module's `owner` function, for every combination of descriptor flags.
Both calls leave the heap intact.

[The comma rules](../../lean/FlowCommaRules.lean) evaluate both
operands as values, propagate abrupt exits with their state and prove
associativity. Deleting a comma expression still reads its last operand.
A normal result of that read gives `true` without deleting a property.
The [Test262 correspondence](../../jscert/JFlowComma.lean) composes
agreement for subexpressions under a shared state projection. The same
argument covers short-circuiting `&&` and `||`.

## Converting a value under a guard

[Exact](exact.mjs) accepts any arguments in any modeled heap. Its
[contract](Exact.lean) returns a BigInt exactly when the first argument
represents an integer with absolute value at most 2⁵³ − 1 as a Number.
All other arguments, including missing arguments and revoked proxies,
give `null`. The proof splits on the guard, recovers the integer from
[the Number relation](../../lean/Test262Number.lean), then uses
[the BigInt conversion relation](../../lean/FlowConversionBig.lean) to
prove that the call returns the same integer. Neither path mutates the heap.

[Direct calls](../../lean/FlowConversionCall.lean) include `Number`,
`BigInt`, `String`, `Boolean`, the global `isFinite` and `isNaN`, and
the four tests `Number.isFinite`, `Number.isNaN`, `Number.isInteger`
and `Number.isSafeInteger`. The Number tests skip conversion. The
global tests coerce their input, including any user hooks. For example
`Number(1n)` succeeds while `isFinite(1n)` throws a TypeError.
`BigInt("1.5")` throws a catchable SyntaxError during execution.
`BigInt(1.5)` throws a RangeError.

[Call rules](../../lean/FlowConversionRules.lean) resolve a shadowing
binding and capture the target before evaluating arguments. Ignored
arguments still execute before conversion. A computed name given by a
string literal can select the same intrinsic as a dotted name. The
model retains well-known symbol names for `String(symbol)` and blocks
unavailable symbol descriptions. Object conversion that yields a symbol
follows ordinary ToString and throws.

## Equality and conversion effects

[Present](present.mjs) uses `x != null`. Its [contract](Present.lean)
quantifies over every heap, receiver and argument list. The result is
false exactly for null and undefined, including an absent argument.
A revoked proxy still produces true. There is no property read, user
call or heap change.

The [equality plan](../../lean/FlowLoosePlan.lean) selects identity,
a nullish comparison, a primitive comparison or a single default-hint
conversion. For mixed Number and BigInt inputs the comparison is exact
in units of 2⁻¹⁰⁷⁴. A string paired with BigInt uses the integer grammar,
so `1n == "1"` and `1n != "1.0"` are both true. A selected hook may
terminate abruptly. The [execution theorem](../../lean/FlowLooseMatch.lean)
retains the thrown value and preceding writes.

[The Test262 comparison](../../jscert/JFlowEquality.lean) relates the two
machines under a projection from the module heap to the test realm.
The projected conversion must agree for the selected object. All
comparisons that skip user code have no such premise. This realm
excludes host objects with the legacy HTMLDDA behavior.

## Numeric literals and unary plus

[RoundedKey](roundedkey.mjs) uses two distinct integer keys. The Number
literal `9_007_199_254_740_993` rounds to 9,007,199,254,740,992. The
BigInt with the same digits retains its final bit. The
[contract](RoundedKey.lean) proves that a lookup by the lower integer
returns the first argument for every receiver and argument list in the
initial realm. A missing argument yields `undefined`. The other two
descriptors hold negative zero and exactly one half.

The [strict reader](../../lean/FlowNumeral.lean) accepts decimal fractions
and exponents, binary, octal and hexadecimal integers, numeric separators
and BigInt suffixes. [The proofs](../../lean/FlowNumeralRules.lean)
relate the integer fast path to binary64 rounding and recover the Test262
numeral judgment wherever both yield a value. After removing excess
trailing zeros, a decimal coefficient must have at most 40 digits and the
absolute exponent must be at most 4,096. The reader accepts long decimals
only if every permitted [rounding choice](../../lean/Test262RoundMV.lean)
agrees with the exact coefficient. A spelling outside these bounds or
with conflicting results cannot produce a checked program.

[Unary plus](../../lean/FlowCoercionPlus.lean) follows the
[ToNumber](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-tonumber)
judgment with the numeric string parser fixed. Conversion first obtains
a primitive with the number hint. A BigInt or symbol raises TypeError,
including when returned by a hook. The correspondence preserves the heap
at the point of an exception.

## Scope

The current parser accepts named function declarations with simple
parameters, ordinary function expressions, expression and block arrows,
optional named exports, block-scoped `let` and `const`,
single-statement and braced control flow, ordinary calls through values, `this`,
`new`, `new.target`, `Reflect.construct`, local class declarations and expressions,
`instanceof`, the three well-known symbols above, `key in obj`, `#x in obj`, public and private methods, fields and accessors, static blocks,
`super()` in derived constructors, `super.x` and `super[k]` inside methods, data record literals
(including shorthand, computed keys, concise methods, getters, setters and a prototype setter), property
reads, `delete`, simple and compound assignments, prefix and postfix updates,
arithmetic, strict and loose equality, relational comparisons, short-circuit operators, comma expressions, `typeof`, conditionals, loops, exceptions and cleanup. The reader
uses a restricted lexical grammar and rejects unresolved names.
Accessing a lexical binding before initialization throws at run time. The heap can contain externally supplied ordinary objects
with data or accessor descriptors. The fresh realm reserves slot zero for
the ordinary object prototype and subsequent slots for module functions,
array methods, function methods, error intrinsics, declaration prototypes and Array.prototype. Array literals support holes.
The internal array tag used by `Array.isArray` survives prototype changes.

Direct calls to `Object.assign`, `Object.create`,
`Object.defineProperty`, `Object.defineProperties`,
`Object.getOwnPropertyDescriptor`, `Object.getOwnPropertyDescriptors`,
`Object.is`, `Object.hasOwn`, `Object.getPrototypeOf`, `Object.setPrototypeOf`,
`Object.preventExtensions` and `Object.isExtensible` model the standard
methods in a fresh realm. A local binding named `Object` takes precedence.
[Assignment](../../lean/FlowTransfer.lean) uses the Test262
[request sequence](../../lean/ObjectAssign.lean). It snapshots the keys
then consults each descriptor in the current heap. A temporary source
wrapper exposes only its own descriptors. Assignment to a primitive
target needs an observable wrapper and is outside this profile.

[Descriptor conversion](../../lean/FlowDefineRules.lean) reads inherited
fields and invokes getters in order. Bulk definitions collect all entries
before applying any of them. A conversion failure preserves effects of
getters and omits the write pass. A rejection during the write pass keeps
the earlier writes. Defining built-in descriptors and inspecting every key
of the realm's prototype are outside this profile.

A missing semantics rule blocks the computation. It cannot count as a JS
throw or as successful verification. Examples include the inherited array
string conversion, most intrinsic properties, exposing a primitive wrapper
as an object, and implicit error diagnostics. Setting a class constructor's parent directly
to Object.prototype is also outside this model. Nested function declarations,
mutable exports, re-exports,
dynamic imports, promises,
generators and the full ECMAScript grammar require additional semantics.
The [Test262 profiles](../../test262/README.md) and the
[JSCert port](../../jscert/STATUS.md) have their own coverage boundaries.

The claim concerns the checked parser and evaluator. It does not establish
that an arbitrary JS engine implements those definitions, that a compiler
preserves the original TypeScript program, or that an external caller
satisfies a precondition. The Node observations in CI provide separate
regression evidence.
