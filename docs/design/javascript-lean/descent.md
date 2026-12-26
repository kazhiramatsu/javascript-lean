# Recursive BigInt sums

The `descent` profile proves termination, the exact return relation and an input-dependent number of machine transitions for a single recursive declaration. The arithmetic uses mathematical integers. A physical JavaScript engine can exhaust its stack or BigInt capacity long before the model reaches a base case.

## Example

[The stride module](../../../examples/stride.mjs) defines the following function.

```js
export function stride(x) {
  return x === 2n ? 5n : x + stride(x - 3n);
}
```

The [contract](../../../examples/stride.descent.json) admits every input `x = 2 + 3k` for natural `k`. For the returned BigInt `y` it requires `x² + 3x + 20 = 6y`. Lean proves this for the whole infinite progression. The [alternative contract](../../../examples/stride.bad.descent.json) requires `5x + 5 = 3y`.

| Depth | Input | Return | Transitions | Alternative equality |
| ---: | ---: | ---: | ---: | --- |
| 0 | 2n | 5n | 8 | 15 = 15 |
| 1 | 5n | 10n | 26 | 30 = 30 |
| 2 | 8n | 18n | 44 | 45 ≠ 54 |

The refutation proves minimality as well as the differing values. All smaller depths satisfy the alternative equality. The [sum case](../../../examples/sum.mjs) gives a second example with base 0, seed 0 and stride 1.

```sh
work=$(mktemp -d)
./js-proof descent verify examples/stride.mjs --spec examples/stride.bad.descent.json \
  --bundle "$work/stride" > "$work/check.json" || test "$?" = 1
./js-proof descent replay "$work/stride" > "$work/replay.json" || test "$?" = 1
jq '.claims[0] | {verdict, stepBound, witness}' "$work/replay.json"
./js-proof descent suite --manifest examples/descent-cases.json
./js-proof descent bench examples/stride.mjs --spec examples/stride.descent.json --iterations 20
```

## Checked boundary

The [source reader](../../../lean/DescentSource.lean) accepts a strict module with one private or exported unary declaration of the form `function f(x) { return x === b ? s : x + f(x - d); }`. The symbols `b`, `s` and `d` stand for unsigned decimal BigInt literals. The stride `d` is positive. The reader checks the repeated names, the positions of the operators and the whole input, including the terminating semicolon. It rejects comments, shadowing, a line terminator between `return` and its expression, and additional declarations.

The [contract reader](../../../lean/DescentContract.lean) requires one entry with the same name and parameter. The base and stride in the precondition must match the program exactly. The four signed BigInt coefficients in the postcondition require

```text
square · x² + linear · x + constant = scale · y
```

The external schema requires a nonzero scale. All comparisons use exact multiplication even for a negative scale. The underlying machine also covers subtraction and multiplication in [difference](../../../examples/difference.mjs) and [product](../../../examples/product.mjs). The quadratic CLI rejects those operations.

## Why the decision covers all inputs

- [Machine](../../../lean/DescentMachine.lean) defines continuations, an executable transition, its inference rules and exact-length execution. Determinism gives the same completion for any sufficient budget.
- [Termination](../../../lean/Descent.lean) characterizes the domain. At input `b + d·k`, recursive calls strictly decrease the depth and the result is a fold starting at `s`. Execution takes exactly `18k + 8` transitions. Every other integer misses the base forever in this unbounded model. The proof constructs arbitrarily long execution prefixes and excludes a finite return. A single exhausted run would be insufficient evidence of divergence.
- [Quadratic decision](../../../lean/DescentQuadratic.lean) uses the constant second difference of both sides along the progression. Equality at depths 0, 1 and 2 determines equality for all natural depths. If any equality fails, the decision produces the earliest failure. This rule depends on the recurrence and contract shapes.
- [Source certificate](../../../lean/DescentCertificate.lean) ties verdicts and cost to the complete source and specification. [Kernel replay](../../../lean/DescentReplay.lean) reconstructs the ticket and audits its proofs independently of the stored verdict. This profile has no uniform `--budget`.
- [M1 correspondence](../../../lean/DescentM1.lean) proves completion, exact fuel and divergence agreement for the translated machine program. This theorem does not change the acyclic source policy of the default CLI.

## Regression checks

Run `node tests/descent.mjs` with Node.js 25.2.1 and Lean 4.37.1. It builds in an empty directory, audits 97 declarations, checks 69 excluded source forms and compares 81 generated strict modules against Node.js. The finite checks cover 2,025 values, smaller and larger budgets, 135 nonterminating prefixes in Lean and 6,075 comparisons for quadratic claims. They do not contribute to [Test262 coverage](../../test262/coverage.md).
