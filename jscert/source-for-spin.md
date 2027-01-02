# Infinite execution of a for statement

```js
for (;;) {}
for (; true;) { continue; }
```

[Spin.initial](JSourceForSpinExamples.lean) proves both examples and
the other two combinations of guard and body in both strictness modes.
Each loop starts separately in the initial global state. All eight
instances have an infinite trace. For each one, a derivation in the
finite execution relation is impossible for **every** output.

## What one turn requires

[Spin.Turn](JSourceForSpinTurn.lean) follows a loop from one test to
the next. [The optional clauses](JSourceForSpinClauses.lean) distinguish
a missing expression from one whose evaluation has effects. A present
test must finish truthy. The body has a unique completion, either normal
or a continue with a matching target. The next saved value follows the
same empty-value rule as the finite semantics. A present update must
complete in the state left by the body. Each successive state is valid.

[Spin.effect](JSourceForSpinEffect.lean) uses an ordinary statement
proof for the body. [Spin.steady](JSourceForSpinFixed.lean) permits
different stores at the test, body and update, provided that all three
together return to the same store. A nonempty result can change the
initial saved value before it stabilizes.

## Why this excludes finite results

[Spin.Prefix](JSourceForSpinPrefix.lean) composes completed turns. A
finite tail with an exact result gives the same exact result before
any prefix. Conversely, inverting any finite derivation through one
turn removes at least six levels of rule applications. The inversion
checks the [body and saved value](JSourceForSpinBody.lean), both
[transfer decisions](JSourceForSpinAdvance.lean), and the omitted or
explicit [test](JSourceForSpinTest.lean) and [update](JSourceForSpinUpdate.lean).

If the proof height is bounded by `h`, a completed prefix of length
`k` requires `6 * k < h`. This is a lower bound on proof height. It
does not measure elapsed time. [Spin.Infinite](JSourceForSpinTrace.lean)
supplies all finite prefixes from one sequence of successive states and
saved values. Choosing `k = h` gives a contradiction. This includes
finite derivations proposing the explicit divergence token.

[Spin.characterization](JSourceForSpinInvariant.lean) gives an
equivalent invariant rule. Every state and saved value in the invariant
must make a complete turn back into the invariant. The trace construction
uses classical choice. The rule allows unboundedly many distinct states.
A computation with missing rules, a failed search or a timeout alone
provides no such evidence. A loop that diverges inside the first test,
body or update needs separate evidence for that inner computation.

The [inventory](source_for_spin.py) checks the 47 public theorems and
their kernel dependency reports during the port build.
