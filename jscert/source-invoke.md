# Evaluate an immediate strict call

The [expression derivation](JSourceInvoke.lean) starts at the function
expression. It allocates a function and its prototype, evaluates the
arguments left to right in the caller's context and applies the resulting
function value. The [receiver example](JSourceInvokeThis.lean) passes
the caller's `this` as an argument. It remains the global object in that
argument, while the receiver inside the strict function is `undefined`.

[Invoke.initial](JSourceInvokeInitial.lean) starts at the initial state.
Choose a one-parameter function from the [accepted language](source-mutable.md)
and up to 10 billion empty object literals as its arguments. Lean proves
existence and characterizes every outcome. Omitting the argument to the
identity function returns `undefined`. With two literals it returns the
first object. Both objects remain in the arguments object at the right
indices. The allocation cursor advances by the argument count plus five.

## A throw in the middle

```js
(function (x) { "use strict"; return x; })({}, ({})({}), {})
```

[Invoke.prefix_abort](JSourceInvokeStop.lean) handles an arbitrary
normally evaluated prefix followed by a failing argument and an
unevaluated suffix satisfying the syntax conditions.
[Invoke.skipped_object](JSourceInvokeThrow.lean) checks the expression
above in the translated JSCert syntax. Let `n` be the initial next address.

| Address | Object |
| --- | --- |
| `n`, `n + 1` | Outer function and its prototype |
| `n + 2` | First argument |
| `n + 3` | Non-callable target of the inner call |
| `n + 4` | Argument of that inner call |
| `n + 5` | Thrown TypeError |
| `n + 6` | Still unallocated |

The inner argument is evaluated before the call fails. Removing the
last argument of the outer call preserves every outcome, including the
heap. The environment table remains unchanged. The proof operates on
the constructed expression tree. The displayed JavaScript illustrates
that tree. This example has no claim about a general JavaScript parser.

[Audit of 137 public theorems](JSourceInvokeAudit.lean)
