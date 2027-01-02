# Verify a JavaScript expression with nested calls

[CallReader](JSourceCallReader.lean) reads the expression below as one
string. The [example source](JSourceCallReaderExamples.lean) binds the
string to a tree of immediate calls. The [execution theorem](JSourceCallReaderRun.lean)
checks all derivations of the translated JSCert expression from the
initial state.

```js
(function(x){ 'use strict'; return x; })(
  (function(x){ 'use strict'; x = true; return x; })(),
  (function(x){ "use strict"; for(;x;x=false){ continue; } return x; })(this)
)
```

The first argument returns `true`. The second argument evaluates the
caller's `this` and returns `false`. The outer identity function receives
both values and returns `true`. The last arguments object has length
two and contains those exact values. The next free address is 16.
A [shorter expression](JSourceCallReaderVerdict.lean) has the same
observable behavior but leaves 6 as the next free address.

## Accepted syntax

The input is an expression of at most 4,096 UTF-8 bytes in a restricted
ASCII alphabet. A leaf is `this`. A call has the exact function form
shown above and zero or more comma-separated expressions. Its body
starts with a single- or double-quoted `use strict` directive, followed
by zero or more supported statements and a final `return x;`. The
statements assign `true` or `false` to `x`, or use the displayed
`for` loop with an empty body or a single `continue;`.

The reader checks the complete token stream, keyword boundaries and
line terminators. Comments, escapes, trailing commas and an extra
statement after the expression are [rejected](JSourceCallReaderReject.lean).
All argument expressions must parse, including any whose results are
unused. The function source slots hold canonical export wrappers.
The original layout and quote spelling cannot be recovered from them.

## Using the theorems

* [Reading and compilation](JSourceCallReaderExact.lean) relate source
  tokens to the compiled expression.
* [Execution](JSourceCallReaderExecution.lean) connects the string to
  the expression judgment. [Flow](JSourceCallReaderFlow.lean) gives a
  second account of the result.
* [Comparison](JSourceCallReaderCompare.lean) checks equality of the
  results and the earlier state visible to the caller. A distinguishing
  input has an execution on each side. The [context lemma](JSourceCallReaderContext.lean)
  supports replacement inside a larger accepted call tree.

These are Lean entry points. They do not extend the input language of
the ordinary npm CLI. [Audit of 109 public theorems](JSourceCallReaderAudit.lean)
