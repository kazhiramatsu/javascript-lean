# Diagnose a rejected request in a JavaScript expression

[CallDiagnostic.diagnose](JSourceCallDiagnostic.lean) accepts source
text and a policy on requests and worlds. It uses the Script receiver
and initial world of the [call expression model](source-call-reader.md).

| Result | What the proof establishes |
| --- | --- |
| `unsupported` | The reader or the [position check](source-call-position.md) rejected the source. |
| `approved value` | Under the policy the expression runs to that value and preserves the initial world. |
| `denied issue` | The initial run reached a request rejected by the policy, and the earlier requests were permitted. |

The [execution proof](JSourceCallDiagnosticExecution.lean) also describes
the ordinary JSCert evaluation under the entry assumptions. The policy
can reject an expression that would evaluate normally in JavaScript.

`Issue.requestIndex` counts earlier requests, starting at zero. Call IDs
start at one in source order. The English label distinguishes a call,
a loop test before its update, and a test after the update. The primary
range and the argument ranges use zero-based UTF-8 bytes with exclusive
ends. A [parent](JSourceCallDiagnosticChain.lean) identifies an enclosing
call whose argument is being evaluated. The enclosing function body may
still be waiting to start.

[The checked examples](JSourceCallDiagnosticExamples.lean) distinguish
two identical operands and find a failure inside a discarded argument.
In the latter case, argument path `[1, 0]` identifies the first argument
of the second operand. The label is `Loop test after update denied`.
