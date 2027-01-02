# Check requests made by a tree of immediate calls

[CallVisit.check](JSourceCallVisitCheck.lean) takes a rule on requests
and worlds, an initial allocation cursor, an input value, a Flow world
and a [tree of functions](source-tree.md). There are three outcomes.

| Decision | Meaning |
| --- | --- |
| `unsupported` | At least one source or argument tree failed the reader. |
| `approved y` | The guarded program has a run returning `y` and preserving the initial Flow world. |
| `refused probe` | The expression has an ordinary evaluation. A reachable request fails the rule, preventing a guarded run. |

[The request theorem](JSourceCallVisitProof.lean) connects a Flow call
to the corresponding activation in the JSCert heap. It preserves the
actual argument list, including extras. A call and its loop tests have
different request forms. The [list theorem](JSourceCallVisitList.lean)
characterizes membership in the finite list by the `Visits` judgment.
The [scan](JSourceCallVisitScan.lean) reports the first refusal in
that list. These membership results alone do not determine the number
or chronological order of VM steps.

[Two examples](JSourceCallVisitExamples.lean) show why the world and
request matter. A function ignores its second argument but the caller
still evaluates it. Forbidding that evaluation rejects a call that
returns the same value as a shorter approved one. In a second example
the first loop test is permitted. Updating the parameter to `false`
causes the next test to be refused.

The rule is an extra condition supplied by a client. A refusal is
distinct from a JavaScript throw. [Audit of 70 public theorems](JSourceCallVisitAudit.lean)
