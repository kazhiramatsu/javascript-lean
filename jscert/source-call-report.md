# Show the first denied request

The [file adapter](JSourceCallReportMain.lean) reads a single expression
of at most 4,096 bytes in the [nested call grammar](source-call-reader.md).
This is a separate JSCert example. It does not execute the input in an
engine or load a user's proof.

In the rules replay directory containing `out/JSourceCallReport.olean`,
try the following expression.

```sh
cat > calls.js <<'JS'
(function(x){"use strict";return x;})(this,
(function(x){'use strict';return x;})((function(x){'use strict';for(;x;x=false){continue;}return x;})(this)))
JS
export LEAN_PATH="$PWD/out" LEAN_NUM_THREADS=1
lean -j1 -s 65536 --run JSourceCallReportMain.lean allow calls.js
lean -j1 -s 65536 --run JSourceCallReportMain.lean beforeReset calls.js
```

The first policy permits every request and returns `globalThis`.
The second rejects a loop test when the current value of `x` is false.
The outer function discards its second argument, but the argument must
be evaluated first.

```text
Loop test after update denied at 2:70–2:71  bytes [113,114)
Request 3 in execution order, call 3 in source order
Argument path   root > argument 2 > argument 1
```

The [report](JSourceCallReportFormat.lean) underlines that specific
`x` and lists the enclosing calls. Lines, columns, argument numbers
and request ordinals in this view start at one. Byte ranges start at
zero and exclude their ends. Tabs expand to four-column stops.

| Policy | Rejects |
| --- | --- |
| `allow` | Nothing |
| `deny` | Every request |
| `beforeReset` | Loop tests with `x` set to false |
| `withoutThird` | Invocation of the third call in source order |

[The status theorems](JSourceCallReport.lean) identify permission
(exit 0), policy rejection (exit 1) and an unresolved request (exit 2).
Invalid input, file errors and unknown policies also exit with 2.
[The location proofs](JSourceCallReportLocations.lean) relate the
displayed ranges to the [diagnosis](source-call-diagnostic.md).
[The examples](JSourceCallReportExamples.lean) include two identical
operands and line breaks with carriage returns.
