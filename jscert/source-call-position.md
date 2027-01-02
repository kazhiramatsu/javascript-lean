# Identify the source of a request

[Call positions](JSourceCallPositionEvent.lean) distinguish occurrences
of a call even if the arguments have identical text. The root call has
ID 1. Assign IDs to nested calls in source order. Use `callAt source id`
for the opening parenthesis, the `function` keyword, the argument list
and the closing parenthesis. `Site.stop` is the exclusive end.

The [token proof](JSourceCallPositionProbe.lean) relates a rejection to
the same tokens the [reader](source-call-reader.md) accepted. The
[position check](JSourceCallPositionLex.lean) also validates each
spelling, the intervening whitespace and the order of the bytes. The
byte-range results require this additional check to succeed.

For a loop, [loopAt](JSourceCallPositionUpdate.lean) selects both a
call and a zero-based command index in its body. A test before the
update and a test after the update can have the same physical
location. The [trace](JSourceCallPositionTrace.lean) retains this
distinction and projects to the [original refusal](source-call-order.md).

The [examples](JSourceCallPositionExamples.lean) put two identical
calls at UTF-8 byte ranges `[38, 77)` and `[78, 117)`. A separate example
places two loops in a single body. Their `for` keywords begin at bytes
33 and 51. Reusing a byte or skipping a word fails the position check.
