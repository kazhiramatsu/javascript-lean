# String property reads with the real prototype chain

`JsProof.JSCert.Source.StringGet.pass_iff` is a bidirectional statement for
every effective source, mode, helper bit, list of power operands, input
configuration and execution context. It compares the repaired judgment with
the pinned Lean `JsProof.Test262.StringExotic.Pass`. Both sides bind the same
script bytes, header, cut positions, token stream, parsed setup and assertions.
There is no extra source eligibility test. The theorem concerns this one
source profile. It makes no general claim about parsing JavaScript, evaluating
arbitrary programs, or equivalence to the Coq interpreter.

## What is executed

* `invoked` constructs the two preallocated builtin calls for an explicit
  argument. The constructor uses its actual String conversion and checked
  allocation. A plain call returns the primitive. The subsequent access
  uses `ToObject`. Both routes retain the actual JSCert prototype, class,
  primitive slot, own method, non-writable length, and initial allocation.
* `Frame` fixes the wrapper and the state used by every assertion.
  Permission for the optional ordinary assignment comes from the pinned
  `Setup.Stored`, including successful Set for every call implementation.
  `ready_iff` recovers the initial absence checks in reverse by proving
  that all existing keys are read-only. The repaired side runs the
  own-property lookup before the store and characterizes every possible
  post-state of `object_set_property`. It does not model arbitrary source
  assignments or the entire JSCert Put relation.
* `history_iff` inverts the prior execution of `spec_object_get` into
  its required own lookup and two actual continuations. `Call` replaces
  the own lookup by [StringOwn](source-own.md) and reuses both
  continuations. On a miss they traverse the string and object prototypes
  to null. The IDs are 70 and 61 in JSCert, 4 and 0 in the pinned fixture.
  `Heap.chain` and `search` prove absence independently on both heaps
  for the names allowed by the reader.
* `run` is an executable typed lookup. `run_iff` identifies its exact
  derivations on this domain. `all_results` covers every receiver, call
  implementation and possible outcome. `Receipt` records each assertion's
  key and value, the descriptor, and the complete normal outcomes with
  unchanged state. `at_index` selects these receipts from a single frame.
  For descriptor checks the pinned writable, enumerable and deletion probes
  remain in the equivalent `Probed` relation.
* The two heaps share the requested descriptor and returned value. They
  need not have identical object IDs or physical property tables. This
  result does not cover monkey-patched prototypes or accessor properties.

[Inherited reads](source-inherited.md) also cover keys outside this profile.
They compare method identities and characterize discrepancies in the
smaller Test262 realm.

## Reproduction and boundaries

Use `ByteIndex.checkCut helpers powers a b` to run a snippet with the
existing split lexer. For a fixed cut, `cut_iff` characterizes acceptance by
the exact parse, power operands and `StringGet.Verified`. `from_cut`
constructs both mode judgments. `program_iff` also works for an existing
lexer and parser proof. The case adapter retains the original
`Case0.proved`, `domain`, and `replay`. It adds separately audited
`repaired` and `equivalent` for both modes plus `compared` for each parsed
program. The 15 existing String scripts have 20 assertions per mode.
These are additional proofs on the same inputs, not additional suite rows.

For manually built ASTs, the optional assignment key must consist of UTF-16
code units. `verified` makes that condition explicit. `valid_source` proves
it automatically from the pinned lexer and parser. `JSourceReadAtom` exposes
the decimal BigInt branch by definitional equality. `JSourceReadHex` gives
the hex tail a local recursive description and checks equality to the
actual numeric extension inside the proof. A change to either definition
can invalidate that reduction. Neither private name lookup nor another
reader is used to authorize source input.

The profile retains its front-end and harness conditions, including the
conditional interpretation of `Math.pow` at the recorded operand pairs.
It limits underlying strings to 4294967295 UTF-16 units. The agreement
with unbounded decimal indexing on that domain and the first difference
outside it are described by `StringOwn.Ideal`. An arbitrary key is not
necessarily an array index.

## Preserved difference

`unchanged_iff` compares **all** results of the previous guarded execution
and the repaired Get. Ordinary own hits always agree. On a table miss the
exceptions are exactly the following cases.

| Decimal key | Prior execution | Repaired lookup |
| --- | --- | --- |
| 2147483648 | No derivation | Existing code unit, otherwise undefined |
| i greater than 2147483648 and below the string length | Undefined | The code unit at i |

The large-index proof `lost` is symbolic. It does not allocate a large
example. `edge_parse`, `edge_replay`, and `edge_result` bind an actual
short script, `var v=new String('ab'); assert.sameValue(v['2147483648'],undefined);`,
and exhibit the first difference. `shadow_returns` verifies a fresh ordinary
write at the same spelling. On its resulting table the two Get operations
agree. This does not imply the earlier code could perform that setup.
Further controls check the primitive path, surrogate keys, descriptors,
wrong answers and malformed input.

`python3 source_read.py modules` lists the build order. `source_read.py`
checks the inventory and exact audit file, including every public theorem.
