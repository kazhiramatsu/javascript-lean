# Rejection on an existing String field

[Fresh definitions](source-define.md) cover the successful write allowed
by the pinned String exotic profile. `StringReject.script` covers the
attempt to replace a read-only field of a newly constructed wrapper.
It uses the same effective script, parser, assignment key and primitive
right-hand side as that profile. The statement concerns setup through
the write. It leaves subsequent assertions in non-strict code unchecked.
No additional Test262 passing file follows from these results.

## What the two operations share

* `StringReject.setup` connects the entry and allocation for
  `new String(...)` and an attempted fresh definition to
  `Objects.Set` or `Objects.strictSet`. The latter two are the operations
  used by the existing Test262 evidence. All three use the same
  receiver's code units, the same property name and value, and the
  same mode. The callback implementation is arbitrary.
* Every existing own property on this initial wrapper is either
  `length` or a data property containing one UTF-16 code unit.
  Both are non-writable and non-configurable. This explains why
  the attempted definition with all three attribute flags set and
  the ordinary write fail for the same inputs, despite their different
  tests. The former attempts to make the field configurable. The
  latter sees a non-writable data property before any receiver update.
* In non-strict mode the internal result is false with the entire heap
  unchanged. The assignment expression itself would return its
  right-hand value. The comparison stops at the internal operation.
  In strict mode the Test262 object machine reports a TypeError and
  preserves its heap. The typed machine allocates a fresh error and
  throws its reference. `StringReject.strict` and `untouched` identify
  this extra allocation and preserve the wrapper and environment.
* For an arbitrary valid typed state and allocation cursor,
  `TypeErrorBox.iff` inverts the entire native error operation. It
  forces the same new object, class `Error`, prototype location 38
  (`TypeError.prototype` in this layout), undefined message, and
  thrown reference. `TypeErrorBox.written` preserves every previous
  object address. The explicit construction also proves existence.

## Where the earlier results differ

`StringReject.length` gives the same refusal in both typed versions.
`StringReject.index` splits all canonical decimal keys in bounds for
strings of at most 4294967295 UTF-16 units, the limit shared with
the pinned StringIndex model.

| Index | Previous guarded definition | Corrected definition and modern operation |
| --- | --- | --- |
| Below 2147483648 | Refuses the write | Refuse the write |
| Exactly 2147483648 | No derivation | Refuse the write |
| Above 2147483648 | Commits a fresh field and returns true | Refuse the write |

The last row proves the previous and corrected results unequal in
both modes. These are symbolic statements over valid inputs. The proof
does not allocate a large JavaScript string. Keys outside the string
length belong to the separate [missing-field results](source-define.md).
The comparison retains the guarded rules and changes the string own
query only. It does not make a claim about a complete Coq interpreter
or arbitrary JavaScript assignment, inherited properties or setters.

## Evidence

The reference rules are in `JsPrettyRules.v` lines 2000–2008, 2070–2072
and 4617–4662. The guard in `JsCommon.v` line 659 includes the attempt
to set configurable. `StringReject.control` and `both` use synthetic
programs for the writes to `v['0']` and `v.length`.
`StringReject.wrong_success` excludes a spurious successful return.
`StringReject.outside` separately proves that a successful setup receipt
cannot exist for such a program. None of the error conclusions rely on
a failed parse or a failed check.

Run `python3 source_reject.py modules` after `source_define.py` to list
the module order. The audit checks the generated selectors and the
public theorem list against their sources.
