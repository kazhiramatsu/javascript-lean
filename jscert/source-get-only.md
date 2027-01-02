# Which results can the execution actually return?

The [forward read](source-get.md) constructs an outcome. `UniqueGet.Exact`
keeps that witness and adds a converse for **every** typed result of the
same `spec_object_get` request in the repaired execution. A derivation exists
exactly when the result is a normal completion carrying the observed
value and the same input state. This rules out an exceptional result, a
different value or a changed heap.

## Why no competing rule can win

The generated views cover all matching conclusion heads, including the
arguments-object and function methods. Inversion uses the actual slot on the
fetched record to select the default method. `UniqueGet.prior` recovers the
mandatory own-property subderivation on exactly the same pointer and key.
`UniqueGet.forced` reads the ordinary table before dispatching an absent
entry to the signed index calculation. On the continuation,
`UniqueGet.no_accessor` uses the clean reply and the sort of the
attributes to rule out interpreting a data descriptor as an accessor.

For a valid UTF-16 key, the modeled string layout, no own accessor at that
key and a null prototype, `UniqueGet.criterion` characterizes even requests
without a witness. `UniqueGet.exists_iff` shows that a derivation exists
unless both conditions hold.

* The ordinary property table has no entry at the key.
* The key is the decimal spelling of 2147483648.

That exception survives the presence of a prototype. Lookup stops before
the prototype step. `UniqueGet.edit_cycle` proves that a low-level table
write at that key enables precisely its own value, and removing the entry
blocks the read again. The proof includes the exact post-states of both
JSCert update relations. It does not grant a source program permission
to perform those updates.

## Source and model boundaries

* `UniqueGet.replay` retains the [existing parser and each observation](source-replay.md),
  including writes and absent properties on the null-ended projection.
* `UniqueGet.position` and `UniqueGet.copy` cover the length and each
  UTF-16 unit on the [typed-array transfer receipts](source-copy.md).
  The real wrapper has a non-null prototype. All requested entries are
  present. The negative control tries to read the high surrogate at the
  position of the low surrogate.
* The reference retains an existence witness. The converse applies to
  `Typed.Execution.Derives` only. These theorems compare the Lean relations,
  without asserting full Coq equivalence or accounting for new Test262
  passes. The [separate corrected lookup](source-own.md) and the pinned
  string-index limit of 4294967295 remain unchanged.

[Inherited reads](source-inherited.md) extend the final inversion with a
resolved descriptor that can come from a nonempty prototype chain.
`UniqueGet.tail_receiver` and `UniqueGet.tail_property` retain the selected
child judgment. [Accessor reads](source-getter.md) reuse both inversions
before dispatching a getter.

After the forward read, `python3 source_get_only.py modules` lists the
module order. `python3 source_get_only.py --check` verifies generated
selector sources and the theorem inventory. The final module prints the
dependencies of all 60 declarations for comparison with the kernel log.
