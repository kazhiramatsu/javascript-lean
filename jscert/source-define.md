# Fresh String properties and the first write

`JsProof.JSCert.Source.StringDefine.pass_iff` compares the independent
typed setup and the preserved [String reads](source-read.md) with
`JsProof.Test262.StringExotic.Pass` on every effective source. Both
directions use the same mode, helper flag and list of host power requests.
The typed frame requires neither the modern `Setup.Stored` nor the modern
heap. The parser, assertion language, profile name restrictions,
subscript conversions and host assumptions remain shared.

## Complete property descriptors

[FullDefine.ordinary](JSourceDefineOrdinary.lean) proves the result of
defining a missing own key on an extensible ordinary receiver. The input
can be any complete data or accessor descriptor. [The conversion
lemma](JSourceDefineCommit.lean) checks the branch taken by the original
rules and recovers all the attributes, including absent getters and
setters. The `FreshDefine` theorems specialize this result to writable,
enumerable and configurable data properties.

[Frame.descriptor](JPreservationPropertyFrame.lean) uses the liveness
of the descriptor's references to preserve the state invariant. Every
other own key, the environment heap, allocation counter, object slots
and unrelated objects retain their previous observations.

## The computation

1. `StringDefine.Frame` invokes the preallocated String builtin and
   establishes the wrapper at its actual address. When the source has no
   assignment the heap stays put. Assignment requires a constructed
   receiver, a valid UTF-16 key and the same fresh-name restriction as
   the profile.
2. `StringDefine.Fresh` runs the repaired own query and the original
   property continuation on a missing descriptor. That continuation
   traverses the two prototypes. The subsequent definition requests
   a data field with writable, enumerable and configurable all true.
3. `FreshDefine.dispatch` projects the full `Execution.Derives`
   definition call into the method dispatch, own query and continuation.
   The selector inverts all four alternatives for stage 3. The proofs
   use the actual extensibility test and characterize every possible
   result, including the whole post-state. `FreshDefine.ordinary`
   applies to any ordinary extensible receiver satisfying the indicated
   layout and vacancy hypotheses.
4. `StringDefine.Run` replaces just the own query. On a missing key,
   `run_iff` forces the unique true return with the object written at its
   original address. `fresh_iff` and `unique` identify the complete state
   and location, also across both strictness choices.
5. `StringDefine.both` equates successful Set for a single arbitrary
   callback implementation with the two typed frames and the expected
   modern heap. `set_all` recovers all callbacks, all outcomes, the
   descriptor and the strict assignment result. `compare` binds these
   facts to the actual setup and indexed read receipts of any accepted
   source.

## Differences left visible

For a string with no prior ordinary entry at decimal index 2147483648,
the old guarded definition has no derivation. `StringDefine.edge_write`
starts with the short string `'ab'`, assigns `'x'` at that index,
proves every corrected definition result and verifies the subsequent
read. The old and new reads agree after the write. For a key absent
even after string indexing, `unchanged` shows that precisely this
spelling can prevent the old definition from succeeding.

`StringDefine.above` instead assumes 2147483648 < i < string length
within the pinned limit of 4294967295 UTF-16 units. The old guarded
definition overwrites a code unit with a fresh ordinary data field.
The repaired fresh-field check rejects that path. The modern Set
returns false without updating the heap for any read-only key and
strict assignment yields TypeError. These are symbolic results.
They do not require allocating a multi-gigabyte string.

The source profile validates successful initialization. A rejected
setup alone is no proof of an exception. The separate read-only
observations come from the modern Set and strictSet rules. This module
does not implement general Put, accessor calls, or a Coq interpreter
equivalence. `source_define.py modules` prints the build order after
`source_read.py`. The selector and theorem inventory are checked by
`source_define.py`.
