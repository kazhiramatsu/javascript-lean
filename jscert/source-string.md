# Signed indices on string boxes

JSCert's original [string object rules](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L5067-L5111)
look up the ordinary property first. If that lookup fails, they
convert the key to a signed 32-bit integer and compare the decimal
spelling of its magnitude to the original key. On a match they
convert the key again. The final bound tests only whether the signed
index is less than the string length.

## An allocated example

[JSourceString.v](JSourceString.v) allocates a string box for `"ab"`
with a null prototype and no ordinary properties, starting from
`state_initial`. It proves the binding, the missing ordinary property
and the last two stages of the lookup. The theorem `SourceString.lookup`
uses two explicit premises about [external number operations](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L33-L75).

* `parse_signed` requires that converting the string `"2147483648"` to
  a number and then to Int32 gives −2147483648.
* `format_magnitude` requires that formatting the number obtained from
  the integer 2147483648 gives that same key.

The two premises are inputs to the Coq theorem. Their concrete Lean
counterparts are [proved](JSourceStringBoundary.lean) using the port's
own operations. The spelling check succeeds for this negative index.
[Restore.onlyWrappedKey](JRestoreStringBoundary.lean) and its arithmetic
dependencies isolate this exceptional natural key for the model's
signed conversion.

| Observation at that index | Result | Reason |
| --- | --- | --- |
| Original Coq rules, given the two premises | Own data property containing `""` | [Shared.string_sub](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/Shared.v#L61-L62) starts at the magnitude, outside the string. |
| Original typed Lean rules | Own data property containing `"a"` | The port clamps the negative starting offset to zero before slicing. |
| [StringIndex.property](../lean/ObjectStringExotic.lean) | Absent | The canonical decimal key is outside the string. |
| Guarded Lean execution at the final stage | No derivation, for every possible result | The signed index is negative. |

The first two observations exhibit derivations. A missing data
property and an unavailable judgment are different outcomes.
[ByteIndex.counterexample](JSourceStringBoundary.lean) includes a
complete typed lookup in the allocated Lean heap. Its impossibility
claim is local to `spec_string_get_own_prop_6`. It makes no claim
that an entire source program reaches this heap, or that a blocked
judgment throws a JavaScript exception.

## General boundary

For typed inputs representing a string, an integer and its actual
length, and a state whose raw term is fault-free,
[ByteIndex.execution_iff](JSourceStringRun.lean) characterizes every
possible output of the final guarded judgment. The index must be in
`[0, 2^31)`, and the output must preserve the state and contain the
computed descriptor. [The inversion](JSourceStringSelect.lean) uses
the complete rule dispatch table. It excludes other rules before
applying the bound. [ByteIndex.valid](JSourceStringBoundary.lean)
constructs both legacy and guarded derivations on that range. The
source projection and the existing indexed-property model agree on
the answer. The source alphabet consists of bytes widened individually
to UTF-16 code units. There is no UTF-8 decoding in this projection.

## Two invalid assumptions in the pinned TLC

In [LibInt.v](https://github.com/charguer/tlc/blob/1c0728037476db697b3b6a9480af4223b0f52077/src/LibInt.v#L446-L448)
`abs` abbreviates `Zabs_nat`. Two later declarations fail on negative
integers.

| Axiom | Substitution | True premise | False conclusion |
| --- | --- | --- | --- |
| [abs_le](https://github.com/charguer/tlc/blob/1c0728037476db697b3b6a9480af4223b0f52077/src/LibInt.v#L514-L515) | `a = −1, b = 0` | −1 ≤ 0 | 1 ≤ 0 |
| [nat_int_eq](https://github.com/charguer/tlc/blob/1c0728037476db697b3b6a9480af4223b0f52077/src/LibInt.v#L524-L525) | `n = −1, m = 1` | 1 = abs(−1) | 1 = −1 |

`no_abs_le` and `no_nat_int_eq` in the [Coq](JSourceString.v) and
[Lean](JSourceString.lean) modules refute the statements independently.
The Lean refutations need no axioms. Two corrected conditions are
proved there. For a natural bound `b`, the magnitude of `a` is at most
`b` exactly when `−b ≤ a ≤ b`. Given `m = abs(n)`, the coercion of
`m` back to an integer equals `n` exactly when `0 ≤ n`.

These counterexamples concern the historical revision identified
above. Checking terms against an environment containing false axioms
cannot establish the consistency of that environment. A proof using
one of the two declarations requires separate scrutiny. The pinned
[LibList.take_last_int](https://github.com/charguer/tlc/blob/1c0728037476db697b3b6a9480af4223b0f52077/src/LibList.v#L688-L704)
mentions `abs_le` for the nonnegative expression `n − 1` under `n > 0`.
It is itself admitted, so the text of that tactic step is insufficient
evidence for any subsequent result.

`python3 source_string.py --check` verifies the public Lean theorem
inventory and the names of the Coq assumption reports. The kernels
check the two sets of proof terms separately. The name check alone
does not validate any proof or any external implementation.
