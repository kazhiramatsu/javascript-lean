# Getting the value after a string property lookup

`DataGet.Read` packages actual `spec_object_get_own_prop`,
`spec_object_get_prop` and `spec_object_get` judgments. The typed
reference and the guarded execution share the same request, property
reply and expression result. The final result is a normal completion
with the observed value and the original input state. Methods are
selected by the receiver's concrete slots.

For a present data property the proof uses the default Get and
GetProperty branches, together with the port's actual attribute
coercions and value projection. Writability, enumerability and
configurability are preserved in the property reply. The receiver may
have a prototype. The nearest property terminates lookup. For an absent
property `DataGet.absent` requires the actual null-prototype guard.
These branches correspond to the pinned `JsPrettyRules.v` at lines
1663–1666, 1754–1765 and 5201–5224.

## Two source-bound uses

* `DataGet.replay` preserves the [StringExotic companion](source-replay.md)
  in both directions. The added sequence gives a full Get witness for
  every observation, including a post-write value and an undefined
  result on the null-prototype projection. A descriptor check admits a
  Get witness too. This extra witness does not count as another source
  operation or assertion.
* `DataGet.position` and `DataGet.copy` use the
  [typed-array receipts](source-copy.md). At the final state of the
  historical ToObject conversion, the string wrapper has its actual
  prototype. Every length and code-unit property read by a successful
  parsed transfer is present. No lack of inherited property is assumed.

The construction covers data reads and the null-prototype miss. It
does not invoke accessors or model arbitrary coercion of property keys.
A raw log edit in `fresh_write` has no independent permission check.
The source-bound sequence retains the existing setup, assertion and
permission evidence. `result_only` concerns the output builder used
here. It does not assert that all derivations of the port are
deterministic. There is no cross-language equivalence claim.

Build after `JSourceFields`, `JSourceReplayTests` and
`JSourceCopyTests`. `python3 source_get.py modules` gives the order.
`python3 source_get.py --check` and `source_get.check(audit)` check
the 30 public theorem reports. The controls include a failed attempt
to read a present unit as undefined, two reads of a surrogate pair,
both typed-array destination families and a read after assignment.
