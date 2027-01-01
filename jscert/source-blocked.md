# Complete inversion of a String own-property request

`JSourceBlockedIff.lean` characterizes the outer
`F.spec_object_get_own_prop_2` request in the repaired execution calculus.
The input is the allocated string box from `ByteIndex.allocated`, with
StringData and the string method installed and an empty ordinary table.
All valid UTF-16 strings and keys, configurations and execution contexts
are allowed. Allocation and object slots are proved, not postulated.

* `Forced.iff` characterizes every typed output of this request.
  `Forced.deterministic` also applies to any record satisfying the three
  observed slot and table facts, given clean state and location.
* `Forced.blocked` proves that absence of every possible output occurs
  exactly for `"2147483648"`. The negative signed index at the last
  rule is forced by both conversions. An execution cannot choose a
  different intermediate number, substitute a fresh state, use a
  different method or propagate a spurious abrupt completion.
* `Forced.exact` is a separate biconditional for the descriptor
  actually returned, including a successful missing result.
  `Forced.modern` specializes it to the pinned Test262 exotic
  descriptor for strings of length at most 4294967295. See
  [source-index.md](source-index.md) for the exact agreement range.
* `Forced.separation` uses the existing concrete `"ab"` state and the
  same outer command on which the reference Lean relation returns the
  first character. On that input the Coq byte projection gives a present
  empty string and Test262 StringExotic reaches undefined through an
  absent field. The repaired execution relation admits **no** result.
  This is a deliberate restriction of the historical relation, not a
  modern JavaScript TypeError or a proof of divergence.
* `Forced.missed` proves a different issue, inherited from ES5's
  signed conversion. At any present unwritten array index strictly
  above 2147483648, the current execution relation derives a missing
  field and cannot derive the actual Test262 character. For a short
  string `Forced.end_of_string` gives a matching miss.

The historical Coq rules are in `JsPrettyRules.v`, in particular the
string rules ending at lines 5104–5111. Their range and assumptions are
documented in [source-string.md](source-string.md). These new proofs
invert Lean's execution relation, without a Coq equivalence claim or an
assumption that every manufactured box is reachable from a parsed JS
program. They address the index branch, not the ordinary `length`
field or an explicitly written field.

## Checking

Run `python3 -B source_blocked.py modules` after the source index,
global layout and typed representation modules. `--check` verifies the
two generated projections and public theorem inventory. `--write`
regenerates them from the actual execution rules. The generator reuses
`preservation_global.artifacts(heads)`. Family 34 also contains the
generic abrupt case. The generated proof requires a proof that this
case cannot apply. The obligations are discharged by the caller using
the actual payload or normal completed result. Each projection is a Lean
theorem, with candidate completeness obtained from `Routing`.
