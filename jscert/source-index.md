# Decimal keys and actual StringExotic reads

`python3 -B source_index.py modules` prints build order after the numeric
repair and the string replay modules. `--write` regenerates
`JSourceIndexAudit.lean` and `--check` compares its full public inventory.
The modules use the pinned Test262 Lean models, without an engine or a
test run. No Test262 case count changes.

## Conversion

`NumberInput.read` evaluates the port's string reader on the actual UTF-16
decimal spelling of every integer from 0 to 2^53 inclusive. The proof
uses the library's digit run, splitting, lowercasing and underscore-aware
parser. `NumberInput.agrees` obtains the same result from the independent
Test262 NumericText semantics, including the maximal scan and decimal
rounding. `NumberInput.print` evaluates the port's actual candidate search
and decimal layout on every natural number below 10^10. It does not assume
a host printer or an exact decimal result. This range includes every
absolute signed 32-bit value. Negative zero as a numeric key becomes
`"0"`, while `"-0"` as a quoted key remains outside the index set.

`NumberInput.unchanged` is a biconditional for an arbitrary list of
code units. The original key equals the absolute signed round trip
exactly when it is the canonical decimal spelling of an integer in
[0, 2147483648]. Even on text that might not admit exact numeric
conversion the absolute signed result cannot exceed 2147483648.
`NumberInput.any_hazard` isolates `"2147483648"` as the sole matching
spelling with a negative signed result. `NumberInput.arithmetic`
characterizes the stronger nonnegative correspondence by i < 2147483648.

## Scope of the observation

`IndexReport.answer` uses an outer option for the excluded conversion
and an inner option for the missing descriptor. `IndexReport.excluded`
identifies the outer failure exactly. For every other valid UTF-16 key
and valid string, `IndexReport.lookup` constructs both Lean derivations
of the complete own-property request on a freshly allocated box with
an empty ordinary table. It proves existence of these derivations.
It does not infer uniqueness or impossibility of all alternatives from
an unsuccessful check.

`IndexReport.agreement` compares this result with the exotic index branch
of `StringIndex.property` for every string of at most 4294967295 code
units. Ordinary own fields such as `length` and a separately assigned
ordinary field must be handled by their own lookup. The proof never
treats an absent exotic descriptor as an absent arbitrary field.

For unwritten array-index keys, `IndexReport.common` and
`IndexReport.long` use the actual Test262 StringExotic heap, prototypes,
property descriptor and `Get`. If 2147483648 < i < 4294967295, the two
Lean JSCert calculi can both return a missing own field. The Test262
lookup returns undefined exactly when the string is too short. For
i below the length it returns the immutable character. `IndexReport.first`
exhibits a string of minimum length i+1 for every such key and every
valid code unit. The first and last examples use lengths 2147483650
and 4294967295. Their proofs specialize a theorem and never allocate
those large lists. These are mathematical model witnesses. They do not
claim an engine permits allocation of such a string.

This is a comparison within Lean. The byte restriction and external
Coq assumptions in [source-string.md](source-string.md) still apply.
No general Coq equivalence or agreement between ES5 and current String
exotic semantics is inferred.
