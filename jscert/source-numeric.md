# String-to-number repair

`JNumbers.fromText` converts an existing JavaScript string. A JavaScript
source-code numeric token follows a different grammar. The caller
`toNum (.text s)` now checks the string before passing it to the old
reader. The unchecked function is preserved as `fromTextUnchecked` for
comparison. Its body is unchanged from the file with SHA-256
`8c91a4fb11900329074a1c51fbde940d6b8077ab9a431f10c0534ffecaa51067`.

| Input string | Previous port | Repaired port | Pinned NumericText |
| --- | --- | --- | --- |
| `1_2` | 12 | NaN | NaN |
| `10e+-1` | 1 | NaN | NaN |
| `10e-1` | 1 | 1 | 1 |
| `10e+1` | 100 | 100 | 100 |

Lean's `String.toNat?` allows underscores between digits. Removing an
exponent's leading plus before `String.toInt?` can expose a second,
negative sign. The repair excludes U+005F and adjacent U+002B U+002D
anywhere in a string. Neither sequence belongs to the ES5 or modern
StringNumericLiteral grammar. The old value can change exactly when the
input contains one of those sequences **and** the old result was not
NaN. `NumberInput.exact_change` proves this for every list of code units.
`NumberInput.digits` proves all decimal index spellings survive the guard.

The existing `Test262NumericInvalid` proof connects every underscore input
within its own length bound of 1,024 units to the same NaN result.
`NumberInput.sign_pair` covers arbitrary prefixes and suffixes in the port.
The counterexamples and positive controls also check the modern reader.
Neither example is a claim about the external `JsNumber.from_string`
parameter. In particular this repair is local to the Lean implementation.

The tests retain three distinct differences. The port accepts no binary
or octal string prefix, so `0b10` and `0o10` produce NaN while the current
reader returns 2 and 8. The port trims U+180E and yields positive zero
for that single unit. The current reader rejects it as NaN. The whitespace
set of the port is recorded as an observation, without inferring the
Unicode version chosen by a historical implementation.

Build `JSourceNumericGuard` after `JNumbers` and `Test262NumericInvalid`,
then `JSourceNumericDiff` after `JSourceReplayKey`. Run
`python3 source_numeric.py --write` to regenerate `JSourceNumericAudit`
and `python3 source_numeric.py modules` for the full order.
The audit covers all 14 public theorems. These are synthetic controls
and universal statements. They do not add any Test262 files.
