# JSCert port verification status

## Independent replay

[Run 53093995269](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53093995269)
checked the original port in commit `5bc095362bb818d20eb9ec8178fda5a699faf9ed`.
Exit code 0. This run used fresh checkouts of

* javascript-lean `b6190ca89fc64a0b6438decc74430b5400bb9298`
* jscert/jscert `891828c11308350836cdb8e832e4d00ed3019d9c`

The runner used Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36),
Python 3.12.3 with assertions enabled and Bash 5.2.21.
It ran `bash jscert/replay.sh "$PWD/snapshots/js" "$PWD/snapshots/coq"`.
The replay directory was
`/home/runner/work/javascript-lean/javascript-lean/jscert/run.hgZnpd`.
The workflow artifact contains `evidence/{inputs.log,replay.log,exit-code}`,
`jscert/run.hgZnpd/dependencies.log`, individual module logs, audit logs and
CSV outputs. The original distribution's logs are excluded.

| Check | Observed in the baseline |
|---|---:|
| Typed introductions | 938 / 938 |
| Operation rows | 1,024 / 1,024 |
| Checked functions | 1,019 / 1,019 |
| Totality and checked-API audits | 1,030 and 1,025 |
| Rejected terms in the two APIs | 10 and 2 |

## Source review and execution changes

The runtime repairs and additional proofs below have their own replay. The
baseline above is evidence only for its specific commit.

* `audit-rules.csv` joins all 938 source declarations to raw and typed Lean
  constructors and the corresponding introductions. Three raw discrepancies
  occur at JsPrettyRules.v lines 2170, 3525 and 5250. See the source notes
  in those rows. Lines 2751, 3520 and 4664 need additional binder or
  answer-type review. No cross-prover equivalence is claimed.
* `risks.md` and `repairs.csv` identify 21 execution repairs. The pinned
  relation remains accessible. The structural review does not certify that
  every remaining rule is reachable, deterministic or correct.
* `calls.csv` has 6,525 original occurrences, including 501 involving an
  operation with an extra domain condition. `execution-calls.csv` covers
  6,519 occurrences and 498 such uses in the repaired relation. Five uses
  share the proof `Total.strict_accessor_site`. `parse_3` is elaborated
  through the configured parser instead of a direct function call.
* `JComposition.lean` covers all five judgments. `Open.plug` substitutes
  derivations with an exact interface. `closed_machine_iff` relates a
  finite sequence of proof obligations to an execution derivation.
  `JSequence.lean` composes blocks, program statements and finalizers.

The next obligations are call-site safety beyond the strict thrower,
initial heap consistency, preservation, the runtime transition system,
semantic correspondence and profile coverage. For current open IDs, filter
the call ledgers by status and the rule review by assessment. A green build
records the specific statements checked by Lean.
