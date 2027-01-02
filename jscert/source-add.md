# Fresh writes on a String wrapper

The pinned StringExotic setup includes an optional assignment to a
fresh, permitted name. A successful definition alone does not explain
how the object Put method reaches the definition. These proofs extend
[the read-only branch](source-put.md) and [the definition
comparison](source-define.md) to that method.

[The common preconditions](JSourceAddCan.lean) now record the actual
receiver, prototype link and chain of misses. The own lookup remains
a separate premise. The same [permission](JSourceAddQuery.lean),
[dispatch](JSourceAddStages.lean) and [completion](JSourceAddRun.lean)
proofs also handle the ordinary receiver of a [mutating getter](source-push-getter.md).

## Which operation runs

* The dispatch rules are at `JsPrettyRules.v` lines 1670–1683. The
  default CanPut and Put algorithms are at lines 1779–1879. On a miss,
  CanPut checks the prototypes and then uses extensibility on the
  receiver. Put repeats the own query and looks up the property through
  the prototype chain. A miss there rules out calling a setter.
  The selected descriptor has all three data flags set to true.
  The last stage consumes the definition result and returns an empty
  completion on its updated state.
* `StringAdd.raw_iff` recovers that path from every typed execution of
  the method under the original miss hypothesis. `StringAdd.resume`
  reconstructs the execution from the path. The same typed input and
  receiver are used at each stage. On the profile's heap the actual
  string and object prototypes at locations 70 and 61 both lack the
  name. `StringExotic.available` restricts which names are admitted.
* `StringAdd.Run` uses the repaired own query in CanPut, the second
  direct own lookup, property lookup and definition. The rest of the
  path uses the original terms and continuations. `run_iff` requires
  an own miss in the modern profile and gives exactly the final
  state. `reject_inside` excludes using the fresh path for an in-range
  index. For the refusal itself see `StringPut.compare`.

## Two distinct disagreements

On a miss in the modern profile, `StringAdd.agreement` shows that
the earlier typed execution reaches the same result exactly when
the key is different from `"2147483648"`. For this spelling the
signed conversion in the earlier path blocks the derivation.
`edge_source` and `edge_write` use a two-unit wrapper and establish
the repaired write followed by the read in both modes.
`ordinary_write` verifies the same steps for `"3"` with both methods.

For an index strictly above 2147483648 and below the length, the
modern result is read-only. `StringAdd.above` proves that the earlier
typed execution instead completes a write, changes the state and
subsequently reads the shadowing data property. The corrected route
agrees with modern Set or strictSet. The theorem quantifies over the
string and the new value. A different value makes the wrong read
observable. The text is valid UTF-16 code units with length at most
4294967295, the limit of the pinned profile. This is a comparison
inside Lean. It does not extend the historical Coq semantics or
cover arbitrary inherited properties, setters or proxy behavior.

## Source and audit

`StringAdd.both` relates modern Set to the same complete post-state
in both modes. `StringAdd.pass_iff` compares at the original effective
script, helper flag, power operands and mode. `StringAdd.compare`
also retains the exact parser proposal, every write obligation and
each indexed assertion on that post-state. No write obligation is
asserted for a setup without an assignment. The source adapter keeps
all previous proofs for the 15 StringExotic files and adds
`put_equivalent`, `put` and `put_compared` to each receipt.
No additional source or assertion is counted.

Build the modules from `python3 source_add.py modules` after
`source_put.py` and `source_define.py`. The audit regenerates the
three missing inversion views, checks the public theorem inventory
and compares it to the printed dependencies.
