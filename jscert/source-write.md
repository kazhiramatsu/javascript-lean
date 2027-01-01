# String assignment and subsequent reads

`StringWrite.Run` relates a write to the Boolean actually returned
by CanPut and the complete typed result. It combines the two paths
proved in [source-add.md](source-add.md) and [source-put.md](source-put.md).
Its domain is one newly allocated String wrapper in the pinned model,
a UTF-16 name accepted by `StringExotic.available`, and a primitive
right-hand value. The wrappers have at most 4294967295 code units.
Prototype changes, accessors, proxies and updates of an already
writable ordinary field are outside this domain.

## Results on the same input

`run_iff` and `total` give existence and uniqueness for every input,
execution context and mode. The true branch needs a missing field.
The false branch needs an existing, read-only own field.
`set_iff` and `strict_iff` compare the typed result with the Test262
operations for any callbacks. `set` also accounts for every possible
modern outcome and its complete heap. For a strict refusal the typed
machine allocates a TypeError and throws its reference. The modern
operation reports TypeError on the original heap. `strict_failure`
rules out continuing normally. After any normal completion, `next`
gives both complete Get judgments with the same value for any
permitted subsequent key, including keys different from the written one.

## Exactly when the previous version agrees

`Original` uses `Execution.Derives` with the previous String own rule,
whose signed conversion has the two documented exceptions.
`original_iff` characterizes the entire result set. `same_key`
shows that equality of this set with the corrected result set holds
exactly when both Get relations agree before the write.
`put_iff` and `get_iff` give a Boolean test. An ordinary own entry
takes priority. Otherwise the two exceptions are the exact spelling
`"2147483648"`, and a canonical index strictly above 2147483648 but
below the text length. The first blocks the earlier query even on
short input. The second can cause a spurious new field.

For an accepted program, `StringWrite.start` returns no bit when the
setup has no assignment. Otherwise `start_iff` identifies exactly
whether the earlier Put reaches the unique corrected post-state.
`reads` compares the actual assertion keys on that state, with
`read_at` proving each bit equivalent to a complete descriptor and
Get comparison at the specified position. A matching read alone
does not establish reachability of that state. `aligned_iff` combines
both checks and is independent of the old adapter's smaller domain.

The synthetic programs in `JSourceWriteTests` separate a failed
earlier read from a successful read on a state the earlier write
could never reach. An assignment to `"2147483649"` on a two-unit
wrapper demonstrates a successful comparison outside the old gate.
These are Lean statements about the specified operations. They do
not claim general JavaScript evaluation or equivalence to Coq.

## Replay

Run `python3 source_write.py modules` after `source_add.py`.
The audit checks the theorem list against the Lean declarations and
their printed dependencies. The 15 StringExotic companions keep the
previous gate and add `earlier`, `earlier_setup` and `earlier_reads`.
No assertion is counted twice.
