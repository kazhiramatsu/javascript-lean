# Checking a property assignment on a boxed string

## Scope

`StringAccess` uses the fresh String allocation, the UTF-16 text,
the property name and the primitive operand from the
[reference comparison](source-ref.md). The context binds the
allocated object as `this` and uses the global lexical chain.
The left expression is a computed access with a string literal.
The right expression is an ES5 literal checked by `Window.Literal`.
The proof evaluates both. The AST equivalence for `expr_member`
also covers dot notation for syntactically valid member names.
It licenses no particular spelling of an arbitrary name as a JS
identifier.

The comparison requires a valid key with at most 2^53 − 1 UTF-16
code units, a name accepted by the pinned StringExotic profile
and a receiver of at most 2^32 − 1 code units. The receiver bound
comes from the array-index decoder in this profile. The calculation
for ideal string indices is separate in [source-own.md](source-own.md).
The receiver has no user-defined prototype hooks.

## Results

`StringAccess.old_iff` characterizes every result of the full
assignment in the earlier Lean execution calculus. The corrected
relation in `StringAccess.run_iff` changes the object write as
described in [source-write.md](source-write.md) and keeps the
left expression, right expression and continuation. The result
includes the state and the completion. `StringAccess.set_iff`
relates this run to Test262's Set and the assignment completion.
`StringAccess.equivalent` gives the exact condition for the earlier
judgment to have those same results. These are Lean statements.
They do not assert equivalence to the historical Coq implementation.

`StringAccess.both` re-evaluates a property expression as a statement
in the resulting store. It proves existence and uniqueness for either
access syntax. On a successful insertion, the subsequent Get uses the
ordinary property and returns the right operand. The synthetic controls
also show three boundaries.

* At the first index of a two-unit string, a non-strict assignment
  returns the new operand and the next read returns the original unit.
* At the same index, a strict assignment produces a TypeError. No
  normal completion is possible.
* At the decimal key 2,147,483,648 on a short string, the earlier
  assignment has no derivation. The corrected assignment creates an
  ordinary property, and even the earlier read observes its value.

## Replay

`StringAccess.compared_iff` adds a reconstructed expression to
`StringRef.Compared` precisely when the optional operand meets the
literal and key conditions. For a write it uses the same typed
assignment frame, allocated object, committed state and Test262 heap
as the later observations. A setup without a write needs no expression.

The pinned case `15.5.5.5.2-1-1.js` declares `s`, assigns `s.foo = 1`
and checks `s["foo"]`. The Test262 reader checks the receiver name
throughout, retaining the text and operands in its parsed program.
The extra proof binds this object as `this` and reconstructs
`this.foo = 1` and `this["foo"]`. It checks that the parsed assertion
uses that same name and number, and that the actual final result
of the assignment is also the result of the read. The global
declaration and identifier resolution of `s` remain outside the
reconstructed expression. There is no additional Test262 count.

`python3 source_access.py modules` gives the build order after
`JSourceRefFrame`, `JSourceRefTests`, `JSiteDataRefGet`,
`JSiteDataAccessQuery` and `JPreservationEquivalence`.
`JSourceAccessUse` supplies the execution projection theorem.
`source_access.check(audit)` checks the public theorem inventory
and the corresponding kernel records.
