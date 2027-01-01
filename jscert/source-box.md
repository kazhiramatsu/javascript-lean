# Primitive string boxing and the pinned typed-array source model

`StringBox.created` and `StringBox.converted` instantiate the actual
Lean rules for `red_spec_prim_new_object_string` and
`red_spec_to_object_prim`. Their Coq source locations are
`JsPrettyRules.v` lines 1565–1571 and 1636–1639. Both the typed
reference and the guarded execution judgment use the same initial
state, the same input and the same returned location and post-state.

## Allocation

The construction selects the port's string prototype at location 70
and the class name `"String"`. It installs the exotic method first,
then the primitive value. It allocates location 65537 and stores an
ordinary `"length"` property with the numeric UTF-16 length. Writable,
enumerable and configurable are all false. `installs` determines the
exact post-state of this write. `returns` checks that the conversion
finishes normally with that state and the new pointer. These facts
refer to the original `ToObject` path, distinct from invoking a
String constructor with arbitrary constructor arguments.

## Observations

`Test262TypedSetPrimitive` uses a different heap, with prototype 1
for string wrappers. The pinned wrapper stores individual character
descriptors. The port computes them during a read. `StringBox.observed`
proves, for every valid string key, that the
[bounded replacement](source-own.md) yields precisely the descriptor
found on the pinned object. The output state is unchanged.
`StringBox.bridge` retains the actual pinned conversion, the typed and
execution derivations and this property for all keys. `complete`
characterizes when a paired wrapper exists on any such pinned input
heap. It requires valid UTF-16 units and length at most 4,294,967,295.

`read_length` and `read_unit` include the pinned model's actual
`Get` judgment, with the fresh object as receiver. Both use the
same post-conversion heap and any positive lookup fuel. At a present
index, a common result with the two historical Lean judgments exists
exactly below 2³¹. The character proof retains the original hypotheses
for both signed and unsigned computations. `blocked` and
`fix_boundary` separately exhibit the old dead end and the replacement
answer. The tests also keep a surrogate pair as two indexed code units
and reject an invalid code unit or a writable length.

This is a comparison of string allocation and own reads. Object
identities are local to each model. The theorem does not assert a
whole-heap bisimulation, equivalence to Coq, or an ES5 implementation
of typed arrays. On its own it does not assert which reads a particular
typed-array invocation performs.

## Audit

Build after `JSourceOwnTests` and the pinned `Test262TypedSetPrimitive`.
Use `python3 source_box.py modules` for the order,
`python3 source_box.py --check` for the generated inventory and
`source_box.check(audit)` for all 41 public theorem reports.
