# Object references and the result of assignment

`JSourceRefPut` through `JSourceRefTests` concern a simple assignment to
an object property. They preserve the key, receiver, strictness, state
and the value on the right. `source_ref.py` checks 53 public theorems.
This is a comparison of Lean judgments. It makes no claim that the Coq
and Lean kernels implement the same relation.

## What is inverted

The relevant rules in the pinned `JsPrettyRules.v` occur at 1497–1508,
1526–1532 and 2365–2370. `ObjectRef.put` proves that all typed Execution
derivations for PutValue on a concrete object reference agree exactly
with the child object write. It uses the independently checked reference
projections in `JSiteDataRef`. An environment, a primitive base, an
unresolved reference and a plain value cannot stand in for this target.

`ObjectRef.split` and `ObjectRef.complete` separate the write from the
assignment's normal result. The empty slot returned by PutValue does
not change the right operand. `ObjectRef.abrupt` handles every terminal
abrupt completion satisfying the state and result invariants. It
propagates the very same typed outcome. `Routing.ActualOut` excludes
the generic abort rule when the proposed output differs from the
selected slot. The remaining return rule requires a normal result.

`ObjectRef.source` inverts a full `expr_assign` with no compound
operator, given `Local.Target` for the left expression and
`Local.Evaluation` for the right. These hypotheses include existence
and uniqueness of the operand evaluations. They permit the right
expression to change the state. The write uses that newer state and
the reference from the left operand. Neither operand hypothesis
specifies the result of the assignment itself.

## String objects

`StringRef.Old` uses `Execution.Derives` throughout for the captured
reference. This is the earlier Lean execution lane, including its
signed index window. `StringRef.Run` uses the same step premises, with
only the object write delegated to `StringWrite.Run`. It keeps the
typed `expr_assign_5` rule for both success and failure. In particular
the replacement rule checks permission before writing and cannot
turn a refused write into a field insertion. See
[source-write.md](source-write.md) for the bounds and allowed keys.

`StringRef.stable` characterizes agreement of the entire outcomes by
the previous key classifier. `StringRef.comparison` lifts this fact to
the full expression under the operand hypotheses above. The fresh
String heap at the write point, its untouched prototype entries and
a permitted valid UTF-16 key are required. The common String model
uses the array index bound of 4,294,967,295 code units. The operand
level permits typed clean values. The stronger source theorem needs
an actual ES5 value satisfying the invariant.

`StringRef.set_iff` and `StringRef.strict_iff` relate every write to the
same Test262-backed Set and strictSet operations on the String heap.
Strict refusal allocates a TypeError in the earlier heap representation.
The modern result exposes the error and unchanged receiver heap.
`StringRef.next` compares every observed value at a permitted subsequent
key with the modern Get operation. In particular `StringRef.ignored`
proves that an in-range sloppy write returns its right operand but a
read still observes the original UTF-16 code unit. `StringRef.blocked`
proves the unique exception for the same index in strict mode.
`StringRef.stored` handles a fresh key. The synthetic controls check
both modes at index zero and the missing earlier derivation at
2,147,483,648.

`StringRef.compared_iff` adds these assignment-continuation facts to
the existing source comparison. Its write claim applies only when the
parsed setup has a write. Of the 15 pinned String files, only
`15.5.5.5.2-1-1.js` has one, assigning 1 to the key `foo`. The other
files retain their read evidence. The setup supplies the bound receiver,
the key and the operand. This step alone does not derive the global
declaration and lookup of `s` in the raw Script. The context with the
box as `this` is a separate construction for expression-level controls.
