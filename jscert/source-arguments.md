# Creating strict arguments

[ArgObject.initial](JSourceArgumentsProgram.lean) starts with the
typed initial state, installs a fresh local frame and runs the
[formal parameter](source-formal.md) and [arguments binding](source-immutable.md)
judgments. At body entry the parameter is a writable cell and the
`arguments` cell holds the immutable reference to a fully populated
object. The proof then identifies the only possible result of the
[parsed command list](source-mutable.md) with the result of the
Flow call on any initial world.

The examples cover an omitted argument and a call containing two
references to the same object followed by an arbitrary modeled Number.
The result includes an execution witness for each binding operation and
excludes alternative completions. The constructor proof covers arbitrary
well-formed parameter lists. The body theorem uses the single parameter
`x` required by the parser.

## From allocation to the returned reference

1. [Allocation](JSourceArgumentsAllocate.lean) forces both components
   of the allocator's reply. The new object is extensible, has the
   `Arguments` class tag and inherits from the preallocated Object
   prototype. [Length](JSourceArgumentsLength.lean) comes from the
   actual list and is writable, non-enumerable and configurable.
2. [Map creation](JSourceArgumentsMap.lean) uses the original
   preallocated Object constructor. Its address is distinct from the
   arguments object. The [strict loop](JSourceArgumentsSweep.lean)
   visits the actual values from the last to the first. Every step
   recovers the selected argument and defines a full data property.
   Formal names beyond the last actual do not add properties. At a
   negative index the selection rule cannot apply. Neither a matching
   parameter nor an extra actual creates a parameter alias.
3. [The last two definitions](JSourceArgumentsCaller.lean) install
   `caller` and `callee` using the same thrower for both accessors.
   Both properties are non-enumerable and non-configurable. The
   [definition proof](source-define.md) preserves the environment
   heap and every unrelated own property.
4. [Constructor inversion](JSourceArgumentsCreate.lean) forces the
   complete state and result of `spec_create_arguments_object`.
   [Readback](JSourceArgumentsObserve.lean) recovers the descriptor
   of every actual and shows that all later decimal keys are absent
   from the receiver. It makes no claim about inherited keys.
   [The handoff](JSourceArgumentsFactory.lean) discharges the
   allocation premise of the immutable binding proof.

## Scope

This follows the strict ES5 rules in the pinned JSCert semantics.
The constructor needs a live Object prototype and a callable thrower.
The input lists have the typed values and lexical environment used by
the derivation. `ArgObject.Formats` specifies the decimal spelling needed
for each index. [The existing Number proof](JSourceIndexCast.lean)
discharges this for all lists of length at most 10,000,000,000. The
runtime does not enforce this proof bound.

The constructor reads the function pointer only on its sloppy path.
The strict theorem takes a clean pointer and leaves function lookup,
the surrounding entry judgment, and execution of the caller to separate
proofs. The parsed body does not yet read `arguments` directly.
