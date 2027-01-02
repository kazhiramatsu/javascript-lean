# Instantiating a formal parameter

[Formal.complete](JSourceFormalProgram.lean) connects a parsed
[function with a writable parameter](source-mutable.md) to a typed
execution of the JSCert formal parameter rules. The argument list can
have any length. Each supplied element must be a live value in the
JSCert store. The Flow module theorem still covers every Flow input.
The empty argument list and a pair of arbitrary modeled Numbers are
replayed as examples.

## What is proved

* [Selection](JSourceFormalWitness.lean) follows the two alternatives of
  `red_spec_binding_inst_formal_params_non_empty`. A missing argument
  supplies `undefined`. Otherwise the rule takes the first value.
  [Argument encoding](JSourceFormalArguments.lean) produces a well-typed
  list and a witness for the selected alternative.
* [Binding lookup](JSourceFormalLookup.lean) determines whether to
  create a new cell. The creation rule passes no deletion flag.
  [Its default](JSourceFormalCreate.lean) makes the fresh binding
  mutable and nondeletable. A writable existing binding keeps its own
  deletion flag. The actual SetMutableBinding call updates the cell
  in both cases, including when the value is `undefined`.
* [Termination](JSourceFormalEnd.lean) depends on the list of names.
  The proof uses the successful constructor application to rule out a
  malformed cons cell. No remaining argument can create another binding
  after the sole parameter has been processed.
* [Formal.Binds](JSourceFormalParameters.lean) contains an execution
  witness and rules out every result except the specified normal
  completion in the updated store. The inversions use all matching
  execution rules from [the generated selection](JPreservationLocalView.lean).
* [The handoff](JSourceFormalEntry.lean) establishes the exact lexical
  cell used by the body proof. The body then has one possible typed
  output, and its return value agrees with the parsed Flow call.
  The same source has an inferred Flow contract and a file proof.

## Entry boundary

The argument phase starts with an empty declarative record at the head
of a strict lexical context. `Formal.initial` obtains one using the
existing fresh environment construction. The caller-to-callee
transition, function object allocation, `arguments` object creation and
execution of module declarations remain separate obligations in the
typed semantics. The connection here composes the parameter judgment
and the body judgment through the resulting store.
