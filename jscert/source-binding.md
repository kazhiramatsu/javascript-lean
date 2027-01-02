# Instantiating bindings for a strict call

[Binding.initial](JSourceBindingInitial.lean) begins with the typed initial
state, a command list accepted by `Param.accept` and a list of live arguments.
It covers lengths up to `10^10` so that the length and index conversion
proofs apply. The fixed grammar has a single writable parameter `x` and
no body-level function or variable declarations. The arguments list can
be shorter or longer than the parameter list.

* [Method slots](JSourceBindingMethod.lean) and [placement](JSourceBindingPlace.lean)
  construct the strict function record at the O3 stage of the JSCert rules.
  The heap contains the code, scope and formal parameters that the call
  reads. Later steps of function creation such as the installation of
  length and prototype properties are separate obligations.
* [Invocation](JSourceBindingLaunch.lean) follows the original
  `spec_binding_inst` rules through parameter binding, the arguments
  decision and the two empty declaration lists. The intermediate
  judgments have unique responses.
* [Heap effects](JSourceBindingFootprint.lean) preserve old object records.
  In a frame with allocation cursor `n`, the arguments object occupies
  `n`, the empty parameter map occupies `n + 1` and the next allocation
  is `n + 2`. The formal cell remains mutable. The arguments reference
  is initialized exactly once.
* [Session.agrees](JSourceBindingProgram.lean) relates this initialization
  followed by the program judgment to the Flow execution for any initial
  world and reply. Omitted arguments and repeated object references are
  concrete corollaries.

The source string is used by the restricted parser and kept as function
metadata. The resulting theorem covers the accepted body and the initial
placement described above. It does not yet cover evaluation of a complete
module containing the declaration.

The [audit](JSourceBindingAudit.lean) contains 151 checked declarations.
