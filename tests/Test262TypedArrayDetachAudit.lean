import Test262TypedArrayDetach


namespace JsProof.Test262.TypedArrayStates
#print axioms JsProof.Test262.TypedArrayStates.Layout.identities
#print axioms JsProof.Test262.TypedArrayStates.Layout.receiver
#print axioms JsProof.Test262.TypedArrayStates.live
#print axioms JsProof.Test262.TypedArrayStates.detached
#print axioms JsProof.Test262.TypedArrayStates.invalid_iff
#print axioms JsProof.Test262.TypedArrayStates.validate_first
#print axioms JsProof.Test262.TypedArrayStates.sort_first
#print axioms JsProof.Test262.TypedArrayStates.post_getters
#print axioms JsProof.Test262.TypedArrayStates.invalid_get
#print axioms JsProof.Test262.TypedArrayStates.method_link
#print axioms JsProof.Test262.TypedArrayStates.invoke_route
#print axioms JsProof.Test262.TypedArrayStates.inherited_method
#print axioms JsProof.Test262.TypedArrayStates.inherited_getter
#print axioms JsProof.Test262.TypedArrayStates.stable_intrinsics
end JsProof.Test262.TypedArrayStates


namespace JsProof.Test262.TypedArraySetup
#print axioms JsProof.Test262.TypedArraySetup.selected_mutable
#print axioms JsProof.Test262.TypedArraySetup.nonempty
#print axioms JsProof.Test262.TypedArraySetup.largest
#print axioms JsProof.Test262.TypedArraySetup.Extent.changed
#print axioms JsProof.Test262.TypedArraySetup.sized
#print axioms JsProof.Test262.TypedArraySetup.bounded
#print axioms JsProof.Test262.TypedArraySetup.aligned
#print axioms JsProof.Test262.TypedArraySetup.in_bounds
#print axioms JsProof.Test262.TypedArraySetup.built
#print axioms JsProof.Test262.TypedArraySetup.detach
end JsProof.Test262.TypedArraySetup


namespace JsProof.Test262.TypedArrayDetach
#print axioms JsProof.Test262.TypedArrayDetach.species
#print axioms JsProof.Test262.TypedArrayDetach.conversions
#print axioms JsProof.Test262.TypedArrayDetach.construction
#print axioms JsProof.Test262.TypedArrayDetach.comparator
#print axioms JsProof.Test262.TypedArrayDetach.subarray
#print axioms JsProof.Test262.TypedArrayDetach.toString_join
#print axioms JsProof.Test262.TypedArrayDetach.attempt_iff
#print axioms JsProof.Test262.TypedArrayDetach.result_iff
#print axioms JsProof.Test262.TypedArrayDetach.deterministic
#print axioms JsProof.Test262.TypedArrayDetach.readValue
#print axioms JsProof.Test262.TypedArrayDetach.name_field
#print axioms JsProof.Test262.TypedArrayDetach.asserted_iff
#print axioms JsProof.Test262.TypedArrayDetach.probe_iff
#print axioms JsProof.Test262.TypedArrayDetach.loops_iff
#print axioms JsProof.Test262.TypedArrayDetach.verified_iff
#print axioms JsProof.Test262.TypedArrayDetach.pass_cut
end JsProof.Test262.TypedArrayDetach
