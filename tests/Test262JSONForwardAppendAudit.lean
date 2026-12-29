import Test262JSONForwardAppend


namespace JsProof.Objects.JSONWrite
#print axioms JsProof.Objects.JSONWrite.quoted_correct
#print axioms JsProof.Objects.JSONWrite.surrogate_pair
#print axioms JsProof.Objects.JSONWrite.isolated_surrogate
#print axioms JsProof.Objects.JSONWrite.finished
#print axioms JsProof.Objects.JSONWrite.hook_model
#print axioms JsProof.Objects.JSONWrite.replace_model
#print axioms JsProof.Objects.JSONWrite.unpack_model
#print axioms JsProof.Objects.JSONWrite.prepare_model
#print axioms JsProof.Objects.JSONWrite.fields_model
#print axioms JsProof.Objects.JSONWrite.members_model
#print axioms JsProof.Objects.JSONWrite.gather_model
#print axioms JsProof.Objects.JSONWrite.container_model
#print axioms JsProof.Objects.JSONWrite.emit_model
#print axioms JsProof.Objects.JSONWrite.machine
#print axioms JsProof.Objects.JSONWrite.run_iff
#print axioms JsProof.Objects.JSONWrite.start_iff
#print axioms JsProof.Objects.JSONWrite.unique
#print axioms JsProof.Objects.JSONWrite.repeats_iff
#print axioms JsProof.Objects.JSONWrite.cycle
#print axioms JsProof.Objects.JSONWrite.nested_cycle
#print axioms JsProof.Objects.JSONWrite.first_throw
#print axioms JsProof.Objects.JSONWrite.next_throw
#print axioms JsProof.Objects.JSONWrite.property_throws
#print axioms JsProof.Objects.JSONWrite.conversion_throws
#print axioms JsProof.Objects.JSONWrite.replacer_throws
#print axioms JsProof.Objects.JSONWrite.bigint_after_conversion
#print axioms JsProof.Objects.JSONWrite.absent_property
#print axioms JsProof.Objects.JSONWrite.nonfinite
#print axioms JsProof.Objects.JSONWrite.emitted_string
end JsProof.Objects.JSONWrite


namespace JsProof.Test262.JSONWriteHeap
#print axioms JsProof.Test262.JSONWriteHeap.gets
#print axioms JsProof.Test262.JSONWriteHeap.keys
#print axioms JsProof.Test262.JSONWriteHeap.number
#print axioms JsProof.Test262.JSONWriteHeap.bigint
end JsProof.Test262.JSONWriteHeap


namespace JsProof.Test262.JSONForwardWrite
#print axioms JsProof.Test262.JSONForwardWrite.read_get
#print axioms JsProof.Test262.JSONForwardWrite.observed
#print axioms JsProof.Test262.JSONForwardWrite.ordinary
#print axioms JsProof.Test262.JSONForwardWrite.pushed
end JsProof.Test262.JSONForwardWrite


namespace JsProof.Test262.JSONForwardAppend
#print axioms JsProof.Test262.JSONForwardAppend.modified
#print axioms JsProof.Test262.JSONForwardAppend.observations
#print axioms JsProof.Test262.JSONForwardAppend.ran
#print axioms JsProof.Test262.JSONForwardAppend.executed
#print axioms JsProof.Test262.JSONForwardAppend.verified
#print axioms JsProof.Test262.JSONForwardAppend.pass
end JsProof.Test262.JSONForwardAppend
