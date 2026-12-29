import Test262JSONStringify


namespace JsProof.Objects.JSONSetup
#print axioms JsProof.Objects.JSONSetup.width_model
#print axioms JsProof.Objects.JSONSetup.item_model
#print axioms JsProof.Objects.JSONSetup.keys_model
#print axioms JsProof.Objects.JSONSetup.properties_model
#print axioms JsProof.Objects.JSONSetup.choose_model
#print axioms JsProof.Objects.JSONSetup.plan_model
#print axioms JsProof.Objects.JSONSetup.run_iff
#print axioms JsProof.Objects.JSONSetup.Run.unique
#print axioms JsProof.Objects.JSONSetup.gap_bound
#print axioms JsProof.Objects.JSONSetup.has_iff
#print axioms JsProof.Objects.JSONSetup.repeated
#print axioms JsProof.Objects.JSONSetup.first
#print axioms JsProof.Objects.JSONSetup.append_fresh
#print axioms JsProof.Objects.JSONSetup.unique_step
#print axioms JsProof.Objects.JSONSetup.distinct_keys
#print axioms JsProof.Objects.JSONSetup.setup_abrupt
#print axioms JsProof.Objects.JSONSetup.width_abrupt
#print axioms JsProof.Objects.JSONSetup.width_bound
#print axioms JsProof.Objects.JSONSetup.configured_width
#print axioms JsProof.Objects.JSONSetup.listed
#print axioms JsProof.Objects.JSONSetup.configured_keys
end JsProof.Objects.JSONSetup


namespace JsProof.Test262.JSONStringRealm
#print axioms JsProof.Test262.JSONStringRealm.getter
#print axioms JsProof.Test262.JSONStringRealm.primitive_key
#print axioms JsProof.Test262.JSONStringRealm.spacing
end JsProof.Test262.JSONStringRealm


namespace JsProof.Test262.JSONStringValue
#print axioms JsProof.Test262.JSONStringValue.boxed
#print axioms JsProof.Test262.JSONStringValue.function
#print axioms JsProof.Test262.JSONStringValue.array
#print axioms JsProof.Test262.JSONStringValue.property
end JsProof.Test262.JSONStringValue


namespace JsProof.Test262.JSONStringify
#print axioms JsProof.Test262.JSONStringify.called
#print axioms JsProof.Test262.JSONStringify.Called.exact
#print axioms JsProof.Test262.JSONStringify.observed
#print axioms JsProof.Test262.JSONStringify.stepped
#print axioms JsProof.Test262.JSONStringify.executed
#print axioms JsProof.Test262.JSONStringify.verified
#print axioms JsProof.Test262.JSONStringify.pass
end JsProof.Test262.JSONStringify
