import Test262StringConcatEffect


namespace JsProof.Objects.Strings.Build
#print axioms JsProof.Objects.Strings.Build.primitive_keeps
#print axioms JsProof.Objects.Strings.Build.Appends.unchanged
#print axioms JsProof.Objects.Strings.Build.throw_step
#print axioms JsProof.Objects.Strings.Build.aborts_iff
#print axioms JsProof.Objects.Strings.Build.Aborts.cut
#print axioms JsProof.Objects.Strings.Build.stopped_iff
end JsProof.Objects.Strings.Build


namespace JsProof.Test262.StringConcatEffect
#print axioms JsProof.Test262.StringConcatEffect.held
#print axioms JsProof.Test262.StringConcatEffect.constructed
#print axioms JsProof.Test262.StringConcatEffect.literals
#print axioms JsProof.Test262.StringConcatEffect.member
#print axioms JsProof.Test262.StringConcatEffect.asText
#print axioms JsProof.Test262.StringConcatEffect.unchanged
#print axioms JsProof.Test262.StringConcatEffect.defaultHint
#print axioms JsProof.Test262.StringConcatEffect.kept
#print axioms JsProof.Test262.StringConcatEffect.forwarded
#print axioms JsProof.Test262.StringConcatEffect.caught
#print axioms JsProof.Test262.StringConcatEffect.verified
#print axioms JsProof.Test262.StringConcatEffect.pass_cut
end JsProof.Test262.StringConcatEffect
