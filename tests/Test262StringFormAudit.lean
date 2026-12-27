import Test262StringForm


namespace JsProof.Objects.Strings.Trimming
#print axioms JsProof.Objects.Strings.Trimming.leading
#print axioms JsProof.Objects.Strings.Trimming.Leading.eq
#print axioms JsProof.Objects.Strings.Trimming.Leading.decompose
#print axioms JsProof.Objects.Strings.Trimming.strip_iff
#print axioms JsProof.Objects.Strings.Trimming.Leading.size
#print axioms JsProof.Objects.Strings.Trimming.Leading.valid
#print axioms JsProof.Objects.Strings.Trimming.reverse_valid
#print axioms JsProof.Objects.Strings.Trimming.Leading.representable
#print axioms JsProof.Objects.Strings.Trimming.trailing
#print axioms JsProof.Objects.Strings.Trimming.representable
end JsProof.Objects.Strings.Trimming


namespace JsProof.Objects.Strings.Unicode
#print axioms JsProof.Objects.Strings.Unicode.lead
#print axioms JsProof.Objects.Strings.Unicode.recover
#print axioms JsProof.Objects.Strings.Unicode.encode_pair
#print axioms JsProof.Objects.Strings.Unicode.paired
#print axioms JsProof.Objects.Strings.Unicode.single_point
#print axioms JsProof.Objects.Strings.Unicode.repairs
#print axioms JsProof.Objects.Strings.Unicode.repair_single
#print axioms JsProof.Objects.Strings.Unicode.repair_iff
#print axioms JsProof.Objects.Strings.Unicode.deterministic
#print axioms JsProof.Objects.Strings.Unicode.Repairs.size
#print axioms JsProof.Objects.Strings.Unicode.isolated
#print axioms JsProof.Objects.Strings.Unicode.Repairs.formed
#print axioms JsProof.Objects.Strings.Unicode.Formed.fixed
#print axioms JsProof.Objects.Strings.Unicode.wellFormed_iff
#print axioms JsProof.Objects.Strings.Unicode.idempotent
#print axioms JsProof.Objects.Strings.Unicode.valid_cons
#print axioms JsProof.Objects.Strings.Unicode.Repairs.valid
#print axioms JsProof.Objects.Strings.Unicode.representable
end JsProof.Objects.Strings.Unicode


namespace JsProof.Objects.Strings
#print axioms JsProof.Objects.Strings.surrogate_retained
#print axioms JsProof.Objects.Strings.Form.answer_iff
#print axioms JsProof.Objects.Strings.Form.output
#print axioms JsProof.Objects.Strings.Form.require
#print axioms JsProof.Objects.Strings.Form.throws
#print axioms JsProof.Objects.Strings.Form.error
#print axioms JsProof.Objects.Strings.Form.normal_iff
end JsProof.Objects.Strings


namespace JsProof.Test262.StringForm
#print axioms JsProof.Test262.StringForm.specified
#print axioms JsProof.Test262.StringForm.verified
#print axioms JsProof.Test262.StringForm.pass_cut
end JsProof.Test262.StringForm
