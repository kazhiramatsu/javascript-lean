import Test262StringExpression


namespace JsProof.Test262.StringLiteralScan
#print axioms JsProof.Test262.StringLiteralScan.refuses_break
#print axioms JsProof.Test262.StringLiteralScan.checked_prefix
#print axioms JsProof.Test262.StringLiteralScan.first_width
#print axioms JsProof.Test262.StringLiteralScan.second_offset
#print axioms JsProof.Test262.StringLiteralScan.lex_stages
end JsProof.Test262.StringLiteralScan


namespace JsProof.Objects.Strings.Composition
#print axioms JsProof.Objects.Strings.Composition.as_text
#print axioms JsProof.Objects.Strings.Composition.Range.exec
#print axioms JsProof.Objects.Strings.Composition.form_exec
#print axioms JsProof.Objects.Strings.Composition.Evaluates.representable
#print axioms JsProof.Objects.Strings.Composition.evaluates_iff
end JsProof.Objects.Strings.Composition


namespace JsProof.Test262.StringExpression
#print axioms JsProof.Test262.StringExpression.expected
#print axioms JsProof.Test262.StringExpression.applied
#print axioms JsProof.Test262.StringExpression.executed
#print axioms JsProof.Test262.StringExpression.verified
#print axioms JsProof.Test262.StringExpression.pass_cut
end JsProof.Test262.StringExpression
