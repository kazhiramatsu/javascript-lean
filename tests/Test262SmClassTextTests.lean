import Test262SmClassText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassText.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(( class  { } ).toString(), \"class  { }\");\nassert.sameValue(((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(( class  { } ).toString(), \"class  { }\");\nassert.sameValue(((\nclass/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(( class { } ).toString(), \"class  { }\");\nassert.sameValue(((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(( class  { } ).toString(), \"class  { }\");\nassert.sameValue(((/*out*/class{ }/*right*/)).toString(), \"class/*in*/{ }\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(( class  { } ).toString(), \"(class  { })\");\nassert.sameValue(((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(( class  { } ).toString(), \"class  { }\");\nassert.sameValue((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = none := by kernel_rfl
example : inspect "assert.sameValue(( class Named { } ).toString(), \"class  { }\");\nassert.sameValue(((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");" = none := by kernel_rfl
example : inspect "assert.sameValue(( class  { } ).toString(), \"class  { }\");\nassert.sameValue(((/*out*/class/*in*/{ }/*right*/)).toString(), \"class/*in*/{ }\");;" = none := by kernel_rfl

end JsProof.Test262.SmClassText.Tests

#print axioms JsProof.Test262.SmClassText.lex
#print axioms JsProof.Test262.SmClassText.Query
#print axioms JsProof.Test262.SmClassText.Program
#print axioms JsProof.Test262.SmClassText.before
#print axioms JsProof.Test262.SmClassText.after
#print axioms JsProof.Test262.SmClassText.expression
#print axioms JsProof.Test262.SmClassText.query
#print axioms JsProof.Test262.SmClassText.parse
#print axioms JsProof.Test262.SmClassText.consumed
#print axioms JsProof.Test262.SmClassText.Located
#print axioms JsProof.Test262.SmClassText.query_iff
#print axioms JsProof.Test262.SmClassText.Located.consumed
#print axioms JsProof.Test262.SmClassText.Inside
#print axioms JsProof.Test262.SmClassText.Located.bounds
#print axioms JsProof.Test262.SmClassText.parsed
#print axioms JsProof.Test262.SmClassText.parent
#print axioms JsProof.Test262.SmClassText.method
#print axioms JsProof.Test262.SmClassText.start
#print axioms JsProof.Test262.SmClassText.Ready
#print axioms JsProof.Test262.SmClassText.initial
#print axioms JsProof.Test262.SmClassText.next
#print axioms JsProof.Test262.SmClassText.id
#print axioms JsProof.Test262.SmClassText.Ready.after
#print axioms JsProof.Test262.SmClassText.reflect
#print axioms JsProof.Test262.SmClassText.hidden
#print axioms JsProof.Test262.SmClassText.text_iff
#print axioms JsProof.Test262.SmClassText.Observed
#print axioms JsProof.Test262.SmClassText.observed_iff
#print axioms JsProof.Test262.SmClassText.approved
#print axioms JsProof.Test262.SmClassText.Runs
#print axioms JsProof.Test262.SmClassText.approved_iff
#print axioms JsProof.Test262.SmClassText.Pass
#print axioms JsProof.Test262.SmClassText.verified
#print axioms JsProof.Test262.SmClassText.Pass.replay
#print axioms JsProof.Test262.SmClassText.Pass.source
