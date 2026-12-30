import Test262SmMethodGrammar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmMethodGrammar.Tests

open JsProof.Values

open GeneratorMeta (ascii)
example : rejected (ascii "b={a(){}}") = false := by kernel_rfl
example : rejected (ascii "{a() { }}") = true := by kernel_rfl
example : rejected (ascii "{*g(){}}") = true := by kernel_rfl
example : rejected (ascii "b={a() 43}") = true := by kernel_rfl
example : rejected (ascii "b={a:7,*g(){}}") = false := by kernel_rfl
example : rejected (ascii "b={*a(){} }") = false := by kernel_rfl
example : rejected (ascii "b={a:8, a() }") = true := by kernel_rfl
example : rejected (ascii "b={a:5 , , a(){}}") = true := by kernel_rfl
example : rejected (ascii "b={*set x(v){}}") = true := by kernel_rfl
example : rejected (ascii "b={get a* ( ){ }}") = true := by kernel_rfl
example : rejected (ascii "b={a:57@,x:0}") = true := by kernel_rfl
example : rejected (ascii "b={a:8,a({}}") = true := by kernel_rfl
example : rejected (ascii "b={set a(v){}}") = false := by kernel_rfl
example : rejected (ascii "b={async *a(){}}") = false := by kernel_rfl
example : rejected (ascii "{a()\n{}}") = false := by kernel_rfl
example : rejected (ascii "b={\"@\":4}") = false := by kernel_rfl
example : rejected (ascii "bb=/z{4}/") = false := by kernel_rfl
example : rejected (ascii "b={*get(){}}") = false := by kernel_rfl
example : rejected (ascii "b={a*(){}}") = true := by kernel_rfl
example : rejected (ascii "b={a: *x}") = true := by kernel_rfl
example : rejected (ascii "b={a:0,() { }}") = true := by kernel_rfl
example : rejected (ascii "b={* g(x){}}") = false := by kernel_rfl
example : rejected (ascii "b={\\u0061(){}}") = false := by kernel_rfl

end JsProof.Test262.SmMethodGrammar.Tests

#print axioms JsProof.Test262.SmMethodGrammar.lex
#print axioms JsProof.Test262.SmMethodGrammar.piece
#print axioms JsProof.Test262.SmMethodGrammar.scheme
#print axioms JsProof.Test262.SmMethodGrammar.unit
#print axioms JsProof.Test262.SmMethodGrammar.invalidToken
#print axioms JsProof.Test262.SmMethodGrammar.bodyPiece
#print axioms JsProof.Test262.SmMethodGrammar.scan
#print axioms JsProof.Test262.SmMethodGrammar.Scanned
#print axioms JsProof.Test262.SmMethodGrammar.scanned
#print axioms JsProof.Test262.SmMethodGrammar.Need
#print axioms JsProof.Test262.SmMethodGrammar.push
#print axioms JsProof.Test262.SmMethodGrammar.nest
#print axioms JsProof.Test262.SmMethodGrammar.Matched
#print axioms JsProof.Test262.SmMethodGrammar.nest_iff
#print axioms JsProof.Test262.SmMethodGrammar.Phase
#print axioms JsProof.Test262.SmMethodGrammar.Phase.consume
#print axioms JsProof.Test262.SmMethodGrammar.advance
#print axioms JsProof.Test262.SmMethodGrammar.walk
#print axioms JsProof.Test262.SmMethodGrammar.Consistent
#print axioms JsProof.Test262.SmMethodGrammar.Offending
#print axioms JsProof.Test262.SmMethodGrammar.walk_iff
#print axioms JsProof.Test262.SmMethodGrammar.fault_iff
#print axioms JsProof.Test262.SmMethodGrammar.candidate
#print axioms JsProof.Test262.SmMethodGrammar.Possible
#print axioms JsProof.Test262.SmMethodGrammar.candidate_iff
#print axioms JsProof.Test262.SmMethodGrammar.exclusion
#print axioms JsProof.Test262.SmMethodGrammar.no_body
#print axioms JsProof.Test262.SmMethodGrammar.accessor_parameter
#print axioms JsProof.Test262.SmMethodGrammar.Fault
#print axioms JsProof.Test262.SmMethodGrammar.rejected
#print axioms JsProof.Test262.SmMethodGrammar.rejected_iff
#print axioms JsProof.Test262.SmMethodGrammar.Fault.witness
#print axioms JsProof.Test262.SmMethodGrammar.helper
#print axioms JsProof.Test262.SmMethodGrammar.one
#print axioms JsProof.Test262.SmMethodGrammar.series
#print axioms JsProof.Test262.SmMethodGrammar.size
#print axioms JsProof.Test262.SmMethodGrammar.Errors
#print axioms JsProof.Test262.SmMethodGrammar.errors_iff
#print axioms JsProof.Test262.SmMethodGrammar.Errors.effects
