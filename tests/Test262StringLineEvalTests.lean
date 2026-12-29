import Test262StringLineEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringLineEval.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def fragment (inner : String) :=
  "assert.throws(ReferenceError,function(){eval(\"var x = asdf" ++ inner ++ "ghjk\");});"

theorem surrounded : test (fragment " \\u0009\\u2028\\u3000") = true := by kernel_rfl
theorem double_break : test (fragment "\\r\\n\\u2029") = true := by kernel_rfl
theorem separate : parseStatements (variableSource [0xfeff,13,10,32]) = some () := by kernel_rfl
theorem content_break : test "assert.sameValue(eval(\"'\\u2029'\"),\"\\u2029\");" = true := by kernel_rfl
theorem ordinary_space : test (fragment "\\u00a0") = false := by kernel_rfl
theorem merged : test (fragment "") = false := by kernel_rfl
theorem vowel : test (fragment "\\u180e") = false := by kernel_rfl
theorem mixed : test (fragment "\\u180e\\n") = false := by kernel_rfl
theorem actual_lf : decode (quoted 10) = none := by kernel_rfl
theorem actual_cr : decode (quoted 13) = none := by kernel_rfl
theorem malformed : decode (quoted 39) = none := by kernel_rfl
theorem wrong_rhs : test "assert.sameValue(eval(\"'\\u180e'\"),\"\\u0020\");" = false := by kernel_rfl
theorem extra : test (fragment "\\n" ++ "evil();") = false := by kernel_rfl
theorem wrong_error : test "assert.throws(SyntaxError,function(){eval('var x = asdf\\nghjk');});" = false := by kernel_rfl
theorem hidden_decl : test ("var asdf = 0;" ++ fragment "\\r") = false := by kernel_rfl
theorem switched : test "assert.throws(ReferenceError,function(){eval(\"'X'\");});" = false := by kernel_rfl

end JsProof.Test262.StringLineEval.Tests

#print axioms JsProof.Test262.StringLineEval.hasBreak
#print axioms JsProof.Test262.StringLineEval.tailName
#print axioms JsProof.Test262.StringLineEval.start
#print axioms JsProof.Test262.StringLineEval.variableSource
#print axioms JsProof.Test262.StringLineEval.Separates
#print axioms JsProof.Test262.StringLineEval.check_break
#print axioms JsProof.Test262.StringLineEval.parseStatements
#print axioms JsProof.Test262.StringLineEval.parseStatements_iff
#print axioms JsProof.Test262.StringLineEval.single
#print axioms JsProof.Test262.StringLineEval.content
#print axioms JsProof.Test262.StringLineEval.quoted
#print axioms JsProof.Test262.StringLineEval.encoded
#print axioms JsProof.Test262.StringLineEval.Term
#print axioms JsProof.Test262.StringLineEval.decode
#print axioms JsProof.Test262.StringLineEval.Parsed
#print axioms JsProof.Test262.StringLineEval.decode_iff
#print axioms JsProof.Test262.StringLineEval.mvs
#print axioms JsProof.Test262.StringLineEval.scope
#print axioms JsProof.Test262.StringLineEval.frame
#print axioms JsProof.Test262.StringLineEval.declareX
#print axioms JsProof.Test262.StringLineEval.owner
#print axioms JsProof.Test262.StringLineEval.ownership
#print axioms JsProof.Test262.StringLineEval.names
#print axioms JsProof.Test262.StringLineEval.Missing
#print axioms JsProof.Test262.StringLineEval.absent
#print axioms JsProof.Test262.StringLineEval.evaluate
#print axioms JsProof.Test262.StringLineEval.stops
#print axioms JsProof.Test262.StringLineEval.interpret
#print axioms JsProof.Test262.StringLineEval.parseText
#print axioms JsProof.Test262.StringLineEval.engine
#print axioms JsProof.Test262.StringLineEval.caller
#print axioms JsProof.Test262.StringLineEval.result
#print axioms JsProof.Test262.StringLineEval.perform
#print axioms JsProof.Test262.StringLineEval.denied
#print axioms JsProof.Test262.StringLineEval.carried
#print axioms JsProof.Test262.StringLineEval.invoke
#print axioms JsProof.Test262.StringLineEval.invoked
#print axioms JsProof.Test262.StringLineEval.observed
#print axioms JsProof.Test262.StringLineEval.caught
#print axioms JsProof.Test262.StringLineEval.unchanged
#print axioms JsProof.Test262.StringLineEval.Program
#print axioms JsProof.Test262.StringLineEval.Tokens
#print axioms JsProof.Test262.StringLineEval.lex
#print axioms JsProof.Test262.StringLineEval.parse
#print axioms JsProof.Test262.StringLineEval.run
#print axioms JsProof.Test262.StringLineEval.Runs
#print axioms JsProof.Test262.StringLineEval.run_iff
#print axioms JsProof.Test262.StringLineEval.succeeds
#print axioms JsProof.Test262.StringLineEval.check
#print axioms JsProof.Test262.StringLineEval.Effects
#print axioms JsProof.Test262.StringLineEval.succeeds_iff
#print axioms JsProof.Test262.StringLineEval.check_iff
#print axioms JsProof.Test262.StringLineEval.Pass
#print axioms JsProof.Test262.StringLineEval.pass_both
#print axioms JsProof.Test262.StringLineEval.replay
#print axioms JsProof.Test262.StringLineEval.Tests.surrounded
#print axioms JsProof.Test262.StringLineEval.Tests.double_break
#print axioms JsProof.Test262.StringLineEval.Tests.separate
#print axioms JsProof.Test262.StringLineEval.Tests.content_break
#print axioms JsProof.Test262.StringLineEval.Tests.ordinary_space
#print axioms JsProof.Test262.StringLineEval.Tests.merged
#print axioms JsProof.Test262.StringLineEval.Tests.vowel
#print axioms JsProof.Test262.StringLineEval.Tests.mixed
#print axioms JsProof.Test262.StringLineEval.Tests.actual_lf
#print axioms JsProof.Test262.StringLineEval.Tests.actual_cr
#print axioms JsProof.Test262.StringLineEval.Tests.malformed
#print axioms JsProof.Test262.StringLineEval.Tests.wrong_rhs
#print axioms JsProof.Test262.StringLineEval.Tests.extra
#print axioms JsProof.Test262.StringLineEval.Tests.wrong_error
#print axioms JsProof.Test262.StringLineEval.Tests.hidden_decl
#print axioms JsProof.Test262.StringLineEval.Tests.switched
