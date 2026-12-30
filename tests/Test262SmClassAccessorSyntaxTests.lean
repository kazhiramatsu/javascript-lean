import Test262SmClassAccessorSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassAccessorSyntax.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() \n8}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() {}}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) {}}\"));" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() return 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()\n=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v,w) 2}\"));" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>(0,eval)(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(`class foo{constructor(){} get a() 19}`));\nassert.throws(SyntaxError,()=>eval(\"class foo{constructor(){} set a(v) 2}\"));;" = none := by kernel_rfl

end JsProof.Test262.SmClassAccessorSyntax.Tests

#print axioms JsProof.Test262.SmClassAccessorSyntax.lex
#print axioms JsProof.Test262.SmClassAccessorSyntax.piece
#print axioms JsProof.Test262.SmClassAccessorSyntax.scheme
#print axioms JsProof.Test262.SmClassAccessorSyntax.Kind
#print axioms JsProof.Test262.SmClassAccessorSyntax.Program
#print axioms JsProof.Test262.SmClassAccessorSyntax.evaluation
#print axioms JsProof.Test262.SmClassAccessorSyntax.shell
#print axioms JsProof.Test262.SmClassAccessorSyntax.Kind.syntaxHead
#print axioms JsProof.Test262.SmClassAccessorSyntax.head
#print axioms JsProof.Test262.SmClassAccessorSyntax.Shape
#print axioms JsProof.Test262.SmClassAccessorSyntax.recognize
#print axioms JsProof.Test262.SmClassAccessorSyntax.check
#print axioms JsProof.Test262.SmClassAccessorSyntax.BodyBegins
#print axioms JsProof.Test262.SmClassAccessorSyntax.Rejected
#print axioms JsProof.Test262.SmClassAccessorSyntax.missing
#print axioms JsProof.Test262.SmClassAccessorSyntax.check_iff
#print axioms JsProof.Test262.SmClassAccessorSyntax.block_continues
#print axioms JsProof.Test262.SmClassAccessorSyntax.parse
#print axioms JsProof.Test262.SmClassAccessorSyntax.approved
#print axioms JsProof.Test262.SmClassAccessorSyntax.Runs
#print axioms JsProof.Test262.SmClassAccessorSyntax.approved_iff
#print axioms JsProof.Test262.SmClassAccessorSyntax.Runs.effects
#print axioms JsProof.Test262.SmClassAccessorSyntax.Pass
#print axioms JsProof.Test262.SmClassAccessorSyntax.verified
#print axioms JsProof.Test262.SmClassAccessorSyntax.Pass.replay
