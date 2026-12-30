import Test262SmSuperSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperSyntax.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : contains (.direct (GeneratorMeta.ascii "super()")) = false := by kernel_rfl
example : reject [.arrow,.constructor 7] (GeneratorMeta.ascii "super()") = none := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = some true := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = some true := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"eval('super()')\"));" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"typeof this\"));" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(\"));" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = none := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()\n=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = none := by kernel_rfl
example : inspect false "assert.throws(TypeError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = none := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>new Function('(() => this)()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>new Function('(() => super())()'));assert.throws(SyntaxError,()=>eval(\"super(); this\"));x();" = none := by kernel_rfl

end JsProof.Test262.SmSuperSyntax.Tests

#print axioms JsProof.Test262.SmSuperSyntax.Form
#print axioms JsProof.Test262.SmSuperSyntax.lex
#print axioms JsProof.Test262.SmSuperSyntax.Program
#print axioms JsProof.Test262.SmSuperSyntax.assertion
#print axioms JsProof.Test262.SmSuperSyntax.parse
#print axioms JsProof.Test262.SmSuperSyntax.contains
#print axioms JsProof.Test262.SmSuperSyntax.Contains
#print axioms JsProof.Test262.SmSuperSyntax.contains_iff
#print axioms JsProof.Test262.SmSuperSyntax.Contains.route
#print axioms JsProof.Test262.SmSuperSyntax.body
#print axioms JsProof.Test262.SmSuperSyntax.invalidFunction
#print axioms JsProof.Test262.SmSuperSyntax.FunctionError
#print axioms JsProof.Test262.SmSuperSyntax.function_iff
#print axioms JsProof.Test262.SmSuperSyntax.reject
#print axioms JsProof.Test262.SmSuperSyntax.engine
#print axioms JsProof.Test262.SmSuperSyntax.site
#print axioms JsProof.Test262.SmSuperSyntax.absence
#print axioms JsProof.Test262.SmSuperSyntax.reject_iff
#print axioms JsProof.Test262.SmSuperSyntax.argument
#print axioms JsProof.Test262.SmSuperSyntax.call
#print axioms JsProof.Test262.SmSuperSyntax.onlyError
#print axioms JsProof.Test262.SmSuperSyntax.call_iff
#print axioms JsProof.Test262.SmSuperSyntax.disabled
#print axioms JsProof.Test262.SmSuperSyntax.derived
#print axioms JsProof.Test262.SmSuperSyntax.rejectEval
#print axioms JsProof.Test262.SmSuperSyntax.rejected_iff
#print axioms JsProof.Test262.SmSuperSyntax.approved
#print axioms JsProof.Test262.SmSuperSyntax.Execution
#print axioms JsProof.Test262.SmSuperSyntax.Runs
#print axioms JsProof.Test262.SmSuperSyntax.approved_iff
#print axioms JsProof.Test262.SmSuperSyntax.Execution.allocations
#print axioms JsProof.Test262.SmSuperSyntax.Pass
#print axioms JsProof.Test262.SmSuperSyntax.verified
#print axioms JsProof.Test262.SmSuperSyntax.both
#print axioms JsProof.Test262.SmSuperSyntax.Pass.replay
