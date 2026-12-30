import Test262GlobalSelected
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalSelected.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "function f(){return 9;}function f(){return 4;}assert.sameValue(f(),4);" = some true := by kernel_rfl
example : inspect false "$262.evalScript('function f(){return 2;}fu'+'nction f(){return 3;}function'+' f(){return 11;}');assert.sameValue(f(),11);" = some true := by kernel_rfl
example : inspect true "eval(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = some true := by kernel_rfl
example : inspect true "function f(){return 9;}function f(){return 4;}assert.sameValue(f(),4);" = some false := by kernel_rfl
example : inspect false "eval(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = some false := by kernel_rfl
example : inspect false "function f(){return 9;}function f(){return 4;}assert.sameValue(f(),9);" = some false := by kernel_rfl
example : inspect false "$262.evalScript('function f(){return 2;}fu'+'nction f(){return 3;}function'+' f(){return 11;}');assert.sameValue(f(),3);" = some false := by kernel_rfl
example : inspect true "eval(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,13);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = some false := by kernel_rfl
example : inspect false "function f(){return\n9;}function f(){return 4;}assert.sameValue(f(),4);" = none := by kernel_rfl
example : inspect false "function g(){return 9;}function f(){return 4;}assert.sameValue(f(),4);" = none := by kernel_rfl
example : inspect false "$262.evalScript('function f(){return 2;}fail();fu'+'nction f(){return 3;}function'+' f(){return 11;}');assert.sameValue(f(),11);" = none := by kernel_rfl
example : inspect true "eval(\"var test262Var;more();\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = some false := by kernel_rfl
example : inspect true "eval(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;other();\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = none := by kernel_rfl
example : inspect true "eval(\"var test262Var;\");eval(\"function hidden(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = some false := by kernel_rfl
example : inspect true "(0,eval)(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);" = none := by kernel_rfl
example : inspect true "eval(\"var test262Var;\");eval(\"function test262Fn(){}\");$262.evalScript(\"let test262Var=7;\");assert.sameValue(test262Var,7);$262.evalScript('const test262Fn=13;');assert.sameValue(test262Fn,13);void 0;" = none := by kernel_rfl

end JsProof.Test262.GlobalSelected.Tests

#print axioms JsProof.Test262.GlobalSelected.Kind
#print axioms JsProof.Test262.GlobalSelected.Kind.name
#print axioms JsProof.Test262.GlobalSelected.Kind.header
#print axioms JsProof.Test262.GlobalSelected.Kind.definitions
#print axioms JsProof.Test262.GlobalSelected.Kind.value
#print axioms JsProof.Test262.GlobalSelected.read
#print axioms JsProof.Test262.GlobalSelected.decode
#print axioms JsProof.Test262.GlobalSelected.evalEnv
#print axioms JsProof.Test262.GlobalSelected.fresh
#print axioms JsProof.Test262.GlobalSelected.live
#print axioms JsProof.Test262.GlobalSelected.globalDecl
#print axioms JsProof.Test262.GlobalSelected.temporary
#print axioms JsProof.Test262.GlobalSelected.gate
#print axioms JsProof.Test262.GlobalSelected.evaluate
#print axioms JsProof.Test262.GlobalSelected.engine
#print axioms JsProof.Test262.GlobalSelected.first
#print axioms JsProof.Test262.GlobalSelected.prior
#print axioms JsProof.Test262.GlobalSelected.a
#print axioms JsProof.Test262.GlobalSelected.b
#print axioms JsProof.Test262.GlobalSelected.afterLet
#print axioms JsProof.Test262.GlobalSelected.afterConst
#print axioms JsProof.Test262.GlobalSelected.Route
#print axioms JsProof.Test262.GlobalSelected.routing
#print axioms JsProof.Test262.GlobalSelected.Input
#print axioms JsProof.Test262.GlobalSelected.Actual
#print axioms JsProof.Test262.GlobalSelected.actual
#print axioms JsProof.Test262.GlobalSelected.Transfer
#print axioms JsProof.Test262.GlobalSelected.transfer
#print axioms JsProof.Test262.GlobalSelected.Program
#print axioms JsProof.Test262.GlobalSelected.approved
#print axioms JsProof.Test262.GlobalSelected.definitions
#print axioms JsProof.Test262.GlobalSelected.Selected
#print axioms JsProof.Test262.GlobalSelected.selected
#print axioms JsProof.Test262.GlobalSelected.Observed
#print axioms JsProof.Test262.GlobalSelected.evaluated
#print axioms JsProof.Test262.GlobalSelected.lex
#print axioms JsProof.Test262.GlobalSelected.returning
#print axioms JsProof.Test262.GlobalSelected.many
#print axioms JsProof.Test262.GlobalSelected.invoked
#print axioms JsProof.Test262.GlobalSelected.duplicate
#print axioms JsProof.Test262.GlobalSelected.combined
#print axioms JsProof.Test262.GlobalSelected.direct
#print axioms JsProof.Test262.GlobalSelected.innerAssignment
#print axioms JsProof.Test262.GlobalSelected.dynamicCalls
#print axioms JsProof.Test262.GlobalSelected.parse
#print axioms JsProof.Test262.GlobalSelected.Pass
#print axioms JsProof.Test262.GlobalSelected.verified
#print axioms JsProof.Test262.GlobalSelected.Pass.replay
