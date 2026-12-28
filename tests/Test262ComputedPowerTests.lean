import Test262ComputedPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedPower.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem powersUsedAsNames :
    test "let o = {[2**2]: 91}; assert.sameValue(o[String(2**2)],91);" = true := by kernel_rfl
theorem mixedAccessor :
    test "class C {get [1+2-3*4/5**6](){return 2.999232;}set [1+2-3*4/5**6](v){return 99;}static [1+2-3*4/5**6] = () => {return 17;};};let c = new C();assert.sameValue(c[1+2-3*4/5**6],2.999232);assert.sameValue(c[String(1+2-3*4/5**6)] = 13,13);assert.sameValue(C[1+2-3*4/5**6](),17);" = true := by kernel_rfl
theorem decimalMismatch :
    test "let o = {[1+2-3*4/5**6]:2.999232};assert.sameValue(o[1+2-3*4/5**6],2.999233);" = false := by kernel_rfl
theorem changedExponent :
    test "let o = {[2**2]:4};assert.sameValue(o[2**3],4);" = false := by kernel_rfl
theorem otherExpression :
    test "let o = {[2**2]:4};assert.sameValue(o[String(1+2-3*4/5**6)],4);" = false := by kernel_rfl
theorem setterResult :
    test "let C=class{get [2**2](){return 1;}set [2**2](v){return 9;} static [2**2] = 0;};let c=new C();assert.sameValue(c[2**2]=8,9);" = false := by kernel_rfl
theorem noBreak :
    test "class C{[2**2](){return\n4;} static [2**2] = 0;};let c=new C();assert.sameValue(c[2**2](),4);" = false := by kernel_rfl
theorem noAccessorChange :
    test "class C{get [2**2](){return 1;}set [1+2-3*4/5**6](v){return 9;} static [2**2] = 0;};let c=new C();assert.sameValue(c[2**2],1);" = false := by kernel_rfl
theorem empty :
    test "let o={[2**2]:1};" = false := by kernel_rfl


end JsProof.Test262.ComputedPower.Tests

#print axioms JsProof.Test262.ComputedPower.Expr
#print axioms JsProof.Test262.ComputedPower.Policy
#print axioms JsProof.Test262.ComputedPower.Expr.value
#print axioms JsProof.Test262.ComputedPower.Expr.key
#print axioms JsProof.Test262.ComputedPower.Expr.reference
#print axioms JsProof.Test262.ComputedPower.reference_key
#print axioms JsProof.Test262.ComputedPower.numericStart
#print axioms JsProof.Test262.ComputedPower.numeric_safe
#print axioms JsProof.Test262.ComputedPower.Member
#print axioms JsProof.Test262.ComputedPower.Layout
#print axioms JsProof.Test262.ComputedPower.Layout.member
#print axioms JsProof.Test262.ComputedPower.Operation
#print axioms JsProof.Test262.ComputedPower.Assertion
#print axioms JsProof.Test262.ComputedPower.Program
#print axioms JsProof.Test262.ComputedPower.Member.result
#print axioms JsProof.Test262.ComputedPower.Layout.result
#print axioms JsProof.Test262.ComputedPower.verify
#print axioms JsProof.Test262.ComputedPower.check
#print axioms JsProof.Test262.ComputedPower.Val
#print axioms JsProof.Test262.ComputedPower.Store
#print axioms JsProof.Test262.ComputedPower.number
#print axioms JsProof.Test262.ComputedPower.receiver
#print axioms JsProof.Test262.ComputedPower.code
#print axioms JsProof.Test262.ComputedPower.Member.inherited
#print axioms JsProof.Test262.ComputedPower.Member.owner
#print axioms JsProof.Test262.ComputedPower.Member.description
#print axioms JsProof.Test262.ComputedPower.Member.install
#print axioms JsProof.Test262.ComputedPower.Member.installed
#print axioms JsProof.Test262.ComputedPower.initialized
#print axioms JsProof.Test262.ComputedPower.lookup
#print axioms JsProof.Test262.ComputedPower.invoke
#print axioms JsProof.Test262.ComputedPower.calls
#print axioms JsProof.Test262.ComputedPower.dispatch
#print axioms JsProof.Test262.ComputedPower.perform
#print axioms JsProof.Test262.ComputedPower.Layout.Valid
#print axioms JsProof.Test262.ComputedPower.performed
#print axioms JsProof.Test262.ComputedPower.observed
#print axioms JsProof.Test262.ComputedPower.Tokens
#print axioms JsProof.Test262.ComputedPower.lex
#print axioms JsProof.Test262.ComputedPower.Read.take
#print axioms JsProof.Test262.ComputedPower.Read.literal
#print axioms JsProof.Test262.ComputedPower.Read.Literal
#print axioms JsProof.Test262.ComputedPower.Read.literal_denotes
#print axioms JsProof.Test262.ComputedPower.Read.four_bits
#print axioms JsProof.Test262.ComputedPower.Read.nearThree
#print axioms JsProof.Test262.ComputedPower.Read.decimal_bits
#print axioms JsProof.Test262.ComputedPower.Read.nearThree_rounded
#print axioms JsProof.Test262.ComputedPower.Read.decimal_unique
#print axioms JsProof.Test262.ComputedPower.Read.power
#print axioms JsProof.Test262.ComputedPower.Read.expression
#print axioms JsProof.Test262.ComputedPower.Read.same
#print axioms JsProof.Test262.ComputedPower.Read.same_iff
#print axioms JsProof.Test262.ComputedPower.Read.body
#print axioms JsProof.Test262.ComputedPower.Read.arrowHead
#print axioms JsProof.Test262.ComputedPower.Read.ordinary
#print axioms JsProof.Test262.ComputedPower.Read.getter
#print axioms JsProof.Test262.ComputedPower.Read.statics
#print axioms JsProof.Test262.ComputedPower.Read.member
#print axioms JsProof.Test262.ComputedPower.Read.asObject
#print axioms JsProof.Test262.ComputedPower.Read.classHead
#print axioms JsProof.Test262.ComputedPower.Read.asClass
#print axioms JsProof.Test262.ComputedPower.Read.declaration
#print axioms JsProof.Test262.ComputedPower.Read.reference
#print axioms JsProof.Test262.ComputedPower.Read.target
#print axioms JsProof.Test262.ComputedPower.Read.operation
#print axioms JsProof.Test262.ComputedPower.Read.assertion
#print axioms JsProof.Test262.ComputedPower.Read.statements
#print axioms JsProof.Test262.ComputedPower.Read.Complete
#print axioms JsProof.Test262.ComputedPower.Read.complete
#print axioms JsProof.Test262.ComputedPower.parse
#print axioms JsProof.Test262.ComputedPower.decoded
#print axioms JsProof.Test262.ComputedPower.Completes
#print axioms JsProof.Test262.ComputedPower.all_observed
#print axioms JsProof.Test262.ComputedPower.Effects
#print axioms JsProof.Test262.ComputedPower.check_iff
#print axioms JsProof.Test262.ComputedPower.Pass
#print axioms JsProof.Test262.ComputedPower.pass_both
#print axioms JsProof.Test262.ComputedPower.replay
#print axioms JsProof.Test262.ComputedPower.Pass.execution
#print axioms JsProof.Test262.ComputedPower.Tests.powersUsedAsNames
#print axioms JsProof.Test262.ComputedPower.Tests.mixedAccessor
#print axioms JsProof.Test262.ComputedPower.Tests.decimalMismatch
#print axioms JsProof.Test262.ComputedPower.Tests.changedExponent
#print axioms JsProof.Test262.ComputedPower.Tests.otherExpression
#print axioms JsProof.Test262.ComputedPower.Tests.setterResult
#print axioms JsProof.Test262.ComputedPower.Tests.noBreak
#print axioms JsProof.Test262.ComputedPower.Tests.noAccessorChange
#print axioms JsProof.Test262.ComputedPower.Tests.empty
