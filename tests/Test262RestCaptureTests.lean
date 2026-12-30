import Test262RestCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RestCapture.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Objects
example (strict : Bool) : (Arguments.Binding.mk .undef (linked strict false)).sync
    (some (.fresh (.object 9))) = ⟨.undef,false⟩ := disabled ..
example : (Arguments.Binding.mk .undef (linked false true)).sync
    (some (.fresh (.object 9))) = ⟨.object 9,true⟩ := simple_link ..
example : Arrow.Ran ⟨false,[2,0],[ ]⟩ := arrow rfl
example : Arrow.Ran ⟨true,[4,9],[4,9]⟩ := arrow rfl

example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = some true := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = some true := by kernel_rfl
example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,32,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = some false := by kernel_rfl
example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[55,9,2]);}f(6,8,9,2);" = some false := by kernel_rfl
example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6);" = none := by kernel_rfl
example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[0]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = none := by kernel_rfl
example : inspect "function f(a,...rest){arguments[2]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = none := by kernel_rfl
example : inspect "function f(a,...a){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = none := by kernel_rfl
example : inspect "function f(a,rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);" = none := by kernel_rfl
example : inspect "function f(a,...rest){arguments[0]=32;assert.sameValue(a,6,\"unchanged\");arguments[1]=55;assert.compareArray(rest,[8,9,2]);}f(6,8,9,2);f();" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[2,8,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = some false := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)=>args)(9,5),[5]);" = some false := by kernel_rfl
example : inspect "var fn=(a,b,...c)/*\n*/=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)\n=>args)(9,5),[9,5]);" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>a;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(,),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[,4]);assert.compareArray(((...args)=>args)(9,5),[9,5]);" = none := by kernel_rfl
example : inspect "var fn=(a,b,...c)=>c;\nassert.compareArray(fn(6),[]);assert.compareArray(fn(5,2,8,4),[8,4]);assert.compareArray(((...args,)=>args)(9,5),[9,5]);" = none := by kernel_rfl

end JsProof.Test262.RestCapture.Tests

#print axioms JsProof.Test262.RestCapture.suffix
#print axioms JsProof.Test262.RestCapture.listed
#print axioms JsProof.Test262.RestCapture.Compared
#print axioms JsProof.Test262.RestCapture.compared
#print axioms JsProof.Test262.RestCapture.repeatable
#print axioms JsProof.Test262.RestCapture.changed
#print axioms JsProof.Test262.RestCapture.written
#print axioms JsProof.Test262.RestCapture.linked
#print axioms JsProof.Test262.RestCapture.disabled
#print axioms JsProof.Test262.RestCapture.simple_link
#print axioms JsProof.Test262.RestCapture.update0
#print axioms JsProof.Test262.RestCapture.update1
#print axioms JsProof.Test262.RestCapture.Mutated
#print axioms JsProof.Test262.RestCapture.mutated
#print axioms JsProof.Test262.RestCapture.Mutation
#print axioms JsProof.Test262.RestCapture.functionKey
#print axioms JsProof.Test262.RestCapture.ordinary
#print axioms JsProof.Test262.RestCapture.ready
#print axioms JsProof.Test262.RestCapture.Mutation.live
#print axioms JsProof.Test262.RestCapture.Mutation.check
#print axioms JsProof.Test262.RestCapture.Mutation.Ran
#print axioms JsProof.Test262.RestCapture.mutation
#print axioms JsProof.Test262.RestCapture.arrowKey
#print axioms JsProof.Test262.RestCapture.reserved
#print axioms JsProof.Test262.RestCapture.closure
#print axioms JsProof.Test262.RestCapture.created
#print axioms JsProof.Test262.RestCapture.installed
#print axioms JsProof.Test262.RestCapture.inlineClosure
#print axioms JsProof.Test262.RestCapture.Declared
#print axioms JsProof.Test262.RestCapture.arrows
#print axioms JsProof.Test262.RestCapture.Arrow
#print axioms JsProof.Test262.RestCapture.Arrow.before
#print axioms JsProof.Test262.RestCapture.Arrow.count
#print axioms JsProof.Test262.RestCapture.Arrow.values
#print axioms JsProof.Test262.RestCapture.Arrow.result
#print axioms JsProof.Test262.RestCapture.Arrow.check
#print axioms JsProof.Test262.RestCapture.Arrow.Ran
#print axioms JsProof.Test262.RestCapture.arrow
#print axioms JsProof.Test262.RestCapture.Program
#print axioms JsProof.Test262.RestCapture.approved
#print axioms JsProof.Test262.RestCapture.Observed
#print axioms JsProof.Test262.RestCapture.evaluated
#print axioms JsProof.Test262.RestCapture.lex
#print axioms JsProof.Test262.RestCapture.compare
#print axioms JsProof.Test262.RestCapture.literal
#print axioms JsProof.Test262.RestCapture.writeAt
#print axioms JsProof.Test262.RestCapture.modified
#print axioms JsProof.Test262.RestCapture.arrowBody
#print axioms JsProof.Test262.RestCapture.nextArrow
#print axioms JsProof.Test262.RestCapture.arrowList
#print axioms JsProof.Test262.RestCapture.declared
#print axioms JsProof.Test262.RestCapture.parse
#print axioms JsProof.Test262.RestCapture.Pass
#print axioms JsProof.Test262.RestCapture.verified
#print axioms JsProof.Test262.RestCapture.Pass.replay
