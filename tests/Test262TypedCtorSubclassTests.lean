import Test262Reflexivity
import Test262TypedCtorSubclass

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorSubclass.Checks
open Objects Values





def input : TypedCtorSubclass.Program := ⟨false,true,3,.ordinary,.ordinary⟩

example : verify input = true := by kernel_rfl
example : verify {input with before:=true} = false := by kernel_rfl
example : verify {input with constructor:=.derived} = false := by kernel_rfl
example : verify {input with proto:=.derived} = false := by kernel_rfl

def reads (s : String) :=
  match lexAll s with
  | .ok t => (Read.declaration t).isSome
  | .error _ => false

def descriptor (actual : String) :=
  "class GrossBuffer extends ArrayBuffer {constructor(){super(..." ++ actual ++
  ");if(throwOnGrossBufferConstruction){throw new Test262Error('reentry');}}" ++
  "static get [Symbol.species](){throw new Test262Error('wrong getter');}}"

example : reads (descriptor "arguments") = true := by kernel_rfl
example : reads (descriptor "args") = false := by kernel_rfl

#print axioms JsProof.Test262.TypedCtorSubclass.passBoth
#print axioms JsProof.Test262.TypedCtorSubclass.created
#print axioms JsProof.Test262.TypedCtorSubclass.spread
end JsProof.Test262.TypedCtorSubclass.Checks
