import Test262Reflexivity
import Test262TypedOfEdit

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedOfEdit.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source (first : String) : String :=
  "let rab=new ArrayBuffer(3,{maxByteLength:6});let ta=new Int8Array(rab);let one={valueOf(){rab.resize(0);return 8;}};let two={valueOf(){rab.resize(3);return 6;}};assert.sameValue(ta.length,3);assert.sameValue(ta[0],0);assert.sameValue(ta[1],0);assert.sameValue(ta[2],0);let result=Int8Array.of.call(function(){return ta;},one,two,5);assert.sameValue(result,ta);assert.sameValue(ta.length,3);assert.sameValue(ta[0]," ++ first ++
  ");assert.sameValue(ta[1],6);assert.sameValue(ta[2],5);"

example : accepts (source "0") = true := by kernel_rfl
example : accepts (source "8") = false := by kernel_rfl

def acceptsEffect (src : String) :=
  match lexAll src with
  | .error _ => false
  | .ok ts => (Read.effect "item" ts).isSome

example : acceptsEffect "let item={valueOf(){rab.resize(0);return 7;}};" = true := by kernel_rfl
example : acceptsEffect "let item={valueOf(){rab.resize(0);return\n7;}};" = false := by kernel_rfl
example : verify ⟨3,6,⟨0,8⟩,⟨3,6⟩,5,[0,0,0],[0,6,0]⟩ = false := by kernel_rfl
example : verify ⟨3,6,⟨0,8⟩,⟨3,6⟩,5,[0,0,0],[0,6,5]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.TypedOfEdit.passBoth
#print axioms JsProof.Test262.TypedOfEdit.written
#print axioms JsProof.Test262.TypedOfEdit.changes
#print axioms JsProof.Test262.TypedOfEdit.skipped
end JsProof.Test262.TypedOfEdit.Checks
