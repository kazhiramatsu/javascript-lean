import Test262Reflexivity
import Test262ArrayJoinGrowth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayJoinGrowth.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false




def clause (view size answer : String) :=
  "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,"
  ++ "4*ctor.BYTES_PER_ELEMENT);const " ++ view ++ "=new ctor(rab" ++ size
  ++ ");let evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return '/';}};"
  ++ "assert.sameValue(Array.prototype.join.call(" ++ view ++ ",evil),'" ++ answer ++ "');}"

def good := clause "fixedLength" ",0,2" "/" ++ clause "lengthTracking" "" "0/"
example : accepts good = true := by kernel_rfl
example : verify ⟨⟨⟨2,4,1,true⟩,[47],[47]⟩,⟨⟨2,4,1,false⟩,[47],[48]⟩⟩ =
    false := by kernel_rfl
example : check ⟨⟨2,4,3,false⟩,[47],[48,47,48]⟩ = true := by kernel_rfl
example : check ⟨⟨2,4,3,false⟩,[47],[48,47,48,47,48]⟩ = false := by kernel_rfl
example : check ⟨⟨2,4,5,true⟩,[47],[48,47,48]⟩ = false := by kernel_rfl
example : (lexAll "return/*\n*/'/';").toOption.isSome = false := by kernel_rfl
example : (lexAll "()\n=>{}").toOption.isSome = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayJoinGrowth.getLength
#print axioms JsProof.Test262.ArrayJoinGrowth.lift
#print axioms JsProof.Test262.ArrayJoinGrowth.executed
#print axioms JsProof.Test262.ArrayJoinGrowth.passBoth
end JsProof.Test262.ArrayJoinGrowth.Checks
