import Test262Reflexivity
import Test262TypedRABRestored

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABRestored.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def membership (neg : String) : String :=
  "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,3*ctor.BYTES_PER_ELEMENT);const array=new ctor(rab,0,2);for(let i=0;i<2;++i){assert(i in array);}rab.resize(0);for(let i=0;i<2;++i){assert(" ++ neg ++
  "(i in array));}rab.resize(2*ctor.BYTES_PER_ELEMENT);for(let i=0;i<2;++i){assert(i in array);}rab.resize(3*ctor.BYTES_PER_ELEMENT);for(let i=0;i<2;++i){assert(i in array);}}"

example : accepts (membership "!") = true := by kernel_rfl
example : accepts (membership "") = false := by kernel_rfl
example : verify ⟨5,7,5,some 7⟩ = false := by kernel_rfl
example : verify ⟨5,4,0,none⟩ = false := by kernel_rfl
example : verify ⟨2,3,0,some 7⟩ = true := by kernel_rfl
example : (punctuation false '`' (bytes "${ctor()} array fails within-bounds read`")).isSome =
    false := by kernel_rfl

theorem erased : value 2 3 = 0 := by kernel_rfl
theorem kept : value 2 1 = 1 := by kernel_rfl

#print axioms JsProof.Test262.TypedRABRestored.passBoth
#print axioms JsProof.Test262.TypedRABRestored.ignored
#print axioms JsProof.Test262.TypedRABRestored.Checks.erased
#print axioms JsProof.Test262.TypedRABRestored.Checks.kept
end JsProof.Test262.TypedRABRestored.Checks
