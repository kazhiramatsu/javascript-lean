import Test262Reflexivity
import Test262TypedRABSpan

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABSpan.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "for (let ctor of ctors) {\n  const rab=CreateRabForTest(ctor);\n  const fixedLength=new ctor(rab,0,3);\n  let evil={valueOf:()=>{rab.resize(2*ctor.BYTES_PER_ELEMENT);return 1;}};\n  assert.compareArray(ToNumbers(fixedLength.subarray(evil,-1)),[2]);\n}"
example : accepts source = true := by kernel_rfl

def clip (endBefore : Bool) (n : Nat) (want : Option (List Datum)) : Piece :=
  ⟨none,none,⟨2,.ofNat n⟩,if endBefore then .first .length else .last (.ofNat 0),want⟩

example : (clip true 1 none).check = true := by kernel_rfl
example : (clip true 1 (some [.number (.ofNat 2)])).check = false := by kernel_rfl
example : (clip false 2 (some [.number (.ofNat 0),.number (.ofNat 2)])).check = true :=
  by kernel_rfl
example : (clip false 2 none).check = false := by kernel_rfl
example : (clip false 3 none).check = true := by kernel_rfl

def before (want : List Datum) : Piece :=
  ⟨some 3,some 1,⟨6,.ofNat 0⟩,.first (.number (.ofNat 1)),some want⟩
example : (before []).check = true := by kernel_rfl
example : (before [.number (.ofNat 0)]).check = false := by kernel_rfl
example : (read "for(let ctor of ctors){}").isNone = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABSpan.prepared
#print axioms JsProof.Test262.TypedRABSpan.transition
#print axioms JsProof.Test262.TypedRABSpan.observed
#print axioms JsProof.Test262.TypedRABSpan.called
#print axioms JsProof.Test262.TypedRABSpan.passBoth
#print axioms JsProof.Test262.TypedRABSpan.Staged.passBoth
end JsProof.Test262.TypedRABSpan.Checks
