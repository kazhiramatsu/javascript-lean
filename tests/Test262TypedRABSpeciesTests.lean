import Test262Reflexivity
import Test262TypedRABSpecies

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABSpecies.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "for(let ctor of ctors){\n  const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\n  const taWrite=new ctor(rab);\n  for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,7);}\n  let resizeWhenConstructorCalled=false;\n  class MyArray extends ctor {constructor(...params){super(...params);if(resizeWhenConstructorCalled){rab.resize(1*ctor.BYTES_PER_ELEMENT);}}};\n  const lengthTracking=new MyArray(rab);resizeWhenConstructorCalled=true;\n  const a=lengthTracking.slice(0,2);\n  assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);\n  assert.sameValue(a.length,2);assert.compareArray(ToNumbers(a),[7,0]);\n}"
example : accepts source = true := by kernel_rfl

def cross (n : Nat) (tail : List Nat) : Cross :=
  ⟨n,listed 8,tail.map (fun i => .number (.ofNat i))⟩

example : (cross 3 [65535,0,0,0]).valid = true := by kernel_rfl
example : (cross 3 [65535,255,0,0]).valid = false := by kernel_rfl
example : (cross 5 [65535,65535,0,0]).valid = true := by kernel_rfl
example : (cross 5 [65535,65535,65280,0]).valid = false := by kernel_rfl
example : (cross 8 [65535,65535,65535,65535]).valid = true := by kernel_rfl
example : (Scenario.mk 3 none 2 true .full none).valid = true := by kernel_rfl
example : (Scenario.mk 3 none 2 false .full none).valid = false := by kernel_rfl
example : (Scenario.mk 3 none 3 true .full none).valid = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABSpecies.choice
#print axioms JsProof.Test262.TypedRABSpecies.forwarded
#print axioms JsProof.Test262.TypedRABSpecies.created
#print axioms JsProof.Test262.TypedRABSpecies.executed
#print axioms JsProof.Test262.TypedRABSpecies.filled
#print axioms JsProof.Test262.TypedRABSpecies.outputWord
#print axioms JsProof.Test262.TypedRABSpecies.partialCase
#print axioms JsProof.Test262.TypedRABSpecies.Staged.passBoth
end JsProof.Test262.TypedRABSpecies.Checks
