import Test262Reflexivity
import Test262TypedRABSlice

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABSlice.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "for(let ctor of ctors){\n  const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);\n  const lengthTracking=new ctor(rab);\n  for(let i=0; i<3; ++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,i+1);}\n  const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 8;}};\n  assert.compareArray(ToNumbers(lengthTracking.slice(0,evil)),[1,0,0]);\n  assert.compareArray(ToNumbers(lengthTracking.slice(0,evil)),[1]);\n  assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);\n}"
example : accepts source = true := by kernel_rfl

def copied (values : List Nat) : Query :=
  ⟨.first .omitted,some (values.map fun n => .number (.ofNat n))⟩
def decline (qs : List Query) : Piece := ⟨3,false,3,⟨1,.ofNat 0⟩,qs,1⟩
def gone (start : Nat) (q : Option (List Datum)) : Piece :=
  ⟨3,true,0,⟨1,.ofNat start⟩,[⟨.first .omitted,q⟩],1⟩

example : (decline [copied [1,0,0],copied [1]]).verify = true := by kernel_rfl
example : (decline [copied [1,2,3]]).verify = false := by kernel_rfl
example : (decline [copied [1]]).verify = false := by kernel_rfl
example : (decline [copied [1,0,0],copied [1,0,0]]).verify = false := by kernel_rfl
example : (gone 1 none).verify = true := by kernel_rfl
example : (gone 3 none).verify = false := by kernel_rfl
example : (gone 3 (some [])).verify = true := by kernel_rfl

#print axioms JsProof.Objects.TypedArrays.Window.FreshCopy.read
#print axioms JsProof.Objects.TypedArrays.Window.FreshCopy.preserves
#print axioms JsProof.Test262.TypedRABSlice.invoked
#print axioms JsProof.Test262.TypedRABSlice.fetched
#print axioms JsProof.Test262.TypedRABSlice.observed
#print axioms JsProof.Test262.TypedRABSlice.steps
#print axioms JsProof.Test262.TypedRABSlice.Staged.passBoth
end JsProof.Test262.TypedRABSlice.Checks
