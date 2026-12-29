import Test262Reflexivity
import Test262TypedRABWindowStage

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABWindow.Checks

def views : IteratorRegrow.Views :=
  ⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩

def checked (n : Nat) (source : String) : Bool :=
  match read source with
  | some (.stmt (.observe q)) => test views ⟨n,fun i => i+2⟩ q
  | _ => false

example : checked 1 "assert.throws(TypeError,()=>{fixedLength.slice();});" = true := by kernel_rfl
example : checked 1 "assert.compareArray(ToNumbers(fixedLength.slice()),[]);" = false := by kernel_rfl
example : checked 1 "assert.compareArray(ToNumbers(fixedLength.subarray(0)),[]);" = true := by kernel_rfl
example : checked 1 "assert.throws(TypeError,()=>{fixedLength.subarray(0);});" = false := by kernel_rfl
example : checked 1 "assert.compareArray(ToNumbers(fixedLengthWithOffset.subarray(0)),[]);" = true := by kernel_rfl
example : checked 0 "assert.throws(RangeError,()=>{fixedLengthWithOffset.subarray(0);});" = true := by kernel_rfl
example : checked 0 "assert.throws(RangeError,()=>{lengthTrackingWithOffset.subarray(0);});" = true := by kernel_rfl
example : checked 0 "assert.throws(RangeError,()=>{lengthTracking.subarray(0);});" = false := by kernel_rfl
example : checked 2 "assert.compareArray(ToNumbers(lengthTracking.subarray(-1)),[3]);" = true := by kernel_rfl
example : checked 2 "assert.compareArray(ToNumbers(lengthTracking.subarray(-1)),[2]);" = false := by kernel_rfl
example : checked 2 "assert.compareArray(ToNumbers(lengthTracking.subarray(0,2)),[2,3]);" = false := by kernel_rfl
example : checked 2 "const fixedLengthSlice=fixedLength.slice();assert.compareArray(ToNumbers(fixedLengthSlice),[2,3]);assert(!fixedLengthSlice.buffer.resizable);" = true := by kernel_rfl
example : checked 2 "const fixedLengthSlice=fixedLength.slice();assert.compareArray(ToNumbers(fixedLengthSlice),[2,3]);assert(fixedLengthSlice.buffer.resizable);" = false := by kernel_rfl

def save : Query := ⟨.save,.tracking,.subarray,.ofNat 0,[]⟩
def len : Query := ⟨.savedLength 2,.tracking,.subarray,.ofNat 0,[]⟩
def priorValues : Query := ⟨.savedValues,.tracking,.slice,.ofNat 0,[]⟩

example : legal blank [.observe save,.observe len] = true := by kernel_rfl
example : legal blank [.observe len,.observe save] = false := by kernel_rfl
example : legal blank [.observe save,.observe save] = false := by kernel_rfl
example : legal blank [.observe save,.observe priorValues] = false := by kernel_rfl
example : legal blank [.observe {save with method:=.slice},.observe priorValues] = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABWindow.issued
#print axioms JsProof.Test262.TypedRABWindow.outside
#print axioms JsProof.Test262.TypedRABWindow.aliases
#print axioms JsProof.Test262.TypedRABWindow.copied
#print axioms JsProof.Test262.TypedRABWindow.shifted
#print axioms JsProof.Test262.TypedRABWindow.compared
#print axioms JsProof.Test262.TypedRABWindow.refetched
#print axioms JsProof.Test262.TypedRABWindow.performed
#print axioms JsProof.Test262.TypedRABWindow.rejected
#print axioms JsProof.Test262.TypedRABWindow.steps
#print axioms JsProof.Test262.TypedRABWindow.passBoth
#print axioms JsProof.Test262.TypedRABWindow.Staged.passBoth

end JsProof.Test262.TypedRABWindow.Checks
