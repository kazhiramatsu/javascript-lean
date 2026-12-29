import Test262Reflexivity
import Test262TypedRABResultStage

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABResult.Checks

def views : IteratorRegrow.Views :=
  ⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩

def checked (op : Operation) (n : Nat) (source : String) : Bool :=
  match read source with
  | some (.stmt (.observe q)) => test [op] views ⟨n,fun i => i⟩ q
  | _ => false

example : checked .mapping 2 "assert.compareArray(MapGathering(fixedLength),[0,1]);" = true := by kernel_rfl
example : checked .mapping 2 "assert.compareArray(MapGathering(fixedLength),[1,2]);" = false := by kernel_rfl
example : checked .mapping 0 "assert.throws(TypeError,()=>{MapGathering(fixedLength);});" = true := by kernel_rfl
example : checked .mapping 0 "assert.compareArray(MapGathering(lengthTracking),[]);" = true := by kernel_rfl
example : checked .mapping 0 "assert.compareArray(MapGathering(fixedLength),[]);" = false := by kernel_rfl
example : checked .filtering 2 "assert.compareArray(ToNumbers(fixedLength.filter(isEven)),[0]);" = true := by kernel_rfl
example : checked .filtering 2 "assert.compareArray(ToNumbers(fixedLength.filter(isEven)),[0,1]);" = false := by kernel_rfl
example : checked .filtering 2 "assert.compareArray(fixedLength.filter(isEven),[0]);" = false := by kernel_rfl
example : checked .filtering 1 "assert.throws(TypeError,()=>{fixedLength.filter(isEven);});" = true := by kernel_rfl
example : cell true (.big 11) = true := by kernel_rfl
example : cell true (.big 12) = false := by kernel_rfl
example : cell false (.big 11) = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABResult.eleven
#print axioms JsProof.Test262.TypedRABResult.stored
#print axioms JsProof.Test262.TypedRABResult.gathered
#print axioms JsProof.Test262.TypedRABResult.invoked
#print axioms JsProof.Test262.TypedRABResult.emitted_cell
#print axioms JsProof.Test262.TypedRABResult.mapped_read
#print axioms JsProof.Test262.TypedRABResult.timing
#print axioms JsProof.Test262.TypedRABResult.written
#print axioms JsProof.Test262.TypedRABResult.ordered
#print axioms JsProof.Test262.TypedRABResult.inspected
#print axioms JsProof.Test262.TypedRABResult.passBoth
#print axioms JsProof.Test262.TypedRABResult.Staged.passBoth
end JsProof.Test262.TypedRABResult.Checks
