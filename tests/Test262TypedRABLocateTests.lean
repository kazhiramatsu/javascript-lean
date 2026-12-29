import Test262Reflexivity
import Test262TypedRABLocateStage

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABLocate.Checks

open IteratorResize (written)
def views : IteratorRegrow.Views :=
  ⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩

def checked (n : Nat) (source : String) : Bool :=
  match read source with
  | some ⟨.command (.observe q),raises⟩ =>
    (IteratorLocate.resolve [("n2",2)] q).any fun raw => test views (written n) ⟨raw,raises⟩
  | _ => false

example : checked 1 "assert.throws(TypeError,()=>{fixedLength.includes(n2);});" = true := by kernel_rfl
example : checked 1 "assert.throws(TypeError,()=>{fixedLength.includes(n1);});" = false := by kernel_rfl
example : checked 1 "assert(!fixedLength.includes(n2));" = false := by kernel_rfl
example : checked 1 "assert(!lengthTrackingWithOffset.includes(n2));" = true := by kernel_rfl
example : checked 2 "assert(fixedLength.includes(n2,-1));" = true := by kernel_rfl
example : checked 2 "assert.sameValue(fixedLength.lastIndexOf(n2,-2),-1);" = true := by kernel_rfl
example : checked 2 "assert.sameValue(fixedLength.indexOf(n2,2),1);" = false := by kernel_rfl
example : checked 1 "assert.sameValue(lengthTrackingWithOffset.join(),'');" = true := by kernel_rfl
example : checked 1 "assert.sameValue(fixedLengthWithOffset.join(),'');" = false := by kernel_rfl
example : checked 2 "assert.sameValue(fixedLength.join(),'0,2');" = true := by kernel_rfl
example : checked 2 "assert.sameValue(fixedLength.join('-'),'0-2');" = false := by kernel_rfl
example : checked 1 "assert.throws(TypeError,()=>{fixedLength.join();throw 1;});" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABLocate.grouped_sound
#print axioms JsProof.Test262.TypedRABLocate.searched
#print axioms JsProof.Test262.TypedRABLocate.joined
#print axioms JsProof.Test262.TypedRABLocate.inspected
#print axioms JsProof.Test262.TypedRABLocate.sound
#print axioms JsProof.Test262.TypedRABLocate.passBoth
#print axioms JsProof.Test262.TypedRABLocate.Staged.passBoth
end JsProof.Test262.TypedRABLocate.Checks
