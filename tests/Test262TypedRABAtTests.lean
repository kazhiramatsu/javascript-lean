import Test262Reflexivity
import Test262TypedRABAt

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABAt.Checks

def views : IteratorRegrow.Views :=
  ⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩

def checked (n : Nat) (raw : String) : Bool :=
  match read raw with
  | some (.action (.observe q)) => test views ⟨n,fun i => i⟩ q
  | _ => false

example : checked 1 "assert.throws(TypeError,()=>{TypedArrayAtHelper(fixedLength,-1);});" = true := by kernel_rfl
example : checked 1 "assert.throws(TypeError,()=>{TypedArrayAtHelper(lengthTrackingWithOffset,-1);});" = false := by kernel_rfl
example : checked 1 "assert.sameValue(TypedArrayAtHelper(lengthTrackingWithOffset,-1),undefined);" = true := by kernel_rfl
example : checked 1 "assert.sameValue(TypedArrayAtHelper(fixedLength,-1),undefined);" = false := by kernel_rfl
example : checked 3 "assert.sameValue(TypedArrayAtHelper(lengthTracking,-1),2);" = true := by kernel_rfl
example : checked 3 "assert.sameValue(TypedArrayAtHelper(lengthTracking,-1),1);" = false := by kernel_rfl
example : (read "function TypedArrayAtHelper(ta,index){const result=ta.at(index);return\nConvert(result);}").isNone = true := by kernel_rfl
example : (read "function TypedArrayAtHelper(ta,index){const result=Array.prototype.at.call(ta,index);return Convert(result);}").isNone = true := by kernel_rfl

def adjusted : IteratorAt.Shrink := ⟨4,false,1,.ofNat 3,.undef⟩
example : ∀ le e, Ordered adjusted le e := ordered (by kernel_rfl)
example : ({adjusted with wanted:=.null}).check = false := by kernel_rfl
example : ({adjusted with relative:=.ofNat 0}).check = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABAt.ordered
#print axioms JsProof.Test262.TypedRABAt.rechecked
#print axioms JsProof.Test262.TypedRABAt.inspected
#print axioms JsProof.Test262.TypedRABAt.sound
#print axioms JsProof.Test262.TypedRABAt.passBoth
#print axioms JsProof.Test262.TypedRABAt.Staged.passBoth
end JsProof.Test262.TypedRABAt.Checks
