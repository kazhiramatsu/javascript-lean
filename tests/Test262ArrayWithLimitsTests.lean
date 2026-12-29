import Test262Reflexivity
import Test262ArrayWithLimits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayWithLimits.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false


example : accepts "[4,5].with(-2,9);assert.throws(RangeError,function(){[1].with(-(2**53)-4,0);});" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,function(){[2].with(2**53+1,1);});" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,function(){[2].with(-2**53-1,1);});" = false := by kernel_rfl
example : accepts "[].with(0,1);assert.throws(RangeError,function(){[].with(2**53+1,2);});" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,function(){[2].with(-1,1);});assert.throws(RangeError,function(){[].with(2**53+1,2);});" = false := by kernel_rfl

def adjusted (neg : Bool) : Call :=
  ⟨[none,none,none],.power neg 2,.ofNat 4,true⟩

def choose (n : Nat) : Objects.Compound.Power.Engine := fun _ _ => .ofNat n

example : (adjusted true).Condition (choose 2) :=
  fun _ => ⟨(Number.ofNat 4).negate,by kernel_rfl,by unfold Call.outside; kernel_rfl⟩

example : (adjusted false).Condition (choose 1) :=
  fun _ => ⟨Number.ofNat 3,by kernel_rfl,by unfold Call.outside; kernel_rfl⟩

theorem counter : ¬ (adjusted true).Condition (choose 1) := by
  intro ok
  obtain ⟨n,eval,miss⟩ := ok rfl
  have value : (adjusted true).idx.eval (TypedPowerLimit.answer (choose 1)) =
      some (Number.ofNat 3).negate := by kernel_rfl
  have hit : ArrayRange.index (adjusted true).xs.length
      (ArraySearch.truncate (Number.ofNat 3).negate) = some 0 := by kernel_rfl
  rw [value] at eval
  cases eval
  rw [Call.outside,hit] at miss
  cases miss

#print axioms JsProof.Test262.ArrayWithLimits.passBoth
#print axioms JsProof.Test262.ArrayWithLimits.Checks.counter
#print axioms JsProof.Test262.ArrayWithLimits.Located.error_iff

end JsProof.Test262.ArrayWithLimits.Checks
