import Test262Reflexivity
import Test262TypedRABCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABCopy.Checks
open Objects Values



open TypedArrays.Ranges (copy25 copy26 copy agrees26)

-- Old callers with a valid end index on a stable buffer see both rules agree.
example (v : TypedArrays.View) (h : DataViews.Bytes) (n a b c : Nat) (endOK : c ≤ n) :
    copy25 v (.make n a b c) n h = copy26 v (.make n a b c) n h :=
  unchanged v endOK h

-- For all refreshed lengths the old placement operation is extensionally
-- equivalent to the 2026 copy, even when the order of writes changes.
example (v : TypedArrays.View) (c : ArrayRange.Copy) (n : Nat)
    (h : DataViews.Bytes) (b i : Nat) : copy v c n h b i = copy26 v c n h b i :=
  (agrees26 ..).symm

example : Scenario.check {shorter with actions:=[.assign,.returned ⟨.target,1,none⟩ newResult]}
    = true := by kernel_rfl
example : Scenario.check {shorter with actions:=[.assign,.returned ⟨.target,1,none⟩ oldResult]}
    = false := by kernel_rfl

def failAt (n : Nat) : Scenario :=
  ⟨true,false,1,2,[.throws ⟨.first,1,some n⟩]⟩
example : (failAt 4).check = true := by kernel_rfl
-- Empty initial copy skips revalidation, even if a conversion shrank the buffer.
example : (failAt 2).check = false := by kernel_rfl
example : Scenario.check {shorter with fixed:=true,actions:=[.throws ⟨.target,0,none⟩,.throws ⟨.target,0,none⟩]} = false := by kernel_rfl

def growth : Scenario := ⟨false,true,7,0,[.assign,.returned ⟨.target,3,none⟩
  ([3,1,2,3,4,5,0].map sequence)]⟩
example : growth.check = true := by kernel_rfl

def annotated (s : String) :=
  match lexAll s with
  | .ok t => (Read.message t).isSome
  | _ => false
example : annotated ",ctor.name+' report');" = true := by kernel_rfl
example : annotated ",ctor.name+log());" = false := by kernel_rfl
example : (grouped [.scenario shorter]).isSome = false := by kernel_rfl
example : (grouped [.helper,.scenario shorter]).isSome = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABCopy.Staged.passBoth
#print axioms JsProof.Test262.TypedRABCopy.reachable
#print axioms JsProof.Test262.TypedRABCopy.unchanged
#print axioms JsProof.Objects.TypedArrays.Ranges.agrees26
end JsProof.Test262.TypedRABCopy.Checks
