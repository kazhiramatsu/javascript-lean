import Test262Reflexivity
import Test262IntlDurationTime

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationTime.Checks
open Objects Values

def row (g : Bool) (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match Read.row g ts with
    | some (_,[]) => true
    | _ => false

def returned (s : String) : Bool :=
  match lexAll s with
  | .error _ => false
  | .ok ts => (Read.returns [.word "v"] ts).isSome

example : row true "seconds: [Number.MAX_SAFE_INTEGER,]," = true := by kernel_rfl
example : row false "seconds:[Number.MAX_SAFE_INTEGER,]," = false := by kernel_rfl
example : row true "days:[Math.ceil(Number.MAX_SAFE_INTEGER/86400),]," = false := by kernel_rfl
example : row false "minutes:[Math.ceil((Number.MAX_SAFE_INTEGER+1)/60),]," = true := by kernel_rfl
example : row false "seconds:[Number.MAX_SAFE_INTEGER+ 1n,]," = false := by kernel_rfl
example : row true "milliseconds: [Number.MAX_SAFE_INTEGER*1e3,nextDown(9007199254740992_000),]," =
  true := by kernel_rfl
example : row true "milliseconds:[Number.MAX_SAFE_INTEGER* 1e6,nextDown(9007199254740992_000),]," =
  false := by kernel_rfl
example : row true "milliseconds:[Number.MAX_SAFE_INTEGER*1e3,nextDown(9007199254740992__000),]," =
  false := by kernel_rfl
example : returned "/*inline*/v;}" = true := by kernel_rfl
example : returned "/*a\nb*/v;}" = false := by kernel_rfl
example : verify ⟨periods,periods.reverse⟩ = false := by kernel_rfl

example : (Formula.literal .micro).compute true =
    some (Number.ofNat (9007199254740992*1000000-1048576)) := by kernel_rfl
example : (Formula.coarse 60).compute false = some (Number.ofNat 150119987579017) := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationTime.passBoth
end JsProof.Test262.IntlDurationTime.Checks
