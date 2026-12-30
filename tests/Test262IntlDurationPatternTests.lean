import Test262Reflexivity
import Test262IntlDurationPattern

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationPattern.Checks
open Objects Values

open Intl.Options (ascii)
open Intl.Duration Intl.Duration.Render

def sample (v : Option Styles.Form) : Program :=
  ⟨v,false,[(.years,-9),(.months,-11),(.weeks,-3),(.days,-14),(.hours,-58),
    (.minutes,-5),(.seconds,-8),(.milliseconds,-3),(.microseconds,-4),(.nanoseconds,-10)]⟩

def focus : Program := ⟨some .short,true,[(.minutes,-30),(.hours,0)]⟩
def simple : Program := ⟨none,false,[(.hours,21),(.years,2),(.seconds,7)]⟩

example : verify (sample (some .digital)) = true := by kernel_rfl
example : verify (sample (some .narrow)) = true := by kernel_rfl
example : verify focus = true := by kernel_rfl
example : verify simple = true := by kernel_rfl
example : verify ⟨none,false,[(.years,8),(.hours,-1)]⟩ = false := by kernel_rfl
example : verify ⟨some .digital,false,[(.nanoseconds,-1)]⟩ = false := by kernel_rfl
example : verify ⟨some .digital,false,[]⟩ = false := by kernel_rfl
example : verify ⟨some .digital,false,[(.hours,0),(.seconds,7),(.nanoseconds,40)]⟩ = true :=
  by kernel_rfl

example : Helper.decimal billion (-8003004010) = ascii "-8.00300401" := by kernel_rfl
example : Helper.parsed (ascii "-8.00300401") = some (-8003004010) := by kernel_rfl
-- BigInt division has no negative zero. The helper loses the sign in this case.
example : Helper.decimal billion (-1) = ascii "0.000000001" := by kernel_rfl
example : Read.integer [⟨.minus,false⟩,⟨.number 0,false⟩] = none := by kernel_rfl
example : Read.fields 2 [⟨.word "days",false⟩,⟨.colon,false⟩,⟨.number 3,false⟩,⟨.comma,false⟩,
    ⟨.word "days",false⟩,⟨.colon,false⟩,⟨.number 1,false⟩,⟨.rc,false⟩] = none := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationPattern.passBoth
end JsProof.Test262.IntlDurationPattern.Checks
