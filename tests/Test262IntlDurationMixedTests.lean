import Test262Reflexivity
import Test262IntlDurationMixed

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationMixed.Checks
open Objects Values


def naive (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match Read.naive ts with
    | some [] => true
    | _ => false

def operand (s : String) :=
  match lexAll s with
  | .error _ => none
  | .ok ts => match Read.number ts with
    | some (x,[]) => some x
    | _ => none

def formula := "let durationSecondsNaive=Math.trunc(duration.milliseconds/1e3+duration.microseconds/"
def check := ");assert.sameValue(Number.isSafeInteger(durationSecondsNaive),false,'Naive approach incorrectly computes duration seconds as out-of-range');"
example : naive (formula ++ "1e6" ++ check) = true := by kernel_rfl
example : naive (formula ++ "1e3" ++ check) = false := by kernel_rfl
example : naive (formula ++ "1e6n" ++ check) = false := by kernel_rfl
example : operand "1_000n" = none := by kernel_rfl
example : operand "4503599627370497_000" = some fixture.ms := by kernel_rfl
example : operand "4503599627370495_000000" = some fixture.us := by kernel_rfl
example : verify ⟨fixture.us,fixture.ms⟩ = false := by kernel_rfl
example : verify ⟨0,0⟩ = false := by kernel_rfl
example : (fixture.ms : Int) < ms := by decide
example : us < (fixture.us : Int) := by decide
example : record.valid = true := by kernel_rfl
example : NumberOps.isSafeInteger (.number large) = false := error
example : NumberOps.isSafeInteger (.number small) = true := safe

#print axioms JsProof.Test262.IntlDurationMixed.passBoth
#print axioms JsProof.Test262.IntlDurationMixed.wrong_limit
end JsProof.Test262.IntlDurationMixed.Checks
