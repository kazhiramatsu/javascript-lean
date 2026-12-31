import Test262IntlRelativeResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IntlRelativeResult.Tests
open Objects.Intl.Options (ascii)
def test (n : Nat) (digit tail : String) : Program :=
  ⟨n,[(ascii "type",ascii "literal"),(ascii "value",ascii "in ")],
    [(ascii "type",ascii "integer"),(ascii "value",ascii digit),(ascii "unit",ascii "second")],
    [(ascii "type",ascii "literal"),(ascii "value",ascii tail)]⟩

example : Passed (test 8 "8" " seconds") := verified (by kernel_rfl)
example : Passed (test 1 "1" " second") := verified (by kernel_rfl)
example : verify (test 1 "1" " seconds") = false := by kernel_rfl
example : verify (test 5 "4" " seconds") = false := by kernel_rfl
example : verify (test 0 "0" " seconds") = false := by kernel_rfl
example : verify {test 6 "6" " seconds" with first := []} = false := by kernel_rfl
example : verify {test 9 "9" " seconds" with middle :=
  [(ascii "type",ascii "integer"),(ascii "value",ascii "9")]} = false := by kernel_rfl

def synthetic (idx : Nat) (flag : String) : Bool :=
  let text := "verifyProperty(parts[1], 'kind', {value:'day', writable: true, enumerable: true, configurable: " ++ flag ++ ",});"
  match lexAll text with
  | .ok ts => (field idx ts).isSome
  | _ => false

example : synthetic 1 "true" = true := by kernel_rfl
example : synthetic 0 "true" = false := by kernel_rfl
example : synthetic 1 "false" = false := by kernel_rfl
end JsProof.Test262.IntlRelativeResult.Tests

#print axioms JsProof.Test262.IntlRelativeResult.passBoth
#print axioms JsProof.Test262.IntlRelativeResult.verified
