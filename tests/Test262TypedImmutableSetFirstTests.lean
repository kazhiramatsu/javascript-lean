import Test262TypedImmutableSetFirst

set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TypedImmutableSetFirst.Examples
open TypedImmutableSet

def one : Row := ⟨.number .second,.first⟩
def probe : Row := ⟨.spy,.first⟩
def entries := [one,one,one,probe,one,one,one,outOfBounds,one]

example : atFailure 7 entries = true := by kernel_rfl
example : atFailure 6 entries = false := by kernel_rfl
example : atFailure 8 entries = false := by kernel_rfl
example : atFailure 1 [one,⟨.number .ten,.text [48]⟩] = false := by kernel_rfl
example : atFailure 1 [one,⟨.string .ten,.text [49]⟩] = false := by kernel_rfl
example : prior 7 [] entries = trace := by kernel_rfl
example : prior 7 [] entries ≠ [note 7] := by intro h;cases h

#print axioms JsProof.Test262.TypedImmutableSetFirst.diagnostic
#print axioms JsProof.Test262.TypedImmutableSetFirst.Stops.unique
#print axioms JsProof.Test262.TypedImmutableSetFirst.out_of_bounds
end JsProof.Test262.TypedImmutableSetFirst.Examples
