import Test262Reflexivity
import Test262IntlDateReceiver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateReceiver.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateReceiver
example : verify .nonfinite = true := rfl
example : verify .foreign = true := rfl
example : (after 8 .method).heap.extra = 9 := rfl
example : (after 8 .string).heap.extra = 8 := rfl
example : run .all (after 8 .method) (.object 1) [.undef] (fun _ _ _ _ _ => none) =
    some (.typeError,after 8 .method) := rfl
example : run .date (allocated (before 0) 0 .invalid) (.object 3) [.undef]
    (fun _ _ _ _ _ => none) = some (.normal invalid,allocated (before 0) 0 .invalid) := rfl
example : run .time (allocated (before 0) 0 (.finite 5)) (.object 3) [.undef]
    (fun _ _ _ _ _ => none) = none := rfl

def partOK (s : String) :=
  match lexAll s with
  | .ok ts => (PromiseMethod.take (Read.pair .all) ts).isSome
  | _ => false
example : partOK "toLocaleString:Date . prototype . toLocaleString" = true := by kernel_rfl
example : partOK "toLocaleString:Date . prototype . toLocaleDateString" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.DateReceiver.afterClip
#print axioms JsProof.Objects.Intl.DateReceiver.clipped
#print axioms JsProof.Test262.IntlDateReceiver.passBoth
end JsProof.Test262.IntlDateReceiver.Checks
