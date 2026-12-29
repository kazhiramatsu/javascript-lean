import Test262Reflexivity
import Test262IteratorZipPadding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipPadding.Checks
open Objects Values



open GeneratorMeta (ascii)

def body : Padding :=
  ⟨ascii "P",ascii "open",ascii "read",ascii "close",
    ["P::Symbol(Symbol.iterator)","open","P::next"].map ascii,ascii "read",ascii "read",
    ["P::return","close"].map ascii⟩
def trial : Program := ⟨2,0,.array body⟩
def missing : Program := {trial with body := .array {body with boundary := []}}

example : schedule trial = [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)] := by kernel_rfl
example : before trial.body = true := by kernel_rfl
example : check trial (0,0) = true := by kernel_rfl
example : check trial (2,1) = true := by kernel_rfl
example : check trial (2,2) = true := by kernel_rfl
example : check missing (2,2) = false := by kernel_rfl
example : check trial (5,6) = true := by kernel_rfl
example : check ⟨1,1,.record [120,121]⟩ (1,2) = true := by kernel_rfl
example : check ⟨1,1,.record [120]⟩ (1,2) = false := by kernel_rfl

def validBound (s : String) :=
  match lexAll s with
  | .ok ts => (Read.bound "n" ts).isSome
  | _ => false

example : validBound "for (var n = 0; n <= 3; ++n) {" = true := by kernel_rfl
example : validBound "for (var n = 0; n < = 3; ++n) {" = false := by kernel_rfl
example : validBound "for (var n = 0; n <= 3; ++k) {" = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorZipPadding.passBoth
#print axioms JsProof.Test262.IteratorZipPadding.grid_covers
#print axioms JsProof.Test262.IteratorZipPadding.checked
#print axioms JsProof.Test262.IteratorZipPadding.invalid_padding
#print axioms JsProof.Test262.IteratorZipPadding.complete
#print axioms JsProof.Objects.Iteration.Zip.padding_end
#print axioms JsProof.Objects.Iteration.Zip.padding_live

end JsProof.Test262.IteratorZipPadding.Checks
