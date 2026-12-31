import Test262IntlDateGetters

set_option Elab.async false
set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Objects
namespace DateGetterExamples
open Intl.Options (ascii)
open IntlDateGetters

def sample : Program :=
  ⟨[⟨"timeStyle",.record (ascii "style")⟩,⟨"timeZone",.record (ascii "zone")⟩,
    ⟨"unrelated",.record (ascii "must not run")⟩],[ascii "zone",ascii "style"]⟩

example : Passed sample := verified (by kernel_rfl)
example : verify {sample with expected:=[ascii "style",ascii "zone"]} = false := by kernel_rfl
example : verify {sample with entries:=[⟨"timeStyle",.poison []⟩]} = false := by kernel_rfl

def readOne (source : String) :=
  match lexAll source with
  | .ok tokens => (getter tokens).isSome
  | _ => false

example : readOne "get minute(){actual.push('a');return undefined;}" = true := by kernel_rfl
example : readOne "get second(){actual.push('s');return\nundefined;}" = false := by kernel_rfl
example : readOne "get second(){actual.push('s');return true;}" = false := by kernel_rfl

end DateGetterExamples

#print axioms JsProof.Test262.IntlDateGetters.passBoth
#print axioms JsProof.Test262.IntlDateGetters.verified
