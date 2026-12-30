import Test262Reflexivity
import Test262IntlCompact

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCompact.Checks
open Objects Values
open Intl.Options (ascii)
open Objects.Intl.Compact

example : Intl.GroupDigits.groups .min2 2 [54,53,52,51,50,49] = [[54],[53,52],[51,50,49]] := by kernel_rfl
example : Intl.GroupDigits.groups .min2 3 [54,53,52,51] = [[54,53,52,51]] := by kernel_rfl
example : Intl.GroupDigits.groups .always 3 [54,53,52,51] = [[54],[53,52,51]] := by kernel_rfl
example : power .ja .short 7 = 4 ∧ power .ko .long 3 = 3 := ⟨rfl,rfl⟩
example : power .de .long 3 = 3 ∧ power .de .short 3 = 0 := ⟨rfl,rfl⟩
example : BatchCalls .ja false .long [.finite .n8] [.string [57,56,55,55,19975]] [] :=
  checked (by kernel_rfl)
example : BatchCalls .de false .short [.finite .n5] [.string (ascii "98.765")] [] :=
  checked (by kernel_rfl)
example : BatchCalls .de false .long [.finite .n5] [.string (ascii "99 Tausend")] [] :=
  checked (by kernel_rfl)
example : BatchCalls .en false .long [.finite .n01,.finite .n02]
    [.string (ascii "0.016"),.string (ascii "0.0016")] [] := checked (by kernel_rfl)
example : run .en false .long [.finite .n02] [.string (ascii "0.002")] = none := by kernel_rfl
example : run .de false .long [.finite .n5] [.string (ascii "98.765")] = none := by kernel_rfl
example : choose false true = none := by kernel_rfl
example : verify ⟨true,.en,[]⟩ = false := by kernel_rfl
example : verify ⟨false,.de,[.string (ascii "1")]⟩ = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.GroupDigits.digitOrder
#print axioms JsProof.Objects.Intl.Compact.rendered
#print axioms JsProof.Test262.IntlCompact.received
#print axioms JsProof.Test262.IntlCompact.passBoth
end JsProof.Test262.IntlCompact.Checks
