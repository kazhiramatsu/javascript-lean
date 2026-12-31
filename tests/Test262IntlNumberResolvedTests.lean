import Test262IntlNumberResolved

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.IntlNumberResolved.Tests
open Objects.Intl.Options (ascii)

example : Passed ⟨expected⟩ := verified (by kernel_rfl)
example : verify ⟨expected.drop 1⟩ = false := by kernel_rfl
example : verify ⟨expected ++ [(ascii "notation",true)]⟩ = false := by kernel_rfl
example : verify ⟨expected.map fun (k,v) => (k,if k = ascii "currency" then true else v)⟩ =
    false := by kernel_rfl
example : validSystem [ascii "thai",ascii "latn"] (ascii "latn") = true := by kernel_rfl
example : validSystem [ascii "finance"] (ascii "finance") = false := by kernel_rfl
example : validSystem [ascii "thai"] (ascii "latn") = false := by kernel_rfl
example {xs} (h : ascii "latn" ∈ xs) : validSystem xs (ascii "latn") = true := latin h
example (s : Values.Text) (p q : Objects.Intl.ResultTable.Payload)
    (good : Objects.Intl.PrototypeTaint.accepted s = true) :
    ∃ t, IntlPluralProperties.Checked 14 (asProbes (after s p q)) (requests s order) t ∧
      t.node 17 = some (record s q) :=
  (executed (Objects.Intl.PrototypeTaint.recognized good) p q).checked
end JsProof.Test262.IntlNumberResolved.Tests

#print axioms JsProof.Test262.IntlNumberResolved.passBoth
#print axioms JsProof.Test262.IntlNumberResolved.verified
