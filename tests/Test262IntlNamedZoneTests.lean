import Test262IntlNamedZone

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNamedZone.Tests
open Objects
open Intl.NamedZone
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)


example : select .identifier (ascii "eTC/gMt") table = some (ascii "Etc/GMT") :=
  by kernel_rfl
example : select .primary (ascii "eTC/gMt") table = some (ascii "UTC") :=
  by kernel_rfl
example : select .identifier (ascii "eTC/gMt") table ≠ select .primary (ascii "Etc/GMT") table :=
  by decide +kernel
example : eligible .legacy (ascii "ACT") = true := by kernel_rfl
example : eligible .legacy (ascii "GMT") = false := by kernel_rfl
example : eligible .bad [97,305,98] = true := by kernel_rfl
example : eligible .bad (ascii "+07:00") = false := by kernel_rfl
example : eligible .links (ascii "Australia/Sydney") = false := by kernel_rfl
example : other .legacy (ascii "ACT") = some (ascii "Australia/Darwin") := by kernel_rfl
example : eligible .utc (ascii "UtC") = true := by kernel_rfl
example : eligible .utc (ascii "Etc/UTC") = false := by kernel_rfl
def mixed : Program := ⟨.utc,[⟨ascii "utC",none⟩,⟨ascii "UTC",none⟩]⟩
example : Passed .standard mixed := verified (by kernel_rfl)
example : verify .proposal mixed = false := by kernel_rfl
example : verify .legacy ⟨.legacy,[]⟩ = false := by kernel_rfl
example : verify .proposal ⟨.etc,[⟨ascii "GMT",none⟩,⟨ascii "Etc/GMT",none⟩,⟨ascii "UTC",none⟩]⟩ =
    false := by kernel_rfl
example (ys) : First .etc 0 (ascii "Etc/GMT"::ys)
    (.failure 0 (ascii "Etc/GMT") (some (ascii "Etc/GMT")) (some UTC)) :=
  .stop (by decide +kernel)
example (ys) : First .legacy 0 (ascii "ACT"::ys)
    (.failure 0 (ascii "ACT") none (some (ascii "Australia/Darwin"))) :=
  .stop (by decide +kernel)

end JsProof.Test262.IntlNamedZone.Tests

#print axioms JsProof.Test262.IntlNamedZone.passBoth
#print axioms JsProof.Test262.IntlNamedZone.verified
#print axioms JsProof.Objects.Intl.NamedZone.agreement
#print axioms JsProof.Objects.Intl.NamedZone.caseIndependent
#print axioms JsProof.Objects.Intl.NamedZone.instantiated
#print axioms JsProof.Objects.Intl.NamedZone.different
