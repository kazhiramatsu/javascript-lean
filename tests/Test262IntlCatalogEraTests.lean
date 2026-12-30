import Test262Reflexivity
import Test262IntlCatalogEra

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCatalogEra.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Catalogue.Era

example : canon (ascii "ethiopic-amete-alem") = ascii "ethioaa" := by kernel_rfl
example : canon (ascii "islamicc") = ascii "islamic-civil" := by kernel_rfl
example : verify ⟨table⟩ = false := by kernel_rfl
example : verify ⟨engine⟩ = false := by kernel_rfl
example : verify ⟨expected⟩ = true := by kernel_rfl
example : Intl.Catalogue.supported (ascii "islamic-rgsa") expected = false := by kernel_rfl
example : Intl.Catalogue.supported (ascii "islamic-rgsa") engine = true := by kernel_rfl
example : Intl.Catalogue.Era.compare engine expected = false := distinct.failed

example : parse [] = none := rfl
#print axioms JsProof.Test262.IntlCatalogEra.passBoth
end JsProof.Test262.IntlCatalogEra.Checks
