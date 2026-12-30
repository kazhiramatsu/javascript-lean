import Test262IntlCatalogShapeParse
import ObjectIntlCatalogShape

/-!
The host supplies sorted, valid locale data. The model verifies
freshness, length, identity, order, uniqueness and subsequent checks
for arbitrary array sizes and every applicable service.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogShape
open Values Objects


open Intl.Catalogue

def need : Program → Bool
  | .zones | .units => true
  | _ => false

def verify (helpers : Bool) (k : Program) := decide (helpers = need k)

def Passed (helpers : Bool) (k : Program) :=
  helpers = need k ∧ ∀ xs, Published k xs → Sorted xs → Conditions k xs →
    (∀ p h, Returned xs p h) ∧ Extra k xs

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p :=
  ⟨of_decide_eq_true ok,fun _ book order facts =>
    ⟨fun _ _ => arrays book order _ _,extra book facts⟩⟩

end JsProof.Test262.IntlCatalogShape
