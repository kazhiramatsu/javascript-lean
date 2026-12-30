import Test262IntlCatalogKeysRead
import ObjectIntlCatalogKeyReturn
import ObjectIntlCatalogKeyReject

/-!
No exact locale data required. The calendar list used by all
three calls can be any fixed array-sized list of strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogKeys
open Values Objects


open Intl.Catalogue.Keys
open Values (Text)

def verify (helpers : Bool) : Program → Bool
  | .coerce => helpers
  | .invalid xs => !helpers && xs.all invalid

def Passed (helpers : Bool) : Program → Prop
  | .coerce => helpers = true ∧ ∀ xs : List Text, xs.length ≤ Arrays.maxLength → Traced xs
  | .invalid xs => helpers = false ∧ ∃ t, Run root xs t

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | coerce => exact ⟨ok,traced⟩
  | invalid xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,run ok.2 []⟩

end JsProof.Test262.IntlCatalogKeys
