import Test262IntlSupportedShapeRead
import Test262IntlSupportedShapeCases
import Test262IntlSupportedListsHelper

/-!
Keep the two includes separate and require a real service.
Property checks use the English string locale. The comparison
checks cover one string and a nonempty dense literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedShape
open Values Objects


def verify (compares : Bool) : Program → Bool
  | .properties s => !compares && decide (s ≠ .locale)
  | .comparisons s t xs => compares && decide (s ≠ .locale) && legal [t] && !xs.isEmpty && legal xs

def Passed (compares : Bool) : Program → Prop
  | .properties s => compares = false ∧ IntlReject.Exposed s ∧ Operations
  | .comparisons s t xs => compares = true ∧ IntlReject.Exposed s ∧
    Comparison .absent [t] ∧ xs.isEmpty = false ∧ Comparison .lookup xs

theorem verified {compares p} (ok : verify compares p = true) : Passed compares p := by
  cases p with
  | properties s =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    exact ⟨ok.1,IntlSupportedLists.exposed s ok.2,operations⟩
  | comparisons s t xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1.1,IntlSupportedLists.exposed s ok.1.1.1.2,compared _ ok.1.1.2,
      ok.1.2,compared _ ok.2⟩
end JsProof.Test262.IntlSupportedShape
