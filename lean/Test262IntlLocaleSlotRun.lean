import Test262IntlLocaleSlotRead

/-!
Evaluate each parsed constructor, the copied receiver identities,
and both forms of CanonicalizeLocaleList.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleSlot
open Values Objects


open Intl.LocaleSlot (construct evaluate trial planned Trial Output Direct Created)
open Intl.Locales (text)

def verify (helpers : Bool) : Program → Bool
  | .mixed b ys => helpers && decide (evaluate b ys = some true)
  | .patched s t u => !helpers && decide (planned s t u = some true)
  | .copy region co => !helpers && decide (trial region = some true) &&
    decide (trial co = some true)
  | .shape _ s => !helpers && (construct s .unchanged).isSome

def Passed (helpers : Bool) : Program → Prop
  | .mixed b ys => helpers = true ∧ ∃ x y z, Intl.LocaleSlot.Machines b ys x y z
  | .patched s t u => helpers = false ∧ Intl.LocaleSlot.Plan s t u
  | .copy region co => helpers = false ∧ (∃ x y, Intl.LocaleSlot.Copied region x y) ∧
    ∃ x y, Intl.LocaleSlot.Copied co x y
  | .shape _ s => helpers = false ∧ ∃ x, Created s .unchanged x ∧ Direct (text s) .unchanged x

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | mixed b ys =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,Intl.LocaleSlot.machines ok.2⟩
  | patched s t u =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    exact ⟨ok.1,Intl.LocaleSlot.plan ok.2⟩
  | copy r co =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,Intl.LocaleSlot.copied ok.1.2,Intl.LocaleSlot.copied ok.2⟩
  | shape p s =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    cases result : construct s .unchanged with
    | none => rw [result] at ok; cases ok.2
    | some x => exact ⟨ok.1,x,Intl.LocaleSlot.created result,Intl.LocaleSlot.direct _ _ _⟩

end JsProof.Test262.IntlLocaleSlot
