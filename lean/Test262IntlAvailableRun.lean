import Test262IntlAvailableRead
import Test262IntlAvailableSite
import Test262IntlAvailableResult
import Test262IntlSupportedListsRows

/-!
Certificate over all resolutions and singleton support results
meeting the explicit premises. There is no fixed locale list or
static equation about an engine's current language data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlAvailable
open Values Objects


open Intl.Filter (Choice noArguments)
open Intl.Options (Each each)
open IntlSupportedLists (chosen label)
open IntlSupportedDefault (creates)

def choices : List Objects.Value := [Choice.lookup.property,Choice.fit.property]
def Matched (v : Objects.Value) :=
  ∃ c, label v = some c ∧ c ≠ .absent ∧ c.property = v ∧ Claim c true

theorem matched : ∀ v, chosen v = true → Matched v := by
  intro v ok
  obtain ⟨c,eq,explicit,read,_⟩ := IntlSupportedLists.used v ok
  exact ⟨c,eq,explicit,read,claim _ _⟩

def verify (helpers : Bool) : Program → Bool
  | .direct s _ _ => !helpers && creates s
  | _ => helpers

def Roster := IntlSupportedLists.Helper ∧ ∀ s ∈ IntlConstruction.roster, Site s

def Passed (helpers : Bool) : Program → Prop
  | .direct s _ arrayTest => helpers = false ∧ Site s ∧ Claim .absent true ∧
    (arrayTest = true → Intl.Filter.EmptyResult noArguments noArguments .undef .absent)
  | .single => helpers = true ∧ Roster ∧ Claim .absent false
  | .both => helpers = true ∧ Roster ∧ Each choices chosen Matched

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | direct s typeTest arrayTest =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,site ok.2,claim _ _,fun _ => Intl.Filter.missing⟩
  | single => exact ⟨ok,⟨IntlSupportedLists.helper,every_site⟩,claim _ _⟩
  | both => exact ⟨ok,⟨IntlSupportedLists.helper,every_site⟩,each rfl matched⟩
end JsProof.Test262.IntlAvailable
