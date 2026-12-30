import Test262IntlDateMirrorRead
import Test262IntlDisplayRealm
import ObjectIntlDateMirrorVisit

/-!
The script comparison is conditional on a single negative named-zone lookup. No date formatting or localized message is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateMirror
open Values Objects


open Intl.DateMirror
def verify (_ : Program) := IntlDisplay.available .dateTime

structure Passed (_ : Program) : Prop where
  allocation : IntlDisplay.Instance .dateTime
  table : Intl.DateReceiver.Loaded
  count : schedule.length = 24
  effects : ∀ r : Registry, ¬ r.has (Intl.Options.ascii "invalid") → ∀ proto,
    Visits r proto schedule initial

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨IntlDisplay.instanceOf ok,Intl.DateReceiver.loaded,rfl,fun _ => complete⟩
end JsProof.Test262.IntlDateMirror
