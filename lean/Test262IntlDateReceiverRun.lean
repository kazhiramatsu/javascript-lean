import Test262IntlDateReceiverRead
import ObjectIntlDateReceiverRows

/-!
A constructor with a non-finite number stores the invalid slot. Direct calls on a foreign value exit before any DateTimeFormat operation or valueOf call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateReceiver
open Values Objects


open Intl.DateReceiver

def verify : Program → Bool
  | .nonfinite => decide (methods.length * badTimes.length = 9)
  | .foreign => decide (methods.length * badReceivers.length = 18)

def Rows : Program → Prop
  | .nonfinite => ∀ x ∈ badTimes, Bad x
  | .foreign => ∀ x ∈ badReceivers, Wrong x

structure Passed (p : Program) : Prop where
  table : Loaded
  calls : ∀ m ∈ methods, Supplied m ∧ Rows p

theorem verified {p} (_ok : verify p = true) : Passed p :=
  ⟨loaded,fun m _ => ⟨loaded.functions m,by cases p;exact clipped;exact rejected⟩⟩

end JsProof.Test262.IntlDateReceiver
