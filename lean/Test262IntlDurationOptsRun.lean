import Test262IntlDurationOptsGate

/-!
For each unit separately prove the full accepted, invalid, and fallback schedule with TwoDigitHours false. Steps can be reused independently of the source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


open Intl.Duration (Axis)

theorem each (k : Axis) : Ran k false := by
  apply ran
  cases k <;> kernel_rfl

inductive Ordered (two : Bool) : List Axis → Prop where
  | done : Ordered two []
  | next : Ran k two → Ordered two ks → Ordered two (k::ks)

theorem checked {two : Bool} (on : gate two = true) (ks : List Axis) : Ordered two ks := by
  cases (gate_iff _).mp on
  induction ks with
  | nil => exact .done
  | cons k _ ih => exact .next (each k) ih

end JsProof.Test262.IntlDurationOpts
