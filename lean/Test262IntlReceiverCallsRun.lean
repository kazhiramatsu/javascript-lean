import Test262IntlReceiverCallsOuter
import Test262IntlReceiverCallsRead

/-!
The verification condition quantifies over both legacy modes, any
continuation and any result of interpreting the local date strings.
Each assertion catches precisely TypeError on an unchanged heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects


def verify : Program → Bool
  | .getter a => accessor a
  | .single a xs => callbacks true a (xs.map Target.value)
  | .nested a b xs => nested a b (xs.map Target.value)
  | .calls a d tests => captured a && decide (d.isSome = a.hasDates) &&
      !tests.isEmpty && tests.all (checked a)

structure Series (a : API) (d : Inputs) (tests : List Attempt) : Prop where
  selected : Captured a
  dates : d.isSome = a.hasDates
  clocks : ∀ (host : Time) (now : Dates.CallNow.Reading),
    let values := readings d host now
    Times a values.1 values.2
  nonempty : tests.isEmpty = false
  every : ∀ t ∈ tests, Attempted a t

def Passed : Program → Prop
  | .getter a => AbruptGet a
  | .single a xs => Walk true a (xs.map Target.value)
  | .nested a b xs => Twice a b (xs.map Target.value)
  | .calls a d tests => Series a d tests

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | getter a => exact failure ok
  | single a xs => exact walk ok
  | nested a b xs => exact twice ok
  | calls a d tests =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨capture ok.1.1.1,of_decide_eq_true ok.1.1.2,fun _ _ => times ..,ok.1.2,
      fun _ member => attempt ((Values.checked_all _ _).mp ok.2 _ member)⟩
end JsProof.Test262.IntlReceiverCalls
