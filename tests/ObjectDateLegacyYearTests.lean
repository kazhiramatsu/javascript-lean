import ObjectDateLegacyYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace JsProof.Objects.Dates.LegacyYear.Tests

theorem before_epoch : getYear (.finite (-1)) = some (.finite 69) := by kernel_rfl

theorem no_date : getYear .invalid = some .invalid := by kernel_rfl

theorem century : setYear (.finite 0) (.finite 0) = some (.finite (-2208988800000)) := by
  kernel_rfl

theorem from_invalid : setYear .invalid (.finite 71) = some (.finite 31536000000) := by
  kernel_rfl

theorem leap_roll : setYear (.finite 951782400000) (.finite 2001) =
    some (.finite 983404800000) := by kernel_rfl

theorem invalid_input : setYear (.finite 0) .invalid = some .invalid := by kernel_rfl

def w : World Nat := ⟨⟨[{},{}],0⟩,fun i => if i = 0 then some (.finite 3723004) else none⟩

def changed : World Nat :=
  {w.put 0 .invalid with heap := {w.heap with extra := 1}}

def mutate (fail : Bool) : Coerce Nat := fun _ _ =>
  some (if fail then .throwValue (.object 1) else .normal (.finite 70),changed)

theorem before_conversion : Action (mutate false) w (.object 0) [.object 1]
    (.normal (.finite 3723004)) (changed.put 0 (.finite 3723004)) := by
  apply action_iff.mp
  kernel_rfl

theorem preserve_throw : Action (mutate true) w (.object 0) [.object 1]
    (.throwValue (.object 1)) changed := by
  apply action_iff.mp
  kernel_rfl

theorem skip_conversion : Action (mutate true) w (.object 1) [.object 1] .typeError w :=
  .missing rfl

#print axioms JsProof.Objects.Dates.LegacyYear.Tests.before_epoch
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.no_date
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.century
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.from_invalid
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.leap_roll
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.invalid_input
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.before_conversion
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.preserve_throw
#print axioms JsProof.Objects.Dates.LegacyYear.Tests.skip_conversion

end JsProof.Objects.Dates.LegacyYear.Tests
