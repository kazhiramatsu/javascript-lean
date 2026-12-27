import ObjectTemporalPayload
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Objects.Temporal.Controls

theorem century : (Date.mk 1900 2 29).valid = false := by kernel_rfl

theorem fourHundred : (Date.mk 2000 2 29).valid = true := by kernel_rfl

theorem yearZero : (Date.mk 0 2 29).valid = true := by kernel_rfl

theorem negativeCycle : (Date.mk (-400) 2 29).valid = true := by kernel_rfl

theorem shortMonth : (Date.mk 2020 4 31).valid = false := by kernel_rfl

theorem invalidMonth : (Date.mk 2020 13 1).valid = false := by kernel_rfl

theorem beforeEpoch : (Date.mk 1969 12 31).utc ⟨23,59,59,999,999,999⟩ = -1 := by kernel_rfl

theorem leapSeconds : (Time.mk 23 59 60 0 0 0).valid = false := by kernel_rfl

theorem minimumInstant : validInstant (-8640000000000000000000) = true := by kernel_rfl

theorem underflow : validInstant (-8640000000000000000001) = false := by kernel_rfl

theorem maximumInstant : validInstant 8640000000000000000000 = true := by kernel_rfl

theorem overflow : validInstant 8640000000000000000001 = false := by kernel_rfl

theorem minDate : (Date.mk (-271821) 4 19).date = true := by kernel_rfl

theorem minMidnight : (Date.mk (-271821) 4 19).dateTime {} = false := by kernel_rfl

theorem minPlusOne : (Date.mk (-271821) 4 19).dateTime {nanosecond := 1} = true := by kernel_rfl

theorem maxLast : (Date.mk 275760 9 13).dateTime ⟨23,59,59,999,999,999⟩ = true := by kernel_rfl

theorem maxNext : (Date.mk 275760 9 14).dateTime {} = false := by kernel_rfl

theorem beforeMinMonth : (Date.mk (-271821) 3 31).yearMonth = false := by kernel_rfl

theorem minFirstMonth : (Date.mk (-271821) 4 1).yearMonth = true := by kernel_rfl

theorem durationPair : Duration.valid {days := 2, nanoseconds := -1} = false := by kernel_rfl

theorem lastYear : Duration.valid {years := -4294967295} = true := by kernel_rfl

theorem extraMonth : Duration.valid {months := 4294967296} = false := by kernel_rfl

theorem secondsLimit : Duration.valid {seconds := 9007199254740992} = false := by kernel_rfl

theorem lastTick : Duration.valid {seconds := 9007199254740991, nanoseconds := 999999999} = true := by kernel_rfl

theorem tooManyTicks : Duration.valid {seconds := -9007199254740991, nanoseconds := -1000000000} = false := by kernel_rfl

end JsProof.Objects.Temporal.Controls

#print axioms JsProof.Objects.Temporal.Family.roundtrip
#print axioms JsProof.Objects.Temporal.Family.unique
#print axioms JsProof.Objects.Temporal.rejected
#print axioms JsProof.Objects.Temporal.accepted
#print axioms JsProof.Objects.Temporal.rejected_iff
#print axioms JsProof.Objects.Temporal.valueOf
#print axioms JsProof.Objects.Temporal.not_inherited
#print axioms JsProof.Objects.Temporal.instant_iff
#print axioms JsProof.Objects.Temporal.leap_iff
#print axioms JsProof.Objects.Temporal.february
#print axioms JsProof.Objects.Temporal.dateTime_iff
#print axioms JsProof.Objects.Temporal.epoch
#print axioms JsProof.Objects.Temporal.Duration.directions_iff
#print axioms JsProof.Objects.Temporal.Duration.mixed
#print axioms JsProof.Objects.Temporal.Duration.within
#print axioms JsProof.Objects.Temporal.World.append
#print axioms JsProof.Objects.Temporal.World.push_state
#print axioms JsProof.Objects.Temporal.World.created
#print axioms JsProof.Objects.Temporal.World.unbranded
#print axioms JsProof.Objects.Temporal.Controls.century
#print axioms JsProof.Objects.Temporal.Controls.fourHundred
#print axioms JsProof.Objects.Temporal.Controls.yearZero
#print axioms JsProof.Objects.Temporal.Controls.negativeCycle
#print axioms JsProof.Objects.Temporal.Controls.shortMonth
#print axioms JsProof.Objects.Temporal.Controls.invalidMonth
#print axioms JsProof.Objects.Temporal.Controls.beforeEpoch
#print axioms JsProof.Objects.Temporal.Controls.leapSeconds
#print axioms JsProof.Objects.Temporal.Controls.minimumInstant
#print axioms JsProof.Objects.Temporal.Controls.underflow
#print axioms JsProof.Objects.Temporal.Controls.maximumInstant
#print axioms JsProof.Objects.Temporal.Controls.overflow
#print axioms JsProof.Objects.Temporal.Controls.minDate
#print axioms JsProof.Objects.Temporal.Controls.minMidnight
#print axioms JsProof.Objects.Temporal.Controls.minPlusOne
#print axioms JsProof.Objects.Temporal.Controls.maxLast
#print axioms JsProof.Objects.Temporal.Controls.maxNext
#print axioms JsProof.Objects.Temporal.Controls.beforeMinMonth
#print axioms JsProof.Objects.Temporal.Controls.minFirstMonth
#print axioms JsProof.Objects.Temporal.Controls.durationPair
#print axioms JsProof.Objects.Temporal.Controls.lastYear
#print axioms JsProof.Objects.Temporal.Controls.extraMonth
#print axioms JsProof.Objects.Temporal.Controls.secondsLimit
#print axioms JsProof.Objects.Temporal.Controls.lastTick
#print axioms JsProof.Objects.Temporal.Controls.tooManyTicks
