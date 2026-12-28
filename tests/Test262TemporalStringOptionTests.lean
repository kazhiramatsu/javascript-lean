import Test262TemporalStringOption
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption.Control

private def run (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  return check p

private def call (field answer fn assertion : String) (arrow := "=>") :=
  "TemporalHelpers.checkStringOptionWrongType('" ++ field ++ "','" ++ answer ++
    "',(" ++ field ++ ")" ++ arrow ++ fn ++ ",(result,descr)=>" ++ assertion ++ ",);"

private def instant (n expected : String) (field := "smallestUnit") (answer := "microsecond")
    (bag := "smallestUnit") (arrow := "=>") (rest := "") :=
  run ("const instant=new Temporal.Instant(" ++ n ++ ");" ++
    call field answer ("instant.round({" ++ bag ++ "})")
      ("assert.sameValue(result.epochNanoseconds," ++ expected ++ ",descr)") arrow ++ rest)

theorem tie : instant "1_500n" "2000n" = some true := by kernel_rfl
theorem before_epoch : instant "-1500n" "-1000n" = some true := by kernel_rfl
theorem wrong_rounding : instant "1500n" "1000n" = some false := by kernel_rfl
theorem zero_wrong_type : instant "0n" "0" = none := by kernel_rfl
theorem constructor_fails : instant "1500" "2000n" = some false := by kernel_rfl
theorem invalid_reply : instant "1n" "0n" "smallestUnit" "nan" = some false := by kernel_rfl
theorem trunc : instant "1999n" "1000n" "roundingMode" "trunc"
    "smallestUnit:'microsecond',roundingMode" = some true := by kernel_rfl
theorem missing_unit : instant "0n" "0n" "roundingMode" "trunc" "roundingMode" =
    some false := by kernel_rfl
theorem mismatch : instant "0n" "0n" "smallestUnit" "hour" "roundingMode" = none := by kernel_rfl
theorem duplicate : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit:'day',smallestUnit" =
    some false := by kernel_rfl
theorem newline : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit" "/*\n*/=>" =
    none := by kernel_rfl
theorem trailing : instant "0n" "0n" "smallestUnit" "hour" "smallestUnit" "=>" "f();" =
    none := by kernel_rfl

private def date (who what result : String) :=
  run ("const earlier=new Temporal.PlainDate(1984,4,1);const later=new Temporal.PlainDate(1986,5,3);" ++
    call "smallestUnit" "year" (who ++ ".since(" ++ what ++ ",{smallestUnit})")
      ("TemporalHelpers.assertDuration(result," ++ result ++ ",0,0,0,0,0,0,0,0,0,descr)"))

theorem forward : date "later" "earlier" "2" = some true := by kernel_rfl
theorem reversed : date "earlier" "later" "-2" = some true := by kernel_rfl
theorem wrong_sign : date "earlier" "later" "2" = some false := by kernel_rfl
theorem same_binding : date "earlier" "earlier" "0" = none := by kernel_rfl

end JsProof.Test262.TemporalStringOption.Control

#print axioms JsProof.Objects.Temporal.CoerceOption.no_hook
#print axioms JsProof.Objects.Temporal.CoerceOption.object_string
#print axioms JsProof.Objects.Temporal.CoerceOption.observed
#print axioms JsProof.Objects.Temporal.CoerceOption.converts
#print axioms JsProof.Objects.Temporal.CoerceOption.run
#print axioms JsProof.Objects.Temporal.CoerceOption.distinct
#print axioms JsProof.Objects.Temporal.CoerceOption.parent
#print axioms JsProof.Objects.Temporal.CoerceOption.seen
#print axioms JsProof.Objects.Temporal.CoerceOption.valid
#print axioms JsProof.Objects.Temporal.CoerceOption.before
#print axioms JsProof.Objects.Temporal.CoerceOption.effects
#print axioms JsProof.Objects.Temporal.CoerceOption.stops
#print axioms JsProof.Objects.Temporal.CoerceOption.failed
#print axioms JsProof.Objects.Temporal.CoerceOption.accepted
#print axioms JsProof.Test262.TemporalStringOption.member
#print axioms JsProof.Test262.TemporalStringOption.checked
#print axioms JsProof.Test262.TemporalStringOption.Computes.valid
#print axioms JsProof.Test262.TemporalStringOption.supply
#print axioms JsProof.Test262.TemporalStringOption.projection
#print axioms JsProof.Test262.TemporalStringOption.visible
#print axioms JsProof.Test262.TemporalStringOption.suppliedValue
#print axioms JsProof.Test262.TemporalStringOption.Bound.later
#print axioms JsProof.Test262.TemporalStringOption.Bound.ready
#print axioms JsProof.Test262.TemporalStringOption.setup
#print axioms JsProof.Test262.TemporalStringOption.operand
#print axioms JsProof.Test262.TemporalStringOption.enter
#print axioms JsProof.Test262.TemporalStringOption.throws
#print axioms JsProof.Test262.TemporalStringOption.walk
#print axioms JsProof.Test262.TemporalStringOption.errors
#print axioms JsProof.Test262.TemporalStringOption.returns
#print axioms JsProof.Test262.TemporalStringOption.verified
#print axioms JsProof.Test262.TemporalStringOption.realized
#print axioms JsProof.Test262.TemporalStringOption.pass
#print axioms JsProof.Test262.TemporalStringOption.Control.tie
#print axioms JsProof.Test262.TemporalStringOption.Control.before_epoch
#print axioms JsProof.Test262.TemporalStringOption.Control.wrong_rounding
#print axioms JsProof.Test262.TemporalStringOption.Control.zero_wrong_type
#print axioms JsProof.Test262.TemporalStringOption.Control.constructor_fails
#print axioms JsProof.Test262.TemporalStringOption.Control.invalid_reply
#print axioms JsProof.Test262.TemporalStringOption.Control.trunc
#print axioms JsProof.Test262.TemporalStringOption.Control.missing_unit
#print axioms JsProof.Test262.TemporalStringOption.Control.mismatch
#print axioms JsProof.Test262.TemporalStringOption.Control.duplicate
#print axioms JsProof.Test262.TemporalStringOption.Control.newline
#print axioms JsProof.Test262.TemporalStringOption.Control.trailing
#print axioms JsProof.Test262.TemporalStringOption.Control.forward
#print axioms JsProof.Test262.TemporalStringOption.Control.reversed
#print axioms JsProof.Test262.TemporalStringOption.Control.wrong_sign
#print axioms JsProof.Test262.TemporalStringOption.Control.same_binding
