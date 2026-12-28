import Test262TemporalObserved
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
namespace JsProof.Test262.TemporalObserved.Control

private def inspect (s : String) : Option Bool := do
  let .ok tokens := lexAll s | none
  let p ← parse tokens
  return check p

theorem minutes : inspect r#"const expected=["get options.roundingIncrement","get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","get options.roundingMode.toString","call options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:7},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){instance.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = some true := by kernel_rfl

theorem valid : inspect r#"const expected=["get options.roundingIncrement","get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","get options.roundingMode.toString","call options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:5},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){instance.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = some false := by kernel_rfl

theorem skipped : inspect r#"const expected=["get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","get options.roundingMode.toString","call options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:7},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){instance.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = some false := by kernel_rfl

theorem late_conversion : inspect r#"const expected=["get options.roundingIncrement","get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","call options.roundingMode.toString","get options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:7},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){instance.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = some false := by kernel_rfl

theorem duplicate : inspect r#"const expected=["get options.roundingIncrement","get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","get options.roundingMode.toString","call options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:7, roundingIncrement:7},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){instance.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = none := by kernel_rfl

theorem wrong_receiver : inspect r#"const expected=["get options.roundingIncrement","get options.roundingIncrement.valueOf","call options.roundingIncrement.valueOf","get options.roundingMode","get options.roundingMode.toString","call options.roundingMode.toString","get options.smallestUnit","get options.smallestUnit.toString","call options.smallestUnit.toString"]; const actual=[]; const options=TemporalHelpers.propertyBagObserver(actual,{roundingMode:"floor",smallestUnit:"minutes",roundingIncrement:7},"options"); const instance=new Temporal.PlainTime(6); assert.throws(RangeError,function(){other.round(options);},"minute divisor"); assert.compareArray(actual,expected,"events");"# = none := by kernel_rfl

open Objects.Temporal.Observed
open Objects.Temporal.Options (ascii)

private def zoned (zone unit : String) (rounding := "trunc") : Bag :=
  [(.timeZoneName,.text (ascii zone)),(.smallestUnit,.text (ascii unit)),
   (.calendarName,.text (ascii "auto")),(.fractionalSecondDigits,.text (ascii "auto")),
   (.offset,.text (ascii "never")),(.roundingMode,.text (ascii rounding))]

private def finding (b : Bag) :=
  (diagnose .display .zonedDateTime b).map fun (_,events,cause) => (events.filterMap access,cause)

private def order : List Objects.Temporal.Options.Field :=
  [.calendarName,.fractionalSecondDigits,.offset,.roundingMode,.smallestUnit,.timeZoneName]

theorem both_invalid : finding (zoned "always" "month") =
    some (order,.option .timeZoneName) := by kernel_rfl

theorem unit_only : finding (zoned "auto" "month") =
    some (order,.combination (.unit .smallestUnit)) := by kernel_rfl

theorem name_only : finding (zoned "always" "second") =
    some (order,.option .timeZoneName) := by kernel_rfl

theorem neither : finding (zoned "auto" "second") = none := by kernel_rfl

theorem interrupted : finding (zoned "always" "month" "invalid") =
    some ([.calendarName,.fractionalSecondDigits,.offset,.roundingMode],.option .roundingMode) := by kernel_rfl

end JsProof.Test262.TemporalObserved.Control

#print axioms JsProof.Objects.Temporal.Observed.early_iff
#print axioms JsProof.Objects.Temporal.Observed.Early.incomplete
#print axioms JsProof.Objects.Temporal.Observed.Early.stops
#print axioms JsProof.Objects.Temporal.Observed.no_early
#print axioms JsProof.Objects.Temporal.Observed.diagnose_iff
#print axioms JsProof.Objects.Temporal.Observed.Rejection.unique
#print axioms JsProof.Test262.TemporalObserved.early_projection
#print axioms JsProof.Test262.TemporalObserved.projection
#print axioms JsProof.Test262.TemporalObserved.Control.both_invalid
#print axioms JsProof.Test262.TemporalObserved.Control.unit_only
#print axioms JsProof.Test262.TemporalObserved.Control.name_only
#print axioms JsProof.Test262.TemporalObserved.Control.neither
#print axioms JsProof.Test262.TemporalObserved.Control.interrupted

#print axioms JsProof.Objects.Temporal.Observed.scheduled
#print axioms JsProof.Objects.Temporal.Observed.increment
#print axioms JsProof.Objects.Temporal.Observed.first_fault
#print axioms JsProof.Objects.Temporal.Observed.reads_iff
#print axioms JsProof.Objects.Temporal.Observed.Reads.unique
#print axioms JsProof.Objects.Temporal.Observed.Reads.order
#print axioms JsProof.Objects.Temporal.Observed.Reads.verified
#print axioms JsProof.Objects.Temporal.Observed.Reads.observed
#print axioms JsProof.Objects.Temporal.Observed.late_iff
#print axioms JsProof.Objects.Temporal.Observed.Late.unique
#print axioms JsProof.Objects.Temporal.Observed.Late.before_validation
#print axioms JsProof.Objects.Temporal.Observed.Late.increment_read
#print axioms JsProof.Objects.Temporal.Observed.Late.no_missing

#print axioms JsProof.Test262.TemporalObserved.own
#print axioms JsProof.Test262.TemporalObserved.forwards
#print axioms JsProof.Test262.TemporalObserved.traps
#print axioms JsProof.Test262.TemporalObserved.proxy_get
#print axioms JsProof.Test262.TemporalObserved.no_symbol
#print axioms JsProof.Test262.TemporalObserved.number_hint
#print axioms JsProof.Test262.TemporalObserved.converted
#print axioms JsProof.Test262.TemporalObserved.critical_get
#print axioms JsProof.Test262.TemporalObserved.projected
#print axioms JsProof.Test262.TemporalObserved.actual_before
#print axioms JsProof.Test262.TemporalObserved.agrees_iff
#print axioms JsProof.Test262.TemporalObserved.parse
#print axioms JsProof.Test262.TemporalObserved.check
#print axioms JsProof.Test262.TemporalObserved.checked
#print axioms JsProof.Test262.TemporalObserved.Checked.mismatch
#print axioms JsProof.Test262.TemporalObserved.Handles.reflect
#print axioms JsProof.Test262.TemporalObserved.install
#print axioms JsProof.Test262.TemporalObserved.make
#print axioms JsProof.Test262.TemporalObserved.verified
#print axioms JsProof.Test262.TemporalObserved.nonempty
#print axioms JsProof.Test262.TemporalObserved.pass

#print axioms JsProof.Test262.TemporalObserved.Control.minutes
#print axioms JsProof.Test262.TemporalObserved.Control.valid
#print axioms JsProof.Test262.TemporalObserved.Control.skipped
#print axioms JsProof.Test262.TemporalObserved.Control.late_conversion
#print axioms JsProof.Test262.TemporalObserved.Control.duplicate
#print axioms JsProof.Test262.TemporalObserved.Control.wrong_receiver
