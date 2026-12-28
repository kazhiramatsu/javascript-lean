import Test262TemporalDefault
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault.Control

private def inspect (source : String) (helper := false) : Option Bool := do
  let .ok ts := lexAll source | none
  let program ← parse ts
  return check helper program

private def february (year day : String) :=
  inspect ("const date=new Temporal.PlainDate(" ++ year ++ ",1,31);" ++
    "const duration={months:1};const explicit=date.add(duration,undefined);" ++
    "assert.sameValue(explicit.month,2);assert.sameValue(explicit.day," ++ day ++ ");")

theorem common : february "1900" "28" = some true := by kernel_rfl
theorem century : february "2000" "29" = some true := by kernel_rfl
theorem wrong_day : february "2100" "29" = some false := by kernel_rfl

private def plain (value : String) :=
  inspect ("const fields={month:2,day:" ++ value ++ "};" ++
    "const lambda=Temporal.PlainMonthDay.from(fields,()=>{});" ++
    "TemporalHelpers.assertPlainMonthDay(lambda,'M02',29);") true

theorem high : plain "40" = some true := by kernel_rfl
theorem low : plain "0" = some false := by kernel_rfl
theorem different : plain "28" = some false := by kernel_rfl

private def clamp (endTime : String) :=
  inspect ("const time=new Temporal.PlainTime(21,12,3);const fields={minute:72};" ++
    "const explicit=time.with(fields,{overflow:undefined});" ++
    "TemporalHelpers.assertPlainTime(explicit," ++ endTime ++ ",3,0,0,0);") true

theorem no_carry : clamp "21,59" = some true := by kernel_rfl
theorem overflow : clamp "22,12" = some false := by kernel_rfl

theorem noncanonical_option : inspect "const fields={month:13,year:1984};const explicit=Temporal.PlainYearMonth.from(fields,{overflow:'reject'});assert.sameValue(explicit.month,12);" = none := by kernel_rfl

theorem reused_name : inspect "const fields={minute:100};const lambda=Temporal.PlainTime.from(fields);assert.sameValue(lambda.minute,59);const lambda=Temporal.PlainTime.from(fields);assert.sameValue(lambda.minute,59);" = none := by kernel_rfl

theorem stale : inspect "const fields={minute:100};const implicit=Temporal.PlainTime.from(fields);assert.sameValue(implicit.minute,59);const explicit=Temporal.PlainTime.from(fields);assert.sameValue(implicit.minute,59);" = none := by kernel_rfl

theorem offset_before_epoch : inspect "const datetime=new Temporal.ZonedDateTime(-1n,'UTC');const duration=new Temporal.Duration(0,1);const implicit=datetime.add(duration,{});assert.sameValue(implicit.epochNanoseconds,2678399999999999n);" = some true := by kernel_rfl

theorem wrong_reference : inspect "const date=new Temporal.PlainDate(2021,3,31);const duration={months:1};const implicit=date.subtract(duration);assert.sameValue(implicit.day,31);" = some false := by kernel_rfl

theorem yearBoundary : inspect "const yearmonth=new Temporal.PlainYearMonth(2001,1);const duration=new Temporal.Duration(0,1);const implicit=yearmonth.subtract(duration,{});TemporalHelpers.assertPlainYearMonth(implicit,2000,12,'M12');" true = some true := by kernel_rfl

end JsProof.Test262.TemporalDefault.Control

#print axioms JsProof.Objects.Temporal.Constrain.clock_valid
#print axioms JsProof.Objects.Temporal.Constrain.unchanged_date
#print axioms JsProof.Objects.Temporal.Constrain.unchanged_clock
#print axioms JsProof.Objects.Temporal.Constrain.february_end
#print axioms JsProof.Objects.Temporal.Constrain.fixed
#print axioms JsProof.Objects.Temporal.Constrain.clock_fixed
#print axioms JsProof.Objects.Temporal.Constrain.returned_iff
#print axioms JsProof.Objects.Temporal.Constrain.Returned.utc
#print axioms JsProof.Objects.Temporal.Constrain.moved
#print axioms JsProof.Objects.Temporal.Constrain.constrained_day
#print axioms JsProof.Objects.Temporal.Constrain.difference
#print axioms JsProof.Objects.Temporal.Constrain.shorter
#print axioms JsProof.Objects.Temporal.Constrain.accepted
#print axioms JsProof.Objects.Temporal.Constrain.observed
#print axioms JsProof.Objects.Temporal.Constrain.defaults
#print axioms JsProof.Test262.TemporalDefault.regulated
#print axioms JsProof.Test262.TemporalDefault.default_fields
#print axioms JsProof.Test262.TemporalDefault.matched
#print axioms JsProof.Test262.TemporalDefault.Matches.unique
#print axioms JsProof.Test262.TemporalDefault.verified_all
#print axioms JsProof.Test262.TemporalDefault.material
#print axioms JsProof.Test262.TemporalDefault.computed
#print axioms JsProof.Test262.TemporalDefault.Computed.valid
#print axioms JsProof.Test262.TemporalDefault.allocate
#print axioms JsProof.Test262.TemporalDefault.Slot.value
#print axioms JsProof.Test262.TemporalDefault.make_signed
#print axioms JsProof.Test262.TemporalDefault.convert
#print axioms JsProof.Test262.TemporalDefault.plus_negated
#print axioms JsProof.Test262.TemporalDefault.Env.resolved
#print axioms JsProof.Test262.TemporalDefault.prepared
#print axioms JsProof.Test262.TemporalDefault.Accepted.unique
#print axioms JsProof.Test262.TemporalDefault.policy
#print axioms JsProof.Test262.TemporalDefault.run
#print axioms JsProof.Test262.TemporalDefault.runs
#print axioms JsProof.Test262.TemporalDefault.checked
#print axioms JsProof.Test262.TemporalDefault.verified
#print axioms JsProof.Test262.TemporalDefault.nonempty
#print axioms JsProof.Test262.TemporalDefault.pass
#print axioms JsProof.Test262.TemporalDefault.Control.common
#print axioms JsProof.Test262.TemporalDefault.Control.century
#print axioms JsProof.Test262.TemporalDefault.Control.wrong_day
#print axioms JsProof.Test262.TemporalDefault.Control.high
#print axioms JsProof.Test262.TemporalDefault.Control.low
#print axioms JsProof.Test262.TemporalDefault.Control.different
#print axioms JsProof.Test262.TemporalDefault.Control.no_carry
#print axioms JsProof.Test262.TemporalDefault.Control.overflow
#print axioms JsProof.Test262.TemporalDefault.Control.noncanonical_option
#print axioms JsProof.Test262.TemporalDefault.Control.reused_name
#print axioms JsProof.Test262.TemporalDefault.Control.stale
#print axioms JsProof.Test262.TemporalDefault.Control.offset_before_epoch
#print axioms JsProof.Test262.TemporalDefault.Control.wrong_reference
#print axioms JsProof.Test262.TemporalDefault.Control.yearBoundary
