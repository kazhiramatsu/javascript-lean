import Test262TemporalMonthLoopCertificate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthLoop.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.ZonedDateTime.from({year,month,day:1,hour:12,minute:34,timeZone:'UTC'});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDateTime.from({year,month,day:1,hour:12,minute:34});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainYearMonth.from({year,month,});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=2003;year<2008;year++){for(var month=1;month<13;month++){const date=Temporal.PlainYearMonth.from({year,month,});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=0;year<2;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1,});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainYearMonth.from({year,month});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = true := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=0;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<=12;month++){const date=Temporal.ZonedDateTime.from({year,month,day:1,hour:12,minute:34,timeZone:'UTC'});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;year++){const date=Temporal.PlainDateTime.from({year,month,day:1,hour:12,minute:34});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year\n++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month\n++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.ZonedDateTime.from({month,year,day:1,hour:12,minute:34,timeZone:'UTC'});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDateTime.from({year,month:year,day:1,hour:12,minute:34});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.ZonedDateTime.from({year,month,day:1,hour:12,minute:34,timeZone:'-08:00'});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.startsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('1'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainYearMonth.from({year,month,});assert.sameValue(date.monthCode.endsWith('L'),true);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.month.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:0});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.ZonedDateTime.from({year,month,day:1,hour:15,minute:34,timeZone:'UTC'});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){var date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(other.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=2015;year<2015;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1999;year<2018;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainYearMonth.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<12;month++){const date=Temporal.PlainDateTime.from({year,month,day:1,hour:12,minute:34});assert.sameValue(date.monthCode.endsWith('L'),false);}}" = false := by kernel_rfl
example : accepts "for(var year=1998;year<1999;year++){for(var month=1;month<13;month++){const date=Temporal.PlainDate.from({year,month,day:1});assert.sameValue(date.monthCode.endsWith('L'),false);}}mutate();" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthLoop.Examples

#print axioms JsProof.Objects.Temporal.MonthLoop.within
#print axioms JsProof.Objects.Temporal.MonthLoop.basic
#print axioms JsProof.Objects.Temporal.MonthLoop.arithmeticCode
#print axioms JsProof.Objects.Temporal.MonthLoop.noLeap

#print axioms JsProof.Test262.TemporalMonthLoop.Live.keep
#print axioms JsProof.Test262.TemporalMonthLoop.possible
#print axioms JsProof.Test262.TemporalMonthLoop.observed
#print axioms JsProof.Test262.TemporalMonthLoop.Assigned.other
#print axioms JsProof.Test262.TemporalMonthLoop.assign
#print axioms JsProof.Test262.TemporalMonthLoop.Assigned.same
#print axioms JsProof.Test262.TemporalMonthLoop.trace
#print axioms JsProof.Test262.TemporalMonthLoop.loop
#print axioms JsProof.Test262.TemporalMonthLoop.bindings
#print axioms JsProof.Test262.TemporalMonthLoop.visit
#print axioms JsProof.Test262.TemporalMonthLoop.yearBody
#print axioms JsProof.Test262.TemporalMonthLoop.runs
#print axioms JsProof.Test262.TemporalMonthLoop.verified
#print axioms JsProof.Test262.TemporalMonthLoop.prove
