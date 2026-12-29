import Test262TemporalSlot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalSlot.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainDate.from({year:2002,month:4,day:22,calendar:temporalObject});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainMonthDay.from({monthCode:\"M10\",day:3,calendar:temporalObject});assert.sameValue(result.calendarId,\"iso8601\",\"ok\");});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.ZonedDateTime.from({year:2002,month:4,day:22,timeZone:\"UTC\",calendar:temporalObject});assert.sameValue(result.calendarId,\"iso8601\",\"ok\");});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const datetime=new Temporal.PlainDateTime(1996,7,3,4);datetime.equals({year:2002,month:4,day:22,calendar:temporalObject});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const date=new Temporal.PlainDate(1996,1,1,\"iso8601\");date.since({year:2002,month:4,day:22,calendar:temporalObject});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const yearmonth=new Temporal.PlainYearMonth(2002,2);yearmonth.until({year:2003,month:7,calendar:temporalObject});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const datetime=new Temporal.ZonedDateTime(16_535n,\"UTC\");datetime.until({year:2002,month:4,day:22,timeZone:\"UTC\",calendar:temporalObject});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{Temporal.PlainDateTime.compare({year:1996,month:4,day:22,calendar:temporalObject},{year:2002,month:4,day:22,calendar:temporalObject},);});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration1=new Temporal.Duration(2);const duration2=new Temporal.Duration(0,24);Temporal.Duration.compare(duration1,duration2,{relativeTo:{year:2002,month:4,day:22,calendar:temporalObject}});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration=new Temporal.Duration(2,3,1,2,3,2,1);duration.round({smallestUnit:\"months\",relativeTo:{year:2002,month:4,day:22,calendar:temporalObject}});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration=new Temporal.Duration(2,3,1,2,3,2,1);duration.total({unit:\"seconds\",relativeTo:{year:2002,month:4,day:22,calendar:temporalObject}});});" = true := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainDate.from({year:2002,month:4,day:22,calendar:temporalObject.calendar});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainDate.from({year:2002,month:4,day:31,calendar:temporalObject});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainMonthDay.from({monthCode:\"M10\",day:3,calendar:temporalObject});assert.sameValue(result.calendarId,\"gregory\",\"ok\");});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.PlainMonthDay.from({monthCode:\"M13\",day:3,calendar:temporalObject});assert.sameValue(result.calendarId,\"iso8601\",\"ok\");});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const result=Temporal.ZonedDateTime.from({year:2002,month:4,day:22,timeZone:\"Europe/Paris\",calendar:temporalObject});assert.sameValue(result.calendarId,\"iso8601\",\"ok\");});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const datetime=new Temporal.PlainDateTime(1996,7,3,4);date.equals({year:2002,month:4,day:22,calendar:temporalObject});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const date=new Temporal.PlainDate(1996,1,1,\"iso8601\");date.since({year:9e4,month:4,day:22,calendar:temporalObject});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const yearmonth=new Temporal.PlainYearMonth(2002,2);yearmonth.until({year:2003,month:0,calendar:temporalObject});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration1=new Temporal.Duration(2);const duration2=new Temporal.Duration(0,24);Temporal.Duration.compare(duration2,duration1,{relativeTo:{year:2002,month:4,day:22,calendar:temporalObject}});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration=new Temporal.Duration(2,3,1,2,3,2,1);duration.round({smallestUnit:\"weeks\",relativeTo:{year:2002,month:4,day:22,calendar:temporalObject}});});" = false := by kernel_rfl
example : accepts "TemporalHelpers.checkToTemporalCalendarFastPath((temporalObject)=>{const duration=new Temporal.Duration(2,3,1,2,3,2,1);duration.total({unit:\"seconds\",relativeTo:{year:2002,month:4,day:22,calendarId:temporalObject}});});" = false := by kernel_rfl

end JsProof.Test262.TemporalSlot.Examples

#print axioms JsProof.Test262.TemporalSlot.definitions
#print axioms JsProof.Test262.TemporalSlot.Tagged.more
#print axioms JsProof.Test262.TemporalSlot.Tagged.distinguish
#print axioms JsProof.Test262.TemporalSlot.fresh
#print axioms JsProof.Test262.TemporalSlot.converted
#print axioms JsProof.Test262.TemporalSlot.allocate
#print axioms JsProof.Test262.TemporalSlot.fetched
#print axioms JsProof.Test262.TemporalSlot.reached
#print axioms JsProof.Test262.TemporalSlot.ordered
#print axioms JsProof.Test262.TemporalSlot.totaled
#print axioms JsProof.Test262.TemporalSlot.rounded
#print axioms JsProof.Test262.TemporalSlot.elapsed
#print axioms JsProof.Test262.TemporalSlot.compared
#print axioms JsProof.Test262.TemporalSlot.computed
#print axioms JsProof.Test262.TemporalSlot.Bound.more
#print axioms JsProof.Test262.TemporalSlot.inspect
#print axioms JsProof.Test262.TemporalSlot.reserve
#print axioms JsProof.Test262.TemporalSlot.bind
#print axioms JsProof.Test262.TemporalSlot.Ready.read
#print axioms JsProof.Test262.TemporalSlot.entry
#print axioms JsProof.Test262.TemporalSlot.finishCall
#print axioms JsProof.Test262.TemporalSlot.chosen
#print axioms JsProof.Test262.TemporalSlot.run
#print axioms JsProof.Test262.TemporalSlot.prepared
#print axioms JsProof.Test262.TemporalSlot.walk
#print axioms JsProof.Test262.TemporalSlot.verified
#print axioms JsProof.Test262.TemporalSlot.realized

#print axioms JsProof.Test262.TemporalSlot.prove
