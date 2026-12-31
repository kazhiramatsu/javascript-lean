import Test262TemporalRelativeCalendar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRelativeCalendar.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[null,\"n\"],[-9,\"negative\"],[9n,\"bigint\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[Symbol(),\"symbol\"],[{},\"plain\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[Temporal.PlainDate,\"ctor\"],[Temporal.PlainDate.prototype,\"p\"],[Temporal.ZonedDateTime,\"z\"],[Temporal.ZonedDateTime.prototype,\"zp\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.round({largestUnit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = true := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[\"iso8601\",\"valid\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[undefined,\"absent\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[Temporal.Duration,\"no\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[null,\"n\"],[-9,\"negative\"],[9n,\"bigint\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${calendar} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[Symbol(),\"symbol\"],[{},\"plain\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(RangeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[Temporal.PlainDate,\"ctor\"],[Temporal.PlainDate.prototype,\"p\"],[Temporal.ZonedDateTime,\"z\"],[Temporal.ZonedDateTime.prototype,\"zp\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar};assert.throws(TypeError,()=>d.round({largestUnit:\"fortnights\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl
example : accepts "const d=new Temporal.Duration(3,1);const wrongTypeTests=[[null,\"n\"],[-9,\"negative\"],[9n,\"bigint\"]];for(const [calendar,description] of wrongTypeTests){const relativeTo={year:2005,monthCode:\"M07\",day:17,calendar:'iso8601'};assert.throws(TypeError,()=>d.total({unit:\"months\",relativeTo}),`${description} is not a valid calendar`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalRelativeCalendar.Examples

#print axioms JsProof.Test262.TemporalRelativeCalendar.Scope.keep
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.blank
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.blankDate
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.getter
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.plain
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.zoned
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.errors
#print axioms JsProof.Test262.TemporalRelativeCalendar.Example.scope
#print axioms JsProof.Test262.TemporalRelativeCalendar.Other.later
#print axioms JsProof.Test262.TemporalRelativeCalendar.Other.wrong
#print axioms JsProof.Test262.TemporalRelativeCalendar.make
#print axioms JsProof.Test262.TemporalRelativeCalendar.rows
#print axioms JsProof.Test262.TemporalRelativeCalendar.each
#print axioms JsProof.Test262.TemporalRelativeCalendar.line
#print axioms JsProof.Test262.TemporalRelativeCalendar.verified

#print axioms JsProof.Test262.TemporalRelativeCalendar.prove
