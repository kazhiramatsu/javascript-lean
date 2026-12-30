import Test262TemporalRelativeReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRelativeReject.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"badca\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"abcd\",\"diagnostic\"],[\"2200-12-31T00:00Z\",\"diagnostic\"],[\"2017-01-02T12.5\",\"diagnostic\"],[\"05:20:44\",\"diagnostic\"],[\"2001-03-04T00:00+01:0000\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>instance.total({unit:\"weeks\",relativeTo}),description);});" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const bad=\"-000000-02-17\";assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:bad}), \"bad value\");" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"foo\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance,{relativeTo}),description);});" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2)\nconst invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2)\r\nconst invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"iso8601\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"gregory\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"badca\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:description};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"badca\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"badca\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const invalidStrings=[[\"badca\",\"diagnostic\"],[\"\",\"diagnostic\"]];for(const [cal,description] of invalidStrings){const arg={year:2019,monthCode:\"M11\",day:1,calendar:cal};assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:arg}),`${arg} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[[\"2020-01-02[u-ca=iso8601]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"minutesx\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2) const invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()\n=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[[\"2020-01-02[u-ca=missing]\",\"diagnostic\"],[\"2003-04-21T00:12.1\",\"diagnostic\"]];for(const [arg,description] of invalidStrings){assert.throws(TypeError,()=>instance.round({largestUnit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"abcd\",\"diagnostic\"],[\"2200-12-31T00:00Z[UTC]\",\"diagnostic\"],[\"2017-01-02T12.5\",\"diagnostic\"],[\"05:20:44\",\"diagnostic\"],[\"2001-03-04T00:00+01:0000\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>instance.total({unit:\"weeks\",relativeTo}),description);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"abcd\",\"diagnostic\"],[\"2200-12-31T00:00Z\",\"diagnostic\"],[\"2017-01-02T12:05\",\"diagnostic\"],[\"05:20:44\",\"diagnostic\"],[\"2001-03-04T00:00+01:0000\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>instance.total({unit:\"weeks\",relativeTo}),description);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"2020-02-29\",\"diagnostic\"],[\"2200-12-31T00:00Z\",\"diagnostic\"],[\"2017-01-02T12.5\",\"diagnostic\"],[\"05:20:44\",\"diagnostic\"],[\"2001-03-04T00:00+01:0000\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>instance.total({unit:\"weeks\",relativeTo}),description);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const bad=\"+000000-02-17\";assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:bad}), \"bad value\");" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const instance2=new Temporal.Duration(3);const bad=\"-000000-02-17\";assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance2,{relativeTo:bad}), \"bad value\");x;" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);[[\"foo\",\"diagnostic\"]].forEach(([relativeTo,description])=>{assert.throws(RangeError,()=>Temporal.Duration.compare(instance,instance,{relativeTo:description}),description);});" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration(2);const invalidStrings=[];for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>instance.total({unit:\"weeks\",relativeTo:arg}),`${description} is not a valid calendar ID`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalRelativeReject.Examples

#print axioms JsProof.Objects.Temporal.RelativeReject.denied
#print axioms JsProof.Objects.Temporal.RelativeReject.stops

#print axioms JsProof.Test262.TemporalRelativeReject.Home.keep
#print axioms JsProof.Test262.TemporalRelativeReject.exampleHeap
#print axioms JsProof.Test262.TemporalRelativeReject.DurationAt.more
#print axioms JsProof.Test262.TemporalRelativeReject.DurationAt.ready
#print axioms JsProof.Test262.TemporalRelativeReject.create
#print axioms JsProof.Test262.TemporalRelativeReject.Operands.more
#print axioms JsProof.Test262.TemporalRelativeReject.build
#print axioms JsProof.Test262.TemporalRelativeReject.access
#print axioms JsProof.Test262.TemporalRelativeReject.copy
#print axioms JsProof.Test262.TemporalRelativeReject.entered
#print axioms JsProof.Test262.TemporalRelativeReject.call
#print axioms JsProof.Test262.TemporalRelativeReject.visit
#print axioms JsProof.Test262.TemporalRelativeReject.execute


#print axioms JsProof.Test262.TemporalRelativeReject.verified
#print axioms JsProof.Test262.TemporalRelativeReject.prove
