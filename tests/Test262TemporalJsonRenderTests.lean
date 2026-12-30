import Test262TemporalJsonRender
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalJsonRender.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainTime(22,4,59,125,90),\"22:04:59.12509\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDateTime(2005,11,12,23,4),\"2005-11-12T23:04:00\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainMonthDay(2,29),\"02-29\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainYearMonth(42,5),\"0042-05\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.Instant(2_000n),\"1970-01-01T00:00:00.000002Z\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.ZonedDateTime(2n,\"UTC\"),\"1970-01-01T00:00:00.000000002+00:00[UTC]\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = true := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2_000_000_000n;return (year-1970n)*avgNsPerYear+(avgNsPerYear/2n);}let instance=new Temporal.Instant(epochNsInYear(1969n));assert.sameValue(instance.toJSON(),\"1969-12-31T23:59:59Z\");" = true := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2_000_000_000n;return (year-1970n)*avgNsPerYear+(avgNsPerYear/2n);}let instance=new Temporal.ZonedDateTime(epochNsInYear(1971n),\"UTC\");assert.sameValue(instance.toString(),\"1970-01-01T00:00:03+00:00[UTC]\");" = true := by kernel_rfl
example : accepts "let instance=new Temporal.PlainDate(-12,8,9);assert.sameValue(instance.toJSON(),\"-000012-08-09\");instance=new Temporal.PlainDate(11000,12,1);assert.sameValue(instance.toJSON(),\"+011000-12-01\");" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toString(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw\nnew Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-31\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,2,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainDate(5,8,30),\"0005-08-30\"],[new Temporal.PlainDate(-1,2,1),\"-000001-02-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}0;" = false := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2_000_000_000n;return (year-1970n)*avgNsPerYear+(avgNsPerYear/3n);}let instance=new Temporal.Instant(epochNsInYear(1969n));assert.sameValue(instance.toJSON(),\"1969-12-31T23:59:59Z\");" = false := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2_000_000_000n;return\n(year-1970n)*avgNsPerYear+(avgNsPerYear/2n);}let instance=new Temporal.Instant(epochNsInYear(1969n));assert.sameValue(instance.toJSON(),\"1969-12-31T23:59:59Z\");" = false := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2_000_000_000n;return (year-1970n)*avgNsPerYear+(avgNsPerYear/2n);}let instance=new Temporal.Instant(epochNsInYear(1970n));assert.sameValue(instance.toJSON(),\"1969-12-31T23:59:59Z\");" = false := by kernel_rfl
example : accepts "function epochNsInYear(year){const avgNsPerYear=2__000_000_000n;return (year-1970n)*avgNsPerYear+(avgNsPerYear/2n);}let instance=new Temporal.Instant(epochNsInYear(1969n));assert.sameValue(instance.toJSON(),\"1969-12-31T23:59:59Z\");" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainMonthDay(7,1),\"1972-07-01\"]];const options=new Proxy({},{get(){throw new Test262Error(\"observable\");}});for(const [datetime,expected] of tests){assert.sameValue(datetime.toJSON(),expected);assert.sameValue(datetime.toJSON(options),expected);}" = false := by kernel_rfl

end JsProof.Test262.TemporalJsonRender.Examples

#print axioms JsProof.Test262.TemporalJsonRender.applied
#print axioms JsProof.Test262.TemporalJsonRender.checked
#print axioms JsProof.Test262.TemporalJsonRender.Live.keep
#print axioms JsProof.Test262.TemporalJsonRender.Example.live
#print axioms JsProof.Test262.TemporalJsonRender.Stored.keep
#print axioms JsProof.Test262.TemporalJsonRender.construct
#print axioms JsProof.Test262.TemporalJsonRender.print_row
#print axioms JsProof.Test262.TemporalJsonRender.element
#print axioms JsProof.Test262.TemporalJsonRender.elements
#print axioms JsProof.Test262.TemporalJsonRender.Decodes.load
#print axioms JsProof.Test262.TemporalJsonRender.Decodes.index
#print axioms JsProof.Test262.TemporalJsonRender.build
#print axioms JsProof.Test262.TemporalJsonRender.visit
#print axioms JsProof.Test262.TemporalJsonRender.table
#print axioms JsProof.Test262.TemporalJsonRender.install
#print axioms JsProof.Test262.TemporalJsonRender.loop
#print axioms JsProof.Test262.TemporalJsonRender.series
#print axioms JsProof.Test262.TemporalJsonRender.reassign


#print axioms JsProof.Test262.TemporalJsonRender.verified
#print axioms JsProof.Test262.TemporalJsonRender.prove
