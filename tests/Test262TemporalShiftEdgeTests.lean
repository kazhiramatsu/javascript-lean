import Test262TemporalShiftEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalShiftEdge.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"+02:30\");const d=new Temporal.Duration(0,1,0,3);const options={overflow:\"reject\"};assert.throws(RangeError,()=>zdt.add(d,options));" = true := by kernel_rfl
example : accepts "const mar31=Temporal.ZonedDateTime.from(\"2023-03-30T08:30+00:00[UTC]\");assert.throws(RangeError,()=>mar31.subtract({months:1},{overflow:\"reject\"}));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275759,7,31,20,30).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.add(duration.negated()));" = true := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({days:1}));" = true := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275760,9,10).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(-1);assert.throws(RangeError,()=>maxYear.subtract(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.subtract(duration.negated()));" = true := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"+02:30\");const d=new Temporal.Duration(0,-3,0,-3);const options={overflow:\"reject\"};assert.throws(RangeError,()=>zdt.subtract(d,options));" = true := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({weeks:1}));" = true := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"+02:30\");const d=new Temporal.Duration(0,1,0,3);const options={overflow:\"constrain\"};assert.throws(RangeError,()=>zdt.add(d,options));" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"+02:30\");const d=new Temporal.Duration(0,2,0,3);const options={overflow:\"reject\"};assert.throws(RangeError,()=>zdt.add(d,options));" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"+02:30\");const d=new Temporal.Duration(0,1,0,3);const options={overflow:\"reject\"};assert.throws(RangeError,()=>zdt.add(options,d));" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(1675166400000000000n,\"-13:00\");const d=new Temporal.Duration(0,2,0,3);const options={overflow:\"reject\"};assert.throws(RangeError,()=>zdt.add(d,options));" = false := by kernel_rfl
example : accepts "const mar31=Temporal.ZonedDateTime.from(\"2023-03-27T08:30+00:00[UTC]\");assert.throws(RangeError,()=>mar31.subtract({months:1},{overflow:\"reject\"}));" = false := by kernel_rfl
example : accepts "const mar31=Temporal.ZonedDateTime.from(\"2023-03-30T08:30+00:01[UTC]\");assert.throws(RangeError,()=>mar31.subtract({months:1},{overflow:\"reject\"}));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275759,7,31,20,30).toZonedDateTime(\"-01\");const duration=new Temporal.Duration(2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275759,7,31,20,30).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.add(duration));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275759,7,31,20,30).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.add(duration.abs()));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDateTime(275759,7,31,20,30).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(2);assert.throws(RangeError,()=>maxYear.add(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n* *17n),\"UTC\");assert.throws(RangeError,()=>minYear.add(duration.negated()));" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({hours:1}));" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({days:-1}));" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({days:1}));" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"UTC\");assert.throws(RangeError,()=>zdt.subtract({days:1}));" = false := by kernel_rfl
example : accepts "var nsMaxInstant=8640n*10n**18n;var nsMinInstant=-nsMaxInstant;var epochNs=nsMinInstant;var zdt=new Temporal.ZonedDateTime(epochNs,\"+01:00\");assert.throws(RangeError,()=>zdt.subtract({days:1}));" = false := by kernel_rfl
example : accepts "const maxYear=new Temporal.PlainDate(275760,9,10).toZonedDateTime(\"UTC\");const duration=new Temporal.Duration(1);assert.throws(RangeError,()=>maxYear.subtract(duration));const minYear=new Temporal.ZonedDateTime(-(86400n*10n**17n),\"UTC\");assert.throws(RangeError,()=>minYear.subtract(duration.negated()));" = false := by kernel_rfl

end JsProof.Test262.TemporalShiftEdge.Examples

#print axioms JsProof.Objects.Temporal.ShiftEdge.excluded
#print axioms JsProof.Objects.Temporal.ShiftEdge.failed

#print axioms JsProof.Test262.TemporalShiftEdge.value
#print axioms JsProof.Test262.TemporalShiftEdge.checked
#print axioms JsProof.Test262.TemporalShiftEdge.next
#print axioms JsProof.Test262.TemporalShiftEdge.planned
#print axioms JsProof.Test262.TemporalShiftEdge.Projection.keep
#print axioms JsProof.Test262.TemporalShiftEdge.Home.keep
#print axioms JsProof.Test262.TemporalShiftEdge.possible
#print axioms JsProof.Test262.TemporalShiftEdge.project
#print axioms JsProof.Test262.TemporalShiftEdge.prepare
#print axioms JsProof.Test262.TemporalShiftEdge.assigned
#print axioms JsProof.Test262.TemporalShiftEdge.setUp
#print axioms JsProof.Test262.TemporalShiftEdge.lookup
#print axioms JsProof.Test262.TemporalShiftEdge.HasPolicy.keep
#print axioms JsProof.Test262.TemporalShiftEdge.options
#print axioms JsProof.Test262.TemporalShiftEdge.policy
#print axioms JsProof.Test262.TemporalShiftEdge.supply
#print axioms JsProof.Test262.TemporalShiftEdge.argument
#print axioms JsProof.Test262.TemporalShiftEdge.reversed
#print axioms JsProof.Test262.TemporalShiftEdge.durationSlot
#print axioms JsProof.Test262.TemporalShiftEdge.invoke
#print axioms JsProof.Test262.TemporalShiftEdge.follow
#print axioms JsProof.Test262.TemporalShiftEdge.verified
#print axioms JsProof.Test262.TemporalShiftEdge.realized
#print axioms JsProof.Test262.TemporalShiftEdge.prove
