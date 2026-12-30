import Test262TemporalRoundGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRoundGuard.Examples
open Objects.Temporal RoundGuard

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert(inst.round({smallestUnit:\"seconds\",roundingIncrement:8}) instanceof Temporal.Instant);" = true := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert(inst.round({smallestUnit:\"second\",roundingIncrement:86400}) instanceof Temporal.Instant);" = true := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert.throws(RangeError,()=>inst.round({smallestUnit:\"minutes\",roundingIncrement:7}));" = true := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert.throws(RangeError,()=>time.round({smallestUnit:\"seconds\",roundingIncrement:8}));assert.throws(RangeError,()=>time.round({smallestUnit:\"second\",roundingIncrement:60}));" = true := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert(time.round({smallestUnit:\"second\",roundingIncrement:30}) instanceof Temporal.PlainTime);" = true := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert.throws(TypeError,()=>time.round());assert.throws(RangeError,()=>time.round({}));assert.throws(TypeError,()=>time.round(undefined));" = true := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);assert.throws(RangeError,()=>dt.round({roundingMode:\"ceil\",roundingIncrement:22}));" = true := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);assert.throws(RangeError,()=>dt.round({smallestUnit:\"day\",roundingIncrement:2}));" = true := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)=>{assert.throws(RangeError,()=>dt.round({smallestUnit:unit,roundingIncrement:7}),`cannot round ${unit} here`);});" = true := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(86_400_000_000_000_000_000_00n,\"UTC\");assert.throws(RangeError,()=>zdt.round({smallestUnit:\"day\"}));" = true := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(86_400_000_000_000_000_000_00n,\"UTC\");assert(zdt.round({smallestUnit:\"hour\",roundingIncrement:1}) instanceof Temporal.ZonedDateTime);" = true := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(-8640000000000000000000n,\"UTC\");assert(zdt.round({smallestUnit:\"day\",roundingIncrement:1}) instanceof Temporal.ZonedDateTime);" = true := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);assert(dt.round({smallestUnit:\"days\",roundingIncrement:1}) instanceof Temporal.PlainDateTime);" = true := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert.throws(RangeError,()=>inst.round({smallestUnit:\"second\",roundingIncrement:8}));" = false := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert.throws(RangeError,()=>inst.round({smallestUnit:\"second\",roundingIncrement:86400}));" = false := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert(inst.round({smallestUnit:\"second\",roundingIncrement:7}) instanceof Temporal.Instant);" = false := by kernel_rfl
example : accepts "const inst=Temporal.Instant.from(\"2024-02-29T09:52:24.001Z\");assert(inst.round({smallestUnit:\"second\",roundingIncrement:8}) instanceof Temporal.PlainTime);" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert(time.round({smallestUnit:\"second\",roundingIncrement:8}) instanceof Temporal.PlainTime);" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert(time.round({smallestUnit:\"second\",roundingIncrement:60}) instanceof Temporal.PlainTime);" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert.throws(RangeError,()=>time.round());" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert.throws(RangeError,()=>time.round(undefined));" = false := by kernel_rfl
example : accepts "const time=Temporal.PlainTime.from(\"12:25:59.1\");assert.throws(TypeError,()=>time.round({}));" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);assert.throws(RangeError,()=>dt.round({smallestUnit:\"day\"}));" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)=>{assert.throws(RangeError,()=>dt.round({smallestUnit:unit,roundingIncrement:5}),`cannot round ${unit} here`);});" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)=>{assert.throws(RangeError,()=>dt.round({smallestUnit:unit,roundingIncrement:7}),`cannot round ${bad()} here`);});" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)=>{assert.throws(RangeError,()=>dt.round({smallestUnit:value,roundingIncrement:7}),`cannot round ${unit} here`);});" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)\n=>{assert.throws(RangeError,()=>dt.round({smallestUnit:unit,roundingIncrement:7}),`cannot round ${unit} here`);});" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);const units=[\"minutes\",\"seconds\",\"day\"];units.forEach((unit)=>{assert.throws(RangeError,()=>dt.round({smallestUnit:unit,roundingIncrement:7}),`cannot round ${unit} here`);});bad();" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(86_400_000_000_000_000_000_00n,\"UTC\");assert(zdt.round({smallestUnit:\"day\",roundingIncrement:1}) instanceof Temporal.ZonedDateTime);" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(86_400_000_000_000_000_000_00n,\"UTC\");assert.throws(RangeError,()=>zdt.round({smallestUnit:\"hour\",roundingIncrement:1}));" = false := by kernel_rfl
example : accepts "const zdt=new Temporal.ZonedDateTime(-8640000000000000000000n,\"UTC\");assert.throws(RangeError,()=>zdt.round({smallestUnit:\"day\",roundingIncrement:1}));" = false := by kernel_rfl
example : accepts "const dt=new Temporal.PlainDateTime(2000,3,16,12);" = false := by kernel_rfl

end JsProof.Test262.TemporalRoundGuard.Examples

#print axioms JsProof.Objects.Temporal.RoundGuard.solar
#print axioms JsProof.Objects.Temporal.RoundGuard.window
#print axioms JsProof.Objects.Temporal.RoundGuard.admitted
#print axioms JsProof.Objects.Temporal.RoundGuard.exclusion
#print axioms JsProof.Objects.Temporal.RoundGuard.plain_excludes_top
#print axioms JsProof.Objects.Temporal.RoundGuard.different_seconds
#print axioms JsProof.Objects.Temporal.RoundGuard.inspected
#print axioms JsProof.Objects.Temporal.RoundGuard.quantum
#print axioms JsProof.Objects.Temporal.RoundGuard.walls
#print axioms JsProof.Objects.Temporal.RoundGuard.rounded
#print axioms JsProof.Objects.Temporal.RoundGuard.start_iff
#print axioms JsProof.Objects.Temporal.RoundGuard.finish_iff
#print axioms JsProof.Objects.Temporal.RoundGuard.day_interval
#print axioms JsProof.Objects.Temporal.RoundGuard.exclusive_end
#print axioms JsProof.Objects.Temporal.RoundGuard.produced
#print axioms JsProof.Objects.Temporal.RoundGuard.calculated
#print axioms JsProof.Objects.Temporal.RoundGuard.Calculated.normal

#print axioms JsProof.Test262.TemporalRoundGuard.Home.keep
#print axioms JsProof.Test262.TemporalRoundGuard.Initial.possible
#print axioms JsProof.Test262.TemporalRoundGuard.select
#print axioms JsProof.Test262.TemporalRoundGuard.trace
#print axioms JsProof.Test262.TemporalRoundGuard.argument
#print axioms JsProof.Test262.TemporalRoundGuard.beginCall
#print axioms JsProof.Test262.TemporalRoundGuard.outcome
#print axioms JsProof.Test262.TemporalRoundGuard.finish
#print axioms JsProof.Test262.TemporalRoundGuard.call
#print axioms JsProof.Test262.TemporalRoundGuard.run
#print axioms JsProof.Test262.TemporalRoundGuard.verified
#print axioms JsProof.Test262.TemporalRoundGuard.realized


#print axioms JsProof.Test262.TemporalRoundGuard.prove
#print axioms JsProof.Test262.TemporalInstance.tested
