import Test262TemporalLunarDelta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalLunarDelta.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = true := by kernel_rfl
example : accepts "const calendar='dangi';const durationCases={days:{duration:{days:5},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},weeks:{duration:{weeks:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},months:{duration:{months:4},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},years:{duration:{years:1,months:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.ZonedDateTime.from({...startDate,timeZone:'UTC',calendar});const end=start.add(duration.negated());const diff=start.since(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = true := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={months:{duration:{months:3},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainYearMonth.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = true := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{result,duration,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.since(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={weeks:{duration:{days:29},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...result,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(duration,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:8000,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='dangi';const durationCases={days:{duration:{days:3},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},days:{duration:{days:4},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='dangi';const durationCases={days:{duration:{days:5},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},weeks:{duration:{weeks:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},months:{duration:{months:4},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},years:{duration:{years:1,months:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.ZonedDateTime.from({...startDate,timeZone:'Asia/Seoul',calendar});const end=start.add(duration.negated());const diff=start.since(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}" = false := by kernel_rfl
example : accepts "const calendar='dangi';const durationCases={days:{duration:{days:5},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},weeks:{duration:{weeks:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},months:{duration:{months:4},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}},years:{duration:{years:1,months:2},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.ZonedDateTime.from({...startDate,timeZone:'UTC',calendar});const end=start.add(duration.negated());const diff=start.since(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${result}`);}" = false := by kernel_rfl
example : accepts "const calendar='chinese';const durationCases={days:{duration:{days:1},result:{year:2021,month:1,monthCode:'M01',day:2,},startDate:{year:2018,month:2,day:1}}};for(var [unit,{duration,result,startDate}] of Object.entries(durationCases)){duration=Temporal.Duration.from(duration);const start=Temporal.PlainDate.from({...startDate,calendar});const end=start.add(duration);const diff=start.until(end,{largestUnit:unit});TemporalHelpers.assertDurationsEqual(diff,duration,`${unit}`);}x;" = false := by kernel_rfl

end JsProof.Test262.TemporalLunarDelta.Examples



#print axioms JsProof.Test262.TemporalLunarDelta.calculated
#print axioms JsProof.Test262.TemporalLunarDelta.Calculation.recovers
#print axioms JsProof.Test262.TemporalLunarDelta.Calculation.initial
#print axioms JsProof.Test262.TemporalLunarDelta.family
#print axioms JsProof.Test262.TemporalLunarDelta.Live.keep
#print axioms JsProof.Test262.TemporalLunarDelta.Live.resolve
#print axioms JsProof.Test262.TemporalLunarDelta.Sample.live
#print axioms JsProof.Test262.TemporalLunarDelta.supply
#print axioms JsProof.Test262.TemporalLunarDelta.build
#print axioms JsProof.Test262.TemporalLunarDelta.keepsSlot
#print axioms JsProof.Test262.TemporalLunarDelta.construct
#print axioms JsProof.Test262.TemporalLunarDelta.names
#print axioms JsProof.Test262.TemporalLunarDelta.ordinary
#print axioms JsProof.Test262.TemporalLunarDelta.Here.keep
#print axioms JsProof.Test262.TemporalLunarDelta.Present.keep
#print axioms JsProof.Test262.TemporalLunarDelta.allocate
#print axioms JsProof.Test262.TemporalLunarDelta.literals
#print axioms JsProof.Test262.TemporalLunarDelta.extra
#print axioms JsProof.Test262.TemporalLunarDelta.objectEntries
#print axioms JsProof.Test262.TemporalLunarDelta.readAll
#print axioms JsProof.Test262.TemporalLunarDelta.pointersOK
#print axioms JsProof.Test262.TemporalLunarDelta.destructure
#print axioms JsProof.Test262.TemporalLunarDelta.compare
#print axioms JsProof.Test262.TemporalLunarDelta.visit
#print axioms JsProof.Test262.TemporalLunarDelta.verified
#print axioms JsProof.Test262.TemporalLunarDelta.realized
#print axioms JsProof.Test262.TemporalLunarDelta.prove
