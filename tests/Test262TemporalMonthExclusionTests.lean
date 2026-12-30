import Test262TemporalMonthExclusion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthExclusion.Examples
open Objects.Temporal GeneratorMeta

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

open Civil
example : MonthBound.fits .hebrew ⟨5,true⟩ = true := by kernel_rfl
example : (Civil.System.hebrew.plan 5784).bind (·.ordinal ⟨5,true⟩) = some 6 := by kernel_rfl
example : (Civil.System.hebrew.plan 5785).bind (·.ordinal ⟨5,true⟩) = none := by kernel_rfl
example : generated 1 = ascii "M01L" := by kernel_rfl
example : generated 12 = ascii "M12L" := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = true := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDateTime.from({year:5791,monthCode:'M13',day:1,hour:12,minute:34,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDateTime.from({year:5792,monthCode:'M13',day:1,hour:12,minute:34,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDateTime.from({year:5791,monthCode,day:1,hour:12,minute:34,calendar});});}\n" = true := by kernel_rfl
example : accepts "const calendar=\"hebrew\";\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1});},`M13 should not be a valid month code for ${calendar} calendar`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1},{overflow:\"constrain\"});},`M13 should not be valid for ${calendar} calendar even with constrain overflow`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1},{overflow:\"reject\"});},`M13 should not be valid for ${calendar} calendar with reject overflow`);\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainMonthDay.from({monthCode,day:1,calendar});});}\n" = true := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainYearMonth.from({year:5791,monthCode:'M13',calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainYearMonth.from({year:5792,monthCode:'M13',calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainYearMonth.from({year:5791,monthCode,calendar});});}\n" = true := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.ZonedDateTime.from({year:5791,monthCode:'M13',day:1,hour:12,minute:34,timeZone:'UTC',calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.ZonedDateTime.from({year:5792,monthCode:'M13',day:1,hour:12,minute:34,timeZone:'UTC',calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.ZonedDateTime.from({year:5791,monthCode,day:1,hour:12,minute:34,timeZone:'UTC',calendar});});}\n" = true := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:0,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M12',day:1,calendar});},'M12 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M12',day:1,calendar});},'M12 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=13;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i\n++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===6)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)break;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(1, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ j.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()\n=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDateTime.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar='hebrew';\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5791,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nassert.throws(RangeError,()=>{Temporal.PlainDate.from({year:5792,monthCode:'M13',day:1,calendar});},'M13 should not be a valid month code');\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainDate.from({year:5791,monthCode,day:1,calendar});});}\ni=1;" = false := by kernel_rfl
example : accepts "const calendar=\"hebrew\";\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1});},`M13 should not be a valid month code for ${calendar} calendar`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1},{overflow:\"reject\"});},`M13 should not be valid for ${calendar} calendar even with constrain overflow`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M13\",day:1},{overflow:\"reject\"});},`M13 should not be valid for ${calendar} calendar with reject overflow`);\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainMonthDay.from({monthCode,day:1,calendar});});}\n" = false := by kernel_rfl
example : accepts "const calendar=\"hebrew\";\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M05L\",day:1});},`M05L should not be a valid month code for ${calendar} calendar`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M05L\",day:1},{overflow:\"constrain\"});},`M05L should not be valid for ${calendar} calendar even with constrain overflow`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode:\"M05L\",day:1},{overflow:\"reject\"});},`M05L should not be valid for ${calendar} calendar with reject overflow`);\nfor(var i=1;i<=12;i++){ if(i===5)continue;\nconst monthCode=`M${ i.toString().padStart(2, \"0\") }L`;\nassert.throws(RangeError,function(){Temporal.PlainMonthDay.from({monthCode,day:1,calendar});});}\n" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthExclusion.Examples

#print axioms JsProof.Test262.TemporalMonthExclusion.counter1
#print axioms JsProof.Test262.TemporalMonthExclusion.counter2
#print axioms JsProof.Test262.TemporalMonthExclusion.counter3
#print axioms JsProof.Test262.TemporalMonthExclusion.counter4
#print axioms JsProof.Test262.TemporalMonthExclusion.counter5
#print axioms JsProof.Test262.TemporalMonthExclusion.counter6
#print axioms JsProof.Test262.TemporalMonthExclusion.counter7
#print axioms JsProof.Test262.TemporalMonthExclusion.counter8
#print axioms JsProof.Test262.TemporalMonthExclusion.counter9
#print axioms JsProof.Test262.TemporalMonthExclusion.counter10
#print axioms JsProof.Test262.TemporalMonthExclusion.counter11
#print axioms JsProof.Test262.TemporalMonthExclusion.counter12
#print axioms JsProof.Test262.TemporalMonthExclusion.counter
#print axioms JsProof.Test262.TemporalMonthExclusion.done



#print axioms JsProof.Test262.TemporalMonthExclusion.missing
#print axioms JsProof.Test262.TemporalMonthExclusion.rejects
#print axioms JsProof.Test262.TemporalMonthExclusion.initial
#print axioms JsProof.Test262.TemporalMonthExclusion.start
#print axioms JsProof.Test262.TemporalMonthExclusion.advance
#print axioms JsProof.Test262.TemporalMonthExclusion.branch
#print axioms JsProof.Test262.TemporalMonthExclusion.iterate
#print axioms JsProof.Test262.TemporalMonthExclusion.verified
#print axioms JsProof.Test262.TemporalMonthExclusion.realized
#print axioms JsProof.Test262.TemporalMonthExclusion.prove
