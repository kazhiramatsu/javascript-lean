import Test262TemporalEraValidation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalEraValidation.Examples
open Objects.Temporal EraValidation

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

open Civil
example : lower ⟨.fixed .gregory,"BcE"⟩ = "bce" := by kernel_rfl
example : unpaired (request ⟨.date,.empty⟩ ⟨.fixed .roc,""⟩ false) = true := by kernel_rfl
example : unknown (request ⟨.date,.empty⟩ ⟨.fixed .roc,""⟩ false) = false := by kernel_rfl
example : unknown (request ⟨.date,.xyz false⟩ ⟨.fixed .roc,""⟩ false) = true := by kernel_rfl
example : unknown (request ⟨.date,.xyz true⟩ ⟨.chinese,""⟩ false) = false := by kernel_rfl
example : evaluate (request ⟨.date,.mixed⟩ ⟨.fixed .gregory,"BcE"⟩ false) = none := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"bE\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainYearMonth,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = true := by kernel_rfl
example : accepts "const calendarsWithEras = [\"hebrew\"];\nconst calendarsWithoutEras = [\"dangi\"];\ncalendarsWithEras.forEach((calendar)=>{assert.throws(TypeError,()=>Temporal.PlainMonthDay.from({year:2000,month:1,day:1,era:\"\",calendar}),`missing eraYear with era present in calendar ${calendar}`);});\ncalendarsWithoutEras.forEach((calendar)=>{const result=Temporal.PlainMonthDay.from({year:2000,month:1,day:1,era:\"\",calendar});assert.sameValue(result instanceof Temporal.PlainMonthDay,true,`era should be ignored for calendar ${calendar}`);});\n" = true := by kernel_rfl
example : accepts "const calendarsWithEras = [\"hebrew\"];\n\ncalendarsWithEras.forEach((calendar)=>{assert.throws(RangeError,()=>Temporal.ZonedDateTime.from({month:1,day:1,hour:12,minute:34,timeZone:\"UTC\",era:\"xyz\",eraYear:2025,calendar}),`xyz is not a valid era in calendar ${calendar}`);});\n\n" = true := by kernel_rfl
example : accepts "const calendarsWithEras = [\"hebrew\"];\nconst calendarsWithoutEras = [\"dangi\"];\ncalendarsWithEras.forEach((calendar)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar}),`xyz is not a valid era in calendar ${calendar}`);});\ncalendarsWithoutEras.forEach((calendar)=>{const result=Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar});assert.sameValue(result instanceof Temporal.PlainDateTime,true,`era should be ignored for calendar ${calendar}`);});\n" = true := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"ethioaa\",era:\"Aa\"},{calendar:\"ethiopic\",era:\"aA\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainDate.from({calendar,era,eraYear:1,month:1,day:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainDate.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,day:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainDate,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = true := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"bE\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(TypeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainYearMonth,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = false := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"be\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainYearMonth,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = false := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"QQ\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainYearMonth,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = false := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"bE\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era,eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainYearMonth,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = false := by kernel_rfl
example : accepts "const calendarsWithCaseInvalidEras = [{calendar:\"buddhist\",era:\"bE\"},{calendar:\"japanese\",era:\"ReiWa\"}];\nfor (const {calendar,era} of calendarsWithCaseInvalidEras) {\nassert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar,era,eraYear:1,month:1,}),`'${era}' is not a recognized era in calendar '${calendar}'`,);\nconst dateLowerCaseEra=Temporal.PlainYearMonth.from({calendar,era:era.toLowerCase(),eraYear:1,month:1,});\nassert.sameValue(dateLowerCaseEra instanceof Temporal.PlainDate,true,`'${era.toLowerCase()}' is an era in calendar '${calendar}'`,);\n}\n" = false := by kernel_rfl
example : accepts "const calendarsWithEras = [\"hebrew\"];\nconst calendarsWithoutEras = [\"roc\"];\ncalendarsWithEras.forEach((calendar)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar}),`xyz is not a valid era in calendar ${calendar}`);});\ncalendarsWithoutEras.forEach((calendar)=>{const result=Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar});assert.sameValue(result instanceof Temporal.PlainDateTime,true,`era should be ignored for calendar ${calendar}`);});\n" = false := by kernel_rfl
example : accepts "const calendarsWithEras = [\"chinese\"];\nconst calendarsWithoutEras = [\"dangi\"];\ncalendarsWithEras.forEach((calendar)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar}),`xyz is not a valid era in calendar ${calendar}`);});\ncalendarsWithoutEras.forEach((calendar)=>{const result=Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar});assert.sameValue(result instanceof Temporal.PlainDateTime,true,`era should be ignored for calendar ${calendar}`);});\n" = false := by kernel_rfl
example : accepts "const calendarsWithEras = [\"hebrew\"];\nconst calendarsWithoutEras = [\"dangi\"];\ncalendarsWithEras.forEach((calendar)=>{assert.throws(RangeError,()=>Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar}),`xyz is not a valid era in calendar ${calendar}`);});\ncalendarsWithoutEras.forEach((calendar)=>{const result=Temporal.PlainDateTime.from({year:2025,month:1,day:1,hour:12,minute:34,era:\"xyz\",eraYear:2025,calendar});assert.sameValue(result instanceof Temporal.PlainDateTime,true,`era should be ignored for calendar ${calendar}`);});\nthrow 1;" = false := by kernel_rfl

end JsProof.Test262.TemporalEraValidation.Examples

#print axioms JsProof.Objects.Temporal.EraValidation.incomplete
#print axioms JsProof.Objects.Temporal.EraValidation.unrecognized
#print axioms JsProof.Objects.Temporal.EraValidation.cannot_resolve
#print axioms JsProof.Objects.Temporal.EraValidation.ignored
#print axioms JsProof.Objects.Temporal.EraValidation.unpack
#print axioms JsProof.Objects.Temporal.EraValidation.selected
#print axioms JsProof.Objects.Temporal.EraValidation.stored
#print axioms JsProof.Objects.Temporal.EraValidation.accepted
#print axioms JsProof.Objects.Temporal.EraValidation.disjoint
#print axioms JsProof.Objects.Temporal.EraValidation.invalid
#print axioms JsProof.Objects.Temporal.EraValidation.pair_required





#print axioms JsProof.Test262.TemporalEraValidation.refused
#print axioms JsProof.Test262.TemporalEraValidation.incompatible
#print axioms JsProof.Test262.TemporalEraValidation.result
#print axioms JsProof.Test262.TemporalEraValidation.converted
#print axioms JsProof.Test262.TemporalEraValidation.different
#print axioms JsProof.Test262.TemporalEraValidation.calendar
#print axioms JsProof.Test262.TemporalEraValidation.family
#print axioms JsProof.Test262.TemporalEraValidation.failed
#print axioms JsProof.Test262.TemporalEraValidation.omitted
#print axioms JsProof.Test262.TemporalEraValidation.Live.keep
#print axioms JsProof.Test262.TemporalEraValidation.possible
#print axioms JsProof.Test262.TemporalEraValidation.tested
#print axioms JsProof.Test262.TemporalEraValidation.built
#print axioms JsProof.Test262.TemporalEraValidation.rejected
#print axioms JsProof.Test262.TemporalEraValidation.session
#print axioms JsProof.Test262.TemporalEraValidation.Visible.keep
#print axioms JsProof.Test262.TemporalEraValidation.loaded
#print axioms JsProof.Test262.TemporalEraValidation.entry
#print axioms JsProof.Test262.TemporalEraValidation.Here.keep
#print axioms JsProof.Test262.TemporalEraValidation.Here.length
#print axioms JsProof.Test262.TemporalEraValidation.buildList
#print axioms JsProof.Test262.TemporalEraValidation.shapeFacts
#print axioms JsProof.Test262.TemporalEraValidation.plain
#print axioms JsProof.Test262.TemporalEraValidation.additional
#print axioms JsProof.Test262.TemporalEraValidation.source
#print axioms JsProof.Test262.TemporalEraValidation.visit
#print axioms JsProof.Test262.TemporalEraValidation.later
#print axioms JsProof.Test262.TemporalEraValidation.verified
#print axioms JsProof.Test262.TemporalEraValidation.realized
#print axioms JsProof.Test262.TemporalEraValidation.nil
#print axioms JsProof.Test262.TemporalEraValidation.cons
#print axioms JsProof.Test262.TemporalEraValidation.checked
#print axioms JsProof.Test262.TemporalEraValidation.prove
#print axioms JsProof.Test262.TemporalEraValidation.certify
