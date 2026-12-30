import Test262TemporalMonthCap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthCap.Examples
open Objects.Temporal MonthCap

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

open Civil MonthReference
example : cap (.fixed .coptic) ⟨13,false⟩ = 6 := by kernel_rfl
example : cap (.fixed .gregory) ⟨2,false⟩ = 29 := by kernel_rfl
example : cap (.fixed .civil) ⟨2,false⟩ = 29 := by kernel_rfl
example : cap .umalqura ⟨2,false⟩ = 30 := by kernel_rfl
example : cap (.fixed .indian) ⟨1,false⟩ = 31 := by kernel_rfl
example : byMonth (.fixed .roc) 61 2 29 ⟨2,false⟩ = true := by kernel_rfl
example : byMonth (.fixed .roc) 62 2 29 ⟨2,false⟩ = false := by kernel_rfl
example : byMonth (.fixed .buddhist) 2515 1 1 ⟨2,false⟩ = false := by kernel_rfl
example : ¬ Happens .chinese ⟨6,true⟩ 31 := impossible (by decide)
example : ¬ Happens (.fixed .coptic) ⟨13,false⟩ 7 := impossible (by decide)
example : (Kind.pairs false).admits ⟨⟨2,false⟩,none⟩ = false := by kernel_rfl
example : (Kind.pairs true).admits ⟨⟨2,false⟩,none⟩ = true := by kernel_rfl
example : firstYear ⟨⟨1,false⟩,none⟩ = 1972 := by kernel_rfl
example : (periods (.fixed .coptic)).any
    (fun xs => checkRow (.fixed .coptic) xs .extra ⟨⟨13,false⟩,some 1971⟩) = true := by kernel_rfl
example : (periods (.fixed .persian)).any
    (fun xs => checkRow (.fixed .persian) xs (.group 31) ⟨⟨10,false⟩,none⟩) = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"dangi\";\nconst day=30;\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nlet pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,day,monthCode,referenceYear);\nlet constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"constrain\"});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,day,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"reject\"});\n});\n}\n" = true := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"chinese\";\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,30,`${monthCode}-30`,referenceYear);\nconst constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,30,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n});\n}\n" = true := by kernel_rfl
example : accepts "const calendar=\"chinese\";\nconst monthCodesWithYears = [\n{monthCode:'M01',referenceYear30:1970},\n{monthCode:'M01',referenceYear30:1970}\n];\nfor (const {monthCode,referenceYear30} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:1});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,1,`${monthCode}-01`,1972);\nconst pmd29=Temporal.PlainMonthDay.from({calendar,monthCode,day:29});\nTemporalHelpers.assertPlainMonthDay(pmd29,monthCode,29,`${monthCode}-29`,1972);\nconst pmd30=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd30,monthCode,30,`${monthCode}-30`,referenceYear30);\nconst constrained=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrained,monthCode,30,`${monthCode}-31 constrained`,referenceYear30);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n},`${monthCode} with day 31 should throw with reject overflow`);\n}\n" = true := by kernel_rfl
example : accepts "const calendar=\"gregory\";\nfor (const {month,monthCode,daysInMonth} of TemporalHelpers.ISOMonths) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:1});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,1,`monthCode ${monthCode} should be preserved`);\nconst pmdMonth=Temporal.PlainMonthDay.from({calendar,year:1996,month,day:1});\nTemporalHelpers.assertPlainMonthDay(pmdMonth,monthCode,1,`Equivalent monthCode ${monthCode} and month ${month} are resolved to the same PlainMonthDay`);\nconst pmdMax=Temporal.PlainMonthDay.from({calendar,monthCode,day:daysInMonth});\nTemporalHelpers.assertPlainMonthDay(pmdMax,monthCode,daysInMonth,`${monthCode} with day ${daysInMonth} should be valid`);\nconst constrained=Temporal.PlainMonthDay.from({calendar,monthCode,day:daysInMonth+1},{overflow:\"constrain\"});\nTemporalHelpers.assertPlainMonthDay(constrained,monthCode,daysInMonth,`day ${daysInMonth + 1} should be constrained to ${daysInMonth} for ${monthCode}`);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:daysInMonth+1},{overflow:\"reject\"});\n},`${monthCode} with day ${daysInMonth + 1} should throw with reject overflow`);\n}\n" = true := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1942}\n];\nconst calendar=\"chinese\";\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,30,`${monthCode}-30`,referenceYear);\nconst constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,30,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n});\n}\n" = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"dangi\";\nconst day=29;\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nlet pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,day,monthCode,referenceYear);\nlet constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"constrain\"});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,day,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"reject\"});\n});\n}\n" = false := by kernel_rfl
example : accepts "const calendar=\"chinese\";\nconst monthCodesWithYears = [\n{monthCode:'M01',referenceYear30:1970}\n];\nfor (const {monthCode,referenceYear30} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:1});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,1,`${monthCode}-01`,1972);\nconst pmd29=Temporal.PlainMonthDay.from({calendar,monthCode,day:29});\nTemporalHelpers.assertPlainMonthDay(pmd29,monthCode,30,`${monthCode}-29`,1972);\nconst pmd30=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd30,monthCode,30,`${monthCode}-30`,referenceYear30);\nconst constrained=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrained,monthCode,30,`${monthCode}-31 constrained`,referenceYear30);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n},`${monthCode} with day 31 should throw with reject overflow`);\n}\n" = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"chinese\";\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,30,`${monthCode}-30`,referenceYear);\nconst constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,30,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(pmd.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n});\n}\n" = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"dangi\";\nconst day=30;\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nlet pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,day,monthCode,referenceYear);\nlet constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"constrain\"});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,day,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"constrain\"});\n});\n}\n" = false := by kernel_rfl
example : accepts "const calendar=\"chinese\";\nconst monthCodesWithYears = [\n{monthCode:'M01',referenceYear30:1971}\n];\nfor (const {monthCode,referenceYear30} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:1});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,1,`${monthCode}-01`,1972);\nconst pmd29=Temporal.PlainMonthDay.from({calendar,monthCode,day:29});\nTemporalHelpers.assertPlainMonthDay(pmd29,monthCode,29,`${monthCode}-29`,1972);\nconst pmd30=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd30,monthCode,30,`${monthCode}-30`,referenceYear30);\nconst constrained=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrained,monthCode,30,`${monthCode}-31 constrained`,referenceYear30);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n},`${monthCode} with day 31 should throw with reject overflow`);\n}\n" = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"chinese\";\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nconst pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day:30});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,30,`${monthCode}-30`,referenceYear);\nconst constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:31});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,30,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()\n=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:31},{overflow:\"reject\"});\n});\n}\n" = false := by kernel_rfl
example : accepts "const monthCodesWithYears = [\n{monthCode:'M06L',referenceYear:1941}\n];\nconst calendar=\"dangi\";\nconst day=30;\nfor (let {monthCode,referenceYear} of monthCodesWithYears) {\nlet pmd=Temporal.PlainMonthDay.from({calendar,monthCode,day});\nTemporalHelpers.assertPlainMonthDay(pmd,monthCode,day,monthCode,referenceYear);\nlet constrain=Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"constrain\"});\nTemporalHelpers.assertPlainMonthDay(constrain,monthCode,day,`${monthCode} (constrained)`,referenceYear);\nassert.sameValue(constrain.equals(pmd),true);\nassert.throws(RangeError,()=>{Temporal.PlainMonthDay.from({calendar,monthCode,day:day + 1},{overflow:\"reject\"});\n});\n}\nextra()" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthCap.Examples

#print axioms JsProof.Objects.Temporal.MonthCap.bound
#print axioms JsProof.Objects.Temporal.MonthCap.maximum
#print axioms JsProof.Objects.Temporal.MonthCap.packed
#print axioms JsProof.Objects.Temporal.MonthCap.expanded
#print axioms JsProof.Objects.Temporal.MonthCap.tabular
#print axioms JsProof.Objects.Temporal.MonthCap.table_small
#print axioms JsProof.Objects.Temporal.MonthCap.widths_small
#print axioms JsProof.Objects.Temporal.MonthCap.hebrew
#print axioms JsProof.Objects.Temporal.MonthCap.umm_fallback
#print axioms JsProof.Objects.Temporal.MonthCap.arithmetic_cap
#print axioms JsProof.Objects.Temporal.MonthCap.day_cap
#print axioms JsProof.Objects.Temporal.MonthCap.limit
#print axioms JsProof.Objects.Temporal.MonthCap.actual
#print axioms JsProof.Objects.Temporal.MonthCap.atMost
#print axioms JsProof.Objects.Temporal.MonthCap.impossible
#print axioms JsProof.Objects.Temporal.MonthCap.last
#print axioms JsProof.Objects.Temporal.MonthCap.unique
#print axioms JsProof.Objects.Temporal.MonthCap.ordinal
#print axioms JsProof.Objects.Temporal.MonthCap.resolved
#print axioms JsProof.Objects.Temporal.MonthCap.boundary







#print axioms JsProof.Test262.TemporalMonthCap.matched
#print axioms JsProof.Test262.TemporalMonthCap.initial
#print axioms JsProof.Test262.TemporalMonthCap.derived
#print axioms JsProof.Test262.TemporalMonthCap.make
#print axioms JsProof.Test262.TemporalMonthCap.saved
#print axioms JsProof.Test262.TemporalMonthCap.distinct
#print axioms JsProof.Test262.TemporalMonthCap.early
#print axioms JsProof.Test262.TemporalMonthCap.body
#print axioms JsProof.Test262.TemporalMonthCap.Dense.keep
#print axioms JsProof.Test262.TemporalMonthCap.Dense.next
#print axioms JsProof.Test262.TemporalMonthCap.allocate
#print axioms JsProof.Test262.TemporalMonthCap.Visible.keep
#print axioms JsProof.Test262.TemporalMonthCap.required
#print axioms JsProof.Test262.TemporalMonthCap.loaded
#print axioms JsProof.Test262.TemporalMonthCap.build
#print axioms JsProof.Test262.TemporalMonthCap.Here.keep
#print axioms JsProof.Test262.TemporalMonthCap.Here.length
#print axioms JsProof.Test262.TemporalMonthCap.buildList
#print axioms JsProof.Test262.TemporalMonthCap.visit
#print axioms JsProof.Test262.TemporalMonthCap.extras
#print axioms JsProof.Test262.TemporalMonthCap.cycle
#print axioms JsProof.Test262.TemporalMonthCap.trace
#print axioms JsProof.Test262.TemporalMonthCap.verified
#print axioms JsProof.Test262.TemporalMonthCap.realized
#print axioms JsProof.Test262.TemporalMonthCap.bound
#print axioms JsProof.Test262.TemporalMonthCap.prove
