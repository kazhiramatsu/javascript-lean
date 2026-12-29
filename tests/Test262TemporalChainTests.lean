import Test262TemporalChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.TemporalChain.Control
open Objects.Temporal Objects.Temporal.Civil

def accepts (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any ready
  | .error _ => false

def unit (second : String := "") (recv : String := "afterWithDay") (expect : String := "2") (year : String := "1997") :=
  "const calendar='gregory';const cases={year2000:{year:1998, month:5, day:31,calendar}" ++ second ++ "};" ++
  "for(var [name,result] of Object.entries(cases)) { const inCal=Temporal.PlainDate.from(result);" ++
  "var afterWithDay = inCal.with({day:2});" ++
  "TemporalHelpers.assertPlainDate(afterWithDay,inCal.year,inCal.month,inCal.monthCode,2," ++
  "`${name} after setting day`, inCal.era,inCal.eraYear);" ++
  "var afterWithMonth = " ++ recv ++ ".with({month:2});" ++
  "TemporalHelpers.assertPlainDate(afterWithMonth,inCal.year,2,'M02'," ++ expect ++
  ",`${name} after setting month`,inCal.era,inCal.eraYear);" ++
  "var afterWithYear=afterWithMonth.with({year:1997});" ++
  "TemporalHelpers.assertPlainDate(afterWithYear," ++ year ++
  ",2,'M02',2,`${name} after setting year`,'ce',1997); }"

def another := ",year1:{year:2016,monthCode:'M03',day:28,calendar}"
theorem basic : accepts (unit "") = true := by kernel_rfl
theorem both : accepts (unit another) = true := by kernel_rfl
theorem original : accepts (unit "" "inCal") = false := by kernel_rfl
theorem staleDay : accepts (unit "" "afterWithDay" "31") = false := by kernel_rfl
theorem staleYear : accepts (unit "" "afterWithDay" "2" "inCal.year") = false := by kernel_rfl
theorem repeated : accepts (unit (another ++ another)) = false := by kernel_rfl
theorem conflict : accepts (unit ",year1:{year:2021,era:'ce',eraYear:2020,month:6,day:2,calendar}") =
    false := by kernel_rfl
theorem residue : accepts (unit "" ++ "other();") = false := by kernel_rfl

theorem outsideTable : System.umalqura.plan 1700 = some (arithmetic .civil 1700) := by kernel_rfl
theorem priorTable : System.umalqura.plan (-640) = some (arithmetic .civil (-640)) := by kernel_rfl
theorem persianOrigin : (System.fixed .persian).plan (-621) = some (arithmetic .persian (-621)) :=
  by kernel_rfl
theorem correction : (System.fixed .persian).plan 1502 = none := by kernel_rfl

end JsProof.Test262.TemporalChain.Control

#print axioms JsProof.Test262.TemporalChain.applied
#print axioms JsProof.Test262.TemporalChain.Global.keep
#print axioms JsProof.Test262.TemporalChain.write
#print axioms JsProof.Test262.TemporalChain.declare
#print axioms JsProof.Test262.TemporalChain.free
#print axioms JsProof.Test262.TemporalChain.initialized
#print axioms JsProof.Test262.TemporalChain.bind
#print axioms JsProof.Test262.TemporalChain.entry
#print axioms JsProof.Test262.TemporalChain.runs
#print axioms JsProof.Test262.TemporalChain.single
#print axioms JsProof.Test262.TemporalChain.entries
#print axioms JsProof.Test262.TemporalChain.row
#print axioms JsProof.Test262.TemporalChain.extra
#print axioms JsProof.Test262.TemporalChain.input
#print axioms JsProof.Test262.TemporalChain.remaining
#print axioms JsProof.Test262.TemporalChain.verified
#print axioms JsProof.Test262.TemporalChain.pass
#print axioms JsProof.Test262.TemporalChain.key_member
#print axioms JsProof.Test262.TemporalChain.named
#print axioms JsProof.Test262.TemporalChain.Control.basic
#print axioms JsProof.Test262.TemporalChain.Control.both
#print axioms JsProof.Test262.TemporalChain.Control.original
#print axioms JsProof.Test262.TemporalChain.Control.staleDay
#print axioms JsProof.Test262.TemporalChain.Control.staleYear
#print axioms JsProof.Test262.TemporalChain.Control.repeated
#print axioms JsProof.Test262.TemporalChain.Control.conflict
#print axioms JsProof.Test262.TemporalChain.Control.residue
#print axioms JsProof.Test262.TemporalChain.Control.outsideTable
#print axioms JsProof.Test262.TemporalChain.Control.priorTable
#print axioms JsProof.Test262.TemporalChain.Control.persianOrigin
#print axioms JsProof.Test262.TemporalChain.Control.correction
