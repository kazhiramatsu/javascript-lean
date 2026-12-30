import Test262TemporalMonth
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
namespace JsProof.Test262.TemporalMonth.Controls
open Objects.Temporal Objects.Temporal.CalendarYear

def checked (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

def literal (a b limit index : String) :=
  "const calendar='gregory';const options={overflow:'reject'};const sampleYears={" ++
  a ++ "," ++ b ++ "};for(var [year,daysInMonth] of Object.entries(sampleYears)){" ++
  "for(var month=1;month<" ++ limit ++ ";month++){" ++
  "const date=Temporal.PlainDate.from({year,month,day:1,calendar});" ++
  "assert.sameValue(date.daysInMonth,daysInMonth[" ++ index ++ "],`${date}`);}}"

def loop (a b : String) := literal a b "daysInMonth.length" "month-1"
def leap := "2000:[31,29,0]"
def common := "2100:[31,28,0]"

-- A length of three yields only two iterations. The sentinel cell at
-- offset two is deliberately wrong for March and cannot be consulted.
theorem lengthBound : checked (loop leap common) = true := by kernel_rfl
theorem extraVisit : checked (literal leap common "4" "month-1") = false := by kernel_rfl
theorem wrongFebruary : checked (loop leap "2100:[31,29,0]") = false := by kernel_rfl
theorem inverted : checked (loop common leap) = false := by kernel_rfl
theorem duplicate : checked (loop leap leap) = false := by kernel_rfl
theorem emptyRange : checked (literal leap common "1" "month-1") = false := by kernel_rfl
theorem hole : checked (loop "2000:[31,,29]" common) = false := by kernel_rfl
theorem wrongSlot : checked (literal leap common "3" "month") = false := by kernel_rfl

def computedTable (rhs : String) :=
  "const calendar='islamic-civil';const options={overflow:'reject'};" ++
  "const leapYear=1390;const commonYear=1391;" ++
  "const leapYearDaysInMonth=[30];const commonYearDaysInMonth=[30];" ++
  "const daysInMonth={};daysInMonth[leapYear]=leapYearDaysInMonth;" ++
  "daysInMonth[commonYear]=commonYearDaysInMonth;" ++
  "for(let year of [leapYear,commonYear]){for(var month=1;month<2;month++){" ++
  "const date=Temporal.PlainYearMonth.from({year,month,calendar});" ++
  "assert.sameValue(date.daysInMonth,daysInMonth[" ++ rhs ++ "][month-1],`${date}`);}}"

theorem computedYear : checked (computedTable "year") = true := by kernel_rfl
theorem wrongYear : checked (computedTable "leapYear") = false := by kernel_rfl

def arms (n : String) :=
  "const calendar='coptic';const options={overflow:'reject'};" ++
  "const leapYear=1703;const commonYear=1704;" ++
  "for(var year of [leapYear,commonYear]){for(var month=1;month<14;month++){" ++
  "const date=Temporal.PlainDate.from({year,month,day:1,calendar});" ++
  "if(month!==13)assert.sameValue(date.daysInMonth,30,`${date}`);" ++
  "else if(year==leapYear)assert.sameValue(date.daysInMonth,6,`${date}`);" ++
  "else assert.sameValue(date.daysInMonth," ++ n ++ ",`${date}`);}}"

theorem lastMonth : checked (arms "5") = true := by kernel_rfl
theorem wrongLastMonth : checked (arms "6") = false := by kernel_rfl
theorem outOfRange : CalendarMonth.width (Calendar.coptic.widths 1703) 13 = none := by kernel_rfl
theorem gregorianFebruary :
    CalendarMonth.day .gregory 2000 1 = (Date.mk 2000 2 1).epochDays := by kernel_rfl
theorem differentOrigin :
    CalendarMonth.day .civil 1390 0 = CalendarMonth.day .tbla 1390 0 + 1 := by kernel_rfl

def sample (first second limit : String) :=
  "const calendar='chinese';const options={overflow:'reject'};" ++
  "const sampleYears={" ++ first ++ "," ++ second ++ ",};" ++
  "for(var [year,daysInMonth] of Object.entries(sampleYears)){" ++
  "for(var month=1;month<" ++ limit ++ ";month++){" ++
  "const date=Temporal.PlainYearMonth.from({year,month,calendar});" ++
  "assert.sameValue(date.daysInMonth,daysInMonth[month-1],`${date}`);}}"

theorem lunarRows : checked (sample "1971:[29,30,0]" "1972:[29,30,0]" "daysInMonth.length") :=
  by kernel_rfl
theorem wrongLunarWidth : checked (sample "1971:[29,29,0]" "1972:[29,30,0]" "daysInMonth.length") =
    false := by kernel_rfl
theorem missingCell : checked (sample "1971:[29,30]" "1972:[29,30]" "4") =
    false := by kernel_rfl
theorem unavailable : checked (sample "1898:[30,29]" "1972:[29,30]" "2") =
    false := by kernel_rfl
theorem beforeFinal : checked (sample "1971:[29,30,0]" "1972:[29,30,0]" "4") =
    false := by kernel_rfl
theorem leapRecovery :
    CalendarSpan.valid (.lunar .hebrew false) .zoned 5779 5 = true := by kernel_rfl
theorem leapWidth :
    CalendarMonth.width ((Series.lunar .hebrew false).widths 5779) 5 = some 30 := by kernel_rfl

end JsProof.Test262.TemporalMonth.Controls
#print axioms JsProof.Test262.TemporalMonth.Controls.lunarRows
#print axioms JsProof.Test262.TemporalMonth.Controls.wrongLunarWidth
#print axioms JsProof.Test262.TemporalMonth.Controls.missingCell
#print axioms JsProof.Test262.TemporalMonth.Controls.unavailable
#print axioms JsProof.Test262.TemporalMonth.Controls.beforeFinal
#print axioms JsProof.Test262.TemporalMonth.Controls.leapRecovery
#print axioms JsProof.Test262.TemporalMonth.Controls.leapWidth

#print axioms JsProof.Test262.TemporalMonth.Controls.lengthBound
#print axioms JsProof.Test262.TemporalMonth.Controls.extraVisit
#print axioms JsProof.Test262.TemporalMonth.Controls.wrongFebruary
#print axioms JsProof.Test262.TemporalMonth.Controls.inverted
#print axioms JsProof.Test262.TemporalMonth.Controls.duplicate
#print axioms JsProof.Test262.TemporalMonth.Controls.emptyRange
#print axioms JsProof.Test262.TemporalMonth.Controls.hole
#print axioms JsProof.Test262.TemporalMonth.Controls.wrongSlot
#print axioms JsProof.Test262.TemporalMonth.Controls.computedYear
#print axioms JsProof.Test262.TemporalMonth.Controls.wrongYear
#print axioms JsProof.Test262.TemporalMonth.Controls.lastMonth
#print axioms JsProof.Test262.TemporalMonth.Controls.wrongLastMonth
#print axioms JsProof.Test262.TemporalMonth.Controls.outOfRange
#print axioms JsProof.Test262.TemporalMonth.Controls.gregorianFebruary
#print axioms JsProof.Test262.TemporalMonth.Controls.differentOrigin
#print axioms JsProof.Objects.Enumerate.fresh_data
#print axioms JsProof.Objects.Enumerate.entry
#print axioms JsProof.Objects.Enumerate.two_entries
#print axioms JsProof.Objects.Temporal.CalendarSpan.first
#print axioms JsProof.Objects.Temporal.CalendarSpan.getter
#print axioms JsProof.Objects.Temporal.CalendarMonth.width
#print axioms JsProof.Objects.Temporal.CalendarMonth.contains
#print axioms JsProof.Objects.Temporal.CalendarMonth.first
#print axioms JsProof.Objects.Temporal.CalendarMonth.getter
#print axioms JsProof.Test262.TemporalMonth.lexAll
#print axioms JsProof.Test262.TemporalMonth.parse
#print axioms JsProof.Test262.TemporalMonth.check
#print axioms JsProof.Test262.TemporalMonth.prepare
#print axioms JsProof.Test262.TemporalMonth.fields
#print axioms JsProof.Test262.TemporalMonth.order
#print axioms JsProof.Test262.TemporalMonth.Live.keep
#print axioms JsProof.Test262.TemporalMonth.Example.live
#print axioms JsProof.Test262.TemporalMonth.construct
#print axioms JsProof.Test262.TemporalMonth.result_at
#print axioms JsProof.Test262.TemporalMonth.message
#print axioms JsProof.Test262.TemporalMonth.row_iff
#print axioms JsProof.Test262.TemporalMonth.all_months
#print axioms JsProof.Test262.TemporalMonth.layout
#print axioms JsProof.Test262.TemporalMonth.computed
#print axioms JsProof.Test262.TemporalMonth.new_pair
#print axioms JsProof.Test262.TemporalMonth.entries
#print axioms JsProof.Test262.TemporalMonth.opened
#print axioms JsProof.Test262.TemporalMonth.pull
#print axioms JsProof.Test262.TemporalMonth.end_step
#print axioms JsProof.Test262.TemporalMonth.missing_return
#print axioms JsProof.Test262.TemporalMonth.destructure
#print axioms JsProof.Test262.TemporalMonth.Bound.keep
#print axioms JsProof.Test262.TemporalMonth.unpack
#print axioms JsProof.Test262.TemporalMonth.length
#print axioms JsProof.Test262.TemporalMonth.array
#print axioms JsProof.Test262.TemporalMonth.first
#print axioms JsProof.Test262.TemporalMonth.second
#print axioms JsProof.Test262.TemporalMonth.literal
#print axioms JsProof.Test262.TemporalMonth.ready
#print axioms JsProof.Test262.TemporalMonth.read_cell
#print axioms JsProof.Test262.TemporalMonth.equals_iff
#print axioms JsProof.Test262.TemporalMonth.subtract
#print axioms JsProof.Test262.TemporalMonth.evaluate
#print axioms JsProof.Test262.TemporalMonth.closed
#print axioms JsProof.Test262.TemporalMonth.inner
#print axioms JsProof.Test262.TemporalMonth.fixed
#print axioms JsProof.Test262.TemporalMonth.declare
#print axioms JsProof.Test262.TemporalMonth.head
#print axioms JsProof.Test262.TemporalMonth.turn
#print axioms JsProof.Test262.TemporalMonth.outer
#print axioms JsProof.Test262.TemporalMonth.verified
#print axioms JsProof.Test262.TemporalMonth.realized
#print axioms JsProof.Test262.TemporalMonth.pass
