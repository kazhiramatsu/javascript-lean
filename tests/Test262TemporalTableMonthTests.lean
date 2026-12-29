import Test262TemporalTableMonthRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 4300000
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Months.Controls

def checkRows (rows : String) :=
  let src := "const calendar='hebrew';const options={overflow:'reject'};const sampleYears={" ++
    rows ++ "};for(var [year,daysInMonth] of Object.entries(sampleYears)){" ++
    "for(var month=1;month<daysInMonth.length;month++){" ++
    "const date=Temporal.PlainDate.from({year,month,day:1,calendar});" ++
    "assert.sameValue(date.daysInMonth,daysInMonth[month-1],`${date}`);}}"
  match TemporalMonth.lexAll src with
  | .ok ts => (parse ts).any check
  | .error _ => false

-- Bounds come from each row. In particular, zero at the final position
-- is never compared by this loop.
example : checkRows "5730:[30,0],5732:[30,30,0],5778:[30,29,0]," = true := by kernel_rfl
example : checkRows "5730:[30,0],5732:[30,30,0],5778:[30,30,0]" = false := by kernel_rfl
example : checkRows "5730:[30,0],5732:[30,0],5732:[30,0]" = false := by kernel_rfl
example : checkRows "5730:[30,0],5778:[30,0],5732:[30,0]" = false := by kernel_rfl
example : checkRows "5730:[30,0],5732:[30,0],,5778:[30,0]" = false := by kernel_rfl

end JsProof.Test262.TemporalTable.Months.Controls

#print axioms JsProof.Objects.Enumerate.Indexed.fresh_append
#print axioms JsProof.Test262.TemporalTable.Literal.install
#print axioms JsProof.Test262.TemporalTable.ordered
#print axioms JsProof.Test262.TemporalTable.traverse
#print axioms JsProof.Test262.TemporalTable.run
#print axioms JsProof.Test262.TemporalTable.Months.build
#print axioms JsProof.Test262.TemporalTable.Months.ready
#print axioms JsProof.Test262.TemporalTable.Months.create
#print axioms JsProof.Test262.TemporalTable.Months.realized
#print axioms JsProof.Test262.TemporalTable.Months.pass
