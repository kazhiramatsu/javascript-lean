import Test262TemporalTableYear
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years.Controls

def checks (cal rows separator extra : String) :=
  let source := "const calendar='" ++ cal ++ "';const options={overflow:'reject'};" ++
    "const sampleData={" ++ rows ++ "}" ++ separator ++
    "for(var [year,days] of Object.entries(sampleData)){" ++
    "const date=Temporal.PlainDateTime.from({year,month:1,calendar,day:1,hour:12,minute:34});" ++
    "assert.sameValue(date.daysInYear,days" ++ extra ++ ");}"
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | .error _ => false

example : checks "hebrew" "5730:383,5731:354," "\n" ",`days in year ${year}`" = true := by
  kernel_rfl
example : checks "chinese" "1969:354,1971:384" ";" "" = true := by kernel_rfl
example : checks "dangi" "1969:354,1971:384" "\n" "" = true := by kernel_rfl
example : checks "chinese" "1969:354,1971:383" ";" "" = false := by kernel_rfl
example : checks "hebrew" "5730:383" " " "" = false := by kernel_rfl
example : checks "hebrew" "5730:383" ";" ",`days in year ${days}`" = false := by kernel_rfl
example : checks "hebrew" "5730:383,5730:383" "\n" "" = false := by kernel_rfl
example : checks "chinese" "1971:384,1969:354" ";" "" = false := by kernel_rfl
example : checks "hebrew" "5730:383,5731:0" "\n" "" = false := by kernel_rfl

end JsProof.Test262.TemporalTable.Years.Controls

#print axioms JsProof.Test262.TemporalYear.inherited_read
#print axioms JsProof.Test262.TemporalTable.Years.valid
#print axioms JsProof.Test262.TemporalTable.Years.prepare
#print axioms JsProof.Test262.TemporalTable.Years.Example.live
#print axioms JsProof.Test262.TemporalTable.Years.construct
#print axioms JsProof.Test262.TemporalTable.Years.assertion
#print axioms JsProof.Test262.TemporalTable.Years.declare
#print axioms JsProof.Test262.TemporalTable.Years.head
#print axioms JsProof.Test262.TemporalTable.Years.binding
#print axioms JsProof.Test262.TemporalTable.Years.build
#print axioms JsProof.Test262.TemporalTable.Years.verified
#print axioms JsProof.Test262.TemporalTable.Years.realized
#print axioms JsProof.Test262.TemporalTable.Years.pass
