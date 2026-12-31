import Test262IntlLunarMonth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
open JsProof.Test262 JsProof.Objects
namespace MonthExamples
open Intl.LunarMonth Intl.Options

def h : Row := ⟨.hebrew,march true,ascii "year"⟩
def x : Row := ⟨.dangi,chinese true,ascii "relatedYear"⟩
def y : Row := ⟨.chinese,chinese false,ascii "relatedYear"⟩

example : h.output.map Intl.NumberSpan.render = some (ascii "5 Adar II 5784") := by kernel_rfl
example : x.output.map Intl.NumberSpan.render = some (ascii "Fourth Monthbis 1, 2020(geng-zi)") :=
  by kernel_rfl
example : y.output.map Intl.NumberSpan.render = some (ascii "Fourth Month 11, 2019(ji-hai)") :=
  by kernel_rfl
example : verify [x,y,h,x,h,y] = true := by kernel_rfl
example : verify [x,y,h,x,h] = false := by kernel_rfl
example : ({x with expected:=ascii "year"} : Row).valid = false := by kernel_rfl
example : ({x with stamp:=⟨2020,13,1⟩} : Row).valid = false := by kernel_rfl
example : read .hebrew h.instant ≠ some ⟨5784,6,⟨5,true⟩,5⟩ := by
  change read .hebrew (Intl.DatePrimitive.millis (march true).date) ≠ _
  rw [adar.1]
  decide

end MonthExamples

#print axioms JsProof.Test262.IntlLunarMonth.passBoth
#print axioms JsProof.Test262.IntlLunarMonth.verified
#print axioms JsProof.Objects.Intl.LunarMonth.eastAsian
#print axioms JsProof.Objects.Intl.LunarMonth.adar
#print axioms JsProof.Objects.Intl.LunarMonth.rebuilt
#print axioms JsProof.Objects.Intl.LunarMonth.observed
#print axioms JsProof.Objects.Intl.LunarMonth.verified
