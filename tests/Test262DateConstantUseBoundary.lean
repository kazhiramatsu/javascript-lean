import Test262DateConstantUse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateConstantUse.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateConstantUse.lexAll s | return false
  return (DateConstantUse.parse ts).isSome

theorem excluded_overrides_helper : admitted r#"var date_2100_start=new Date(start_of_time);assert.sameValue(typeof date_2100_start,"object");"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var prior=new Date(date_1999_start); assert.sameValue(typeof prior, "object"); var next=new Date(date_2000_start); assert(Date.prototype.isPrototypeOf(next));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var prior=new Date(date_1999_end,0); assert.sameValue(typeof prior, "object"); var next=new Date(date_2000_start); assert(Date.prototype.isPrototypeOf(next));"# = false := by kernel_rfl
theorem excluded_number : admitted r#"Date.prototype.toString=Object.prototype.toString; var edge=new Date(0); assert.sameValue(edge.toString(), "[object Date]");"# = false := by kernel_rfl

theorem endpoint_decimal : DateConstants.execute "var a=-8.64e15;var b=8.64e15;" =
    some [("a",-Objects.Dates.limit),("b",Objects.Dates.limit)] := by kernel_rfl

theorem rejected_overflow : DateConstants.execute "var a=9.99e15;" = none := by kernel_rfl
theorem rejected_shadow : DateConstants.check "var date_1900_start=0;" = false := by kernel_rfl
theorem rejected_zero : DateConstants.execute "var a=-0;" = none := by kernel_rfl

#print axioms JsProof.Test262.DateConstantUse.Boundary.endpoint_decimal
#print axioms JsProof.Test262.DateConstantUse.Boundary.rejected_overflow
#print axioms JsProof.Test262.DateConstantUse.Boundary.rejected_shadow
#print axioms JsProof.Test262.DateConstantUse.Boundary.rejected_zero
#print axioms JsProof.Test262.DateConstantUse.Boundary.excluded_overrides_helper
#print axioms JsProof.Test262.DateConstantUse.Boundary.excluded_unknown
#print axioms JsProof.Test262.DateConstantUse.Boundary.excluded_extra
#print axioms JsProof.Test262.DateConstantUse.Boundary.excluded_number

end JsProof.Test262.DateConstantUse.Boundary
