import Test262StringPointBulk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointBulk.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_setter : admitted r#"String.fromCodePoint=foo;"# = false := by kernel_rfl
theorem excluded_power : admitted r#"var counter=Math.pow(2,14)*3/2;"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"while(counter-->=0){"# = false := by kernel_rfl
theorem excluded_bad_compare : admitted r#"while(--counter>0){"# = false := by kernel_rfl
theorem excluded_correction : admitted r#"while(- -counter>=0){"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"result.push(obj.x);"# = false := by kernel_rfl
theorem excluded_proxy : admitted r#"var result=new Proxy([],{});"# = false := by kernel_rfl
theorem excluded_callee : admitted r#"String.fromCodePoint.apply(null,args);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(String.fromCodePoint(0),'x');foo();"# = false := by kernel_rfl
theorem excluded_range_error : admitted r#"assert.throws(TypeError,function(){String.fromCodePoint(-2);});"# = false := by kernel_rfl
theorem excluded_unsafe_number : admitted r#"assert.sameValue(String.fromCodePoint(9007199254740992),'');"# = false := by kernel_rfl
theorem excluded_reserved_name : admitted r#"assert.sameValue(String.propertyIsEnumerable('foo'),false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_setter
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_power
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_postfix
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_bad_compare
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_correction
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_effect
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_proxy
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_callee
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_extra
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_range_error
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_unsafe_number
#print axioms JsProof.Test262.StringPointBulk.Boundary.excluded_reserved_name

theorem incomplete : assemble [] [.counter,.empty,.test,.push (.literal 0),.endWhile] = none := rfl

theorem boundary : Formula.ok (.add 1114111 1) = false := by kernel_rfl

#print axioms JsProof.Test262.StringPointBulk.Boundary.incomplete
#print axioms JsProof.Test262.StringPointBulk.Boundary.boundary

end JsProof.Test262.StringPointBulk.Boundary
