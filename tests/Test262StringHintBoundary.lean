import Test262StringHint
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringHint.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_same_line : accepted "var v={} if(String(v)!=='[object Object]'){throw new Test262Error('asi');}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var v={toString:function(){return 1},toString:function(){return 2}};if(String(v)!=='2'){throw new Test262Error('duplicate');}" = false := by kernel_rfl

theorem excluded_newline : accepted "var v={toString:function(){return\n7}};if(String(v)!=='7'){throw new Test262Error('newline');}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var String={};if(String(String)!=='x'){throw new Test262Error('shadow');}" = false := by kernel_rfl

theorem excluded_hook : accepted "var m={[Symbol.toPrimitive]:function(){return 5}};if(String(m)!=='5'){throw new Test262Error('hook');}" = false := by kernel_rfl

theorem excluded_unbound : accepted "if(String(unbound)!=='absent'){throw new Test262Error('missing');}" = false := by kernel_rfl

theorem excluded_wrong_error : accepted "try{var m={};String(m);throw new Test262Error('missing');}catch(x){if((x instanceof RangeError)!==true){throw new Test262Error('type');}}" = false := by kernel_rfl

theorem excluded_extra : accepted "if(String(undefined)!=='undefined'){throw new Test262Error('primitive');}call();" = false := by kernel_rfl

theorem excluded_object_bigint : accepted "if(String(new Number(1n))!=='1'){throw new Test262Error('big');}" = false := by kernel_rfl

end JsProof.Test262.StringHint.Boundary

#print axioms JsProof.Test262.StringHint.Boundary.excluded_same_line
#print axioms JsProof.Test262.StringHint.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringHint.Boundary.excluded_newline
#print axioms JsProof.Test262.StringHint.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringHint.Boundary.excluded_hook
#print axioms JsProof.Test262.StringHint.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringHint.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.StringHint.Boundary.excluded_extra
#print axioms JsProof.Test262.StringHint.Boundary.excluded_object_bigint
