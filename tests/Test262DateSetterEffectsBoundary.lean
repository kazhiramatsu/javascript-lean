import Test262DateSetterEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetterEffects.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateSetterEffects.lexAll s | return false
  return (DateSetterEffects.parse ts).isSome

theorem excluded_over_arity : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate(NaN,{valueOf:function(){global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_bad_key : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({toString:function(){global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDay({valueOf:function(){global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_early_reference : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){secondGlobal=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_nonlocal : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){this.global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_extra_call : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){f();global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){global=8}});assert.sameValue(global,8);assert(false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var global=0;var date;var Date;date=new Date(NaN).setUTCDate({valueOf:function(){global=8}});assert.sameValue(global,8);"# = false := by kernel_rfl
theorem excluded_unsafe_literal : admitted r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){global=9007199254740993}});assert.sameValue(global,8);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_over_arity
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_bad_key
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_early_reference
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_nonlocal
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_extra_call
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_trailing
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateSetterEffects.Boundary.excluded_unsafe_literal

end JsProof.Test262.DateSetterEffects.Boundary
