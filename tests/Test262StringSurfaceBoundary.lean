import Test262StringSurface
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSurface.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_helper : accepted "verifyNotConfigurable(String,'prototype');" = false := by kernel_rfl

theorem excluded_method : accepted "Function.prototype.bind=2; if(String.bind!==2){throw new Test262Error('bind');}" = false := by kernel_rfl

theorem excluded_ctor : accepted "Function.prototype.raw=1; if(String.raw!==1){throw new Test262Error('raw');}" = false := by kernel_rfl

theorem excluded_bad_own : accepted "if(!(String.hasOwnProperty('length'))){throw new Test262Error('wrong key');}" = false := by kernel_rfl

theorem excluded_alias : accepted "var w=new String('x'); if(m.length!==1){throw new Test262Error('alias');}" = false := by kernel_rfl

theorem excluded_count_var : accepted "var n=0;for(var n in String){if(n==='prototype')n++;} if(n!==0){throw new Test262Error('count');}" = false := by kernel_rfl

theorem excluded_tick_var : accepted "var n=0;for(var k in String){if(k==='prototype')m++;} if(n!==0){throw new Test262Error('count');}" = false := by kernel_rfl

theorem excluded_tick_line : accepted "var n=0;for(var k in String){if(k==='prototype')n\n++;} if(n!==0){throw new Test262Error('count');}" = false := by kernel_rfl

theorem excluded_unmodeled : accepted "var t=new String; t.valueOf=function(){return sideEffect()}; if(t!='x'){throw new Test262Error('text');}" = false := by kernel_rfl

theorem excluded_typo : accepted "if(String.length!==1){throw new Test262Error('length');} unknown();" = false := by kernel_rfl

end JsProof.Test262.StringSurface.Boundary

#print axioms JsProof.Test262.StringSurface.Boundary.excluded_helper
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_method
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_ctor
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_bad_own
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_alias
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_count_var
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_tick_var
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_tick_line
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_unmodeled
#print axioms JsProof.Test262.StringSurface.Boundary.excluded_typo
