import Test262StringCreation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCreation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_newline : accepted "var v=String(function(){return\n[5]}()); if(v!=='5'){throw new Test262Error('incorrect');}" = false := by kernel_rfl

theorem excluded_continued : accepted "assert.sameValue(String(1),'1'); unknown();" = false := by kernel_rfl

theorem excluded_builtin : accepted "var String=new String; if(String!=''){throw new Test262Error('collision');}" = false := by kernel_rfl

theorem excluded_changing_name : accepted "var a=new String; if(a!=''){throw new Test262Error('empty');} b=new String; if(b!=''){throw new Test262Error('second');}" = false := by kernel_rfl

theorem excluded_wrong_binding : accepted "var b=new String('z'); if(a!='z'){throw new Test262Error('other');}" = false := by kernel_rfl

theorem excluded_argument : accepted "assert.sameValue(String({},extra()),'s');" = false := by kernel_rfl

theorem excluded_slash : accepted "var f=new String(5); if(f!=(1/'1')+''){throw new Test262Error('denominator');}" = false := by kernel_rfl

theorem excluded_detached_dot : accepted "assert.sameValue(String(. 222),'0.222');" = false := by kernel_rfl

theorem excluded_short_circuit : accepted "assert.sameValue(String('x')||'y','x');" = false := by kernel_rfl

theorem excluded_abrupt : accepted "var t=new String('m'); if(t!='m'){throw\nnew Test262Error('break');}" = false := by kernel_rfl

end JsProof.Test262.StringCreation.Boundary

#print axioms JsProof.Test262.StringCreation.Boundary.excluded_newline
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_continued
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_builtin
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_changing_name
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_argument
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_slash
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_detached_dot
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_short_circuit
#print axioms JsProof.Test262.StringCreation.Boundary.excluded_abrupt
