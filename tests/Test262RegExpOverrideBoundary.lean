import Test262RegExpOverride
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOverride.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unknown : accepted "var opts=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,other)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_object_name : accepted "var opts={};try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_rebind : accepted "var RegExp=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,RegExp)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_rebind_error : accepted "var SyntaxError=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,SyntaxError)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_invalid_inner : accepted "try{throw new Test262Error(\"generated\"+(new RegExp(new RegExp(\"??\"),\"x\")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_bad_literal : accepted "try{throw new Test262Error(\"generated\"+(RegExp(/?/g,7)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_subclass : accepted "try{throw new Test262Error(\"generated\"+(new Other(/k/,{})));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_trapped : accepted "try{throw new Test262Error(\"generated\"+(RegExp(/k/,{toString(){return 'x';}})));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_binding_unused : accepted "var f=3;try{throw new Test262Error(\"generated\"+(RegExp(/k/,9)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_missing : accepted "try{throw new Test262Error(\"generated\"+(RegExp(/k/)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_call_gap : accepted "var opts=7;try{throw\nnew Test262Error(\"generated\"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_class_ref : accepted "var opts=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(fault instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_alias_ref : accepted "var opts=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(other instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_extra : accepted "var opts=7;try{throw new Test262Error(\"generated\"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}done();" = false := by kernel_rfl

end JsProof.Test262.RegExpOverride.Boundary

#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_object_name
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_rebind_error
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_invalid_inner
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_bad_literal
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_subclass
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_trapped
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_binding_unused
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_call_gap
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_class_ref
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_alias_ref
#print axioms JsProof.Test262.RegExpOverride.Boundary.excluded_extra
