import Test262RegExpHierarchy
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpHierarchy.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_setter : accepted "var r=new RegExp();RegExp.prototype.__proto__=1;assert.sameValue(r.__proto__,1);" = false := by kernel_rfl

theorem excluded_existing : accepted "var r=new RegExp();RegExp.prototype.global=3;assert.sameValue(r.global,3);" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "Function.prototype.probeX=8;assert.sameValue(RegExp.probeY,8);" = false := by kernel_rfl

theorem excluded_literal_override : accepted "var a=new RegExp;a.toString=RegExp.prototype.toString;assert.sameValue(a.toString(),\"[object \"+\"RegExp\"+\"]\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=RegExp.prototype.constructor;var value=new Object();assert.sameValue(value instanceof RegExp,true);assert.sameValue(value.constructor,RegExp);" = false := by kernel_rfl

theorem excluded_alias_reused : accepted "var ctor=RegExp.prototype.constructor;var ctor=new ctor();assert.sameValue(ctor instanceof RegExp,true);assert.sameValue(ctor.constructor,RegExp);" = false := by kernel_rfl

theorem excluded_rebind : accepted "var ctor=RegExp.prototype.constructor;ctor=Array;var value=new ctor();assert.sameValue(value instanceof RegExp,true);assert.sameValue(value.constructor,RegExp);" = false := by kernel_rfl

theorem excluded_observer : accepted "var result=Object.prototype.toString.call(RegExp.prototype);assert.sameValue(other,\"[object Object]\");" = false := by kernel_rfl

theorem excluded_missing_alias : accepted "assert.sameValue(r.constructor,RegExp);" = false := by kernel_rfl

theorem excluded_skip : accepted "var a=new RegExp;a.toString=Object.prototype.toString;assert.sameValue(a.toString(),\"[object \"+\"RegExp\"+\"]\");print(1);" = false := by kernel_rfl

theorem excluded_call_site : accepted "assert.throws(TypeError,function(){RegExp.prototype.exec.call({ },'X');});" = false := by kernel_rfl

theorem excluded_mutating : accepted "var r=new RegExp();RegExp.prototype.probeX=f();assert.sameValue(r.probeX,8);" = false := by kernel_rfl

theorem excluded_reserved : accepted "var Object=new RegExp();RegExp.prototype.probeX=8;assert.sameValue(Object.probeX,8);" = false := by kernel_rfl

end JsProof.Test262.RegExpHierarchy.Boundary

#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_existing
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_literal_override
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_alias_reused
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_observer
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_missing_alias
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_skip
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_call_site
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_mutating
#print axioms JsProof.Test262.RegExpHierarchy.Boundary.excluded_reserved
