import Test262RegExpHierarchy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpHierarchy.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem alias_ctor : checked r#"var ctor=RegExp.prototype.constructor;var value=new ctor();assert.sameValue(value instanceof RegExp,true);assert.sameValue(value.constructor,RegExp);"# = some true := by kernel_rfl

theorem alias_object : checked r#"var ctor=RegExp.prototype.constructor;var value=new ctor();assert.sameValue(value instanceof Object,true);assert.sameValue(value.constructor,RegExp);"# = some true := by kernel_rfl

theorem alias_callable : checked r#"var ctor=RegExp.prototype.constructor;var value=new ctor();assert.sameValue(value instanceof Function,false);assert.sameValue(value.constructor,RegExp);"# = some true := by kernel_rfl

theorem alias_parent : checked r#"assert.sameValue(Object.prototype.isPrototypeOf(RegExp.prototype),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpHierarchy.Controls

#print axioms JsProof.Test262.RegExpHierarchy.Controls.alias_ctor
#print axioms JsProof.Test262.RegExpHierarchy.Controls.alias_object
#print axioms JsProof.Test262.RegExpHierarchy.Controls.alias_callable
#print axioms JsProof.Test262.RegExpHierarchy.Controls.alias_parent
