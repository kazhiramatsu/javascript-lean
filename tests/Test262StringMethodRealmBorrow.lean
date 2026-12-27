import Test262StringMethodRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMethodRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem borrow_scalar : checked r#"var o=$262.createRealm().global;var m=o.String.prototype.toString;assert.throws(o.TypeError,function(){m.call(-0);});"# = some true := by kernel_rfl

theorem borrow_array : checked r#"var o=$262.createRealm().global;var m=o.String.prototype.valueOf;assert.throws(o.TypeError,function(){m.call([1]);});"# = some true := by kernel_rfl

theorem borrow_local : checked r#"var o=$262.createRealm().global;var m=o.String.prototype.toString;assert.throws(TypeError,function(){m.call(null);});"# = some false := by kernel_rfl

theorem borrow_ok : checked r#"var o=$262.createRealm().global;var m=o.String.prototype.toString;assert.sameValue(m.call(Object('ab')),'ab');"# = some true := by kernel_rfl

end JsProof.Test262.StringMethodRealm.Controls

#print axioms JsProof.Test262.StringMethodRealm.Controls.borrow_scalar
#print axioms JsProof.Test262.StringMethodRealm.Controls.borrow_array
#print axioms JsProof.Test262.StringMethodRealm.Controls.borrow_local
#print axioms JsProof.Test262.StringMethodRealm.Controls.borrow_ok
