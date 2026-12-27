import Test262StringMethodRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem missing : accepted "var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call(1);});" = false := by kernel_rfl

theorem root : accepted "var o=$262.createRealm().global;var m=String.prototype.toString;assert.throws(o.TypeError,function(){m.call(1);});" = false := by kernel_rfl

theorem qualifier : accepted "var o=$262.createRealm().global;var m=o.String.prototype.toString;assert.throws(p.TypeError,function(){m.call(1);});" = false := by kernel_rfl

theorem alias : accepted "var o=$262.createRealm().global;var o=o.String.prototype.toString;assert.throws(o.TypeError,function(){o.call(1);});" = false := by kernel_rfl

theorem repeated : accepted "var o=$262.createRealm().global;var m=o.String.prototype.toString;var o=$262.createRealm().global;var m=o.String.prototype.toString;assert.throws(o.TypeError,function(){m.call(1);});" = false := by kernel_rfl

end JsProof.Test262.StringMethodRealm.Boundary

#print axioms JsProof.Test262.StringMethodRealm.Boundary.missing
#print axioms JsProof.Test262.StringMethodRealm.Boundary.root
#print axioms JsProof.Test262.StringMethodRealm.Boundary.qualifier
#print axioms JsProof.Test262.StringMethodRealm.Boundary.alias
#print axioms JsProof.Test262.StringMethodRealm.Boundary.repeated
