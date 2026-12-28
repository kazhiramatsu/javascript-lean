import Test262RegExpSource
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSource.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_lexical : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.sameValue(get.call(arguments),\"\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.throws(TypeError,function(){get.call(other);});" = false := by kernel_rfl

theorem excluded_setter : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").set;assert.throws(TypeError,function(){get.call(false);});" = false := by kernel_rfl

theorem excluded_wrong : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"global\").get;assert.throws(TypeError,function(){get.call({});});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.throws(TypeError,function(){get.call([]);});" = false := by kernel_rfl

theorem excluded_symbol : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;var get=Symbol();assert.throws(TypeError,function(){get.call(get);});" = false := by kernel_rfl

theorem excluded_receiver : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.throws(TypeError,function(){getter.call([]);});" = false := by kernel_rfl

theorem excluded_callback : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.throws(TypeError,function(get){get.call([]);});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"source\").get;assert.throws(TypeError,function(){get.call([]);});out();" = false := by kernel_rfl

end JsProof.Test262.RegExpSource.Boundary

#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_lexical
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpSource.Boundary.excluded_trailing
