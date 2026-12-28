import Test262ForwardFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardFailure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ForwardFailure.lexAll s | return false
  return (ForwardFailure.parse ts).isSome

theorem excluded_literal_with_flags : admitted r#"assert.throws(TypeError,function(){Function.prototype.apply.call(/item/g,null,[]);}); assert.throws(TypeError,function(){Function.prototype.apply.call(false,{},[]);}); "# = false := by kernel_rfl
theorem excluded_escaped_division : admitted r#"assert.throws(TypeError,function(){Function.prototype.apply.call(left/right,null,[]);}); assert.throws(TypeError,function(){Function.prototype.apply.call(false,{},[]);}); "# = false := by kernel_rfl
theorem excluded_unsafe_guard : admitted r#"var matcher = (/alpha/); if (typeof unknown === "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(matcher,undefined); throw new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = false := by kernel_rfl
theorem excluded_wrong_branch_name : admitted r#"var matcher = (/alpha/); if (typeof matcher === "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(other,undefined); throw new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = false := by kernel_rfl
theorem excluded_line_restriction : admitted r#"var matcher = (/alpha/); if (typeof matcher === "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(matcher,undefined); throw
new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = false := by kernel_rfl
theorem excluded_not_strict_check : admitted r#"var matcher = (/alpha/); if (typeof matcher == "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(matcher,undefined); throw new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = false := by kernel_rfl
theorem excluded_shadowed_global : admitted r#"var child=$262.createRealm().global; var child=child.Function.prototype.apply; assert.throws(child.TypeError,function(){child.call(/entry/,{},[]);}); assert.throws(child.TypeError,function(){child.call(undefined,{},[]);}); "# = false := by kernel_rfl
theorem excluded_wrong_frame : admitted r#"var child=$262.createRealm().global; var passArgs=child.Function.prototype.apply; assert.throws(missing.TypeError,function(){passArgs.call(/entry/,{},[]);}); assert.throws(child.TypeError,function(){passArgs.call(undefined,{},[]);}); "# = false := by kernel_rfl
theorem excluded_unsupported_new : admitted r#"var child=$262.createRealm().global; var runIt=new child.Function('fail()'); assert.throws(child.TypeError,function(){runIt.apply(null,21.5678);}); assert.throws(child.TypeError,function(){runIt.apply(null,Symbol("tag"));}); "# = false := by kernel_rfl
theorem excluded_invalid_number : admitted r#"var child=$262.createRealm().global; var runIt=new child.Function(); assert.throws(child.TypeError,function(){runIt.apply(null,021.5678);}); assert.throws(child.TypeError,function(){runIt.apply(null,Symbol("tag"));}); "# = false := by kernel_rfl
theorem excluded_ignored_tail : admitted r#"var child=$262.createRealm().global; var passArgs=child.Function.prototype.apply; assert.throws(child.TypeError,function(){passArgs.call(/entry/,{},[]);}); assert.throws(child.TypeError,function(){passArgs.call(undefined,{},[]);});  hazard();"# = false := by kernel_rfl

theorem excluded_catch_reserved : admitted r#"var matcher = (/alpha/); if (typeof matcher === "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(matcher,undefined); throw new Test262Error("first" + "second");} catch(TypeError) { assert(TypeError instanceof TypeError,"category"); } }"# = false := by kernel_rfl
theorem excluded_local_reserved : admitted r#"var Function = (/alpha/); if (typeof Function === "function") { Function.prototype.call.call(Function,undefined,"u"); } else { try {Function.prototype.bind.call(Function,undefined); throw new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = false := by kernel_rfl

#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_catch_reserved
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_local_reserved
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_literal_with_flags
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_escaped_division
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_unsafe_guard
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_wrong_branch_name
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_line_restriction
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_not_strict_check
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_shadowed_global
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_wrong_frame
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_unsupported_new
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_invalid_number
#print axioms JsProof.Test262.ForwardFailure.Boundary.excluded_ignored_tail

end JsProof.Test262.ForwardFailure.Boundary
