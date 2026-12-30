import Test262StringPointApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointApply.Boundary

private def admitted (s : String) : Bool := (StringPointApply.line s).isSome

theorem excluded_array_like : admitted r#"assert.sameValue(String.prototype.codePointAt.apply("q",{length:1,0:0}),113);"# = false := by kernel_rfl
theorem excluded_hollow : admitted r#"assert.sameValue(String.prototype.codePointAt.apply("q",[,0]),113);"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"assert.sameValue(String.prototype.codePointAt.bind("q")(0),113);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"assert.sameValue(String.prototype.codePointAt.call({get toString(){return null;}},0),0);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.sameValue(String.prototype.propertyIsEnumerable("charAt"),false);"# = false := by kernel_rfl
theorem excluded_invoked : admitted r#"(function(){String.prototype.codePointAt.call(undefined);}(),TypeError);"# = false := by kernel_rfl
theorem excluded_different : admitted r#"(function(){String.prototype.codePointAt.call(null);},TypeError);"# = false := by kernel_rfl
theorem excluded_continuation : admitted r#"assert.sameValue("x".codePointAt(0),120); extra();"# = false := by kernel_rfl
theorem excluded_truncated : admitted r#"assert.sameValue("x".codePointAt(0),120)"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_array_like
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_hollow
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_bound
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_getter
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_other
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_invoked
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_different
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_continuation
#print axioms JsProof.Test262.StringPointApply.Boundary.excluded_truncated

end JsProof.Test262.StringPointApply.Boundary
