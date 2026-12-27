import Test262RegexpFlagAccess
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlagAccess.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem early : accepted "assert.sameValue(/b/vu.unicodeSets,true);" = false := by kernel_rfl

theorem dupes : accepted "assert.sameValue(/d/ii.ignoreCase,true);" = false := by kernel_rfl

theorem bad_body : accepted "assert.throws(SyntaxError,function(){new RegExp('(','vu');});" = false := by kernel_rfl

theorem shadow : accepted "var TypeError=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){TypeError.call(undefined);});" = false := by kernel_rfl

theorem no_alias : accepted "assert.throws(TypeError,function(){capture.call({});});" = false := by kernel_rfl

theorem unbound : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(missing);});" = false := by kernel_rfl

theorem alias : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){other.call({});});" = false := by kernel_rfl

theorem unused : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;" = false := by kernel_rfl

theorem wrong_kind : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(RangeError,function(){capture.call({});});" = false := by kernel_rfl

theorem wrong_generic : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;assert.throws(TypeError,function(){capture.call({});});" = false := by kernel_rfl

theorem top_arguments : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.sameValue(capture.call(arguments),false);" = false := by kernel_rfl

theorem extra_arg : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call([],unused);});" = false := by kernel_rfl

theorem lambda : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(() => 1);});" = false := by kernel_rfl

theorem injected : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call([fail()]);});" = false := by kernel_rfl

theorem effect : accepted "assert.throws(SyntaxError,function(){new RegExp('q','k');});touch();" = false := by kernel_rfl

theorem reassign : accepted "var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture=Object;capture.call({});});" = false := by kernel_rfl

end JsProof.Test262.RegexpFlagAccess.Boundary

#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.early
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.dupes
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.bad_body
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.shadow
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.no_alias
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.unbound
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.alias
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.unused
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.wrong_kind
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.wrong_generic
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.top_arguments
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.extra_arg
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.lambda
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.injected
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.effect
#print axioms JsProof.Test262.RegexpFlagAccess.Boundary.reassign
