import Test262RegExpCompileGuard
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileGuard.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_duplicate : accepted "var f=RegExp.prototype.compile; var f=Symbol(\"\"); assert.throws(TypeError,function(){f.call(f);});" = false := by kernel_rfl

theorem excluded_symbol : accepted "var f=RegExp.prototype.compile; assert.throws(TypeError,function(){f.call(k);});" = false := by kernel_rfl

theorem excluded_brand : accepted "var f=RegExp.prototype.compile; assert.throws(TypeError,function(){f.call(/a/);});" = false := by kernel_rfl

theorem excluded_spread : accepted "var f=RegExp.prototype.compile; assert.throws(TypeError,function(){f.call(...args);});" = false := by kernel_rfl

theorem excluded_other : accepted "var r=/r/g; assert.throws(TypeError,function(){r.compile(other,false);});" = false := by kernel_rfl

theorem excluded_nested : accepted "var f=RegExp.prototype.compile; assert.throws(TypeError,function(){unknown();f.call({});});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var TypeError=RegExp.prototype.compile; assert.throws(TypeError,function(){TypeError.call(null);});" = false := by kernel_rfl

theorem excluded_formal : accepted "var f=RegExp.prototype.compile; assert.throws(TypeError,function(f){f.call(arguments);});" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileGuard.Boundary

#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_brand
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_spread
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileGuard.Boundary.excluded_formal
