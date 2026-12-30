import Test262RegExpLegacyCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyCompile.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLegacyCompile.lexAll s | return false
  return (RegExpLegacyCompile.parse ts).isSome

theorem excluded_input : admitted r#"const subclass_regexp=new(class extends RegExp{})('');assert.throws(TypeError,function(){subclass_regexp.compile('x');},"check brand");assert.throws(TypeError,function(){RegExp.prototype.compile.call(subclass_regexp);},"check brand");"# = false := by kernel_rfl
theorem excluded_new_target : admitted r#"const subclass_regexp=new(class extends Object{})('');assert.throws(TypeError,function(){subclass_regexp.compile();},"check brand");assert.throws(TypeError,function(){RegExp.prototype.compile.call(subclass_regexp);},"check brand");"# = false := by kernel_rfl
theorem excluded_global_member : admitted r#"const subclass_regexp=new(class extends RegExp{})('');assert.throws(other.TypeError,function(){subclass_regexp.compile();},"check brand");assert.throws(TypeError,function(){RegExp.prototype.compile.call(subclass_regexp);},"check brand");"# = false := by kernel_rfl
theorem excluded_empty_pattern : admitted r#"const other=$262.createRealm().global; const regexp=new RegExp('X'); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(otherRealm_regexp);},"check brand");assert.throws(other.TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.sameValue(otherRealm_regexp.compile(),otherRealm_regexp);"# = false := by kernel_rfl
theorem excluded_own : admitted r#"const other=$262.createRealm().global; const regexp=new RegExp(''); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(regexp);},"check brand");assert.throws(other.TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.sameValue(otherRealm_regexp.compile(),otherRealm_regexp);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"const other=$262.createRealm().global; const regexp=new RegExp(''); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(otherRealm_regexp);},"check brand");assert.throws(other.TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.sameValue(otherRealm_regexp.compile(),otherRealm_regexp);const x=2;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_input
#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_new_target
#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_global_member
#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_empty_pattern
#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_own
#print axioms JsProof.Test262.RegExpLegacyCompile.Boundary.excluded_tail

end JsProof.Test262.RegExpLegacyCompile.Boundary
