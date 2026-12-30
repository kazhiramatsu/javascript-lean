import Test262RegExpLegacyCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyCompile.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyCompile.lexAll s | none
  let c ← RegExpLegacyCompile.parse ts
  return RegExpLegacyCompile.check c

theorem wrong_realm : checked r#"const other=$262.createRealm().global; const regexp=new RegExp(''); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(otherRealm_regexp);},"check brand");assert.throws(TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.sameValue(otherRealm_regexp.compile(),otherRealm_regexp);"# = some false := by kernel_rfl
theorem wrong_class : checked r#"const subclass_regexp=new(class extends RegExp{})('');assert.throws(RangeError,function(){subclass_regexp.compile();},"check brand");assert.throws(TypeError,function(){RegExp.prototype.compile.call(subclass_regexp);},"check brand");"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"const other=$262.createRealm().global; const regexp=new RegExp(''); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(otherRealm_regexp);},"check brand");assert.throws(other.TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.notSameValue(otherRealm_regexp.compile(),otherRealm_regexp);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyCompile.Wrong.wrong_realm
#print axioms JsProof.Test262.RegExpLegacyCompile.Wrong.wrong_class
#print axioms JsProof.Test262.RegExpLegacyCompile.Wrong.wrong_identity

end JsProof.Test262.RegExpLegacyCompile.Wrong
