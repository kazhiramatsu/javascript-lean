import Test262RegExpLegacyCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyCompile.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyCompile.lexAll s | none
  let c ← RegExpLegacyCompile.parse ts
  return RegExpLegacyCompile.check c

theorem inherited_twice : checked r#"const subclass_regexp=new(class extends RegExp{})('');assert.throws(TypeError,function(){subclass_regexp.compile();},"check brand");assert.throws(TypeError,function(){RegExp.prototype.compile.call(subclass_regexp);},"check brand");"# = some true := by kernel_rfl
theorem pair : checked r#"const other=$262.createRealm().global; const regexp=new RegExp(''); const otherRealm_regexp=new other.RegExp('');assert.throws(TypeError,function(){RegExp.prototype.compile.call(otherRealm_regexp);},"check brand");assert.throws(other.TypeError,function(){other.RegExp.prototype.compile.call(regexp);},"check brand");assert.sameValue(otherRealm_regexp.compile(),otherRealm_regexp);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyCompile.Ordinary.inherited_twice
#print axioms JsProof.Test262.RegExpLegacyCompile.Ordinary.pair

end JsProof.Test262.RegExpLegacyCompile.Ordinary
