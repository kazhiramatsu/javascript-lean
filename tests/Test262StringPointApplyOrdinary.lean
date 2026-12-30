import Test262StringPointApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointApply.Ordinary

private def checked (s : String) : Option Bool := do
  let item ← StringPointApply.line s
  return StringPointApply.check [item]

theorem single_high : checked r#"assert.sameValue("\ud83e!".codePointAt(NaN),0xD83E);"# = some true := by kernel_rfl
theorem supplementary : checked r#"assert.sameValue("z\uD835\uDC00".codePointAt("1"),0x1d400);"# = some true := by kernel_rfl
theorem spread : checked r#"assert.sameValue(String.prototype.codePointAt.apply({'toString':function(){return 'tree';}},[3]),101);"# = some true := by kernel_rfl
theorem nullish : checked r#"assert.throws(TypeError,function(){String.prototype.codePointAt.apply(null,[]);});"# = some true := by kernel_rfl
theorem explicit : checked r#"assert.sameValue(String.prototype.codePointAt.call(821,0),56);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPointApply.Ordinary.single_high
#print axioms JsProof.Test262.StringPointApply.Ordinary.supplementary
#print axioms JsProof.Test262.StringPointApply.Ordinary.spread
#print axioms JsProof.Test262.StringPointApply.Ordinary.nullish
#print axioms JsProof.Test262.StringPointApply.Ordinary.explicit

end JsProof.Test262.StringPointApply.Ordinary
