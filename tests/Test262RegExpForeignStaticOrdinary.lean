import Test262RegExpForeignStatic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpForeignStatic.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpForeignStatic.lexAll s | none
  let c ← RegExpForeignStatic.parse ts
  return RegExpForeignStatic.check c

theorem descriptor : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(proto);});assert.throws(outside.TypeError,function(){second.call(RegExp.prototype);});"# = some true := by kernel_rfl
theorem escape_ascii : checked r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = some true := by kernel_rfl
theorem surrogate : checked r#"const str='\uD800\uDC00\uD800';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpForeignStatic.Ordinary.descriptor
#print axioms JsProof.Test262.RegExpForeignStatic.Ordinary.escape_ascii
#print axioms JsProof.Test262.RegExpForeignStatic.Ordinary.surrogate

end JsProof.Test262.RegExpForeignStatic.Ordinary
