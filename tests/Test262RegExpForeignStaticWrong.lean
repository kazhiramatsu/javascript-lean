import Test262RegExpForeignStatic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpForeignStatic.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpForeignStatic.lexAll s | none
  let c ← RegExpForeignStatic.parse ts
  return RegExpForeignStatic.check c

theorem incorrect_source : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(outside.TypeError,function(){get.call(proto);});assert.throws(outside.TypeError,function(){second.call(RegExp.prototype);});"# = some false := by kernel_rfl
theorem incorrect_return : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(proto);});assert.throws(TypeError,function(){second.call(RegExp.prototype);});"# = some false := by kernel_rfl
theorem unexpected_type : checked r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'object');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = some false := by kernel_rfl
theorem changed_text : checked r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.notSameValue(answer,RegExp.escape(str));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpForeignStatic.Wrong.incorrect_source
#print axioms JsProof.Test262.RegExpForeignStatic.Wrong.incorrect_return
#print axioms JsProof.Test262.RegExpForeignStatic.Wrong.unexpected_type
#print axioms JsProof.Test262.RegExpForeignStatic.Wrong.changed_text

end JsProof.Test262.RegExpForeignStatic.Wrong
