import Test262RegExpForeignStatic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpForeignStatic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpForeignStatic.lexAll s | return false
  return (RegExpForeignStatic.parse ts).isSome

theorem excluded_shadow : admitted r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var Object=$262.createRealm().global;var proto=Object.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(proto);});assert.throws(Object.TypeError,function(){second.call(RegExp.prototype);});"# = false := by kernel_rfl
theorem excluded_key : admitted r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(proto);});assert.throws(outside.TypeError,function(){second.call(RegExp.prototype);});"# = false := by kernel_rfl
theorem excluded_same_realm : admitted r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(RegExp.prototype);});assert.throws(outside.TypeError,function(){second.call(RegExp.prototype);});"# = false := by kernel_rfl
theorem excluded_bad_method : admitted r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,'source').get;var outside=$262.createRealm().global;var proto=outside.RegExp.prototype;var second=Object.getOwnPropertyDescriptor(proto,"source").get;assert.throws(TypeError,function(){get.call(proto);});assert.throws(outside.TypeError,function(){get.call(RegExp.prototype);});"# = false := by kernel_rfl
theorem excluded_stale : admitted r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(other));"# = false := by kernel_rfl
theorem excluded_bad_receiver : admitted r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(outside.RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));$262.createRealm();"# = false := by kernel_rfl
theorem excluded_decl : admitted r#"let str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof outside.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = false := by kernel_rfl
theorem excluded_other_callee : admitted r#"const str='z.\u005B';const outside=$262.createRealm().global;assert.sameValue(typeof globalThis.RegExp.escape,'function');const answer=outside.RegExp.escape.call(RegExp,str);assert.sameValue(answer,RegExp.escape(str));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_same_realm
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_bad_method
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_stale
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_bad_receiver
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_decl
#print axioms JsProof.Test262.RegExpForeignStatic.Boundary.excluded_other_callee

end JsProof.Test262.RegExpForeignStatic.Boundary
