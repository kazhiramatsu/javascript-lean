import Test262RegExpLegacyReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyReceiver.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyReceiver.lexAll s | none
  let c ← RegExpLegacyReceiver.parse ts
  return RegExpLegacyReceiver.check c

theorem wrong_diagnostic : checked r#"class MyRegExp extends RegExp {}assert.throws(RangeError,function(){MyRegExp.input;},"brand");"# = some false := by kernel_rfl
theorem wrong_second : checked r#"const other=$262.createRealm().global;assert.throws(TypeError,function(){Reflect.get(RegExp,'$+',other.RegExp);},"brand");assert.throws(RangeError,function(){Reflect.set(RegExp,"$_","",other.RegExp);},"brand");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyReceiver.Wrong.wrong_diagnostic
#print axioms JsProof.Test262.RegExpLegacyReceiver.Wrong.wrong_second

end JsProof.Test262.RegExpLegacyReceiver.Wrong
