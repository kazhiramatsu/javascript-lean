import Test262RegExpBufferQuantifier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferQuantifier.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferQuantifier.lexAll s | none
  let c ← RegExpBufferQuantifier.parse ts
  return RegExpBufferQuantifier.check c

theorem legacy_atom : checked r#"var assertions=["\\A"];var quantifiers=["*"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"");},"bad: "+source+" invalid");}}"# = some false := by kernel_rfl
theorem literal_operand : checked r#"var assertions=["\\z","k"];var quantifiers=["?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferQuantifier.Wrong.legacy_atom
#print axioms JsProof.Test262.RegExpBufferQuantifier.Wrong.literal_operand

end JsProof.Test262.RegExpBufferQuantifier.Wrong
