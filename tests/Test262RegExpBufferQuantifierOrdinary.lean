import Test262RegExpBufferQuantifier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferQuantifier.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferQuantifier.lexAll s | none
  let c ← RegExpBufferQuantifier.parse ts
  return RegExpBufferQuantifier.check c

theorem unicode_lanes : checked r#"var assertions=["\\Z","\\A"];var quantifiers=["+","??","{2,3}"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"u");},"bad: "+source+" invalid");}}"# = some true := by kernel_rfl
theorem set_count : checked r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferQuantifier.Ordinary.unicode_lanes
#print axioms JsProof.Test262.RegExpBufferQuantifier.Ordinary.set_count

end JsProof.Test262.RegExpBufferQuantifier.Ordinary
