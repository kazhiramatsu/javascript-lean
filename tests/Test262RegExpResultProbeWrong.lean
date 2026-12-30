import Test262RegExpResultProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpResultProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpResultProbe.lexAll s | none
  let c ← RegExpResultProbe.parse ts
  return RegExpResultProbe.check c

theorem wrong_count : checked r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,1);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem wrong_attr : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<v>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{enumerable:false,configurable:true,writable:true});"# = some false := by kernel_rfl
theorem wrong_value : checked r#"const pat=/(?<slot>q)/d;const pos=pat.exec("q").indices;verifyProperty(pos,"groups",{writable:true,value:undefined,enumerable:true,configurable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpResultProbe.Wrong.wrong_count
#print axioms JsProof.Test262.RegExpResultProbe.Wrong.wrong_attr
#print axioms JsProof.Test262.RegExpResultProbe.Wrong.wrong_value

end JsProof.Test262.RegExpResultProbe.Wrong
