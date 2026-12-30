import Test262RegExpResultProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpResultProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpResultProbe.lexAll s | none
  let c ← RegExpResultProbe.parse ts
  return RegExpResultProbe.check c

theorem array_record : checked r#"let hits=0;Object.defineProperty(Array.prototype,"indices",{set(){hits++;}});let output=/(p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"indices",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem array_indexed : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<v>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem group_string : checked r#"let hits=0;Object.defineProperty(Object.prototype,"part",{set(){hits++;}});let output=/(?<part>p)/.exec("p");let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"part",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem group_position : checked r#"let hits=0;Object.defineProperty(Object.prototype,"part",{set(){hits++;}});let output=/(?<part>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"part",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem text_swap : checked r#"let hits=0;Object.defineProperty(Object.prototype,"part",{set(){hits++;}});let output=/(?<part>unlikelyValue)/.exec("unlikelyValue");let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"part",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem missing_group : checked r#"const pat=/(p)/du;const pos=pat.exec("pp").indices;verifyProperty(pos,"groups",{value:undefined,configurable:true,enumerable:true,writable:true,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.array_record
#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.array_indexed
#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.group_string
#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.group_position
#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.text_swap
#print axioms JsProof.Test262.RegExpResultProbe.Ordinary.missing_group

end JsProof.Test262.RegExpResultProbe.Ordinary
