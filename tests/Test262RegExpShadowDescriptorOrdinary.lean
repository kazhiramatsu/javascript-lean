import Test262RegExpShadowDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpShadowDescriptor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpShadowDescriptor.lexAll s | none
  let c ← RegExpShadowDescriptor.parse ts
  return RegExpShadowDescriptor.check c

theorem missing_after : checked r#"const q=/./;const row=q.exec('X');assert.sameValue(undefined,row.groups);verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});assert.sameValue(false,row.hasOwnProperty('groups'));"# = some true := by kernel_rfl
theorem fresh_match : checked r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});Array.prototype.groups={id:"LEAK"}; assert.sameValue("$<id>","X".replace(q,"$<id>")); Array.prototype.groups=undefined;"# = some true := by kernel_rfl
theorem undefined_value : checked r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{value:undefined,configurable:true,enumerable:true,writable:true,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpShadowDescriptor.Ordinary.missing_after
#print axioms JsProof.Test262.RegExpShadowDescriptor.Ordinary.fresh_match
#print axioms JsProof.Test262.RegExpShadowDescriptor.Ordinary.undefined_value

end JsProof.Test262.RegExpShadowDescriptor.Ordinary
