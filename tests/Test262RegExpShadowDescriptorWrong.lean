import Test262RegExpShadowDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpShadowDescriptor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpShadowDescriptor.lexAll s | none
  let c ← RegExpShadowDescriptor.parse ts
  return RegExpShadowDescriptor.check c

theorem flags : checked r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:false,writable:true,});"# = some false := by kernel_rfl
theorem inherited : checked r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});Array.prototype.groups={id:"LEAK"}; assert.sameValue("LEAK","X".replace(q,"$<id>")); Array.prototype.groups=undefined;"# = some false := by kernel_rfl
theorem deleted : checked r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});assert(row.hasOwnProperty("groups"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpShadowDescriptor.Wrong.flags
#print axioms JsProof.Test262.RegExpShadowDescriptor.Wrong.inherited
#print axioms JsProof.Test262.RegExpShadowDescriptor.Wrong.deleted

end JsProof.Test262.RegExpShadowDescriptor.Wrong
