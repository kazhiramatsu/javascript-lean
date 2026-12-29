import Test262IteratorProposalReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalReceiver.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalReceiver.lexAll s | none
  let c ← IteratorProposalReceiver.parse ts
  return IteratorProposalReceiver.check c

theorem number : checked r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = some true := by kernel_rfl
theorem undefined_base : checked r#"assert.throws(TypeError,function(){Iterator.prototype.chunks.call(undefined,-1);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.chunks.call(0,-1);},'test');"# = some true := by kernel_rfl
theorem primitive : checked r#"assert.throws(TypeError,function(){Iterator.prototype.includes.call(false,null);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.includes.call(1,null);},'test');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalReceiver.Ordinary.number
#print axioms JsProof.Test262.IteratorProposalReceiver.Ordinary.undefined_base
#print axioms JsProof.Test262.IteratorProposalReceiver.Ordinary.primitive

end JsProof.Test262.IteratorProposalReceiver.Ordinary
