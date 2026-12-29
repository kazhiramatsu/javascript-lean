import Test262IteratorProposalReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalReceiver.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalReceiver.lexAll s | none
  let c ← IteratorProposalReceiver.parse ts
  return IteratorProposalReceiver.check c

theorem invalid_reordered : checked r#"assert.throws(RangeError,function(){Iterator.prototype.windows.call(false,0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(RangeError,function(){Iterator.prototype.windows.call(1,0);},'test');"# = some false := by kernel_rfl
theorem wrong : checked r#"assert.throws(RangeError,function(){Iterator.prototype.chunks.call(null,1);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(RangeError,function(){Iterator.prototype.chunks.call(1,1);},'test');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalReceiver.Wrong.invalid_reordered
#print axioms JsProof.Test262.IteratorProposalReceiver.Wrong.wrong

end JsProof.Test262.IteratorProposalReceiver.Wrong
