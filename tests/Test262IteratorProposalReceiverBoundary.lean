import Test262IteratorProposalReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalReceiver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProposalReceiver.lexAll s | return false
  return (IteratorProposalReceiver.parse ts).isSome

theorem excluded_key : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);},'test');Object.defineProperty(Number.prototype,'step',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw
new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = false := by kernel_rfl
theorem excluded_continued : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');true;"# = false := by kernel_rfl
theorem excluded_global_alias : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call(null,0);},'test');Object.defineProperty(String.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = false := by kernel_rfl
theorem excluded_spoof : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.apply(null,0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = false := by kernel_rfl
theorem excluded_object : admitted r#"assert.throws(TypeError,function(){Iterator.prototype.windows.call({},0);},'test');Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Iterator.prototype.windows.call(2,0);},'test');"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_key
#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_getter
#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_continued
#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_global_alias
#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_spoof
#print axioms JsProof.Test262.IteratorProposalReceiver.Boundary.excluded_object

end JsProof.Test262.IteratorProposalReceiver.Boundary
