import Test262IteratorProposalNoCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalNoCoerce.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalNoCoerce.lexAll s | none
  let c ← IteratorProposalNoCoerce.parse ts
  return IteratorProposalNoCoerce.check c

theorem hooks : checked r#"let gen=(function*(){})();let saw=false;assert.throws(TypeError,()=>{gen.chunks({toString(){saw=true;return 9;}});});assert.sameValue(saw,false);let seen=false;assert.throws(TypeError,()=>{gen.chunks({valueOf(){seen=true;return 9;}});});assert.sameValue(seen,false);"# = some true := by kernel_rfl
theorem invalid_modes : checked r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.windows(2, Symbol());});assert.throws(TypeError,()=>{gen.windows(2, null);});assert.throws(TypeError,()=>{gen.windows(2, true);});assert.throws(TypeError,()=>{gen.windows(2, 'bad');});"# = some true := by kernel_rfl
theorem objects : checked r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.chunks([4]);});assert.throws(TypeError,()=>{gen.chunks({});});assert.throws(TypeError,()=>{gen.chunks(Symbol());});"# = some true := by kernel_rfl
theorem numbers : checked r#"let gen=(function*(){})();assert.throws(TypeError,()=>{gen.chunks();});assert.throws(TypeError,()=>{gen.chunks(4.5);});assert.throws(TypeError,()=>{gen.chunks(NaN);});assert.throws(TypeError,()=>{gen.chunks(-Infinity);});assert.throws(TypeError,()=>{gen.chunks(0.5);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalNoCoerce.Ordinary.hooks
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Ordinary.invalid_modes
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Ordinary.objects
#print axioms JsProof.Test262.IteratorProposalNoCoerce.Ordinary.numbers

end JsProof.Test262.IteratorProposalNoCoerce.Ordinary
