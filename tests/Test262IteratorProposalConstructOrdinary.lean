import Test262IteratorProposalConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalConstruct.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProposalConstruct.lexAll s | none
  let c ← IteratorProposalConstruct.parse ts
  return IteratorProposalConstruct.check c

theorem derived_missing : checked r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()=>{ new class extends Iterator {}.includes(99); });"# = some true := by kernel_rfl
theorem shared_prototype : checked r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, ()=>{ new seq.chunks(7); }); assert.throws(TypeError, ()=>{ new Iterator.prototype.windows(3); }); assert.throws(TypeError, ()=>{ new class extends Iterator {}.windows(3); });"# = some true := by kernel_rfl
theorem twice : checked r#"function* source(){ yield 7; } let seq=source(); assert.throws(TypeError, function(){ new seq.includes(1,2); }); assert.throws(TypeError, function(){ new seq.includes(3); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalConstruct.Ordinary.derived_missing
#print axioms JsProof.Test262.IteratorProposalConstruct.Ordinary.shared_prototype
#print axioms JsProof.Test262.IteratorProposalConstruct.Ordinary.twice

end JsProof.Test262.IteratorProposalConstruct.Ordinary
