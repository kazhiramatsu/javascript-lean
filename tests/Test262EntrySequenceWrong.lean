import Test262EntrySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntrySequence.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := EntrySequence.lexAll s | none
  let p ← EntrySequence.parse ts
  return EntrySequence.check m helper p

theorem wrong_value : checked .both false r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){++k;return {done:false,value:{'0':'u0','1':'u1',get [Symbol.iterator](){throw new Test262Error('bad');},},};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'other');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EntrySequence.Wrong.wrong_value
end JsProof.Test262.EntrySequence.Wrong
