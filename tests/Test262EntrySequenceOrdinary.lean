import Test262EntrySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntrySequence.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := EntrySequence.lexAll s | none
  let p ← EntrySequence.parse ts
  return EntrySequence.check m helper p

theorem unread_accessor : checked .both false r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){++k;return {done:false,value:{'0':'u0','1':'u1',get [Symbol.iterator](){throw new Test262Error('bad');},},};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = some true := by kernel_rfl
theorem array_replacement : checked .both false r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){++k;Array.prototype[Symbol.iterator]=function(){throw new Test262Error('array');};return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = some true := by kernel_rfl
theorem next_arm : checked .both false r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){++k;return {done:false,value:['u0','u1'],};}else if(k===1){++k;return {done:false,value:['v0','v1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');assert.sameValue(obj['v0'],'v1');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EntrySequence.Ordinary.unread_accessor
#print axioms JsProof.Test262.EntrySequence.Ordinary.array_replacement
#print axioms JsProof.Test262.EntrySequence.Ordinary.next_arm
end JsProof.Test262.EntrySequence.Ordinary
