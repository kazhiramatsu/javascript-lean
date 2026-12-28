import Test262EntryArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryArray.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryArray.parse ts
  return EntryArray.check m helper p

theorem hidden_field : checked .both true r#"var table=Object.fromEntries([['item',3]]);verifyProperty(table,'item',{enumerable:false});"# = some false := by kernel_rfl
theorem first_wins : checked .both false r#"var table=Object.fromEntries([['a',0],['a',1]]);assert.sameValue(table.a,0);"# = some false := by kernel_rfl
theorem boxed_wrong : checked .both false r#"var table=Object.fromEntries([new String('pq')]);assert.sameValue(table.q,'p');"# = some false := by kernel_rfl
theorem hint_number : checked .both false r#"var token={[Symbol.toPrimitive]:function(word){assert.sameValue(word,'number');return 'ok';}};var table=Object.fromEntries([[token,9]]);assert.sameValue(table.ok,9);"# = some false := by kernel_rfl
theorem bad_api_type : checked .both false r#"assert.sameValue(typeof Object.fromEntries,'object');assert.throws(TypeError,function(){Object.fromEntries();});"# = some false := by kernel_rfl
theorem pair_throws : checked .both false r#"assert.sameValue(typeof Object.fromEntries,'function');assert.throws(TypeError,function(){Object.fromEntries([Object('xy')]);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EntryArray.Wrong.hidden_field
#print axioms JsProof.Test262.EntryArray.Wrong.first_wins
#print axioms JsProof.Test262.EntryArray.Wrong.boxed_wrong
#print axioms JsProof.Test262.EntryArray.Wrong.hint_number
#print axioms JsProof.Test262.EntryArray.Wrong.bad_api_type
#print axioms JsProof.Test262.EntryArray.Wrong.pair_throws
end JsProof.Test262.EntryArray.Wrong
