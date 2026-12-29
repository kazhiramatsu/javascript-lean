import Test262IntegrityPatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntegrityPatch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IntegrityPatch.lexAll s | none
  let c ← IntegrityPatch.parse ts
  return IntegrityPatch.check c

theorem frozen_fields : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.freeze(view);assert.sameValue(notes[mark].writable,false,"captured");assert.sameValue(notes[mark].value,undefined,"captured");assert.sameValue(notes.balance.get,undefined,"captured");assert.sameValue(notes.balance.set,undefined,"captured");assert.sameValue(notes.balance.configurable,false,"captured");assert.sameValue(notes[mark].configurable,false,"captured");assert.sameValue(notes[mark].enumerable,undefined,"captured");assert.sameValue(notes.balance.enumerable,undefined,"captured");"# = some true := by kernel_rfl
theorem sealed_data : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = some true := by kernel_rfl
theorem accessor_shape : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes.balance.writable,undefined,"captured");assert.sameValue(notes.balance.get,undefined,"captured");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IntegrityPatch.Ordinary.frozen_fields
#print axioms JsProof.Test262.IntegrityPatch.Ordinary.sealed_data
#print axioms JsProof.Test262.IntegrityPatch.Ordinary.accessor_shape

end JsProof.Test262.IntegrityPatch.Ordinary
