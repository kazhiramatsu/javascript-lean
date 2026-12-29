import Test262IntegrityPatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntegrityPatch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IntegrityPatch.lexAll s | none
  let c ← IntegrityPatch.parse ts
  return IntegrityPatch.check c

theorem lost_readonly : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.freeze(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = some false := by kernel_rfl
theorem invented_writable : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,false,"captured");"# = some false := by kernel_rfl
theorem present_callable : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.freeze(view);assert.sameValue(notes.balance.get,false,"captured");"# = some false := by kernel_rfl
theorem value_is_not_copied : checked r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.freeze(view);assert.sameValue(notes[mark].value,28,"captured");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IntegrityPatch.Wrong.lost_readonly
#print axioms JsProof.Test262.IntegrityPatch.Wrong.invented_writable
#print axioms JsProof.Test262.IntegrityPatch.Wrong.present_callable
#print axioms JsProof.Test262.IntegrityPatch.Wrong.value_is_not_copied

end JsProof.Test262.IntegrityPatch.Wrong
