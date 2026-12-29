import Test262IntegrityPatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntegrityPatch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IntegrityPatch.lexAll s | return false
  return (IntegrityPatch.parse ts).isSome

theorem excluded_shadow : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,notes){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_other_key : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[mark]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){throw 0;},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set total(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_bad_order : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,fields,item);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return
Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_wrong_log : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(view[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_wrong_marker : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[other].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_hidden_proto : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get __proto__(){},set __proto__(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var mark=Symbol();var notes={};var view=new Proxy({[mark]:28,get balance(){},set balance(arg){},},{defineProperty:function(owner,item,fields){notes[item]=fields;return Reflect.defineProperty(owner,item,fields);},});Object.seal(view);assert.sameValue(notes[mark].writable,undefined,"captured");void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_other_key
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_getter
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_setter
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_bad_order
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_newline
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_wrong_log
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_wrong_marker
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_hidden_proto
#print axioms JsProof.Test262.IntegrityPatch.Boundary.excluded_extra

end JsProof.Test262.IntegrityPatch.Boundary
