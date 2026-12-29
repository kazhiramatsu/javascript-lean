import Test262PrototypeChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChain.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChain.parse ts
  return PrototypeChain.check m helper p

theorem mixed_walk : checked .both false r#"var base=new Object(); Object.defineProperty(base,'name',{value:3,enumerable:true}); Object.defineProperty(base,'n',{value:4,enumerable:true}); var mid=Object.create(base); Object.defineProperty(mid,'n',{value:5}); var leaf=Object.create(mid); var a=false; var b=false; for(var k in leaf){if(k==='n'){b=true;} if(k==='name'){a=true;}} var hasOwnProperty=!leaf.hasOwnProperty('name') && !leaf.hasOwnProperty('n'); assert(hasOwnProperty); assert(a); assert.sameValue(b,false); assert.sameValue(leaf.n,5);"# = some true := by kernel_rfl
theorem identity : checked .both false r#"var base={}; Object.defineProperty(base,'field',{value:1,writable:true}); var leaf=Object.create(base); var stamp=new Date('unparsed'); leaf.field=stamp; assert.sameValue(leaf.field,stamp); assert(leaf.hasOwnProperty('field'));"# = some true := by kernel_rfl
theorem two_layers : checked .both false r#"var root={}; var data=2; Object.defineProperty(root,'field',{get:function(){return data;},set:function(v){data=v;}}); var deck=Object.create(root); var leaf=Object.create(deck); var stamp=new Date('2001'); leaf.field=stamp; assert(!leaf.hasOwnProperty('field')); assert.sameValue(leaf.field,stamp); assert.sameValue(data,stamp);"# = some true := by kernel_rfl
theorem blocked : checked .both false r#"var base={}; Object.defineProperty(base,'field',{value:4}); var leaf=Object.create(base); try {var lock=new Date('anything'); leaf.field=lock;} catch(err){assert(err instanceof TypeError);} assert.sameValue(leaf.field,4);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChain.Ordinary.mixed_walk
#print axioms JsProof.Test262.PrototypeChain.Ordinary.identity
#print axioms JsProof.Test262.PrototypeChain.Ordinary.two_layers
#print axioms JsProof.Test262.PrototypeChain.Ordinary.blocked
end JsProof.Test262.PrototypeChain.Ordinary
