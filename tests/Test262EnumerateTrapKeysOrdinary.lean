import Test262EnumerateTrapKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapKeys.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateTrapKeys.lexAll s | none
  let c ← EnumerateTrapKeys.parse ts
  return EnumerateTrapKeys.check c

theorem empty_list : checked r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l.length,3);assert.sameValue(l[1].receiver,h);assert.sameValue(l[2].receiver,a);assert.sameValue(v.length,0);"# = some true := by kernel_rfl
theorem skip_symbol : checked r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 2;},get 0(){l.push({name:'0',receiver:this});return z;},get 1(){l.push({name:'1',receiver:this});return 'v';}};let d={[z]:{enumerable:true,configurable:true,value:0},'v':{enumerable:true,configurable:true,value:1}};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l.length,7);assert.sameValue(l[6].args[0],t);assert.sameValue(l[6].args[1],'v');assert.sameValue(v[0],'v');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapKeys.Ordinary.empty_list
#print axioms JsProof.Test262.EnumerateTrapKeys.Ordinary.skip_symbol

end JsProof.Test262.EnumerateTrapKeys.Ordinary
