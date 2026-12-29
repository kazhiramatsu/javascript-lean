import Test262EnumerateTrapKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapKeys.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateTrapKeys.lexAll s | none
  let c ← EnumerateTrapKeys.parse ts
  return EnumerateTrapKeys.check c

theorem wrong_call : checked r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 1;},get 0(){l.push({name:'0',receiver:this});return 'k';}};let d={'k':{enumerable:false,configurable:true,value:0}};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l[5].args.length,1);"# = some false := by kernel_rfl
theorem order_violation : checked r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l[1].name,'L');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapKeys.Wrong.wrong_call
#print axioms JsProof.Test262.EnumerateTrapKeys.Wrong.order_violation

end JsProof.Test262.EnumerateTrapKeys.Wrong
