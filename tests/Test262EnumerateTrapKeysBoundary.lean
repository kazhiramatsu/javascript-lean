import Test262EnumerateTrapKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapKeys.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateTrapKeys.lexAll s | return false
  return (EnumerateTrapKeys.parse ts).isSome

theorem excluded_split_rest : admitted r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (. . .args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l.length,3);assert.sameValue(l[1].receiver,h);assert.sameValue(l[2].receiver,a);assert.sameValue(v.length,0);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let l=[];let z=Symbol('');let args={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(args,h);let v=Object.keys(p);assert.sameValue(l.length,3);assert.sameValue(l[1].receiver,h);assert.sameValue(l[2].receiver,a);assert.sameValue(v.length,0);"# = false := by kernel_rfl
theorem excluded_broken_arrow : admitted r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)/*
*/=>{l.push({name:'k',receiver:this,args});return a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l.length,3);assert.sameValue(l[1].receiver,h);assert.sameValue(l[2].receiver,a);assert.sameValue(v.length,0);"# = false := by kernel_rfl
theorem excluded_changed_return : admitted r#"let l=[];let z=Symbol('');let t={q:false};let a={get length(){l.push({name:'L',receiver:this});return 0;}};let d={};let h={get ownKeys(){l.push({name:'K',receiver:this});return (...args)=>{l.push({name:'k',receiver:this,args});return
a;};},get getOwnPropertyDescriptor(){l.push({name:'D',receiver:this});return (...args)=>{l.push({name:'d',receiver:this,args});const name=args[1];return d[name];};}};let p=new Proxy(t,h);let v=Object.keys(p);assert.sameValue(l.length,3);assert.sameValue(l[1].receiver,h);assert.sameValue(l[2].receiver,a);assert.sameValue(v.length,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapKeys.Boundary.excluded_split_rest
#print axioms JsProof.Test262.EnumerateTrapKeys.Boundary.excluded_shadow
#print axioms JsProof.Test262.EnumerateTrapKeys.Boundary.excluded_broken_arrow
#print axioms JsProof.Test262.EnumerateTrapKeys.Boundary.excluded_changed_return

end JsProof.Test262.EnumerateTrapKeys.Boundary
