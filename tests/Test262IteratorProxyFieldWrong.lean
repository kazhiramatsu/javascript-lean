import Test262IteratorProxyField
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyField.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyField.lexAll s | none
  let c ← IteratorProxyField.parse ts
  return IteratorProxyField.check c

theorem missed_done : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:3,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next`);"# = some false := by kernel_rfl
theorem read_twice : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:3,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
get: value`);"# = some false := by kernel_rfl
theorem premature : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:3,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
defineProperty: value`);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyField.Wrong.missed_done
#print axioms JsProof.Test262.IteratorProxyField.Wrong.read_twice
#print axioms JsProof.Test262.IteratorProxyField.Wrong.premature

end JsProof.Test262.IteratorProxyField.Wrong
