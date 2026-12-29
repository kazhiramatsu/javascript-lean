import Test262IteratorProxyField
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyField.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyField.lexAll s | none
  let c ← IteratorProxyField.parse ts
  return IteratorProxyField.check c

theorem silent : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<2)return {done:false,value:this.value++};return {done:true,value:undefined};},value:4,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value`);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyField.Ordinary.silent

end JsProof.Test262.IteratorProxyField.Ordinary
