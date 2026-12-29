import Test262IteratorProxyMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyMap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorProxyMap.lexAll s | none
  let c ← IteratorProxyMap.parse ts
  return IteratorProxyMap.check c

theorem callback : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw 'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = some true := by kernel_rfl
theorem upstream : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){throw 'upstream';return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>p);try{mapped.next();}catch(reason){assert.sameValue(reason,'upstream');}mapped.next();assert.sameValue(journal.join('/'),'get: map/get: next');"# = some true := by kernel_rfl
theorem after_yield : checked r#"class Source extends Iterator {constructor(a){super();this.log=a;}next(){return {done:false,value:9};}return(value){journal.push('shut');return {done:true,value};}}const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=new Source(journal);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>p);mapped.next();mapped.return();mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = some true := by kernel_rfl
theorem before_start : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>p);mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = some true := by kernel_rfl
theorem catch_skipped : checked r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>p);try{mapped.next();}catch(reason){assert.sameValue(reason,'unused');}assert.sameValue(journal.join('/'),'get: map/get: next');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyMap.Ordinary.callback
#print axioms JsProof.Test262.IteratorProxyMap.Ordinary.upstream
#print axioms JsProof.Test262.IteratorProxyMap.Ordinary.after_yield
#print axioms JsProof.Test262.IteratorProxyMap.Ordinary.before_start
#print axioms JsProof.Test262.IteratorProxyMap.Ordinary.catch_skipped

end JsProof.Test262.IteratorProxyMap.Ordinary
