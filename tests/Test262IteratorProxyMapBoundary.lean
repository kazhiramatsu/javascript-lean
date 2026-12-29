import Test262IteratorProxyMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyMap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProxyMap.lexAll s | return false
  return (IteratorProxyMap.parse ts).isSome

theorem excluded_capture : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(a)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw 'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw
'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = false := by kernel_rfl
theorem excluded_template : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString(7))}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw 'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[1];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw 'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');"# = false := by kernel_rfl
theorem excluded_ts : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const start=Object.setPrototypeOf({next:function(){return {done:false,value:9};},return:function(value){journal.push('shut');return {done:true,value};},},Iterator.prototype);const via=new Proxy(start,relay(journal));const mapped=via.map(p=>{throw 'mapper';});try{mapped.next();}catch(reason){assert.sameValue(reason,'mapper');}mapped.return();assert.sameValue(journal.join('/'),'get: map/get: next/get: return/shut');mapped.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyMap.Boundary.excluded_capture
#print axioms JsProof.Test262.IteratorProxyMap.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorProxyMap.Boundary.excluded_template
#print axioms JsProof.Test262.IteratorProxyMap.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorProxyMap.Boundary.excluded_ts

end JsProof.Test262.IteratorProxyMap.Boundary
