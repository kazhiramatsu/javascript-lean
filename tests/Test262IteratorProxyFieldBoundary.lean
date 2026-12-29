import Test262IteratorProxyField
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProxyField.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorProxyField.lexAll s | return false
  return (IteratorProxyField.parse ts).isSome

theorem excluded_postfix : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value
++};return {done:true,value:undefined};},value:2,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value`);"# = false := by kernel_rfl
theorem excluded_change : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:2,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>other);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value`);"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(a)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:this.value++};return {done:true,value:undefined};},value:2,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value`);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"const relay=journal=>new Proxy({},{get:(t,k,r)=>(...a)=>{const t=a[0];const v=Reflect[k](...a);journal.push(`${k}: ${a.filter(x => typeof x != 'object').map(x => x.toString())}`);switch(typeof v){case 'function':return v.bind(new Proxy(t,relay(journal)));case 'object':return new Proxy(v,relay(journal));default:return v;}},});const journal=[];const src=Object.setPrototypeOf({next:function(){if(this.value<3)return {done:false,value:src.value++};return {done:true,value:undefined};},value:2,},Iterator.prototype);const px=new Proxy(src,relay(journal));const out=px.map(lead=>lead);for(const part of out){}assert.sameValue(journal.join('\n'),`get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value`);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyField.Boundary.excluded_postfix
#print axioms JsProof.Test262.IteratorProxyField.Boundary.excluded_change
#print axioms JsProof.Test262.IteratorProxyField.Boundary.excluded_binding
#print axioms JsProof.Test262.IteratorProxyField.Boundary.excluded_receiver

-- Isolate the cost of one proxy update from parsing the spelling of the callback.
theorem transition_last_item : check ⟨2,3,[10],
    (JsProof.bytes r#"get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value"#).map Char.toNat⟩ = true := by kernel_rfl

theorem transition_once : check ⟨2,3,[10],
    (JsProof.bytes r#"get: map
get: next
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,3
get: value"#).map Char.toNat⟩ = false := by kernel_rfl

theorem transition_swapped : check ⟨2,3,[10],
    (JsProof.bytes r#"get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
set: value,3
defineProperty: value
get: value"#).map Char.toNat⟩ = false := by kernel_rfl

theorem transition_accessor : check ⟨2,3,[10],
    (JsProof.bytes r#"get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
get: get
has: set
defineProperty: value
set: value,3
get: value"#).map Char.toNat⟩ = false := by kernel_rfl

theorem transition_predicted : check ⟨2,3,[10],
    (JsProof.bytes r#"get: map
get: next
get: value
get: value
getOwnPropertyDescriptor: value
has: enumerable
get: enumerable
has: configurable
get: configurable
has: value
get: value
has: writable
get: writable
has: get
has: set
defineProperty: value
set: value,2
get: value"#).map Char.toNat⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProxyField.Boundary.transition_last_item
#print axioms JsProof.Test262.IteratorProxyField.Boundary.transition_once
#print axioms JsProof.Test262.IteratorProxyField.Boundary.transition_swapped
#print axioms JsProof.Test262.IteratorProxyField.Boundary.transition_accessor
#print axioms JsProof.Test262.IteratorProxyField.Boundary.transition_predicted

end JsProof.Test262.IteratorProxyField.Boundary
