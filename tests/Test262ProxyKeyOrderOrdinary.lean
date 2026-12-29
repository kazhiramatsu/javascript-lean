import Test262ProxyKeyOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyKeyOrder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ProxyKeyOrder.lexAll s | none
  let c ← ProxyKeyOrder.parse ts
  return ProxyKeyOrder.check c

theorem numeric_order : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = some true := by kernel_rfl
theorem symbol_after_string : checked r#"var record={};var token=Symbol();record[token]=3;record.value=1;record[9]=4;var trail=[];var shell=new Proxy(record,{defineProperty:function(obj,prop,item){trail.push(prop);return Reflect.defineProperty(obj,prop,item);},});Object.seal(shell);assert.compareArray(trail,["9","value",token]);"# = some true := by kernel_rfl
theorem prepared : checked r#"var record={};var token=Symbol();record.alpha=1;record[token]=8;record[5]=0;Object.seal(record);var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.isSealed(shell);assert.compareArray(trail,["5","alpha",token]);"# = some true := by kernel_rfl
theorem hidden_keys : checked r#"var record={};var token=Symbol();record[token]=9;record[7]=1;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);},});Object.defineProperties( {},shell);assert.compareArray(trail,["7",token]);"# = some true := by kernel_rfl
theorem description : checked r#"var record={};var token=Symbol();record.data=8;record.extra=3;record.data=5;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);},});Object.getOwnPropertyDescriptors(shell);assert.compareArray(trail,["data","extra"]);"# = some true := by kernel_rfl
theorem empty_when_extensible : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.isFrozen(shell);assert.compareArray(trail,[]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.numeric_order
#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.symbol_after_string
#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.prepared
#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.hidden_keys
#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.description
#print axioms JsProof.Test262.ProxyKeyOrder.Ordinary.empty_when_extensible

end JsProof.Test262.ProxyKeyOrder.Ordinary
