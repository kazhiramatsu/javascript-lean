import Test262ProxyKeyOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyKeyOrder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ProxyKeyOrder.lexAll s | none
  let c ← ProxyKeyOrder.parse ts
  return ProxyKeyOrder.check c

theorem insertion_order : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{defineProperty:function(obj,prop,item){trail.push(prop);return Reflect.defineProperty(obj,prop,item);},});Object.seal(shell);assert.compareArray(trail,[token,"01","10","zone","2"]);"# = some false := by kernel_rfl
theorem missing_token : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone"]);"# = some false := by kernel_rfl
theorem symbol_as_name : checked r#"var record={};var token=Symbol();record[token]=9;record[7]=1;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);},});Object.defineProperties( {},shell);assert.compareArray(trail,["7","token"]);"# = some false := by kernel_rfl
theorem hidden_still_observed : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);},});Object.getOwnPropertyDescriptors(shell);assert.compareArray(trail,[]);"# = some false := by kernel_rfl
theorem phase_error : checked r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.isSealed(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ProxyKeyOrder.Wrong.insertion_order
#print axioms JsProof.Test262.ProxyKeyOrder.Wrong.missing_token
#print axioms JsProof.Test262.ProxyKeyOrder.Wrong.symbol_as_name
#print axioms JsProof.Test262.ProxyKeyOrder.Wrong.hidden_still_observed
#print axioms JsProof.Test262.ProxyKeyOrder.Wrong.phase_error

end JsProof.Test262.ProxyKeyOrder.Wrong
