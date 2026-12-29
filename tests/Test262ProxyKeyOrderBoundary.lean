import Test262ProxyKeyOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyKeyOrder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ProxyKeyOrder.lexAll s | return false
  return (ProxyKeyOrder.parse ts).isSome

theorem excluded_foreign_receiver : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;other[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,trail){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_reordered_params : admitted r#"var record={};var token=Symbol();record[token]=3;record.value=1;record[9]=4;var trail=[];var shell=new Proxy(record,{defineProperty:function(obj,prop,item){trail.push(prop);return Reflect.defineProperty(obj,item,prop);},});Object.seal(shell);assert.compareArray(trail,["9","value",token]);"# = false := by kernel_rfl
theorem excluded_other_data : admitted r#"var record={};var token=Symbol();record[token]=3;record.value=1;record[9]=4;var trail=[];var shell=new Proxy(record,{defineProperty:function(obj,prop,item){trail.push(prop);return Reflect.defineProperty(obj,prop,replacement);},});Object.seal(shell);assert.compareArray(trail,["9","value",token]);"# = false := by kernel_rfl
theorem excluded_wrong_log : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(record,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_foreign_symbol : admitted r#"var record={};var token=Symbol();record[outer]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.__proto__=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var Object={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return
Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.freeze(shell);assert.compareArray(trail,["2","10","01","zone",token]);shell.ignored;"# = false := by kernel_rfl
theorem excluded_actual_descriptors : admitted r#"var record={};var token=Symbol();record[token]=8;record["01"]=3;record[10]=2;record.zone=7;record[2]=9;var trail=[];var shell=new Proxy(record,{getOwnPropertyDescriptor:function(obj,prop){trail.push(prop);return Reflect.getOwnPropertyDescriptor(obj,prop);},});Object.getOwnPropertyDescriptors(shell);assert.compareArray(trail,["2","10","01","zone",token]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_foreign_receiver
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_shadow
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_reordered_params
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_other_data
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_wrong_log
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_foreign_symbol
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_legacy
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_unbound
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_line
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_tail
#print axioms JsProof.Test262.ProxyKeyOrder.Boundary.excluded_actual_descriptors

end JsProof.Test262.ProxyKeyOrder.Boundary
