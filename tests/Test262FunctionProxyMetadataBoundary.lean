import Test262FunctionProxyMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyMetadata.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionProxyMetadata.lexAll s | return false
  return (FunctionProxyMetadata.parse ts).isSome

theorem excluded_asi : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}})var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_name_key : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='title')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_split_eq : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name= ='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get:(target,name)=>{if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_fallthrough : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(true,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return/*
*/7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_descriptor : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:false};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_trap : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},getPrototypeOf(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_borrowed : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=proxy.bind();assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_old : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};assert.sameValue(bound.length,7);"# = false := by kernel_rfl
theorem excluded_space : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};fun=function f(a,. . .b){};"# = false := by kernel_rfl
theorem excluded_captured : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};bound=fun.bind(null,2);"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};var bound=fun.bind();"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_asi
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_name_key
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_split_eq
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_fallthrough
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_newline
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_descriptor
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_trap
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_borrowed
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_old
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_space
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_captured
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_hidden
#print axioms JsProof.Test262.FunctionProxyMetadata.Boundary.excluded_extra

end JsProof.Test262.FunctionProxyMetadata.Boundary
