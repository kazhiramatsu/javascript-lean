import Test262FunctionProxyMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyMetadata.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProxyMetadata.lexAll s | none
  let c ← FunctionProxyMetadata.parse ts
  return FunctionProxyMetadata.check c

theorem report_length : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,91);"# = some false := by kernel_rfl
theorem owner_key : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'name');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = some false := by kernel_rfl
theorem coerced_name : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 2;if(name=='name')return 42;assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound 42');assert.sameValue(bound.length,2);"# = some false := by kernel_rfl
theorem coerced_arity : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};Object.defineProperty(fun,'length',{value:'8'});bound=fun.bind();assert.sameValue(bound.length,8);"# = some false := by kernel_rfl
theorem changed_old : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};bound=fun.bind();Object.defineProperty(fun,'length',{value:9});assert.sameValue(bound.length,9);"# = some false := by kernel_rfl
theorem counts_rest : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};fun=function f(a,...b){};bound=fun.bind();assert.sameValue(bound.length,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.report_length
#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.owner_key
#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.coerced_name
#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.coerced_arity
#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.changed_old
#print axioms JsProof.Test262.FunctionProxyMetadata.Wrong.counts_rest

end JsProof.Test262.FunctionProxyMetadata.Wrong
