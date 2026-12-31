import Test262FunctionProxyMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyMetadata.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProxyMetadata.lexAll s | none
  let c ← FunctionProxyMetadata.parse ts
  return FunctionProxyMetadata.check c

theorem different_report : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);"# = some true := by kernel_rfl
theorem not_numeric : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:-2,configurable:true};},get(target,name){if(name=='length')return '22';if(name=='name')return 42;assert.sameValue(false,true);}})
var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound ');assert.sameValue(bound.length,0);"# = some true := by kernel_rfl
theorem negative : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return -8;if(name=='name')return false;assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound ');assert.sameValue(bound.length,0);"# = some true := by kernel_rfl
theorem cap : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};Object.defineProperty(fun,'length',{value:Number.MAX_SAFE_INTEGER});bound=fun.bind();assert.sameValue(bound.length,Number.MAX_SAFE_INTEGER);"# = some true := by kernel_rfl
theorem replacement : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};fun=function f(a,...b){};assert.sameValue(fun.length,1);bound=fun.bind();assert.sameValue(bound.length,1);assert.sameValue(bound.name,'bound f');"# = some true := by kernel_rfl
theorem past : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};bound=fun.bind();Object.defineProperty(fun,'name',{value:23});assert.sameValue(bound.name,'bound fun');bound=fun.bind();assert.sameValue(bound.name,'bound ');"# = some true := by kernel_rfl
theorem trim : checked r#"var proxy=new Proxy(function(){},{getOwnPropertyDescriptor(target,name){assert.sameValue(name,'length');return {value:91,configurable:true};},get(target,name){if(name=='length')return 7;if(name=='name')return 'note';assert.sameValue(false,true);}});var bound=Function.prototype.bind.call(proxy);assert.sameValue(bound.name,'bound note');assert.sameValue(bound.length,7);var fun=function(){};Object.defineProperty(fun,'length',{value:-3});bound=fun.bind();assert.sameValue(bound.length,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.different_report
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.not_numeric
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.negative
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.cap
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.replacement
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.past
#print axioms JsProof.Test262.FunctionProxyMetadata.Ordinary.trim

end JsProof.Test262.FunctionProxyMetadata.Ordinary
