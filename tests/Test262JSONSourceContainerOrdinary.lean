import Test262JSONSourceContainer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONSourceContainer.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONSourceContainer.lexAll s | none
  let c ← JSONSourceContainer.parse ts
  return JSONSourceContainer.check c

theorem nested_object : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const box=JSON.parse('[2.0,{"n":4}]',reader(['2.0','4']));assert.sameValue(box[0],2);inspect(box[1],['n'],'field');assert.sameValue(box[1].n,4);"# = some true := by kernel_rfl
theorem nested_array : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const rec=JSON.parse('{"x":[2,3],"a":2}',reader(['2','3',undefined,'2']));inspect(rec,['x','a'],'top');assert.compareArray(rec.x,[2,3]);"# = some true := by kernel_rfl
theorem two_queries : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}inspect(JSON.parse('{}',reader([])),[],'empty');assert.compareArray(JSON.parse('[0.0]',reader(['0.0'])),[0]);"# = some true := by kernel_rfl
theorem key_order : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const obj=JSON.parse('{"7":3e0,"1":3.00}',reader(['3.00','3e0']));inspect(obj,["1","7"],"index keys");assert.sameValue(obj[7],3);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONSourceContainer.Ordinary.nested_object
#print axioms JsProof.Test262.JSONSourceContainer.Ordinary.nested_array
#print axioms JsProof.Test262.JSONSourceContainer.Ordinary.two_queries
#print axioms JsProof.Test262.JSONSourceContainer.Ordinary.key_order

end JsProof.Test262.JSONSourceContainer.Ordinary
