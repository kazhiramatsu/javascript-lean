import Test262JSONSourceScalar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONSourceScalar.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONSourceScalar.lexAll s | none
  let c ← JSONSourceScalar.parse ts
  return JSONSourceScalar.check c

theorem plain_wrong : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(21,JSON.parse("2.1e1",reader(["21"])));"# = some false := by kernel_rfl
theorem other_zero : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(0,JSON.parse("-0",reader(["-0"])));"# = some false := by kernel_rfl
theorem lost_quotes : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue('x',JSON.parse("\"x\"",reader(["x"])));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONSourceScalar.Wrong.plain_wrong
#print axioms JsProof.Test262.JSONSourceScalar.Wrong.other_zero
#print axioms JsProof.Test262.JSONSourceScalar.Wrong.lost_quotes

end JsProof.Test262.JSONSourceScalar.Wrong
