import Test262JSONSourceContainer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONSourceContainer.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONSourceContainer.lexAll s | none
  let c ← JSONSourceContainer.parse ts
  return JSONSourceContainer.check c

theorem wrong_slice : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const box=JSON.parse('[2.0,{"n":4}]',reader(['2','4']));assert.sameValue(box[0],2);inspect(box[1],['n'],'field');assert.sameValue(box[1].n,4);"# = some false := by kernel_rfl
theorem missing_parent : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const rec=JSON.parse('{"x":[2,3],"a":2}',reader(['2','3','2']));inspect(rec,['x','a'],'top');assert.compareArray(rec.x,[2,3]);"# = some false := by kernel_rfl
theorem extra_member : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const box=JSON.parse('[2.0,{"n":4}]',reader(['2.0','4']));assert.sameValue(box[0],2);inspect(box[1],['x','n'],'field');assert.sameValue(box[1].n,4);"# = some false := by kernel_rfl
theorem wrong_member : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}const rec=JSON.parse('{"x":[2,3],"a":2}',reader(['2','3',undefined,'2']));inspect(rec,['x','a'],'top');assert.compareArray(rec.x,[2,4]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONSourceContainer.Wrong.wrong_slice
#print axioms JsProof.Test262.JSONSourceContainer.Wrong.missing_parent
#print axioms JsProof.Test262.JSONSourceContainer.Wrong.extra_member
#print axioms JsProof.Test262.JSONSourceContainer.Wrong.wrong_member

end JsProof.Test262.JSONSourceContainer.Wrong
