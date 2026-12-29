import Test262JSONSourceScalar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONSourceScalar.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONSourceScalar.lexAll s | none
  let c ← JSONSourceScalar.parse ts
  return JSONSourceScalar.check c

theorem exponent_spelling : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(21,JSON.parse("2.1E+1",reader(["2.1E+1"])));"# = some true := by kernel_rfl
theorem trim_edges : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(JSON.parse("  12.00  ",reader(["12.00"])),12);"# = some true := by kernel_rfl
theorem signed_zero : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(-0,JSON.parse("-0",reader(["-0"])));"# = some true := by kernel_rfl
theorem quoted : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue('hey',JSON.parse("\"hey\"",reader(["\"hey\""])));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONSourceScalar.Ordinary.exponent_spelling
#print axioms JsProof.Test262.JSONSourceScalar.Ordinary.trim_edges
#print axioms JsProof.Test262.JSONSourceScalar.Ordinary.signed_zero
#print axioms JsProof.Test262.JSONSourceScalar.Ordinary.quoted

end JsProof.Test262.JSONSourceScalar.Ordinary
