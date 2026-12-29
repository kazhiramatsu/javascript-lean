import Test262JSONSourceScalar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONSourceScalar.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONSourceScalar.lexAll s | return false
  return (JSONSourceScalar.parse ts).isSome

theorem excluded_no_restore : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:false});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_template_call : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint()}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_line_increment : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j
++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_line_return : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return
function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_expected_shadow : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(JSON){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(JSON[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:JSON[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_names_call : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.keys(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));"# = false := by kernel_rfl
theorem excluded_after_code : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}function reader(rows){let j=0;return function show(k,x,ctx){assert.sameValue(typeof ctx,"object");assert.sameValue(Object.getPrototypeOf(ctx),Object.prototype);if(rows[j]!==undefined){inspect(ctx,["source"],"data");verifyProperty(ctx,"source",{value:rows[j++],configurable:true,enumerable:true,writable:true},{restore:true});}else{inspect(ctx,[],"container");j++;}return x;};}assert.sameValue(12,JSON.parse("12.0",reader(["12.0"])));reader([]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_no_restore
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_template_call
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_line_increment
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_line_return
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_expected_shadow
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_names_call
#print axioms JsProof.Test262.JSONSourceScalar.Boundary.excluded_after_code

end JsProof.Test262.JSONSourceScalar.Boundary
