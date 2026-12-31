import Test262FunctionBuiltinPrototype
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBuiltinPrototype.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBuiltinPrototype.lexAll s | none
  let c ← FunctionBuiltinPrototype.parse ts
  return FunctionBuiltinPrototype.check c

theorem pairs : checked r#"assert.sameValue(undefined,void 0);assert.sameValue(Function.prototype.hasOwnProperty('prototype'),false);assert.sameValue(Function.prototype.prototype,undefined);var builtin_ctors=[Object,Function,Array,String,Boolean,Number,Date,RegExp].concat(nativeErrors);for(var i=0;i<builtin_ctors.length;i++){var c=builtin_ctors[i];assert.sameValue(typeof c.prototype,(c===Function)?'function':'object');assert.sameValue(c.prototype.constructor,c);}var builtin_funcs=[eval,isFinite,isNaN,parseFloat,parseInt,decodeURI,decodeURIComponent,encodeURI,encodeURIComponent];for(var i=0;i<builtin_funcs.length;i++){assert.sameValue(builtin_funcs[i].hasOwnProperty('prototype'),false);assert.sameValue(builtin_funcs[i].prototype,undefined);}var names=Object.getOwnPropertyNames(Math);for(var i=0;i<names.length;i++){var m=Math[names[i]];if(typeof m==='function')assert.sameValue(m.prototype,undefined);}assert.sameValue(0,0,'test');"# = some true := by kernel_rfl
theorem survey : checked r#"assert.sameValue(undefined,void 0);assert.sameValue(Function.prototype.hasOwnProperty('prototype'),false);assert.sameValue(Function.prototype.prototype,undefined);var builtin_ctors=[Object,Function,Array,String,Boolean,Number,Date,RegExp].concat(nativeErrors);for(var i=0;i<builtin_ctors.length;i++){var c=builtin_ctors[i];assert.sameValue(typeof c.prototype,(c===Function)?'function':'object');assert.sameValue(c.prototype.constructor,c);}var builtin_funcs=[eval,isFinite,isNaN,parseFloat,parseInt,decodeURI,decodeURIComponent,encodeURI,encodeURIComponent];for(var i=0;i<builtin_funcs.length;i++){assert.sameValue(builtin_funcs[i].hasOwnProperty('prototype'),false);assert.sameValue(builtin_funcs[i].prototype,undefined);}var names=Object.getOwnPropertyNames(Math);for(var i=0;i<names.length;i++){
 /* visit */ var m=Math[names[i]];if(typeof m==='function')assert.sameValue(m.prototype,undefined);}assert.sameValue(0,0,'survey');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionBuiltinPrototype.Ordinary.pairs
#print axioms JsProof.Test262.FunctionBuiltinPrototype.Ordinary.survey

end JsProof.Test262.FunctionBuiltinPrototype.Ordinary
