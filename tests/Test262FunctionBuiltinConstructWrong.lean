import Test262FunctionBuiltinConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBuiltinConstruct.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBuiltinConstruct.lexAll s | none
  let c ← FunctionBuiltinConstruct.parse ts
  return FunctionBuiltinConstruct.check c

theorem wrong_class : checked r#"function checkMethod(method){assert.throws(RangeError,function(){new method();});}function checkMethods(proto){var names=Object.getOwnPropertyNames(proto);for(var i=0;i<names.length;i++){var name=names[i];if(['constructor','arguments','caller'].indexOf(name)>=0)continue;var prop=proto[name];if(typeof prop==='function')checkMethod(prop);}}checkMethod(Function.prototype);checkMethods(JSON);checkMethods(Math);checkMethods(Proxy);var builtin_ctors=[Object,Function,Array,String,Boolean,Number,Date,RegExp].concat(nativeErrors);for(var i=0;i<builtin_ctors.length;i++){checkMethods(builtin_ctors[i]);checkMethods(builtin_ctors[i].prototype);}var builtin_funcs=[eval,isFinite,isNaN,parseFloat,parseInt,decodeURI,decodeURIComponent,encodeURI,encodeURIComponent];for(var i=0;i<builtin_funcs.length;i++){checkMethod(builtin_funcs[i]);}"# = some false := by kernel_rfl
theorem wrong_scope : checked r#"function checkMethod(method){assert.throws(ReferenceError,function(){new method();});}function checkMethods(proto){var names=Object.getOwnPropertyNames(proto);for(var i=0;i<names.length;i++){var name=names[i];if(['constructor','arguments','caller'].indexOf(name)>=0)continue;var prop=proto[name];if(typeof prop==='function')checkMethod(prop);}}checkMethod(Function.prototype);checkMethods(JSON);checkMethods(Math);checkMethods(Proxy);var builtin_ctors=[Object,Function,Array,String,Boolean,Number,Date,RegExp].concat(nativeErrors);for(var i=0;i<builtin_ctors.length;i++){checkMethods(builtin_ctors[i]);checkMethods(builtin_ctors[i].prototype);}var builtin_funcs=[eval,isFinite,isNaN,parseFloat,parseInt,decodeURI,decodeURIComponent,encodeURI,encodeURIComponent];for(var i=0;i<builtin_funcs.length;i++){checkMethod(builtin_funcs[i]);}"# = some false := by kernel_rfl
theorem wrong_early : checked r#"function checkMethod(method){assert.throws(SyntaxError,function(){new method();});}function checkMethods(proto){var names=Object.getOwnPropertyNames(proto);for(var i=0;i<names.length;i++){var name=names[i];if(['constructor','arguments','caller'].indexOf(name)>=0)continue;var prop=proto[name];if(typeof prop==='function')checkMethod(prop);}}checkMethod(Function.prototype);checkMethods(JSON);checkMethods(Math);checkMethods(Proxy);var builtin_ctors=[Object,Function,Array,String,Boolean,Number,Date,RegExp].concat(nativeErrors);for(var i=0;i<builtin_ctors.length;i++){checkMethods(builtin_ctors[i]);checkMethods(builtin_ctors[i].prototype);}var builtin_funcs=[eval,isFinite,isNaN,parseFloat,parseInt,decodeURI,decodeURIComponent,encodeURI,encodeURIComponent];for(var i=0;i<builtin_funcs.length;i++){checkMethod(builtin_funcs[i]);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBuiltinConstruct.Wrong.wrong_class
#print axioms JsProof.Test262.FunctionBuiltinConstruct.Wrong.wrong_scope
#print axioms JsProof.Test262.FunctionBuiltinConstruct.Wrong.wrong_early

end JsProof.Test262.FunctionBuiltinConstruct.Wrong
