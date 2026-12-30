import Test262StringThisFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringThisFailure.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringThisFailureScan.lexAll s | none
  let c ← StringThisFailure.parse ts
  return StringThisFailure.check c

theorem constructor_value : checked r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'null');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()=>String.prototype[name].call(arg),name);
    } else {
      var label=`String.prototype.${name} called on incompatible ${arg}`;
      assert.throws(TypeError,()=>String.prototype[name].call(arg),label)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = some false := by kernel_rfl
theorem brand_error : checked r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(RangeError,()=>String.prototype[name].call(arg),name);
    } else {
      var label=`String.prototype.${name} called on incompatible ${arg}`;
      assert.throws(TypeError,()=>String.prototype[name].call(arg),label)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = some false := by kernel_rfl
theorem guard_error : checked r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()=>String.prototype[name].call(arg),name);
    } else {
      var label=`String.prototype.${name} called on incompatible ${arg}`;
      assert.throws(RangeError,()=>String.prototype[name].call(arg),label)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = some false := by kernel_rfl
theorem symbol_error : checked r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()=>String.prototype[name].call(arg),name);
    } else {
      var label=`String.prototype.${name} called on incompatible ${arg}`;
      assert.throws(TypeError,()=>String.prototype[name].call(arg),label)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(RangeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringThisFailure.Wrong.constructor_value
#print axioms JsProof.Test262.StringThisFailure.Wrong.brand_error
#print axioms JsProof.Test262.StringThisFailure.Wrong.guard_error
#print axioms JsProof.Test262.StringThisFailure.Wrong.symbol_error

end JsProof.Test262.StringThisFailure.Wrong
