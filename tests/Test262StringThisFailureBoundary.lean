import Test262StringThisFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringThisFailure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringThisFailureScan.lexAll s | return false
  return (StringThisFailure.parse ts).isSome

theorem excluded_asi : admitted r#"function each(arg){
  var subset=['valueOf', 'length',] var arr = Object.getOwnPropertyNames(String.prototype);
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
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_symbol : admitted r#"function each(arg){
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
  assert.throws(TypeError,()=> String.prototype[Symbol.split].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_template : admitted r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()=>String.prototype[name].call(arg),name);
    } else {
      var label=`String.prototype.${String} called on incompatible ${arg}`;
      assert.throws(TypeError,()=>String.prototype[name].call(arg),label)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()=>String.prototype[name].call(arg),name);
    } else {
      var Object=`String.prototype.${name} called on incompatible ${arg}`;
      assert.throws(TypeError,()=>String.prototype[name].call(arg),Object)
    }
  }
}
each(undefined); each(null);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_used : admitted r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of subset){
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
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"function each(arg){
  var subset=['valueOf', 'length',]
  var arr = Object.getOwnPropertyNames(String.prototype);
  for (var name of arr){
    if (name === 'constructor') {
      assert.sameValue(String.prototype[name].call(arg),'');
    } else if (subset.includes(name)){
      assert.throws(TypeError,()
=>String.prototype[name].call(arg),name);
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
probe(null); probe(undefined);"# = false := by kernel_rfl
theorem excluded_double : admitted r#"function each(arg){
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
each(undefined); each(undefined);
function probe(z){
  assert.throws(TypeError,()=> String.prototype[Symbol.iterator].call(z),`String.prototype[Symbol.iterator] called on incompatible ${z}`);
}
probe(null); probe(undefined);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_asi
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_symbol
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_template
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_used
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_arrow
#print axioms JsProof.Test262.StringThisFailure.Boundary.excluded_double

end JsProof.Test262.StringThisFailure.Boundary
