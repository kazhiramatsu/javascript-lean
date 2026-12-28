import Test262ApplyEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ApplyEffects.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ApplyEffects.lexAll s | none
  let p ← ApplyEffects.parse ts
  return ApplyEffects.check false p

theorem length_first : checked r#"var arrayLike={get length(){throw new Test262Error();}, 0:5}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = some true := by kernel_rfl
theorem skip_holes : checked r#"var arrayLike={length:4, get 3(){throw new Test262Error();},1:7,}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = some true := by kernel_rfl
theorem numeric_string : checked r#"var arrayLike={length:"2.8", get 1(){throw new Test262Error();}}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = some true := by kernel_rfl
theorem invalid_primitives : checked r#"let count=0;function fn(){count++;}assert.throws(TypeError,()=>{Reflect.apply(fn,null,null);});assert.throws(TypeError,()=>{Reflect.apply(fn,null,Symbol());});assert.sameValue(count,0);"# = some true := by kernel_rfl
theorem sparse : checked r#"var o={}; var count=0; var results,args; function fn(){count++;results={thisArg:this,args:arguments};} Reflect.apply(fn,o,[,11,,null,]); assert.sameValue(results.args.length,4);assert.sameValue(results.args[2],undefined);assert.sameValue(results.thisArg,o);assert.sameValue(count,1);"# = some true := by kernel_rfl
theorem saved_identity : checked r#"var o={};function fn(){return o;}var result=Reflect.apply(fn,false,[2,]);assert.sameValue(result,o);"# = some true := by kernel_rfl
theorem past_end : checked r#"var arrayLike={length:1,get 1(){throw new Test262Error();}}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = some false := by kernel_rfl
theorem wrong_class : checked r#"var arrayLike={get length(){throw new Test262Error();}}; assert.throws(TypeError,function(){ (function(){}).apply(null,arrayLike); });"# = some false := by kernel_rfl
theorem wrong_count : checked r#"let count=0;function fn(){count++;}assert.throws(TypeError,()=>{Reflect.apply(fn,null,null);});assert.throws(TypeError,()=>{Reflect.apply(fn,null,Symbol());});assert.sameValue(count,1);"# = some false := by kernel_rfl
theorem wrong_hole : checked r#"var o={}; var count=0; var results,args; function fn(){count++;results={thisArg:this,args:arguments};} Reflect.apply(fn,o,[,11,,null,]); assert.sameValue(results.args[0],11);"# = some false := by kernel_rfl
theorem wrong_length : checked r#"var o={}; var count=0; var results,args; function fn(){count++;results={thisArg:this,args:arguments};} Reflect.apply(fn,o,[,11,,null,]); assert.sameValue(results.args.length,5);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ApplyEffects.Ordinary.length_first
#print axioms JsProof.Test262.ApplyEffects.Ordinary.skip_holes
#print axioms JsProof.Test262.ApplyEffects.Ordinary.numeric_string
#print axioms JsProof.Test262.ApplyEffects.Ordinary.invalid_primitives
#print axioms JsProof.Test262.ApplyEffects.Ordinary.sparse
#print axioms JsProof.Test262.ApplyEffects.Ordinary.saved_identity
#print axioms JsProof.Test262.ApplyEffects.Ordinary.past_end
#print axioms JsProof.Test262.ApplyEffects.Ordinary.wrong_class
#print axioms JsProof.Test262.ApplyEffects.Ordinary.wrong_count
#print axioms JsProof.Test262.ApplyEffects.Ordinary.wrong_hole
#print axioms JsProof.Test262.ApplyEffects.Ordinary.wrong_length

end JsProof.Test262.ApplyEffects.Ordinary
