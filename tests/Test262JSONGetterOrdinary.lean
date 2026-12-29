import Test262JSONGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONGetter.lexAll s | none
  let c ← JSONGetter.parse ts
  return JSONGetter.check c

theorem next_named : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:fail}); }); });"# = some true := by kernel_rfl
theorem next_index : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('[false,null]',function(){ Object.defineProperty(this,'1',{get:fail}); }); });"# = some true := by kernel_rfl
theorem numeric_priority : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"name":7,"2":0}',function(){ Object.defineProperty(this,'name',{get:fail}); }); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONGetter.Ordinary.next_named
#print axioms JsProof.Test262.JSONGetter.Ordinary.next_index
#print axioms JsProof.Test262.JSONGetter.Ordinary.numeric_priority

end JsProof.Test262.JSONGetter.Ordinary
