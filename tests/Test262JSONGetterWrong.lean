import Test262JSONGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONGetter.lexAll s | none
  let c ← JSONGetter.parse ts
  return JSONGetter.check c

theorem missing_member : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"a":4}',function(){ Object.defineProperty(this,'b',{get:fail}); }); });"# = some false := by kernel_rfl
theorem replaced_current : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"a":4}',function(){ Object.defineProperty(this,'a',{get:fail}); }); });"# = some false := by kernel_rfl
theorem no_array_entry : checked r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('[]',function(){ Object.defineProperty(this,'0',{get:fail}); }); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONGetter.Wrong.missing_member
#print axioms JsProof.Test262.JSONGetter.Wrong.replaced_current
#print axioms JsProof.Test262.JSONGetter.Wrong.no_array_entry

end JsProof.Test262.JSONGetter.Wrong
