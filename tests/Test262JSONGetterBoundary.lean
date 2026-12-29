import Test262JSONGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONGetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONGetter.lexAll s | return false
  return (JSONGetter.parse ts).isSome

theorem excluded_wrong_throw : admitted r#"var fail = function(){ throw new Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:fail}); }); });"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{set:fail}); }); });"# = false := by kernel_rfl
theorem excluded_reassigned : admitted r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:other}); }); });"# = false := by kernel_rfl
theorem excluded_shadowed : admitted r#"var JSON = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:JSON}); }); });"# = false := by kernel_rfl
theorem excluded_line_after_throw : admitted r#"var fail = function(){ throw
new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:fail}); }); });"# = false := by kernel_rfl
theorem excluded_read_after : admitted r#"var fail = function(){ throw new Test262Error(); }; assert.throws(Test262Error, function(){ JSON.parse('{"x":2,"y":4}',function(){ Object.defineProperty(this,'y',{get:fail}); }); });fail();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_wrong_throw
#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_setter
#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_reassigned
#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_shadowed
#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_line_after_throw
#print axioms JsProof.Test262.JSONGetter.Boundary.excluded_read_after

end JsProof.Test262.JSONGetter.Boundary
