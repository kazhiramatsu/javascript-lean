import Test262FunctionLiteralClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionLiteralClosure.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionLiteralClosure.lexAll s | none
  let c ← FunctionLiteralClosure.parse ts
  return FunctionLiteralClosure.check c

theorem case_wrong_self : checked r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return g;}();}();}var actual=typeof f();var expect="object";assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem case_wrong_parameter : checked r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return a;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem case_zero_sign : checked r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-0;var x=make(function(c){return c*z;});var y=make(function(c){return -c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=callg(y,2);assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem case_same_body : checked r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=2;var x=make(function(c){return c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,3);expect=-callg(y,3);assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem case_unequal : checked r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={p0:6,m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "a";actual += "b";assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionLiteralClosure.Wrong.case_wrong_self
#print axioms JsProof.Test262.FunctionLiteralClosure.Wrong.case_wrong_parameter
#print axioms JsProof.Test262.FunctionLiteralClosure.Wrong.case_zero_sign
#print axioms JsProof.Test262.FunctionLiteralClosure.Wrong.case_same_body
#print axioms JsProof.Test262.FunctionLiteralClosure.Wrong.case_unequal

end JsProof.Test262.FunctionLiteralClosure.Wrong
