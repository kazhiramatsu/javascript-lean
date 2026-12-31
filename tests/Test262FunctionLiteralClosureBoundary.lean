import Test262FunctionLiteralClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionLiteralClosure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionLiteralClosure.lexAll s | return false
  return (FunctionLiteralClosure.parse ts).isSome

theorem excluded_scope : admitted r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return self;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_renamed : admitted r#"var BUGNUMBER=11; var summary="check";function f(){return function h(a){return function(){return g;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_former : admitted r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return
 g;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_actual : admitted r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return g;}();}(2);}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_bind : admitted r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:f};return o;}var z=-3;var x=make(function(c){return -c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=-callg(y,2);assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_member : admitted r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-3;var x=make(function(c){return -c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.f(c);};actual=callg(x,2);expect=-callg(y,2);assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_switched : admitted r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-3;var x=make(function(c){return -c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=-callg(x,2);assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-3;var x=make(function(c){return -c*z++;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=-callg(y,2);assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_reused : admitted r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={p0:6,p0:7,p2:8,m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "!";actual += "!";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={__proto__:6,p1:7,p2:8,m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "!";actual += "!";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={p0:6,p1:7,p2:8,get m(){return 4;}};return obj;}var expect=f(),actual=f();expect += "!";actual += "!";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={p0:6,p1:7,p2:f(),m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "!";actual += "!";assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return g;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_scope
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_renamed
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_former
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_actual
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_bind
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_member
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_switched
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_escaped
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_reused
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_prototype
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_accessor
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_effect
#print axioms JsProof.Test262.FunctionLiteralClosure.Boundary.excluded_extra

end JsProof.Test262.FunctionLiteralClosure.Boundary
