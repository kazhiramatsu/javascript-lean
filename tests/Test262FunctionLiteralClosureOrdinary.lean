import Test262FunctionLiteralClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionLiteralClosure.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionLiteralClosure.lexAll s | none
  let c ← FunctionLiteralClosure.parse ts
  return FunctionLiteralClosure.check c

theorem case_self : checked r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return g;}();}();}var actual=typeof f();var expect="function";assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_omitted : checked r#"var BUGNUMBER=11; var summary="check";function f(){return function g(a){return function(){return a;}();}();}var actual=typeof f();var expect="undefined";assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_flip : checked r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-3;var x=make(function(c){return -c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=-callg(y,2);assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_zero : checked r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=-0;var x=make(function(c){return c*z;});var y=make(function(c){return -c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=-callg(y,2);assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_match : checked r#"var BUGNUMBER=11; var summary="check";var actual;var expect;function make(g){var o={f:function(a,b){return a*b;},g:g};return o;}var z=4;var x=make(function(c){return c*z;});var y=make(function(c){return c*z;});function callg(o,c){return o.g(c);};actual=callg(x,2);expect=callg(y,2);assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_tables : checked r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={p0:6,p1:7,p2:8,m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "!";actual += "!";assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem case_no_fields : checked r#"var BUGNUMBER=11; var summary="check";function f(){var proto={p8:3};var obj={m:function(){return 4;}};return obj;}var expect=f(),actual=f();expect += "";actual += "";assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_self
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_omitted
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_flip
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_zero
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_match
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_tables
#print axioms JsProof.Test262.FunctionLiteralClosure.Ordinary.case_no_fields

end JsProof.Test262.FunctionLiteralClosure.Ordinary
