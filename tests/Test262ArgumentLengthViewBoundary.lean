import Test262ArgumentLengthView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentLengthView.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentLengthView.lexAll s | return false
  return (ArgumentLengthView.parse ts).isSome

theorem excluded_over : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<6;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i
++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl
theorem excluded_missing_join : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl
theorem excluded_first : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(0,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i++)assert.sameValue(arguments[i],undefined);}fun.call(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl
theorem excluded_wrong_scope : admitted r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(x){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_over
#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_postfix
#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_missing_join
#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_first
#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_other
#print axioms JsProof.Test262.ArgumentLengthView.Boundary.excluded_wrong_scope

end JsProof.Test262.ArgumentLengthView.Boundary
