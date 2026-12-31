import Test262ArgumentLengthView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentLengthView.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentLengthView.lexAll s | none
  let c ← ArgumentLengthView.parse ts
  return ArgumentLengthView.check c

theorem extended : checked r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:2});assert.sameValue(arguments.length,2);assert.sameValue(arguments[length],2);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:5});function fun(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[length],5);assert.sameValue(arguments[0],'x');for(var i=1;i<5;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('x');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = some true := by kernel_rfl
theorem one_element : checked r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:0});assert.sameValue(arguments.length,0);assert.sameValue(arguments[length],0);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:1});function fun(){assert.sameValue(arguments.length,1);assert.sameValue(arguments[length],1);assert.sameValue(arguments[0],'hidden');for(var i=1;i<1;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('hidden');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = some true := by kernel_rfl
theorem early_stop : checked r#"function test_JSOP_ARGCNT(){var length='length';Object.defineProperty(arguments,length,{value:128});assert.sameValue(arguments.length,128);assert.sameValue(arguments[length],128);}test_JSOP_ARGCNT();
function test_js_fun_apply(){var length='length';Object.defineProperty(arguments,length,{value:35});function fun(){assert.sameValue(arguments.length,35);assert.sameValue(arguments[length],35);assert.sameValue(arguments[0],'q');for(var i=1;i<14;i++)assert.sameValue(arguments[i],undefined);}fun.apply(null,arguments);}test_js_fun_apply('q');
function test_array_toString_sub_1(){Object.defineProperty(arguments,'length',{value:1});arguments.join=[].join;assert.sameValue([].toString.call(arguments),'1');}test_array_toString_sub_1(1,9);
function test_array_toString_sub_2(){Object.defineProperty(arguments,'length',{value:1});assert.sameValue([].toLocaleString.call(arguments),'1');}test_array_toString_sub_2(1,9);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentLengthView.Ordinary.extended
#print axioms JsProof.Test262.ArgumentLengthView.Ordinary.one_element
#print axioms JsProof.Test262.ArgumentLengthView.Ordinary.early_stop

end JsProof.Test262.ArgumentLengthView.Ordinary
