import Test262Spread
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpreadScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem invalid_result : checked r#"var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,...iter];});"# = some true := by kernel_rfl

theorem throws_in_capture : checked r#"var iter={};iter[Symbol.iterator]=function(){return {get next(){throw new Test262Error();}};};assert.throws(Test262Error,function(){new function(){}(...iter);});"# = some true := by kernel_rfl

theorem throws_in_done : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){return {get done(){throw new Test262Error();}};}};};assert.throws(Test262Error,function(){[...iter];});"# = some true := by kernel_rfl

theorem null_in_next : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){return null;}};};assert.throws(TypeError,function(){[...iter];});"# = some true := by kernel_rfl

theorem poison_read : checked r#"var iter={};var poisonedValue=Object.defineProperty({}, "value",{get:function(){throw new Test262Error();}});iter[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};assert.throws(Test262Error,function(){(function(){}(...iter));});"# = some true := by kernel_rfl

theorem skips_poison : checked r#"var iter={};var poisonedValue=Object.defineProperty({done:true}, "value",{get:function(){throw new Test262Error();}});iter[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};var callCount=0;(function(){assert.sameValue(arguments.length,2);assert.sameValue(arguments[0],1);assert.sameValue(arguments[1],2);callCount+=1;}.apply(null,[1,...iter,2]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem generator_thrown : checked r#"assert.throws(Test262Error,function(){[0,...function*(){throw new Test262Error();}()];});"# = some true := by kernel_rfl

theorem object_unbound : checked r#"assert.throws(ReferenceError,function(){[{a:0,...unresolvableReference}];});"# = some true := by kernel_rfl

theorem first_error : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();}};};assert.throws(Test262Error,function(){[...[9],...iter,...unresolvableReference];});"# = some true := by kernel_rfl

theorem second_error : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();}};};assert.throws(ReferenceError,function(){[...[9],...iter,...unresolvableReference];});"# = some false := by kernel_rfl

theorem unbound_first : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();}};};assert.throws(ReferenceError,function(){new function(){}(...unresolvableReference,...iter);});"# = some true := by kernel_rfl

theorem unbound_later : checked r#"var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();}};};assert.throws(Test262Error,function(){new function(){}(...unresolvableReference,...iter);});"# = some false := by kernel_rfl

theorem generator_first : checked r#"var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(Test262Error,function(){(function(){}(...function*(){throw new Test262Error();}(),...iter));});"# = some true := by kernel_rfl

theorem method_later : checked r#"var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){(function(){}(...function*(){throw new Test262Error();}(),...iter));});"# = some false := by kernel_rfl

theorem two_iterators : checked r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount===7,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem wrong_stop : checked r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount===7,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,3);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],7);callCount+=1;}(...iter));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem zero_yields : checked r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=60;return {next:function(){nextCount+=1;return {done:nextCount===61,value:nextCount};}};};var callCount=0;new function(){assert.sameValue(arguments.length,0);callCount+=1;}(...iter);assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem wrong_zero_yields : checked r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=60;return {next:function(){nextCount+=1;return {done:nextCount===61,value:nextCount};}};};var callCount=0;new function(){assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],61);callCount+=1;}(...iter);assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem exact_max : checked r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=9007199254740989;return {next:function(){nextCount+=1;return {done:nextCount===9007199254740991,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],9007199254740990);callCount+=1;}.apply(null,[...iter]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem alias : checked r#"var source=[8,5];var target;var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],8);assert.sameValue(arguments[1],5);assert.sameValue(arguments[2],0);assert.sameValue(arguments[3],8);assert.sameValue(arguments[4],5);assert.sameValue(target,source);callCount+=1;}(...target=source,0,...source));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem no_assignment : checked r#"var source=[8,5];var target;var callCount=0;(function(){assert.sameValue(arguments.length,2);assert.sameValue(arguments[0],8);assert.sameValue(arguments[1],5);assert.sameValue(target,source);callCount+=1;}.apply(null,[...source]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem arguments_order : checked r#"var callCount=0;new function(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[0],1);assert.sameValue(arguments[1],2);assert.sameValue(arguments[2],3);assert.sameValue(arguments[3],4);callCount+=1;}(...[1,2],...[],3,...[4]);assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem arguments_reversed : checked r#"var callCount=0;new function(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[0],2);assert.sameValue(arguments[1],1);assert.sameValue(arguments[2],3);assert.sameValue(arguments[3],4);callCount+=1;}(...[1,2],...[],3,...[4]);assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem callback_once : checked r#"var callCount=0;(function(){assert.sameValue(arguments.length,0);callCount+=3;}.apply(null,[...[]]));assert.sameValue(callCount,3);"# = some true := by kernel_rfl

theorem extra_callback : checked r#"var callCount=0;(function(){assert.sameValue(arguments.length,0);callCount+=3;}.apply(null,[...[]]));assert.sameValue(callCount,6);"# = some false := by kernel_rfl

theorem no_throw : checked r#"assert.throws(TypeError,function(){[...[0]];});"# = some false := by kernel_rfl

theorem wrong_exception : checked r#"var iter={};var poisonedValue=Object.defineProperty({}, "value",{get:function(){throw new Test262Error();}});iter[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};assert.throws(TypeError,function(){new function(){}(...iter);});"# = some false := by kernel_rfl

theorem not_poisoned : checked r#"var iter={};var poisonedValue=Object.defineProperty({done:true}, "value",{get:function(){throw new Test262Error();}});iter[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};assert.throws(Test262Error,function(){new function(){}(...iter);});"# = some false := by kernel_rfl

end JsProof.Test262.SpreadScripts.Controls

#print axioms JsProof.Test262.SpreadScripts.Controls.invalid_result
#print axioms JsProof.Test262.SpreadScripts.Controls.throws_in_capture
#print axioms JsProof.Test262.SpreadScripts.Controls.throws_in_done
#print axioms JsProof.Test262.SpreadScripts.Controls.null_in_next
#print axioms JsProof.Test262.SpreadScripts.Controls.poison_read
#print axioms JsProof.Test262.SpreadScripts.Controls.skips_poison
#print axioms JsProof.Test262.SpreadScripts.Controls.generator_thrown
#print axioms JsProof.Test262.SpreadScripts.Controls.object_unbound
#print axioms JsProof.Test262.SpreadScripts.Controls.first_error
#print axioms JsProof.Test262.SpreadScripts.Controls.second_error
#print axioms JsProof.Test262.SpreadScripts.Controls.unbound_first
#print axioms JsProof.Test262.SpreadScripts.Controls.unbound_later
#print axioms JsProof.Test262.SpreadScripts.Controls.generator_first
#print axioms JsProof.Test262.SpreadScripts.Controls.method_later
#print axioms JsProof.Test262.SpreadScripts.Controls.two_iterators
#print axioms JsProof.Test262.SpreadScripts.Controls.wrong_stop
#print axioms JsProof.Test262.SpreadScripts.Controls.zero_yields
#print axioms JsProof.Test262.SpreadScripts.Controls.wrong_zero_yields
#print axioms JsProof.Test262.SpreadScripts.Controls.exact_max
#print axioms JsProof.Test262.SpreadScripts.Controls.alias
#print axioms JsProof.Test262.SpreadScripts.Controls.no_assignment
#print axioms JsProof.Test262.SpreadScripts.Controls.arguments_order
#print axioms JsProof.Test262.SpreadScripts.Controls.arguments_reversed
#print axioms JsProof.Test262.SpreadScripts.Controls.callback_once
#print axioms JsProof.Test262.SpreadScripts.Controls.extra_callback
#print axioms JsProof.Test262.SpreadScripts.Controls.no_throw
#print axioms JsProof.Test262.SpreadScripts.Controls.wrong_exception
#print axioms JsProof.Test262.SpreadScripts.Controls.not_poisoned
