import Test262Spread
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpreadScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unknown : accepted "var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,...other];});" = false := by kernel_rfl

theorem no_marker : accepted "var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,iter];});" = false := by kernel_rfl

theorem spaced_marker : accepted "var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,.. .iter];});" = false := by kernel_rfl

theorem newline_marker : accepted "var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,.\n..iter];});" = false := by kernel_rfl

theorem return_asi : accepted "var iter={};iter[Symbol.iterator]=function(){return\nnull;};assert.throws(TypeError,function(){[1,...iter];});" = false := by kernel_rfl

theorem return_cr : accepted "var iter={};iter[Symbol.iterator]=function(){return\rnull;};assert.throws(TypeError,function(){[1,...iter];});" = false := by kernel_rfl

theorem return_crlf : accepted "var iter={};iter[Symbol.iterator]=function(){return\r\nnull;};assert.throws(TypeError,function(){[1,...iter];});" = false := by kernel_rfl

theorem throw_asi : accepted "assert.throws(Test262Error,function(){[0,...function*(){throw\nnew Test262Error();}()];});" = false := by kernel_rfl

theorem fake_generator : accepted "assert.throws(Test262Error,function(){[0,...function!(){throw new Test262Error();}()];});" = false := by kernel_rfl

theorem custom_global : accepted "var Symbol=0;var iter={};iter[Symbol.iterator]=function(){return null;};assert.throws(TypeError,function(){[1,...iter];});" = false := by kernel_rfl

theorem no_alias_setup : accepted "var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],8);assert.sameValue(arguments[1],5);assert.sameValue(arguments[2],0);assert.sameValue(arguments[3],8);assert.sameValue(arguments[4],5);assert.sameValue(target,source);callCount+=1;}(...target=source,0,...source));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem wrong_assignment : accepted "var source=[8,5];var target;var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],8);assert.sameValue(arguments[1],5);assert.sameValue(arguments[2],0);assert.sameValue(arguments[3],8);assert.sameValue(arguments[4],5);assert.sameValue(target,source);callCount+=1;}(...target=other,0,...source));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem loose_terminator : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount==7,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem spaced_compare : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount= ==7,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem spaced_increment : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+ =1;return {done:nextCount===7,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem infinite_count : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount===4,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem oversized_stop : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=4;return {next:function(){nextCount+=1;return {done:nextCount===9007199254740993,value:nextCount};}};};var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],5);assert.sameValue(arguments[1],6);assert.sameValue(arguments[2],9);assert.sameValue(arguments[3],5);assert.sameValue(arguments[4],6);callCount+=1;}(...iter,9,...iter));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem trailing : accepted "assert.throws(ReferenceError,function(){[{a:0,...unresolvableReference}];});alert();" = false := by kernel_rfl

theorem callback_throw : accepted "var iter={};iter[Symbol.iterator]=function(){return {get next(){throw new Test262Error();}};};assert.throws(Test262Error,function(){new function(){throw new Test262Error();}(...iter);});" = false := by kernel_rfl

theorem poison_missing : accepted "var iter={};var poisonedValue=Object.defineProperty({}, \"key\",{get:function(){throw new Test262Error();}});iter[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};assert.throws(Test262Error,function(){(function(){}(...iter));});" = false := by kernel_rfl

theorem wrong_reference : accepted "assert.throws(ReferenceError,function(){[{a:0,...target}];});" = false := by kernel_rfl

theorem iterator_extras : accepted "var iter={};iter[Symbol.iterator]=function(){foo();return null;};assert.throws(TypeError,function(){[1,...iter];});" = false := by kernel_rfl

theorem callback_extras : accepted "var source=[8,5];var target;var callCount=0;(function(){assert.sameValue(arguments.length,5);assert.sameValue(arguments[0],8);assert.sameValue(arguments[1],5);assert.sameValue(arguments[2],0);assert.sameValue(arguments[3],8);assert.sameValue(arguments[4],5);assert.sameValue(target,source);callCount+=1;foo();}(...target=source,0,...source));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unknown_argument : accepted "var callCount=0;new function(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[0],1);assert.sameValue(arguments[1],2);assert.sameValue(arguments[2],3);assert.sameValue(arguments[3],4);callCount+=1;}(...[1,,2],...[],3,...[4]);assert.sameValue(callCount,1);" = false := by kernel_rfl

end JsProof.Test262.SpreadScripts.Boundary

#print axioms JsProof.Test262.SpreadScripts.Boundary.unknown
#print axioms JsProof.Test262.SpreadScripts.Boundary.no_marker
#print axioms JsProof.Test262.SpreadScripts.Boundary.spaced_marker
#print axioms JsProof.Test262.SpreadScripts.Boundary.newline_marker
#print axioms JsProof.Test262.SpreadScripts.Boundary.return_asi
#print axioms JsProof.Test262.SpreadScripts.Boundary.return_cr
#print axioms JsProof.Test262.SpreadScripts.Boundary.return_crlf
#print axioms JsProof.Test262.SpreadScripts.Boundary.throw_asi
#print axioms JsProof.Test262.SpreadScripts.Boundary.fake_generator
#print axioms JsProof.Test262.SpreadScripts.Boundary.custom_global
#print axioms JsProof.Test262.SpreadScripts.Boundary.no_alias_setup
#print axioms JsProof.Test262.SpreadScripts.Boundary.wrong_assignment
#print axioms JsProof.Test262.SpreadScripts.Boundary.loose_terminator
#print axioms JsProof.Test262.SpreadScripts.Boundary.spaced_compare
#print axioms JsProof.Test262.SpreadScripts.Boundary.spaced_increment
#print axioms JsProof.Test262.SpreadScripts.Boundary.infinite_count
#print axioms JsProof.Test262.SpreadScripts.Boundary.oversized_stop
#print axioms JsProof.Test262.SpreadScripts.Boundary.trailing
#print axioms JsProof.Test262.SpreadScripts.Boundary.callback_throw
#print axioms JsProof.Test262.SpreadScripts.Boundary.poison_missing
#print axioms JsProof.Test262.SpreadScripts.Boundary.wrong_reference
#print axioms JsProof.Test262.SpreadScripts.Boundary.iterator_extras
#print axioms JsProof.Test262.SpreadScripts.Boundary.callback_extras
#print axioms JsProof.Test262.SpreadScripts.Boundary.unknown_argument
