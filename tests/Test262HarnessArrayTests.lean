import Test262HarnessArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessArray.Examples
open Objects

def accepts (s : String) := ((lex s).toOption.bind parse).any approved

example : accepts "assert.compareArray([,],[undefined]);" = true := by kernel_rfl
example : accepts "assert.compareArray([1,],[1]);" = true := by kernel_rfl
example : accepts "assert.compareArray([,,1],[undefined,,1]);" = true := by kernel_rfl
example : accepts "assert.compareArray([NaN,1],[NaN,1]);" = true := by kernel_rfl
example : accepts "assert.compareArray([-0],[-0]);" = true := by kernel_rfl
example : accepts "var obj={};var first=[obj,1];var second=[obj,1];assert.compareArray(first,second);" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([0],[-0]);},'fail');" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([,],[,,]);},'fail');" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([],[null]);},'fail');" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([Symbol('x')],[Symbol('x')]);},'fail');" = true := by kernel_rfl
example : accepts "var threw=false;try{assert.compareArray([Symbol('a')],[Symbol('b')]);}catch(err){threw=true;assert.sameValue(err.constructor,Test262Error);assert(err.message.indexOf('[Symbol(a)]')!==-1);assert(err.message.indexOf('[Symbol(b)]')!==-1);}assert(threw);" = true := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray([]),\"Expected argument [undefined] shouldn't be primitive. \");" = true := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray(null, [],'x'),\"Actual argument [null] shouldn't be primitive. x\");" = true := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray([,1],[0,1],'x'),\"Actual [, 1] and expected [0, 1] should have the same contents. x\");" = true := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray([0],[-0]),\"Actual [0] and expected [0] should have the same contents. \");" = true := by kernel_rfl
example : accepts "const fixture=[undefined,1,'text'];function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}function f(){assert.compareArray(arguments,fixture);assert.compareArray(fixture,arguments);assertThrows(()=>assert.compareArray([],arguments),\"Actual [] and expected [undefined, 1, text] should have the same contents. \");}f(...fixture);" = true := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}const fixture={length:3,0:0,1:1,2:'s'};assert.compareArray(fixture,[0,1,'s']);" = true := by kernel_rfl
example : accepts "assert.compareArray([1],[1],1n);assert.compareArray([1],[1],true);assert.compareArray([1],[1],0.1);assert.compareArray([1],[1],-0.1);assert.compareArray([1],[1],Infinity);assert.compareArray([1],[1],-Infinity);assert.compareArray([1],[1],() => {});assert.compareArray([1],[1],{});assert.compareArray([1],[1],[]);assert.compareArray([1],[1],Symbol('s'));" = true := by kernel_rfl
example : accepts "assert.compareArray([0],[-0]);" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([,],[undefined]);},'fail');" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{assert.compareArray([,],[,]);},'fail');" = false := by kernel_rfl
example : accepts "assert.compareArray([1],[1,,]);" = false := by kernel_rfl
example : accepts "assert.compareArray([,1],[1,]);" = false := by kernel_rfl
example : accepts "assert.compareArray(null,[]);" = false := by kernel_rfl
example : accepts "assert.compareArray([Symbol('a')],[Symbol('a')]);" = false := by kernel_rfl
example : accepts "assert.compareArray(arguments,[]);" = false := by kernel_rfl
example : accepts "var threw=false;try{assert.compareArray([Symbol('a')],[Symbol('b')]);}catch(err){threw=true;assert.sameValue(err.constructor,Test262Error);assert(err.message.indexOf('Symbol(a)')!==-1);assert(err.message.indexOf('Symbol(c)')!==-1);}assert(threw);" = false := by kernel_rfl
example : accepts "var threw=false;try{assert.compareArray([Symbol('a')],[Symbol('b')]);}catch(err){threw=false;assert.sameValue(err.constructor,Test262Error);assert(err.message.indexOf('Symbol(a)')!==-1);assert(err.message.indexOf('Symbol(b)')!==-1);}assert(threw);" = false := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray([1],[]),\"Actual [1] and expected [] should have the same contents.\");" = false := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}assertThrows(()=>assert.compareArray(null,[]),'x');" = false := by kernel_rfl
example : accepts "const fixture=[undefined,1,'text'];function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}function f(){assert.compareArray(arguments,fixture);}f(fixture);" = false := by kernel_rfl
example : accepts "const fixture=[undefined,1,'text'];function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}function f(arguments){assert.compareArray(arguments,fixture);}f(...fixture);" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()\n=>{assert.compareArray([1],[]);},'fail');" = false := by kernel_rfl
example : accepts "assert.compareArray([],[],1 n);" = false := by kernel_rfl
example : accepts "assert.compareArray([],[],1no);" = false := by kernel_rfl
example : accepts "assert.compareArray([],[],Symbol('1'));x();" = false := by kernel_rfl
example : accepts "var first=[1];" = false := by kernel_rfl
example : accepts "function assertThrows(func,errorMessage){var caught=false;try{func();}catch(error){caught=true;assert.sameValue(error.constructor,Test262Error);assert.sameValue(error.message,errorMessage);}assert(caught,`Expected ${func} to throw, but it didn't.`);}const fixture={length:3,0:0,2:1,1:1};assert.compareArray(fixture,[0,1,1]);" = false := by kernel_rfl

end JsProof.Test262.HarnessArray.Examples

#print axioms JsProof.Test262.HarnessArray.slot_read
#print axioms JsProof.Test262.HarnessArray.read_get
#print axioms JsProof.Test262.HarnessArray.length_ok
#print axioms JsProof.Test262.HarnessArray.actual_index
#print axioms JsProof.Test262.HarnessArray.holes_read_like_undefined
#print axioms JsProof.Test262.HarnessArray.probe_sound
#print axioms JsProof.Test262.HarnessArray.walk_sound
#print axioms JsProof.Test262.HarnessArray.all_equal
#print axioms JsProof.Test262.HarnessArray.compared
#print axioms JsProof.Test262.HarnessArray.covers
#print axioms JsProof.Test262.HarnessArray.mapped
#print axioms JsProof.Test262.HarnessArray.formatted
#print axioms JsProof.Test262.HarnessArray.diagnostic_hole
#print axioms JsProof.Test262.HarnessArray.passed
#print axioms JsProof.Test262.HarnessArray.failure
#print axioms JsProof.Test262.HarnessArray.omitted_first
#print axioms JsProof.Test262.HarnessArray.spread_sound
#print axioms JsProof.Test262.HarnessArray.invoked
#print axioms JsProof.Test262.HarnessArray.symbol_identity
#print axioms JsProof.Test262.HarnessArray.caught_sound
#print axioms JsProof.Test262.HarnessArray.observed
#print axioms JsProof.Test262.HarnessArray.step_sound
#print axioms JsProof.Test262.HarnessArray.run_sound
#print axioms JsProof.Test262.HarnessArray.verified_run
#print axioms JsProof.Test262.HarnessArray.assertion_pass
#print axioms JsProof.Test262.HarnessArray.adjacentBigInt

#print axioms JsProof.Test262.HarnessArray.helper_name
#print axioms JsProof.Test262.HarnessArray.verified
#print axioms JsProof.Test262.HarnessArray.all_observed
#print axioms JsProof.Test262.HarnessArray.failure_must_throw
