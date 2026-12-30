import Test262SmDispatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmDispatch.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g1();var outer=delegate(inner);assertIteratorNext(outer,2);assertThrowsValue(function(){outer.throw(5);},5);assertThrowsValue(function(){outer.throw(5);},5);" = some true := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);assertIteratorNext(outer,3);assertIteratorResult(outer.throw(5),5,false);assertThrowsValue(function(){outer.throw(5);},5);" = some true := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);var outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);assertIteratorNext(outer,3);delete GeneratorObjectPrototype.throw;assert.throws(TypeError,outer_throw_42);assertThrowsValue(outer_throw_42,5);" = some true := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);assertIteratorNext(outer,3);var outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);GeneratorObjectPrototype.throw=function(e){return {value:e*2};}\nassert.sameValue(10,outer_throw_42().value);GeneratorObjectPrototype.throw=GeneratorObjectPrototype_throw;assertIteratorResult(outer_throw_42(),5,false);assertIteratorDone(outer,undefined);" = some true := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g1();var outer=delegate(inner);inner.next=function(){return {value:8,done:true}};assertIteratorDone(outer,8);inner=g2();outer=delegate(inner);assertIteratorNext(outer,3);inner.throw=function(e){return {value:e*2};}\nassert.sameValue(10,outer.throw(5).value);assertIteratorDone(outer,undefined);" = some true := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g1();var outer=delegate(inner);assertIteratorNext(outer,2);assertThrowsValue(function(){outer.throw(5);},4);assertThrowsValue(function(){outer.throw(5);},5);" = some false := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);assertIteratorNext(outer,3);assertThrowsValue(function(){outer.throw(5);},5);assertThrowsValue(function(){outer.throw(5);},5);" = some false := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);var outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);assertIteratorNext(outer,3);assert.throws(TypeError,outer_throw_42);assertThrowsValue(outer_throw_42,5);" = some false := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);assertIteratorNext(outer,3);delete GeneratorObjectPrototype.throw;assert.throws(TypeError,outer_throw_42);assertThrowsValue(outer_throw_42,5);" = none := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);assertIteratorNext(outer,3);var outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);GeneratorObjectPrototype.throw=function(e){return {value:e*2};}\nassert.sameValue(5,outer_throw_42().value);GeneratorObjectPrototype.throw=GeneratorObjectPrototype_throw;assertIteratorResult(outer_throw_42(),5,false);assertIteratorDone(outer,undefined);" = some false := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);assertIteratorNext(outer,3);var outer_throw_42=GeneratorObjectPrototype_throw.bind(outer,5);GeneratorObjectPrototype.throw=function(e){return {value:e*2};} assert.sameValue(10,outer_throw_42().value);GeneratorObjectPrototype.throw=GeneratorObjectPrototype_throw;assertIteratorResult(outer_throw_42(),5,false);assertIteratorDone(outer,undefined);" = none := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g1();var outer=delegate(inner);inner.next=function(){return {value:8,done:true}};assertIteratorDone(outer,8);inner=g2();outer=delegate(inner);assertIteratorNext(outer,3);inner.throw=function(e){return {value:e*3};}\nassert.sameValue(10,outer.throw(5).value);assertIteratorDone(outer,undefined);" = none := by kernel_rfl
example : inspect "function* g1(){return(yield 2);}function* g2(){try{yield 3;}catch(e){yield e;}}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g1).prototype;var GeneratorObjectPrototype_throw=GeneratorObjectPrototype.throw;var inner=g2();var outer=delegate(inner);" = none := by kernel_rfl

end JsProof.Test262.SmDispatch.Tests

#print axioms JsProof.Test262.SmDispatch.Slot
#print axioms JsProof.Test262.SmDispatch.Point
#print axioms JsProof.Test262.SmDispatch.Inner
#print axioms JsProof.Test262.SmDispatch.natural
#print axioms JsProof.Test262.SmDispatch.nextFn
#print axioms JsProof.Test262.SmDispatch.raising
#print axioms JsProof.Test262.SmDispatch.Reply
#print axioms JsProof.Test262.SmDispatch.put
#print axioms JsProof.Test262.SmDispatch.advance
#print axioms JsProof.Test262.SmDispatch.raisingInto
#print axioms JsProof.Test262.SmDispatch.double
#print axioms JsProof.Test262.SmDispatch.dispatch
#print axioms JsProof.Test262.SmDispatch.first_catch
#print axioms JsProof.Test262.SmDispatch.handler_free
#print axioms JsProof.Test262.SmDispatch.inherited_lookup
#print axioms JsProof.Test262.SmDispatch.noMethod
#print axioms JsProof.Test262.SmDispatch.shut
#print axioms JsProof.Test262.SmDispatch.missing_closes
#print axioms JsProof.Test262.SmDispatch.Suspension
#print axioms JsProof.Test262.SmDispatch.State
#print axioms JsProof.Test262.SmDispatch.Action
#print axioms JsProof.Test262.SmDispatch.Outcome
#print axioms JsProof.Test262.SmDispatch.Plan
#print axioms JsProof.Test262.SmDispatch.prepare
#print axioms JsProof.Test262.SmDispatch.deliver
#print axioms JsProof.Test262.SmDispatch.request
#print axioms JsProof.Test262.SmDispatch.Requested
#print axioms JsProof.Test262.SmDispatch.requested_iff
#print axioms JsProof.Test262.SmDispatch.closed_again
#print axioms JsProof.Test262.SmDispatch.removed
#print axioms JsProof.Test262.SmDispatch.Expect
#print axioms JsProof.Test262.SmDispatch.expected
#print axioms JsProof.Test262.SmDispatch.matchesResult
#print axioms JsProof.Test262.SmDispatch.Checks
#print axioms JsProof.Test262.SmDispatch.comparison_iff
#print axioms JsProof.Test262.SmDispatch.Instruction
#print axioms JsProof.Test262.SmDispatch.Program
#print axioms JsProof.Test262.SmDispatch.fresh
#print axioms JsProof.Test262.SmDispatch.step
#print axioms JsProof.Test262.SmDispatch.Did
#print axioms JsProof.Test262.SmDispatch.step_iff
#print axioms JsProof.Test262.SmDispatch.run
#print axioms JsProof.Test262.SmDispatch.Ran
#print axioms JsProof.Test262.SmDispatch.run_iff
#print axioms JsProof.Test262.SmDispatch.initial
#print axioms JsProof.Test262.SmDispatch.Runs
#print axioms JsProof.Test262.SmDispatch.approved
#print axioms JsProof.Test262.SmDispatch.approved_iff
#print axioms JsProof.Test262.SmDispatch.lex
#print axioms JsProof.Test262.SmDispatch.definitions
#print axioms JsProof.Test262.SmDispatch.pair
#print axioms JsProof.Test262.SmDispatch.direct
#print axioms JsProof.Test262.SmDispatch.call
#print axioms JsProof.Test262.SmDispatch.nextProbe
#print axioms JsProof.Test262.SmDispatch.compareResult
#print axioms JsProof.Test262.SmDispatch.compareValue
#print axioms JsProof.Test262.SmDispatch.compareAbrupt
#print axioms JsProof.Test262.SmDispatch.change
#print axioms JsProof.Test262.SmDispatch.bindFn
#print axioms JsProof.Test262.SmDispatch.command
#print axioms JsProof.Test262.SmDispatch.commands
#print axioms JsProof.Test262.SmDispatch.parse
#print axioms JsProof.Test262.SmDispatch.Pass
#print axioms JsProof.Test262.SmDispatch.verified
#print axioms JsProof.Test262.SmDispatch.Pass.replay
