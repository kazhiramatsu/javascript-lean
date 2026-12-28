import Test262AsyncIteratorReject
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.ctor_eq
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.distinct
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.class_checked
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.distinguishes
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.no_normal
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.queued
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.never_inline
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.detached_last
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.run_iff
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.Passed.effects
#print axioms JsProof.Test262.AsyncIteratorReject.Assertion.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorReject.reserved
#print axioms JsProof.Test262.AsyncIteratorReject.Loop.verified
#print axioms JsProof.Test262.AsyncIteratorReject.Loop.ordered_read
#print axioms JsProof.Test262.AsyncIteratorReject.invokes
#print axioms JsProof.Test262.AsyncIteratorReject.accessor
#print axioms JsProof.Test262.AsyncIteratorReject.absent_mapper
#print axioms JsProof.Test262.AsyncIteratorReject.invalid_mapper
#print axioms JsProof.Test262.AsyncIteratorReject.bigint_error
#print axioms JsProof.Test262.AsyncIteratorReject.natural_length
#print axioms JsProof.Test262.AsyncIteratorReject.first_failure
#print axioms JsProof.Test262.AsyncIteratorReject.sync_failure
#print axioms JsProof.Test262.AsyncIteratorReject.needs_both
#print axioms JsProof.Test262.AsyncIteratorReject.big_length
#print axioms JsProof.Test262.AsyncIteratorReject.length_bound
#print axioms JsProof.Test262.AsyncIteratorReject.getter_failure
#print axioms JsProof.Test262.AsyncIteratorReject.first_getter
#print axioms JsProof.Test262.AsyncIteratorReject.generator_failure
#print axioms JsProof.Test262.AsyncIteratorReject.sync_throw
#print axioms JsProof.Test262.AsyncIteratorReject.async_throw
#print axioms JsProof.Test262.AsyncIteratorReject.immediate
#print axioms JsProof.Test262.AsyncIteratorReject.run_iff
#print axioms JsProof.Test262.AsyncIteratorReject.complete
#print axioms JsProof.Test262.AsyncIteratorReject.check_iff
#print axioms JsProof.Test262.AsyncIteratorReject.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorReject.passBoth
#print axioms JsProof.Test262.AsyncIteratorReject.lexAll
#print axioms JsProof.Test262.AsyncIteratorReject.parse
#print axioms JsProof.Test262.AsyncIteratorReject.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem check_notMapper : accepted "asyncTest(async()=>{await assert.throwsAsync(TypeError,()=>Array.fromAsync([],0.125));await assert.throwsAsync(TypeError,()=>Array.fromAsync([],5n));});" = true :=
  by kernel_rfl

theorem check_badCtor : accepted "asyncTest(async function(){await assert.throwsAsync(Test262Error,()=>Array.fromAsync(null));});" = false :=
  by kernel_rfl

theorem check_method : accepted "asyncTest(async function(){for(const v of [Symbol(),9n,{}]){await assert.throwsAsync(TypeError,()=>Array.fromAsync({[Symbol.iterator]:v}),`@@iterator = ${typeof v}`);}});" = true :=
  by kernel_rfl

theorem check_typo : accepted "asyncTest(async function(){for(const v of [Symbol(),9n,{}]){await assert.throwsAsync(TypeError,()=>Array.fromAsync({[Symbol.iterator]:v}),`@@iterator = ${typeof null}`);}});" = false :=
  by kernel_rfl

theorem check_getter : accepted "asyncTest(async function(){await assert.throwsAsync(Test262Error,()=>Array.fromAsync({get [Symbol.asyncIterator](){throw new Test262Error('not a method')}}));});" = true :=
  by kernel_rfl

theorem check_brokenThrow : accepted "asyncTest(async function(){await assert.throwsAsync(Test262Error,()=>Array.fromAsync({get [Symbol.iterator](){throw/*\n*/new Test262Error()}}));});" = false :=
  by kernel_rfl

theorem check_detached : accepted "asyncTest(async function(){const input={length:1,get 0(){throw new Test262Error(\"read\")},};const outputPromise=Array.fromAsync(input);assert.throwsAsync(Test262Error,()=>outputPromise);});" = true :=
  by kernel_rfl

theorem check_tooBig : accepted "asyncTest(async function(){const notConstructor={};await assert.throwsAsync(RangeError,()=>Array.fromAsync.call(notConstructor,{length:4294967300}));});" = true :=
  by kernel_rfl

theorem check_fits : accepted "asyncTest(async function(){const notConstructor={};await assert.throwsAsync(RangeError,()=>Array.fromAsync.call(notConstructor,{length:4294967295}));});" = false :=
  by kernel_rfl

theorem check_acceptUndefined : accepted "asyncTest(async function(){await assert.throwsAsync(TypeError,()=>Array.fromAsync([],undefined));});" = false :=
  by kernel_rfl

theorem check_immediate : accepted "asyncTest(async function(){function *generateInput(){throw new Test262Error(\"synthetic\")}const input=generateInput();const outputPromise=Array.fromAsync(input);await assert.throwsAsync(Test262Error,()=>outputPromise);});" = true :=
  by kernel_rfl

theorem check_asyncBody : accepted "asyncTest(async function(){async function *generateInput(){throw new Test262Error(\"synthetic\")}const input=generateInput();const outputPromise=Array.fromAsync(input);await assert.throwsAsync(Test262Error,()=>outputPromise);});" = true :=
  by kernel_rfl

theorem check_asyncLine : accepted "asyncTest(async function(){async\nfunction *generateInput(){throw new Test262Error(\"synthetic\")}const input=generateInput();const outputPromise=Array.fromAsync(input);await assert.throwsAsync(Test262Error,()=>outputPromise);});" = false :=
  by kernel_rfl

theorem check_wrongNative : accepted "asyncTest(async function(){async function *generateInput(){throw new Test262Error(\"synthetic\")}const input=generateInput();const outputPromise=Array.fromAsync(input);await assert.throwsAsync(TypeError,()=>outputPromise);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorReject
