import Test262AsyncFactory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncFactory.Tests


private def ok (required : Policy) (s : String) : Bool := match lexAll s with
  | .error _ => false
  | .ok ts => (parse ts).any (checkFor required)

private def intro := "var AsyncFunction=async function foo(){}.constructor;"
private def createWith (args : String) :=
  intro ++ "var fn;fn=new AsyncFunction(" ++ args ++ ");assert.sameValue(fn.length,2);"
private def desc := "{writable:false,enumerable:false,configurable:true,}"
private def counts (breakLine : String) :=
  "async function l1(a){}assert.sameValue(l1.length,1)" ++ breakLine
    ++ "verifyProperty(l1,'length'," ++ desc ++ ");"
private def newThrows (name : String) :=
  "assert.throws(TypeError,function(){new " ++ name ++ "()});"
private def foo := "async function foo(){};"
private def closure :=
  foo ++ newThrows "foo" ++ "var AsyncFunction=Object.getPrototypeOf(foo).constructor;"
  ++ "var instance=AsyncFunction();" ++ newThrows "instance"

theorem create : ok .dynamic (createWith "'a,b','await 7'") = true := by kernel_rfl
theorem asi : ok .property (counts "/*\n*/") = true := by kernel_rfl
theorem errors : ok .dynamic closure = true := by kernel_rfl

theorem call : ok .dynamic
    (intro ++ "var fn;fn=AsyncFunction('a','b','await 9');assert.sameValue(fn.length,2)") =
    true := by kernel_rfl
theorem wrong_length : ok .dynamic (createWith "'a','await 3'") = false := by kernel_rfl
theorem no_dynamic : ok .plain (createWith "'a,b','await 3'") = false := by kernel_rfl
theorem no_injection : ok .dynamic (createWith "'a/*','*/b','await 2'") = false := by kernel_rfl
theorem no_unknown_body : ok .dynamic (createWith "'a,b','g()'") = false := by kernel_rfl
theorem no_recovery : ok .property (counts "") = false := by kernel_rfl
theorem no_wrong_helper : ok .plain (counts ";") = false := by kernel_rfl
theorem no_broken_async : ok .plain
    "async/*\n*/function foo(){}assert.sameValue(foo.length,0)" = false := by kernel_rfl
theorem no_ordinary : ok .plain "function foo(){}assert.sameValue(foo.length,0)" = false := by kernel_rfl
theorem no_unobserved : ok .plain foo = false := by kernel_rfl
theorem no_trailing : ok .dynamic (closure ++ "hidden();") = false := by kernel_rfl
theorem inherited :
    ok .plain (foo ++ "var AsyncFunction=foo.constructor;assert(foo instanceof Function);"
      ++ "assert.sameValue(Object.getPrototypeOf(AsyncFunction),Function)") = true := by kernel_rfl
theorem missing :
    ok .plain (foo ++ "assert.sameValue(foo.prototype,undefined);"
      ++ "assert(!foo.hasOwnProperty('prototype'))") = true := by kernel_rfl
theorem writable : ok .plain
    (intro ++ "AsyncFunction.prototype.x=7;assert.sameValue(AsyncFunction.prototype.x,7)") =
    true := by kernel_rfl
theorem no_wrong_result : ok .plain
    (intro ++ "AsyncFunction.x=9;assert.sameValue(AsyncFunction.x,7)") = false := by kernel_rfl
theorem tag : ok .property
    (intro ++ "var AFP=AsyncFunction.prototype;assert.sameValue(AFP[Symbol.toStringTag],'AsyncFunction');"
      ++ "verifyConfigurable(AFP,Symbol.toStringTag)") = true := by kernel_rfl
theorem undeletable : ok .property
    (intro ++ "verifyNotConfigurable(AsyncFunction,'prototype');"
      ++ "verifyNotWritable(AsyncFunction,'prototype')") = true := by kernel_rfl
theorem no_deletion : ok .property
    (intro ++ "verifyConfigurable(AsyncFunction,'prototype')") = false := by kernel_rfl
theorem noncallable : ok .plain
    ("var AsyncFunctionPrototype=Object.getPrototypeOf(async function(){});"
      ++ "assert.throws(TypeError,function(){AsyncFunctionPrototype()});"
      ++ "assert(!AsyncFunctionPrototype.hasOwnProperty('length'))") = true := by kernel_rfl
theorem reference : ok .plain
    "assert.throws(ReferenceError,function(){AsyncFunction;})" = true := by kernel_rfl
theorem no_function_ref : ok .plain
    "assert.throws(ReferenceError,function(){Function;})" = false := by kernel_rfl
private def known := "var AsyncFunction=getWellKnownIntrinsicObject('%AsyncFunction%');"
    ++ "assert.sameValue(isConstructor(AsyncFunction),true);new AsyncFunction()"
theorem helper : ok .intrinsic known = true := by kernel_rfl
theorem no_helper : ok .dynamic known = false := by kernel_rfl
private def transfer (v : String) :=
  "var AsyncFunction=Object.getPrototypeOf(async function(){}).constructor;"
  ++ "var other=$262.createRealm().global;var OtherAsyncFunction="
  ++ "Object.getPrototypeOf(other.eval('(0,async function(){})')).constructor;"
  ++ "var newTarget=new other.Function();var fn;newTarget.prototype=" ++ v ++ ";"
  ++ "fn=Reflect.construct(AsyncFunction,[],newTarget);"
  ++ "assert.sameValue(Object.getPrototypeOf(fn),OtherAsyncFunction.prototype)"
theorem foreign : ok .realm (transfer "42") = true := by kernel_rfl
theorem no_unrequested : ok .dynamic (transfer "42") = false := by kernel_rfl
theorem no_unknown : ok .realm (transfer "{}") = false := by kernel_rfl

theorem roles : ok .dynamic
  (intro ++ "var fn;fn=AsyncFunction('a,b','await 8');assert.sameValue(fn.length,2);"
   ++ "fn=new AsyncFunction('a','b','await 9');assert.sameValue(fn.length,2);") = true :=
  by kernel_rfl


end JsProof.Test262.AsyncFactory.Tests

#print axioms JsProof.Test262.AsyncFactory.ctor
#print axioms JsProof.Test262.AsyncFactory.base
#print axioms JsProof.Test262.AsyncFactory.constructorObject
#print axioms JsProof.Test262.AsyncFactory.baseObject
#print axioms JsProof.Test262.AsyncFactory.initial
#print axioms JsProof.Test262.AsyncFactory.allocate
#print axioms JsProof.Test262.AsyncFactory.graph
#print axioms JsProof.Test262.AsyncFactory.constructor_descriptors
#print axioms JsProof.Test262.AsyncFactory.prototype_descriptors
#print axioms JsProof.Test262.AsyncFactory.instance_properties
#print axioms JsProof.Test262.AsyncFactory.extend
#print axioms JsProof.Test262.AsyncFactory.extensible
#print axioms JsProof.Test262.AsyncFactory.unbound
#print axioms JsProof.Test262.AsyncFactory.inaccessible
#print axioms JsProof.Test262.AsyncFactory.Code
#print axioms JsProof.Test262.AsyncFactory.body
#print axioms JsProof.Test262.AsyncFactory.names
#print axioms JsProof.Test262.AsyncFactory.compile
#print axioms JsProof.Test262.AsyncFactory.separate
#print axioms JsProof.Test262.AsyncFactory.enabled
#print axioms JsProof.Test262.AsyncFactory.create
#print axioms JsProof.Test262.AsyncFactory.literal
#print axioms JsProof.Test262.AsyncFactory.literal_binding
#print axioms JsProof.Test262.AsyncFactory.helper
#print axioms JsProof.Test262.AsyncFactory.new_target
#print axioms JsProof.Test262.AsyncFactory.Foreign.pair
#print axioms JsProof.Test262.AsyncFactory.Foreign.fresh
#print axioms JsProof.Test262.AsyncFactory.Foreign.lookups
#print axioms JsProof.Test262.AsyncFactory.Foreign.replace
#print axioms JsProof.Test262.AsyncFactory.Foreign.reflect
#print axioms JsProof.Test262.AsyncFactory.Foreign.direct
#print axioms JsProof.Test262.AsyncFactory.Foreign.primitive
#print axioms JsProof.Test262.AsyncFactory.Foreign.Note
#print axioms JsProof.Test262.AsyncFactory.Foreign.expected
#print axioms JsProof.Test262.AsyncFactory.Foreign.trial
#print axioms JsProof.Test262.AsyncFactory.Foreign.first
#print axioms JsProof.Test262.AsyncFactory.Foreign.run
#print axioms JsProof.Test262.AsyncFactory.Foreign.Runs
#print axioms JsProof.Test262.AsyncFactory.Foreign.run_iff
#print axioms JsProof.Test262.AsyncFactory.Foreign.all_observed
#print axioms JsProof.Test262.AsyncFactory.Destination
#print axioms JsProof.Test262.AsyncFactory.Destination.bind
#print axioms JsProof.Test262.AsyncFactory.Change
#print axioms JsProof.Test262.AsyncFactory.Change.run
#print axioms JsProof.Test262.AsyncFactory.Query
#print axioms JsProof.Test262.AsyncFactory.Event
#print axioms JsProof.Test262.AsyncFactory.Query.run
#print axioms JsProof.Test262.AsyncFactory.not_configurable
#print axioms JsProof.Test262.AsyncFactory.Instruction
#print axioms JsProof.Test262.AsyncFactory.Instruction.observes
#print axioms JsProof.Test262.AsyncFactory.Instruction.property
#print axioms JsProof.Test262.AsyncFactory.Instruction.dynamic
#print axioms JsProof.Test262.AsyncFactory.Outcome
#print axioms JsProof.Test262.AsyncFactory.step
#print axioms JsProof.Test262.AsyncFactory.Step
#print axioms JsProof.Test262.AsyncFactory.step_iff
#print axioms JsProof.Test262.AsyncFactory.Step.count
#print axioms JsProof.Test262.AsyncFactory.execute
#print axioms JsProof.Test262.AsyncFactory.Ran
#print axioms JsProof.Test262.AsyncFactory.execute_iff
#print axioms JsProof.Test262.AsyncFactory.Ran.count
#print axioms JsProof.Test262.AsyncFactory.Policy
#print axioms JsProof.Test262.AsyncFactory.Program
#print axioms JsProof.Test262.AsyncFactory.policy
#print axioms JsProof.Test262.AsyncFactory.helpers
#print axioms JsProof.Test262.AsyncFactory.lookup
#print axioms JsProof.Test262.AsyncFactory.NameResult
#print axioms JsProof.Test262.AsyncFactory.getValue
#print axioms JsProof.Test262.AsyncFactory.reference_iff
#print axioms JsProof.Test262.AsyncFactory.evaluate
#print axioms JsProof.Test262.AsyncFactory.Success
#print axioms JsProof.Test262.AsyncFactory.evaluate_iff
#print axioms JsProof.Test262.AsyncFactory.checkFor
#print axioms JsProof.Test262.AsyncFactory.check_iff
#print axioms JsProof.Test262.AsyncFactory.locals
#print axioms JsProof.Test262.AsyncFactory.property
#print axioms JsProof.Test262.AsyncFactory.gettable
#print axioms JsProof.Test262.AsyncFactory.readable
#print axioms JsProof.Test262.AsyncFactory.compileCommand
#print axioms JsProof.Test262.AsyncFactory.tight
#print axioms JsProof.Test262.AsyncFactory.asyncHead
#print axioms JsProof.Test262.AsyncFactory.anonymous
#print axioms JsProof.Test262.AsyncFactory.declaration
#print axioms JsProof.Test262.AsyncFactory.viaLiteral
#print axioms JsProof.Test262.AsyncFactory.proto
#print axioms JsProof.Test262.AsyncFactory.extension
#print axioms JsProof.Test262.AsyncFactory.verifyFixed
#print axioms JsProof.Test262.AsyncFactory.beforeProbe
#print axioms JsProof.Test262.AsyncFactory.shared
#print axioms JsProof.Test262.AsyncFactory.instruction
#print axioms JsProof.Test262.AsyncFactory.commands
#print axioms JsProof.Test262.AsyncFactory.Tokens
#print axioms JsProof.Test262.AsyncFactory.lexAll
#print axioms JsProof.Test262.AsyncFactory.missing
#print axioms JsProof.Test262.AsyncFactory.intrinsic
#print axioms JsProof.Test262.AsyncFactory.emptyFunction
#print axioms JsProof.Test262.AsyncFactory.crossCases
#print axioms JsProof.Test262.AsyncFactory.other
#print axioms JsProof.Test262.AsyncFactory.convert
#print axioms JsProof.Test262.AsyncFactory.actions
#print axioms JsProof.Test262.AsyncFactory.parse
#print axioms JsProof.Test262.AsyncFactory.Pass
#print axioms JsProof.Test262.AsyncFactory.pass
#print axioms JsProof.Test262.AsyncFactory.Pass.replay
#print axioms JsProof.Test262.AsyncFactory.Pass.observed
#print axioms JsProof.Test262.AsyncFactory.commands_policy
#print axioms JsProof.Test262.AsyncFactory.Pass.intrinsic
#print axioms JsProof.Test262.AsyncFactory.Pass.realm
#print axioms JsProof.Test262.AsyncFactory.Pass.plain
#print axioms JsProof.Test262.AsyncFactory.Tests.create
#print axioms JsProof.Test262.AsyncFactory.Tests.asi
#print axioms JsProof.Test262.AsyncFactory.Tests.errors
#print axioms JsProof.Test262.AsyncFactory.Tests.call
#print axioms JsProof.Test262.AsyncFactory.Tests.wrong_length
#print axioms JsProof.Test262.AsyncFactory.Tests.no_dynamic
#print axioms JsProof.Test262.AsyncFactory.Tests.no_injection
#print axioms JsProof.Test262.AsyncFactory.Tests.no_unknown_body
#print axioms JsProof.Test262.AsyncFactory.Tests.no_recovery
#print axioms JsProof.Test262.AsyncFactory.Tests.no_wrong_helper
#print axioms JsProof.Test262.AsyncFactory.Tests.no_broken_async
#print axioms JsProof.Test262.AsyncFactory.Tests.no_ordinary
#print axioms JsProof.Test262.AsyncFactory.Tests.no_unobserved
#print axioms JsProof.Test262.AsyncFactory.Tests.no_trailing
#print axioms JsProof.Test262.AsyncFactory.Tests.inherited
#print axioms JsProof.Test262.AsyncFactory.Tests.missing
#print axioms JsProof.Test262.AsyncFactory.Tests.writable
#print axioms JsProof.Test262.AsyncFactory.Tests.no_wrong_result
#print axioms JsProof.Test262.AsyncFactory.Tests.tag
#print axioms JsProof.Test262.AsyncFactory.Tests.undeletable
#print axioms JsProof.Test262.AsyncFactory.Tests.no_deletion
#print axioms JsProof.Test262.AsyncFactory.Tests.noncallable
#print axioms JsProof.Test262.AsyncFactory.Tests.reference
#print axioms JsProof.Test262.AsyncFactory.Tests.no_function_ref
#print axioms JsProof.Test262.AsyncFactory.Tests.helper
#print axioms JsProof.Test262.AsyncFactory.Tests.no_helper
#print axioms JsProof.Test262.AsyncFactory.Tests.foreign
#print axioms JsProof.Test262.AsyncFactory.Tests.no_unrequested
#print axioms JsProof.Test262.AsyncFactory.Tests.no_unknown
#print axioms JsProof.Test262.AsyncFactory.Tests.roles
