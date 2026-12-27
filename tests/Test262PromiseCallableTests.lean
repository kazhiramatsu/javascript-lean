import Test262Reflexivity
import Test262PromiseCallable
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseCallable.Tests

private def verdict (mode : Helpers) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check mode then return "passed"
  if decide (mode ≠ f.test.requires) then return "mismatch"
  return "failed"

private def src_executor := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert(Object.isExtensible(executorFunction));"
theorem executor : verdict .plain src_executor = "passed" := by kernel_rfl

private def src_resolve := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert(Object.isExtensible(resolveFunction));"
theorem resolve : verdict .plain src_resolve = "passed" := by kernel_rfl

private def src_reject := "var rejectFunction;new Promise(function(resolve,reject){rejectFunction=reject;});assert.sameValue(Object.getPrototypeOf(rejectFunction),Function.prototype);"
theorem reject : verdict .plain src_reject = "passed" := by kernel_rfl

private def src_aggregate := "var resolveElementFunction;var thenable={then(fulfill){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.all.call(NotPromise,[thenable]);assert.sameValue(Object.getPrototypeOf(resolveElementFunction),Function.prototype);"
theorem aggregate : verdict .plain src_aggregate = "passed" := by kernel_rfl

private def src_settleOk := "var resolveElementFunction;var thenable={then(fulfill){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable]);assert(Object.isExtensible(resolveElementFunction));"
theorem settleOk : verdict .plain src_settleOk = "passed" := by kernel_rfl

private def src_settleErr := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable]);assert(Object.isExtensible(rejectElementFunction));"
theorem settleErr : verdict .plain src_settleErr = "passed" := by kernel_rfl

private def src_any := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.any.call(NotPromise,[thenable]);assert(Object.isExtensible(rejectElementFunction));"
theorem any : verdict .plain src_any = "passed" := by kernel_rfl

private def src_adjacent := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});var propNames=Object.getOwnPropertyNames(resolveFunction);var lengthIndex=propNames.indexOf('length');var nameIndex=propNames.indexOf('name');assert(lengthIndex>=0&&nameIndex===lengthIndex+1);"
theorem adjacent : verdict .plain src_adjacent = "passed" := by kernel_rfl

private def src_nonConstructible := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'prototype'),false);assert.throws(TypeError,()=>{new resolveFunction();});"
theorem nonConstructible : verdict .plain src_nonConstructible = "passed" := by kernel_rfl

private def src_rejectHasPrototype := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'prototype'),true);assert.throws(TypeError,()=>{new resolveFunction();});"
theorem rejectHasPrototype : verdict .plain src_rejectHasPrototype = "failed" := by kernel_rfl

private def src_wrongProbeKind := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'name'),false);assert.throws(TypeError,()=>{new resolveFunction();});"
theorem wrongProbeKind : verdict .plain src_wrongProbeKind = "unsupported" := by kernel_rfl

private def src_ctorHelper := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),false);assert.throws(TypeError,()=>{new executorFunction();});"
theorem ctorHelper : verdict .ctor src_ctorHelper = "passed" := by kernel_rfl

private def src_wrongCtorHelper := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),true);assert.throws(TypeError,()=>{new executorFunction();});"
theorem wrongCtorHelper : verdict .ctor src_wrongCtorHelper = "failed" := by kernel_rfl

private def src_wrongOwnCtor := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),true);assert.sameValue(isConstructor(executorFunction),false);assert.throws(TypeError,()=>{new executorFunction();});"
theorem wrongOwnCtor : verdict .ctor src_wrongOwnCtor = "failed" := by kernel_rfl

private def src_withNewline := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),false);assert.throws(TypeError,()/*\n*/=>{new executorFunction();});"
theorem withNewline : verdict .ctor src_withNewline = "unsupported" := by kernel_rfl

private def src_partialCtor := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),false);"
theorem partialCtor : verdict .ctor src_partialCtor = "unsupported" := by kernel_rfl

private def src_resolveLength := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem resolveLength : verdict .property src_resolveLength = "passed" := by kernel_rfl

private def src_executorLength := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);verifyProperty(executorFunction,'length',{value:2,writable:false,enumerable:false,configurable:true});"
theorem executorLength : verdict .property src_executorLength = "passed" := by kernel_rfl

private def src_elementLength := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable]);assert.sameValue(rejectElementFunction.length,1);verifyProperty(rejectElementFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem elementLength : verdict .property src_elementLength = "passed" := by kernel_rfl

private def src_resolverName := "var rejectFunction;new Promise(function(resolve,reject){rejectFunction=reject;});verifyProperty(rejectFunction,'name',{value:'',writable:false,enumerable:false,configurable:true});"
theorem resolverName : verdict .property src_resolverName = "passed" := by kernel_rfl

private def src_executorName := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);verifyProperty(executorFunction,'name',{value:'',writable:false,enumerable:false,configurable:true});"
theorem executorName : verdict .property src_executorName = "passed" := by kernel_rfl

private def src_wrongArity := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:2,writable:false,enumerable:false,configurable:true});"
theorem wrongArity : verdict .property src_wrongArity = "failed" := by kernel_rfl

private def src_wrongName := "var rejectFunction;new Promise(function(resolve,reject){rejectFunction=reject;});verifyProperty(rejectFunction,'name',{value:'reject',writable:false,enumerable:false,configurable:true});"
theorem wrongName : verdict .property src_wrongName = "failed" := by kernel_rfl

private def src_badFlagWritable := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:true,enumerable:false,configurable:true});"
theorem badFlagWritable : verdict .property src_badFlagWritable = "failed" := by kernel_rfl

private def src_badFlagEnumerable := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:true,configurable:true});"
theorem badFlagEnumerable : verdict .property src_badFlagEnumerable = "failed" := by kernel_rfl

private def src_badFlagConfigurable := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,configurable:false});"
theorem badFlagConfigurable : verdict .property src_badFlagConfigurable = "failed" := by kernel_rfl

private def src_wrongPrecheck := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable]);assert.sameValue(rejectElementFunction.length,2);verifyProperty(rejectElementFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem wrongPrecheck : verdict .property src_wrongPrecheck = "failed" := by kernel_rfl

private def src_incorrectName := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable]);verifyProperty(rejectElementFunction,'name',{value:'f',writable:false,enumerable:false,configurable:true});"
theorem incorrectName : verdict .property src_incorrectName = "failed" := by kernel_rfl

private def src_wrongExecutorLength := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);verifyProperty(executorFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem wrongExecutorLength : verdict .property src_wrongExecutorLength = "failed" := by kernel_rfl

private def src_propertyDisabled := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem propertyDisabled : verdict .plain src_propertyDisabled = "mismatch" := by kernel_rfl

private def src_ctorDisabled := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),false);assert.throws(TypeError,()=>{new executorFunction();});"
theorem ctorDisabled : verdict .plain src_ctorDisabled = "mismatch" := by kernel_rfl

private def src_wrongHelper := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem wrongHelper : verdict .ctor src_wrongHelper = "mismatch" := by kernel_rfl

private def src_reverseHelper := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert.sameValue(Object.prototype.hasOwnProperty.call(executorFunction,'prototype'),false);assert.sameValue(isConstructor(executorFunction),false);assert.throws(TypeError,()=>{new executorFunction();});"
theorem reverseHelper : verdict .property src_reverseHelper = "mismatch" := by kernel_rfl

private def src_extraHelper := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'prototype'),false);assert.throws(TypeError,()=>{new resolveFunction();});"
theorem extraHelper : verdict .property src_extraHelper = "mismatch" := by kernel_rfl

private def src_extraCtor := "var rejectFunction;new Promise(function(resolve,reject){rejectFunction=reject;});assert(Object.isExtensible(rejectFunction));"
theorem extraCtor : verdict .ctor src_extraCtor = "mismatch" := by kernel_rfl

private def src_numericKey := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,0,{value:1,writable:false,enumerable:false,configurable:true});"
theorem numericKey : verdict .property src_numericKey = "unsupported" := by kernel_rfl

private def src_partialFlags := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,configurable:true});"
theorem partialFlags : verdict .property src_partialFlags = "unsupported" := by kernel_rfl

private def src_duplicateFlags := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,enumerable:false,configurable:true});"
theorem duplicateFlags : verdict .property src_duplicateFlags = "unsupported" := by kernel_rfl

private def src_misboundDescriptor := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(rejectFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem misboundDescriptor : verdict .property src_misboundDescriptor = "unsupported" := by kernel_rfl

private def src_spread := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{...{value:1},writable:false,enumerable:false,configurable:true});"
theorem spread : verdict .property src_spread = "unsupported" := by kernel_rfl

private def src_alteredCall := "var executorFunction;function NotPromise(executor){executorFunction=executor;executor();}Promise.resolve.call(NotPromise);assert(Object.isExtensible(executorFunction));"
theorem alteredCall : verdict .plain src_alteredCall = "unsupported" := by kernel_rfl

private def src_earlyExecutor := "var executorFunction;function NotPromise(executor){executor(function(){},function(){});}Promise.resolve.call(NotPromise);assert(Object.isExtensible(executorFunction));"
theorem earlyExecutor : verdict .plain src_earlyExecutor = "unsupported" := by kernel_rfl

private def src_wrongSource := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=reject;});assert(Object.isExtensible(resolveFunction));"
theorem wrongSource : verdict .plain src_wrongSource = "unsupported" := by kernel_rfl

private def src_wrongSlot := "var rejectFunction;new Promise(function(resolve,reject){rejectFunction=resolve;});assert(Object.isExtensible(rejectFunction));"
theorem wrongSlot : verdict .plain src_wrongSlot = "unsupported" := by kernel_rfl

private def src_omittedReject := "var rejectFunction;new Promise(function(resolve){rejectFunction=reject;});assert(Object.isExtensible(rejectFunction));"
theorem omittedReject : verdict .plain src_omittedReject = "unsupported" := by kernel_rfl

private def src_mutableBinding := "let resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert(Object.isExtensible(resolveFunction));"
theorem mutableBinding : verdict .plain src_mutableBinding = "unsupported" := by kernel_rfl

private def src_renamedInput := "var resolveElementFunction;var thenable={then(reject){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.all.call(NotPromise,[thenable]);assert(Object.isExtensible(resolveElementFunction));"
theorem renamedInput : verdict .plain src_renamedInput = "unsupported" := by kernel_rfl

private def src_identityNewline := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return/*\n*/v;};Promise.allSettled.call(NotPromise,[thenable]);assert(Object.isExtensible(rejectElementFunction));"
theorem identityNewline : verdict .plain src_identityNewline = "unsupported" := by kernel_rfl

private def src_differentElement := "var resolveElementFunction;var thenable={then(fulfill){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return {};};Promise.all.call(NotPromise,[thenable]);assert(Object.isExtensible(resolveElementFunction));"
theorem differentElement : verdict .plain src_differentElement = "unsupported" := by kernel_rfl

private def src_notBuiltin := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.all.call(NotPromise,[thenable]);assert(Object.isExtensible(rejectElementFunction));"
theorem notBuiltin : verdict .plain src_notBuiltin = "unsupported" := by kernel_rfl

private def src_notBuiltinAny := "var resolveElementFunction;var thenable={then(fulfill){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.any.call(NotPromise,[thenable]);assert(Object.isExtensible(resolveElementFunction));"
theorem notBuiltinAny : verdict .plain src_notBuiltinAny = "unsupported" := by kernel_rfl

private def src_raceHasNoElement := "var resolveElementFunction;var thenable={then(fulfill){resolveElementFunction=fulfill;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.race.call(NotPromise,[thenable]);assert(Object.isExtensible(resolveElementFunction));"
theorem raceHasNoElement : verdict .plain src_raceHasNoElement = "unsupported" := by kernel_rfl

private def src_absentIteration := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[]);assert(Object.isExtensible(rejectElementFunction));"
theorem absentIteration : verdict .plain src_absentIteration = "unsupported" := by kernel_rfl

private def src_multipleElements := "var rejectElementFunction;var thenable={then(_,reject){rejectElementFunction=reject;}};function NotPromise(executor){executor(function(){},function(){});}NotPromise.resolve=function(v){return v;};Promise.allSettled.call(NotPromise,[thenable,thenable]);assert(Object.isExtensible(rejectElementFunction));"
theorem multipleElements : verdict .plain src_multipleElements = "unsupported" := by kernel_rfl

private def src_splitGe := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});var propNames=Object.getOwnPropertyNames(resolveFunction);var lengthIndex=propNames.indexOf('length');var nameIndex=propNames.indexOf('name');assert(lengthIndex> =0&&nameIndex===lengthIndex+1);"
theorem splitGe : verdict .plain src_splitGe = "unsupported" := by kernel_rfl

private def src_orderAlias := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});var propNames=Object.getOwnPropertyNames(resolveFunction);var lengthIndex=propNames.indexOf('length');var lengthIndex=propNames.indexOf('name');assert(lengthIndex>=0&&nameIndex===lengthIndex+1);"
theorem orderAlias : verdict .plain src_orderAlias = "unsupported" := by kernel_rfl

private def src_malformedOrder := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});var propNames=Object.getOwnPropertyNames(resolveFunction);var lengthIndex=propNames.indexOf('length');var nameIndex=propNames.indexOf('name');assert(lengthIndex>=0&&nameIndex===lengthIndex+2);"
theorem malformedOrder : verdict .plain src_malformedOrder = "unsupported" := by kernel_rfl

private def src_extraStatement := "var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'prototype'),false);assert.throws(TypeError,()=>{new resolveFunction();});new Promise(function(){});"
theorem extraStatement : verdict .plain src_extraStatement = "unsupported" := by kernel_rfl

private def src_shadowedIntrinsic := "var Promise=Object;var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});assert.sameValue(Object.prototype.hasOwnProperty.call(resolveFunction,'prototype'),false);assert.throws(TypeError,()=>{new resolveFunction();});"
theorem shadowedIntrinsic : verdict .plain src_shadowedIntrinsic = "unsupported" := by kernel_rfl

private def src_shadowedProbe := "var verifyProperty=function(){};var resolveFunction;new Promise(function(resolve,reject){resolveFunction=resolve;});verifyProperty(resolveFunction,'length',{value:1,writable:false,enumerable:false,configurable:true});"
theorem shadowedProbe : verdict .property src_shadowedProbe = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseCallable.Tests

#print axioms JsProof.Test262.PromiseCallable.Helpers
#print axioms JsProof.Test262.PromiseCallable.Group
#print axioms JsProof.Test262.PromiseCallable.Group.reject
#print axioms JsProof.Test262.PromiseCallable.Origin
#print axioms JsProof.Test262.PromiseCallable.Origin.binding
#print axioms JsProof.Test262.PromiseCallable.Origin.arity
#print axioms JsProof.Test262.PromiseCallable.Test
#print axioms JsProof.Test262.PromiseCallable.Test.requires
#print axioms JsProof.Test262.PromiseCallable.File
#print axioms JsProof.Test262.PromiseCallable.Tokens
#print axioms JsProof.Test262.PromiseCallable.Reader
#print axioms JsProof.Test262.PromiseCallable.lexAll
#print axioms JsProof.Test262.PromiseCallable.capability
#print axioms JsProof.Test262.PromiseCallable.resolver
#print axioms JsProof.Test262.PromiseCallable.element
#print axioms JsProof.Test262.PromiseCallable.origin
#print axioms JsProof.Test262.PromiseCallable.boolean
#print axioms JsProof.Test262.PromiseCallable.nonConstructor
#print axioms JsProof.Test262.PromiseCallable.descriptor
#print axioms JsProof.Test262.PromiseCallable.observation
#print axioms JsProof.Test262.PromiseCallable.readFile
#print axioms JsProof.Test262.PromiseCallable.parse
#print axioms JsProof.Test262.PromiseCallable.parse_iff
#print axioms JsProof.Test262.PromiseCallable.layout
#print axioms JsProof.Test262.PromiseCallable.create
#print axioms JsProof.Test262.PromiseCallable.Resident
#print axioms JsProof.Test262.PromiseCallable.created
#print axioms JsProof.Test262.PromiseCallable.created_fresh
#print axioms JsProof.Test262.PromiseCallable.created_helpers
#print axioms JsProof.Test262.PromiseCallable.Resident.distinct
#print axioms JsProof.Test262.PromiseCallable.Resident.preserve
#print axioms JsProof.Test262.PromiseCallable.Pair
#print axioms JsProof.Test262.PromiseCallable.createPair
#print axioms JsProof.Test262.PromiseCallable.two
#print axioms JsProof.Test262.PromiseCallable.Pair.select
#print axioms JsProof.Test262.PromiseCallable.selected
#print axioms JsProof.Test262.PromiseCallable.metadata
#print axioms JsProof.Test262.PromiseCallable.Resident.identity
#print axioms JsProof.Test262.PromiseCallable.provide
#print axioms JsProof.Test262.PromiseCallable.executeConstructor
#print axioms JsProof.Test262.PromiseCallable.capability_valid
#print axioms JsProof.Test262.PromiseCallable.Element
#print axioms JsProof.Test262.PromiseCallable.Arguments
#print axioms JsProof.Test262.PromiseCallable.Arguments.select
#print axioms JsProof.Test262.PromiseCallable.Subscription
#print axioms JsProof.Test262.PromiseCallable.subscribe
#print axioms JsProof.Test262.PromiseCallable.then_argument
#print axioms JsProof.Test262.PromiseCallable.shared_cell
#print axioms JsProof.Test262.PromiseCallable.Element.invoke
#print axioms JsProof.Test262.PromiseCallable.Element.once
#print axioms JsProof.Test262.PromiseCallable.Native
#print axioms JsProof.Test262.PromiseCallable.allocate
#print axioms JsProof.Test262.PromiseCallable.Native.fresh
#print axioms JsProof.Test262.PromiseCallable.Native.once
#print axioms JsProof.Test262.PromiseCallable.Event
#print axioms JsProof.Test262.PromiseCallable.Found
#print axioms JsProof.Test262.PromiseCallable.bind
#print axioms JsProof.Test262.PromiseCallable.bound
#print axioms JsProof.Test262.PromiseCallable.Resident.bound
#print axioms JsProof.Test262.PromiseCallable.Thenable
#print axioms JsProof.Test262.PromiseCallable.resolveAs
#print axioms JsProof.Test262.PromiseCallable.invokeThen
#print axioms JsProof.Test262.PromiseCallable.identity_then
#print axioms JsProof.Test262.PromiseCallable.position
#print axioms JsProof.Test262.PromiseCallable.Origin.path
#print axioms JsProof.Test262.PromiseCallable.beginGroup
#print axioms JsProof.Test262.PromiseCallable.acquire
#print axioms JsProof.Test262.PromiseCallable.Origin.remaining
#print axioms JsProof.Test262.PromiseCallable.Origin.ledger
#print axioms JsProof.Test262.PromiseCallable.Captured
#print axioms JsProof.Test262.PromiseCallable.acquire_total
#print axioms JsProof.Test262.PromiseCallable.captured
#print axioms JsProof.Test262.PromiseCallable.Captured.quiet
#print axioms JsProof.Test262.PromiseCallable.gate
#print axioms JsProof.Test262.PromiseCallable.helper
#print axioms JsProof.Test262.PromiseCallable.ownPrototype
#print axioms JsProof.Test262.PromiseCallable.precheck
#print axioms JsProof.Test262.PromiseCallable.agrees
#print axioms JsProof.Test262.PromiseCallable.Resident.gated
#print axioms JsProof.Test262.PromiseCallable.Resident.helper_false
#print axioms JsProof.Test262.PromiseCallable.Resident.noNew
#print axioms JsProof.Test262.PromiseCallable.Resident.length
#print axioms JsProof.Test262.PromiseCallable.Resident.preliminary
#print axioms JsProof.Test262.PromiseCallable.Resident.layout_checks
#print axioms JsProof.Test262.PromiseCallable.requested
#print axioms JsProof.Test262.PromiseCallable.finish
#print axioms JsProof.Test262.PromiseCallable.Finished
#print axioms JsProof.Test262.PromiseCallable.finish_iff
#print axioms JsProof.Test262.PromiseCallable.ResultState
#print axioms JsProof.Test262.PromiseCallable.start
#print axioms JsProof.Test262.PromiseCallable.File.checked
#print axioms JsProof.Test262.PromiseCallable.File.run
#print axioms JsProof.Test262.PromiseCallable.File.Execution
#print axioms JsProof.Test262.PromiseCallable.File.run_iff
#print axioms JsProof.Test262.PromiseCallable.File.check
#print axioms JsProof.Test262.PromiseCallable.File.check_iff
#print axioms JsProof.Test262.PromiseCallable.File.Execution.unique
#print axioms JsProof.Test262.PromiseCallable.File.required
#print axioms JsProof.Test262.PromiseCallable.Metadata
#print axioms JsProof.Test262.PromiseCallable.attributes
#print axioms JsProof.Test262.PromiseCallable.Verified
#print axioms JsProof.Test262.PromiseCallable.verified
#print axioms JsProof.Test262.PromiseCallable.Observed
#print axioms JsProof.Test262.PromiseCallable.observed
#print axioms JsProof.Test262.PromiseCallable.File.Post
#print axioms JsProof.Test262.PromiseCallable.File.Execution.post
#print axioms JsProof.Test262.PromiseCallable.Pass
#print axioms JsProof.Test262.PromiseCallable.pass
#print axioms JsProof.Test262.PromiseCallable.Pass.checked
#print axioms JsProof.Test262.PromiseCallable.Pass.completed
#print axioms JsProof.Test262.PromiseCallable.Tests.executor
#print axioms JsProof.Test262.PromiseCallable.Tests.resolve
#print axioms JsProof.Test262.PromiseCallable.Tests.reject
#print axioms JsProof.Test262.PromiseCallable.Tests.aggregate
#print axioms JsProof.Test262.PromiseCallable.Tests.settleOk
#print axioms JsProof.Test262.PromiseCallable.Tests.settleErr
#print axioms JsProof.Test262.PromiseCallable.Tests.any
#print axioms JsProof.Test262.PromiseCallable.Tests.adjacent
#print axioms JsProof.Test262.PromiseCallable.Tests.nonConstructible
#print axioms JsProof.Test262.PromiseCallable.Tests.rejectHasPrototype
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongProbeKind
#print axioms JsProof.Test262.PromiseCallable.Tests.ctorHelper
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongCtorHelper
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongOwnCtor
#print axioms JsProof.Test262.PromiseCallable.Tests.withNewline
#print axioms JsProof.Test262.PromiseCallable.Tests.partialCtor
#print axioms JsProof.Test262.PromiseCallable.Tests.resolveLength
#print axioms JsProof.Test262.PromiseCallable.Tests.executorLength
#print axioms JsProof.Test262.PromiseCallable.Tests.elementLength
#print axioms JsProof.Test262.PromiseCallable.Tests.resolverName
#print axioms JsProof.Test262.PromiseCallable.Tests.executorName
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongArity
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongName
#print axioms JsProof.Test262.PromiseCallable.Tests.badFlagWritable
#print axioms JsProof.Test262.PromiseCallable.Tests.badFlagEnumerable
#print axioms JsProof.Test262.PromiseCallable.Tests.badFlagConfigurable
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongPrecheck
#print axioms JsProof.Test262.PromiseCallable.Tests.incorrectName
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongExecutorLength
#print axioms JsProof.Test262.PromiseCallable.Tests.propertyDisabled
#print axioms JsProof.Test262.PromiseCallable.Tests.ctorDisabled
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongHelper
#print axioms JsProof.Test262.PromiseCallable.Tests.reverseHelper
#print axioms JsProof.Test262.PromiseCallable.Tests.extraHelper
#print axioms JsProof.Test262.PromiseCallable.Tests.extraCtor
#print axioms JsProof.Test262.PromiseCallable.Tests.numericKey
#print axioms JsProof.Test262.PromiseCallable.Tests.partialFlags
#print axioms JsProof.Test262.PromiseCallable.Tests.duplicateFlags
#print axioms JsProof.Test262.PromiseCallable.Tests.misboundDescriptor
#print axioms JsProof.Test262.PromiseCallable.Tests.spread
#print axioms JsProof.Test262.PromiseCallable.Tests.alteredCall
#print axioms JsProof.Test262.PromiseCallable.Tests.earlyExecutor
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongSource
#print axioms JsProof.Test262.PromiseCallable.Tests.wrongSlot
#print axioms JsProof.Test262.PromiseCallable.Tests.omittedReject
#print axioms JsProof.Test262.PromiseCallable.Tests.mutableBinding
#print axioms JsProof.Test262.PromiseCallable.Tests.renamedInput
#print axioms JsProof.Test262.PromiseCallable.Tests.identityNewline
#print axioms JsProof.Test262.PromiseCallable.Tests.differentElement
#print axioms JsProof.Test262.PromiseCallable.Tests.notBuiltin
#print axioms JsProof.Test262.PromiseCallable.Tests.notBuiltinAny
#print axioms JsProof.Test262.PromiseCallable.Tests.raceHasNoElement
#print axioms JsProof.Test262.PromiseCallable.Tests.absentIteration
#print axioms JsProof.Test262.PromiseCallable.Tests.multipleElements
#print axioms JsProof.Test262.PromiseCallable.Tests.splitGe
#print axioms JsProof.Test262.PromiseCallable.Tests.orderAlias
#print axioms JsProof.Test262.PromiseCallable.Tests.malformedOrder
#print axioms JsProof.Test262.PromiseCallable.Tests.extraStatement
#print axioms JsProof.Test262.PromiseCallable.Tests.shadowedIntrinsic
#print axioms JsProof.Test262.PromiseCallable.Tests.shadowedProbe
