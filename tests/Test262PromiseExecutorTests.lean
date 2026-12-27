import Test262Reflexivity
import Test262PromiseExecutor
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseExecutor.Tests

private def atRow : Nat → List Trial → Option Trial
  | 0,x::_ => some x
  | n+1,_::xs => atRow n xs
  | _,[] => none

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some (done,s) := f.run | return "blocked"
  if f.check && done then return "passed"
  let row :: _ := s.rows | return "incomplete"
  let some trial := atRow row.id f.trials | return "incomplete"
  if !trial.catches && row.result.error.isSome then return "threw"
  if !done then return "failed"
  return "incomplete"

private def src_blankPair := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem blankPair : verdict src_blankPair = "passed" := by kernel_rfl

private def src_blankMany := "var checkPoint='';Promise.resolve.call(function(executor){executor();executor(undefined);executor(undefined,undefined);checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem blankMany : verdict src_blankMany = "passed" := by kernel_rfl

private def src_singleResolve := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor(function(){});checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem singleResolve : verdict src_singleResolve = "passed" := by kernel_rfl

private def src_singleMissing := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor(undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem singleMissing : verdict src_singleMissing = "passed" := by kernel_rfl

private def src_occupiedResolve := "var checkPoint='';assert.throws(TypeError,function(){Promise.reject.call(function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem occupiedResolve : verdict src_occupiedResolve = "passed" := by kernel_rfl

private def src_occupiedReject := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor(undefined,function(){});checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem occupiedReject : verdict src_occupiedReject = "passed" := by kernel_rfl

private def src_nonCallableSet := "var checkPoint='';assert.throws(TypeError,function(){Promise.reject.call(function(executor){checkPoint+='a';executor('bad',123);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem nonCallableSet : verdict src_nonCallableSet = "passed" := by kernel_rfl

private def src_cannotClear := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor(function(){},function(){});checkPoint+='b';executor(undefined,undefined);checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem cannotClear : verdict src_cannotClear = "passed" := by kernel_rfl

private def src_firstFailure := "var checkPoint='';assert.throws(TypeError,function(){Promise.race.call(function(executor){checkPoint+='a';executor(function(){},function(){});checkPoint+='b';executor();checkPoint+='c';executor(function(){},function(){});checkPoint+='d';},[]);});assert.sameValue(checkPoint,'ab');"
theorem firstFailure : verdict src_firstFailure = "passed" := by kernel_rfl

private def src_lateMissing := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';},{});});assert.sameValue(checkPoint,'ab');"
theorem lateMissing : verdict src_lateMissing = "passed" := by kernel_rfl

private def src_lateBadSecond := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor(function(){},99);checkPoint+='b';},{});});assert.sameValue(checkPoint,'ab');"
theorem lateBadSecond : verdict src_lateBadSecond = "passed" := by kernel_rfl

private def src_noCall := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';},{});});assert.sameValue(checkPoint,'a');"
theorem noCall : verdict src_noCall = "passed" := by kernel_rfl

private def src_legacyInvalid := "function ZeroArgConstructor(){}assert.throws(TypeError,function(){Promise.race.call(ZeroArgConstructor,[3]);});"
theorem legacyInvalid : verdict src_legacyInvalid = "passed" := by kernel_rfl

private def src_missingResolve := "var checkPoint='';Promise.race.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},[]);assert.sameValue(checkPoint,'abc');"
theorem missingResolve : verdict src_missingResolve = "passed" := by kernel_rfl

private def src_getterUntouched := "var checkPoint='';function fn1(executor){checkPoint+='a';executor(undefined,function(){});checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}Object.defineProperty(fn1,'resolve',{get(){throw new Test262Error;}});assert.throws(TypeError,function(){Promise.all.call(fn1,[]);});assert.sameValue(checkPoint,'ab');"
theorem getterUntouched : verdict src_getterUntouched = "passed" := by kernel_rfl

private def src_getterConverted := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}Object.defineProperty(fn1,'resolve',{get(){throw new Test262Error;}});Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem getterConverted : verdict src_getterConverted = "passed" := by kernel_rfl

private def src_throwOnCallUnused := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){throw new Test262Error();};Promise.any.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem throwOnCallUnused : verdict src_throwOnCallUnused = "passed" := by kernel_rfl

private def src_readOnRace := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.race.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem readOnRace : verdict src_readOnRace = "passed" := by kernel_rfl

private def src_claimAny := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.any.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem claimAny : verdict src_claimAny = "passed" := by kernel_rfl

private def src_emptyAllSettled := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.allSettled.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem emptyAllSettled : verdict src_emptyAllSettled = "passed" := by kernel_rfl

private def src_spacedReset := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem spacedReset : verdict src_spacedReset = "passed" := by kernel_rfl

private def src_pendingThen := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');"
theorem pendingThen : verdict src_pendingThen = "passed" := by kernel_rfl

private def src_failedThen := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});var checkPoint='';assert.throws(TypeError,function(){constructorFunction=function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();});assert.sameValue(checkPoint,'ab');"
theorem failedThen : verdict src_failedThen = "passed" := by kernel_rfl

private def src_pendingInterleaved := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});var checkPoint='';assert.throws(TypeError,function(){constructorFunction=function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();});assert.sameValue(checkPoint,'ab');var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');var checkPoint='';assert.throws(TypeError,function(){constructorFunction=function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();});assert.sameValue(checkPoint,'ab');var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');var checkPoint='';assert.throws(TypeError,function(){constructorFunction=function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();});assert.sameValue(checkPoint,'ab');"
theorem pendingInterleaved : verdict src_pendingInterleaved = "passed" := by kernel_rfl

private def src_expectedTypeError := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'abc');"
theorem expectedTypeError : verdict src_expectedTypeError = "failed" := by kernel_rfl

private def src_expectedShort := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'ab');"
theorem expectedShort : verdict src_expectedShort = "failed" := by kernel_rfl

private def src_expectedLong := "var checkPoint='';assert.throws(TypeError,function(){Promise.resolve.call(function(executor){checkPoint+='a';executor(function(){});checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'abc');"
theorem expectedLong : verdict src_expectedLong = "failed" := by kernel_rfl

private def src_wrongLate := "var checkPoint='';assert.throws(TypeError,function(){Promise.reject.call(function(executor){checkPoint+='a';executor();checkPoint+='b';},{});});assert.sameValue(checkPoint,'a');"
theorem wrongLate : verdict src_wrongLate = "failed" := by kernel_rfl

private def src_forgotAssertion := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor(function(){});checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'ab');"
theorem forgotAssertion : verdict src_forgotAssertion = "threw" := by kernel_rfl

private def src_missingCall := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='x';},{});assert.sameValue(checkPoint,'x');"
theorem missingCall : verdict src_missingCall = "threw" := by kernel_rfl

private def src_getterIsRejection := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}Object.defineProperty(fn1,'resolve',{get(){throw new Test262Error;}});assert.throws(TypeError,function(){Promise.all.call(fn1,[]);});assert.sameValue(checkPoint,'abc');"
theorem getterIsRejection : verdict src_getterIsRejection = "failed" := by kernel_rfl

private def src_failedThenExpected := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});var checkPoint='';assert.throws(TypeError,function(){constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();});assert.sameValue(checkPoint,'abc');"
theorem failedThenExpected : verdict src_failedThenExpected = "failed" := by kernel_rfl

private def src_splitAssignment := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+ ='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem splitAssignment : verdict src_splitAssignment = "unsupported" := by kernel_rfl

private def src_constructorShadow := "var checkPoint='';Promise.resolve.call(function(checkPoint){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem constructorShadow : verdict src_constructorShadow = "unsupported" := by kernel_rfl

private def src_functionEffect := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){checkPoint+='!';},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem functionEffect : verdict src_functionEffect = "unsupported" := by kernel_rfl

private def src_extraArg := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor(1,2,3);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem extraArg : verdict src_extraArg = "unsupported" := by kernel_rfl

private def src_differentError := "var checkPoint='';assert.throws(RangeError,function(){Promise.reject.call(function(executor){checkPoint+='a';executor(function(){},undefined);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});});assert.sameValue(checkPoint,'ab');"
theorem differentError : verdict src_differentError = "unsupported" := by kernel_rfl

private def src_unacceptedValue := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor(globalThis);checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem unacceptedValue : verdict src_unacceptedValue = "unsupported" := by kernel_rfl

private def src_lostContext := "var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');"
theorem lostContext : verdict src_lostContext = "unsupported" := by kernel_rfl

private def src_lineAfterReturn := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return/*\n*/{};}return super(executor);}}(function(){});var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');"
theorem lineAfterReturn : verdict src_lineAfterReturn = "unsupported" := by kernel_rfl

private def src_returnOther := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return super(executor);}return super(executor);}}(function(){});var checkPoint='';constructorFunction=function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';};promise.then();assert.sameValue(checkPoint,'abc');"
theorem returnOther : verdict src_returnOther = "unsupported" := by kernel_rfl

private def src_lineAfterThrow := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}Object.defineProperty(fn1,'resolve',{get(){throw\nnew Test262Error;}});Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem lineAfterThrow : verdict src_lineAfterThrow = "unsupported" := by kernel_rfl

private def src_poisonAlias := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}Object.defineProperty(fn1,'then',{get(){throw new Test262Error;}});Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem poisonAlias : verdict src_poisonAlias = "unsupported" := by kernel_rfl

private def src_nameMismatch := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn2.resolve=function(){};Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem nameMismatch : verdict src_nameMismatch = "unsupported" := by kernel_rfl

private def src_duplicateGlobal := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.all.call(fn1,[]);assert.sameValue(checkPoint,'abc');"
theorem duplicateGlobal : verdict src_duplicateGlobal = "unsupported" := by kernel_rfl

private def src_invalidReceiverName := "function ZeroArgConstructor(){}assert.throws(TypeError,function(){Promise.race.call(BadPromiseConstructor,[3]);});"
theorem invalidReceiverName : verdict src_invalidReceiverName = "unsupported" := by kernel_rfl

private def src_noReset := "Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem noReset : verdict src_noReset = "unsupported" := by kernel_rfl

private def src_extraCode := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');checkPoint='';"
theorem extraCode : verdict src_extraCode = "unsupported" := by kernel_rfl

private def src_unsupportedArray := "var checkPoint='';function fn1(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';}fn1.resolve=function(){};Promise.all.call(fn1,[1]);assert.sameValue(checkPoint,'abc');"
theorem unsupportedArray : verdict src_unsupportedArray = "unsupported" := by kernel_rfl

private def src_wrongSource := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem wrongSource : verdict src_wrongSource = "unsupported" := by kernel_rfl

private def src_emptyFunction := "var constructorFunction;var promise=new class extends Promise{constructor(executor){if(constructorFunction){constructorFunction(executor);return {};}return super(executor);}}(function(){});"
theorem emptyFunction : verdict src_emptyFunction = "unsupported" := by kernel_rfl

private def src_typeBinding := "var Promise=null;var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');"
theorem typeBinding : verdict src_typeBinding = "unsupported" := by kernel_rfl

private def src_asyncHost := "var checkPoint='';Promise.resolve.call(function(executor){checkPoint+='a';executor();checkPoint+='b';executor(function(){},function(){});checkPoint+='c';},{});assert.sameValue(checkPoint,'abc');$DONE();"
theorem asyncHost : verdict src_asyncHost = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseExecutor.Tests

#print axioms JsProof.Test262.PromiseExecutor.Param
#print axioms JsProof.Test262.PromiseExecutor.Arguments
#print axioms JsProof.Test262.PromiseExecutor.Instruction
#print axioms JsProof.Test262.PromiseExecutor.Body
#print axioms JsProof.Test262.PromiseExecutor.Lookup
#print axioms JsProof.Test262.PromiseExecutor.Method
#print axioms JsProof.Test262.PromiseExecutor.Actual
#print axioms JsProof.Test262.PromiseExecutor.Trial
#print axioms JsProof.Test262.PromiseExecutor.File
#print axioms JsProof.Test262.PromiseExecutor.Failure
#print axioms JsProof.Test262.PromiseExecutor.Failure.during
#print axioms JsProof.Test262.PromiseExecutor.Cells
#print axioms JsProof.Test262.PromiseExecutor.Snapshot
#print axioms JsProof.Test262.PromiseExecutor.Completion
#print axioms JsProof.Test262.PromiseExecutor.Tokens
#print axioms JsProof.Test262.PromiseExecutor.Reader
#print axioms JsProof.Test262.PromiseExecutor.lexAll
#print axioms JsProof.Test262.PromiseExecutor.param
#print axioms JsProof.Test262.PromiseExecutor.arguments
#print axioms JsProof.Test262.PromiseExecutor.body
#print axioms JsProof.Test262.PromiseExecutor.constructorBody
#print axioms JsProof.Test262.PromiseExecutor.thrown
#print axioms JsProof.Test262.PromiseExecutor.descriptor
#print axioms JsProof.Test262.PromiseExecutor.group
#print axioms JsProof.Test262.PromiseExecutor.readMethod
#print axioms JsProof.Test262.PromiseExecutor.startCatch
#print axioms JsProof.Test262.PromiseExecutor.endCatch
#print axioms JsProof.Test262.PromiseExecutor.checkpoint
#print axioms JsProof.Test262.PromiseExecutor.reset
#print axioms JsProof.Test262.PromiseExecutor.dependentInit
#print axioms JsProof.Test262.PromiseExecutor.named
#print axioms JsProof.Test262.PromiseExecutor.inlineTrial
#print axioms JsProof.Test262.PromiseExecutor.dependentTrial
#print axioms JsProof.Test262.PromiseExecutor.trial
#print axioms JsProof.Test262.PromiseExecutor.trials
#print axioms JsProof.Test262.PromiseExecutor.zero
#print axioms JsProof.Test262.PromiseExecutor.readFile
#print axioms JsProof.Test262.PromiseExecutor.parse
#print axioms JsProof.Test262.PromiseExecutor.parse_iff
#print axioms JsProof.Test262.PromiseExecutor.Param.missing
#print axioms JsProof.Test262.PromiseExecutor.Param.callable
#print axioms JsProof.Test262.PromiseExecutor.Arguments.cells
#print axioms JsProof.Test262.PromiseExecutor.Cells.vacant
#print axioms JsProof.Test262.PromiseExecutor.Cells.callable
#print axioms JsProof.Test262.PromiseExecutor.Cells.guardWrite
#print axioms JsProof.Test262.PromiseExecutor.Cells.validate
#print axioms JsProof.Test262.PromiseExecutor.Cells.writable
#print axioms JsProof.Test262.PromiseExecutor.Cells.well_formed
#print axioms JsProof.Test262.PromiseExecutor.Cells.blank
#print axioms JsProof.Test262.PromiseExecutor.Cells.supplied
#print axioms JsProof.Test262.PromiseExecutor.Cells.early
#print axioms JsProof.Test262.PromiseExecutor.Cells.late
#print axioms JsProof.Test262.PromiseExecutor.Snapshot.append
#print axioms JsProof.Test262.PromiseExecutor.Snapshot.log
#print axioms JsProof.Test262.PromiseExecutor.Snapshot.store
#print axioms JsProof.Test262.PromiseExecutor.Snapshot.finish
#print axioms JsProof.Test262.PromiseExecutor.Snapshot.interrupt
#print axioms JsProof.Test262.PromiseExecutor.runBody
#print axioms JsProof.Test262.PromiseExecutor.Evaluate
#print axioms JsProof.Test262.PromiseExecutor.runBody_evaluates
#print axioms JsProof.Test262.PromiseExecutor.Evaluate.exec
#print axioms JsProof.Test262.PromiseExecutor.runBody_iff
#print axioms JsProof.Test262.PromiseExecutor.inputs
#print axioms JsProof.Test262.PromiseExecutor.marks
#print axioms JsProof.Test262.PromiseExecutor.Ready
#print axioms JsProof.Test262.PromiseExecutor.accepts_from
#print axioms JsProof.Test262.PromiseExecutor.accepts
#print axioms JsProof.Test262.PromiseExecutor.commit
#print axioms JsProof.Test262.PromiseExecutor.Writable
#print axioms JsProof.Test262.PromiseExecutor.committed_marks
#print axioms JsProof.Test262.PromiseExecutor.Boundary
#print axioms JsProof.Test262.PromiseExecutor.Evaluate.boundary
#print axioms JsProof.Test262.PromiseExecutor.through_prefix
#print axioms JsProof.Test262.PromiseExecutor.boundary_iff
#print axioms JsProof.Test262.PromiseExecutor.full_effect
#print axioms JsProof.Test262.PromiseExecutor.early_effect
#print axioms JsProof.Test262.PromiseExecutor.Payload
#print axioms JsProof.Test262.PromiseExecutor.Event
#print axioms JsProof.Test262.PromiseExecutor.emptyActions
#print axioms JsProof.Test262.PromiseExecutor.follow
#print axioms JsProof.Test262.PromiseExecutor.route
#print axioms JsProof.Test262.PromiseExecutor.no_lookup
#print axioms JsProof.Test262.PromiseExecutor.valid_callbacks
#print axioms JsProof.Test262.PromiseExecutor.guarded_getter
#print axioms JsProof.Test262.PromiseExecutor.guarded_method
#print axioms JsProof.Test262.PromiseExecutor.follow_nonempty
#print axioms JsProof.Test262.PromiseExecutor.no_effects_iff
#print axioms JsProof.Test262.PromiseExecutor.Method.subscribes
#print axioms JsProof.Test262.PromiseExecutor.only_dependency
#print axioms JsProof.Test262.PromiseExecutor.Row
#print axioms JsProof.Test262.PromiseExecutor.Row.registered
#print axioms JsProof.Test262.PromiseExecutor.Row.registered_iff
#print axioms JsProof.Test262.PromiseExecutor.registrations
#print axioms JsProof.Test262.PromiseExecutor.Session
#print axioms JsProof.Test262.PromiseExecutor.start
#print axioms JsProof.Test262.PromiseExecutor.Session.push
#print axioms JsProof.Test262.PromiseExecutor.Invariant
#print axioms JsProof.Test262.PromiseExecutor.initial
#print axioms JsProof.Test262.PromiseExecutor.Session.pushed
#print axioms JsProof.Test262.PromiseExecutor.Invariant.step
#print axioms JsProof.Test262.PromiseExecutor.Invariant.deliver
#print axioms JsProof.Test262.PromiseExecutor.Trial.checkpoint
#print axioms JsProof.Test262.PromiseExecutor.Trial.tests
#print axioms JsProof.Test262.PromiseExecutor.Trial.accepted
#print axioms JsProof.Test262.PromiseExecutor.Observed
#print axioms JsProof.Test262.PromiseExecutor.Trial.observed
#print axioms JsProof.Test262.PromiseExecutor.Trial.row
#print axioms JsProof.Test262.PromiseExecutor.step
#print axioms JsProof.Test262.PromiseExecutor.Checked
#print axioms JsProof.Test262.PromiseExecutor.step_iff
#print axioms JsProof.Test262.PromiseExecutor.execute
#print axioms JsProof.Test262.PromiseExecutor.Execution
#print axioms JsProof.Test262.PromiseExecutor.execute_iff
#print axioms JsProof.Test262.PromiseExecutor.File.run
#print axioms JsProof.Test262.PromiseExecutor.File.Success
#print axioms JsProof.Test262.PromiseExecutor.File.check
#print axioms JsProof.Test262.PromiseExecutor.File.check_iff
#print axioms JsProof.Test262.PromiseExecutor.Trial.receives
#print axioms JsProof.Test262.PromiseExecutor.Trial.add
#print axioms JsProof.Test262.PromiseExecutor.schedule
#print axioms JsProof.Test262.PromiseExecutor.recorded
#print axioms JsProof.Test262.PromiseExecutor.Checked.frame
#print axioms JsProof.Test262.PromiseExecutor.Checked.invariant
#print axioms JsProof.Test262.PromiseExecutor.Checked.flags
#print axioms JsProof.Test262.PromiseExecutor.Checked.failure
#print axioms JsProof.Test262.PromiseExecutor.Checked.returned
#print axioms JsProof.Test262.PromiseExecutor.Execution.complete
#print axioms JsProof.Test262.PromiseExecutor.Execution.every
#print axioms JsProof.Test262.PromiseExecutor.Execution.unique
#print axioms JsProof.Test262.PromiseExecutor.File.Post
#print axioms JsProof.Test262.PromiseExecutor.File.Success.post
#print axioms JsProof.Test262.PromiseExecutor.File.Post.subsequent
#print axioms JsProof.Test262.PromiseExecutor.Pass
#print axioms JsProof.Test262.PromiseExecutor.pass
#print axioms JsProof.Test262.PromiseExecutor.Pass.checked
#print axioms JsProof.Test262.PromiseExecutor.Pass.completed
#print axioms JsProof.Test262.PromiseExecutor.Tests.blankPair
#print axioms JsProof.Test262.PromiseExecutor.Tests.blankMany
#print axioms JsProof.Test262.PromiseExecutor.Tests.singleResolve
#print axioms JsProof.Test262.PromiseExecutor.Tests.singleMissing
#print axioms JsProof.Test262.PromiseExecutor.Tests.occupiedResolve
#print axioms JsProof.Test262.PromiseExecutor.Tests.occupiedReject
#print axioms JsProof.Test262.PromiseExecutor.Tests.nonCallableSet
#print axioms JsProof.Test262.PromiseExecutor.Tests.cannotClear
#print axioms JsProof.Test262.PromiseExecutor.Tests.firstFailure
#print axioms JsProof.Test262.PromiseExecutor.Tests.lateMissing
#print axioms JsProof.Test262.PromiseExecutor.Tests.lateBadSecond
#print axioms JsProof.Test262.PromiseExecutor.Tests.noCall
#print axioms JsProof.Test262.PromiseExecutor.Tests.legacyInvalid
#print axioms JsProof.Test262.PromiseExecutor.Tests.missingResolve
#print axioms JsProof.Test262.PromiseExecutor.Tests.getterUntouched
#print axioms JsProof.Test262.PromiseExecutor.Tests.getterConverted
#print axioms JsProof.Test262.PromiseExecutor.Tests.throwOnCallUnused
#print axioms JsProof.Test262.PromiseExecutor.Tests.readOnRace
#print axioms JsProof.Test262.PromiseExecutor.Tests.claimAny
#print axioms JsProof.Test262.PromiseExecutor.Tests.emptyAllSettled
#print axioms JsProof.Test262.PromiseExecutor.Tests.spacedReset
#print axioms JsProof.Test262.PromiseExecutor.Tests.pendingThen
#print axioms JsProof.Test262.PromiseExecutor.Tests.failedThen
#print axioms JsProof.Test262.PromiseExecutor.Tests.pendingInterleaved
#print axioms JsProof.Test262.PromiseExecutor.Tests.expectedTypeError
#print axioms JsProof.Test262.PromiseExecutor.Tests.expectedShort
#print axioms JsProof.Test262.PromiseExecutor.Tests.expectedLong
#print axioms JsProof.Test262.PromiseExecutor.Tests.wrongLate
#print axioms JsProof.Test262.PromiseExecutor.Tests.forgotAssertion
#print axioms JsProof.Test262.PromiseExecutor.Tests.missingCall
#print axioms JsProof.Test262.PromiseExecutor.Tests.getterIsRejection
#print axioms JsProof.Test262.PromiseExecutor.Tests.failedThenExpected
#print axioms JsProof.Test262.PromiseExecutor.Tests.splitAssignment
#print axioms JsProof.Test262.PromiseExecutor.Tests.constructorShadow
#print axioms JsProof.Test262.PromiseExecutor.Tests.functionEffect
#print axioms JsProof.Test262.PromiseExecutor.Tests.extraArg
#print axioms JsProof.Test262.PromiseExecutor.Tests.differentError
#print axioms JsProof.Test262.PromiseExecutor.Tests.unacceptedValue
#print axioms JsProof.Test262.PromiseExecutor.Tests.lostContext
#print axioms JsProof.Test262.PromiseExecutor.Tests.lineAfterReturn
#print axioms JsProof.Test262.PromiseExecutor.Tests.returnOther
#print axioms JsProof.Test262.PromiseExecutor.Tests.lineAfterThrow
#print axioms JsProof.Test262.PromiseExecutor.Tests.poisonAlias
#print axioms JsProof.Test262.PromiseExecutor.Tests.nameMismatch
#print axioms JsProof.Test262.PromiseExecutor.Tests.duplicateGlobal
#print axioms JsProof.Test262.PromiseExecutor.Tests.invalidReceiverName
#print axioms JsProof.Test262.PromiseExecutor.Tests.noReset
#print axioms JsProof.Test262.PromiseExecutor.Tests.extraCode
#print axioms JsProof.Test262.PromiseExecutor.Tests.unsupportedArray
#print axioms JsProof.Test262.PromiseExecutor.Tests.wrongSource
#print axioms JsProof.Test262.PromiseExecutor.Tests.emptyFunction
#print axioms JsProof.Test262.PromiseExecutor.Tests.typeBinding
#print axioms JsProof.Test262.PromiseExecutor.Tests.asyncHost
