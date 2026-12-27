import Test262Reflexivity
import Test262PromiseStatic
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseStatic.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some (done,s) := f.run | return "blocked"
  if f.check && done && s.complete then return "passed"
  if f.diagnostic && done && !f.check then return "notice"
  if !done && !s.world.host.checks then return "failed"
  return "incomplete"

private def src_primitives := "assert.throws(TypeError,function(){ Promise.all.call(null,[]); });assert.throws(TypeError,function(){ Promise.any.call(Symbol(),[]); });assert.throws(TypeError,function(){ Promise.reject.call(true); });assert.throws(TypeError,function(){ Promise.race.call(undefined); });assert.throws(TypeError,function(){ Promise.resolve.call(eval); });"
theorem primitives : verdict src_primitives = "passed" := by kernel_rfl

private def src_earlyConstructor := "function CustomPromise(){throw new Test262Error();}assert.throws(Test262Error,function(){ Promise.resolve.call(CustomPromise); });"
theorem earlyConstructor : verdict src_earlyConstructor = "passed" := by kernel_rfl

private def src_primitiveClass := "assert.throws(Test262Error,function(){ Promise.withResolvers.call(false); });"
theorem primitiveClass : verdict src_primitiveClass = "failed" := by kernel_rfl

private def src_unexpectedEvalClass := "assert.throws(Test262Error,function(){ Promise.any.call(eval); });"
theorem unexpectedEvalClass : verdict src_unexpectedEvalClass = "failed" := by kernel_rfl

private def src_unexpectedUserError := "function CustomPromise(){throw new Test262Error();}assert.throws(TypeError,function(){ Promise.resolve.call(CustomPromise); });"
theorem unexpectedUserError : verdict src_unexpectedUserError = "failed" := by kernel_rfl

private def src_stopAtSecond := "assert.throws(TypeError,function(){ Promise.resolve.call(0); });assert.throws(Test262Error,function(){ Promise.resolve.call(eval); });assert.throws(TypeError,function(){ Promise.withResolvers.call(0); });"
theorem stopAtSecond : verdict src_stopAtSecond = "failed" := by kernel_rfl

private def src_typedThenProbe := "assert.sameValue(typeof Promise.any,'function');assert.throws(TypeError,function(){ Promise.any.call(eval); });"
theorem typedThenProbe : verdict src_typedThenProbe = "passed" := by kernel_rfl

private def src_typeMismatch := "assert.sameValue(typeof Promise.any,'object');assert.throws(TypeError,function(){ Promise.any.call(eval); });"
theorem typeMismatch : verdict src_typeMismatch = "failed" := by kernel_rfl

private def src_inherited := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem inherited : verdict src_inherited = "passed" := by kernel_rfl

private def src_constructorMismatch := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem constructorMismatch : verdict src_constructorMismatch = "failed" := by kernel_rfl

private def src_counterMismatch := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,2);assert.sameValue(typeof executor,'function');"
theorem counterMismatch : verdict src_counterMismatch = "failed" := by kernel_rfl

private def src_captureMismatch := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'object');"
theorem captureMismatch : verdict src_captureMismatch = "failed" := by kernel_rfl

private def src_record := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,1);"
theorem record : verdict src_record = "passed" := by kernel_rfl

private def src_resolveType := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'object');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,1);"
theorem resolveType : verdict src_resolveType = "failed" := by kernel_rfl

private def src_resolveName := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'resolve');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,1);"
theorem resolveName : verdict src_resolveName = "failed" := by kernel_rfl

private def src_rejectName := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'reject');assert.sameValue(instance.reject.length,1);"
theorem rejectName : verdict src_rejectName = "failed" := by kernel_rfl

private def src_rejectLength := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,2);"
theorem rejectLength : verdict src_rejectLength = "failed" := by kernel_rfl

private def src_rejectLengthZero := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,0);"
theorem rejectLengthZero : verdict src_rejectLengthZero = "failed" := by kernel_rfl

private def src_forwarding := "class SubPromise extends Promise{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,SubPromise);assert.sameValue(instance.promise instanceof Promise,true);"
theorem forwarding : verdict src_forwarding = "passed" := by kernel_rfl

private def src_wrongMember := "class SubPromise extends Promise{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,Promise);assert.sameValue(instance.promise instanceof Promise,true);"
theorem wrongMember : verdict src_wrongMember = "failed" := by kernel_rfl

private def src_wrongInherited := "class SubPromise extends Promise{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,SubPromise);assert.sameValue(instance.promise instanceof Promise,false);"
theorem wrongInherited : verdict src_wrongInherited = "failed" := by kernel_rfl

private def src_nativeBrand := "var p=Promise.all([]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);"
theorem nativeBrand : verdict src_nativeBrand = "passed" := by kernel_rfl

private def src_nativePending := "var p=Promise.race([]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);"
theorem nativePending : verdict src_nativePending = "passed" := by kernel_rfl

private def src_identity := "var p1=Promise.resolve(42),p2=Promise.resolve(p1);assert.sameValue(p1,p2);"
theorem identity : verdict src_identity = "passed" := by kernel_rfl

private def src_unhandledEmpty := "var p=Promise.any([]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);"
theorem unhandledEmpty : verdict src_unhandledEmpty = "notice" := by kernel_rfl

private def src_unhandledSubclass := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.reject.call(SubPromise);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem unhandledSubclass : verdict src_unhandledSubclass = "notice" := by kernel_rfl

private def src_noAssert := "var p=Promise.all([]);"
theorem noAssert : verdict src_noAssert = "unsupported" := by kernel_rfl

private def src_brokenTypeof := "assert.sameValue(Promise.any,'function');"
theorem brokenTypeof : verdict src_brokenTypeof = "unsupported" := by kernel_rfl

private def src_noSemicolon := "assert.sameValue(typeof Promise.any,'function')"
theorem noSemicolon : verdict src_noSemicolon = "unsupported" := by kernel_rfl

private def src_differentGroup := "assert.sameValue(typeof Promise.allKeyed,'function');"
theorem differentGroup : verdict src_differentGroup = "unsupported" := by kernel_rfl

private def src_otherConstructor := "function CustomPromise(){throw new Error();}assert.throws(Test262Error,function(){ Promise.resolve.call(CustomPromise); });"
theorem otherConstructor : verdict src_otherConstructor = "unsupported" := by kernel_rfl

private def src_lineAfterThrow := "function CustomPromise(){throw/*\n*/new Test262Error();}assert.throws(Test262Error,function(){ Promise.resolve.call(CustomPromise); });"
theorem lineAfterThrow : verdict src_lineAfterThrow = "unsupported" := by kernel_rfl

private def src_noDeclaration := "assert.throws(TypeError,function(){ Promise.all.call(CustomPromise); });"
theorem noDeclaration : verdict src_noDeclaration = "unsupported" := by kernel_rfl

private def src_otherValue := "assert.throws(TypeError,function(){ Promise.all.call({},[]); });"
theorem otherValue : verdict src_otherValue = "unsupported" := by kernel_rfl

private def src_arbitraryReceiver := "assert.throws(TypeError,function(){ Promise.resolve.call(Proxy); });"
theorem arbitraryReceiver : verdict src_arbitraryReceiver = "unsupported" := by kernel_rfl

private def src_sideEffectBefore := "assert.throws(TypeError,function(){ Promise.resolve.call(Symbol(++n)); });"
theorem sideEffectBefore : verdict src_sideEffectBefore = "unsupported" := by kernel_rfl

private def src_arrayItem := "var p=Promise.all([0]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);"
theorem arrayItem : verdict src_arrayItem = "unsupported" := by kernel_rfl

private def src_splitAdd := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+ =1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem splitAdd : verdict src_splitAdd = "unsupported" := by kernel_rfl

private def src_noSuper := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem noSuper : verdict src_noSuper = "unsupported" := by kernel_rfl

private def src_changedForwarding := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(()=>{});executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise,[]);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem changedForwarding : verdict src_changedForwarding = "unsupported" := by kernel_rfl

private def src_notForwarded := "class SubPromise extends Object{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,SubPromise);assert.sameValue(instance.promise instanceof Promise,true);"
theorem notForwarded : verdict src_notForwarded = "unsupported" := by kernel_rfl

private def src_unboundName := "class Other extends Promise{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,SubPromise);assert.sameValue(instance.promise instanceof Promise,true);"
theorem unboundName : verdict src_unboundName = "unsupported" := by kernel_rfl

private def src_noArgument := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.all.call(SubPromise);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem noArgument : verdict src_noArgument = "unsupported" := by kernel_rfl

private def src_wrongHolder := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem wrongHolder : verdict src_wrongHolder = "unsupported" := by kernel_rfl

private def src_alteredSecond := "var p1=Promise.resolve(42),p2=Promise.resolve(42);assert.sameValue(p1,p2);"
theorem alteredSecond : verdict src_alteredSecond = "unsupported" := by kernel_rfl

private def src_identityConstructor := "var p1=Promise.resolve(42),p2=Promise.reject(p1);assert.sameValue(p1,p2);"
theorem identityConstructor : verdict src_identityConstructor = "unsupported" := by kernel_rfl

private def src_wrongOperator := "var p=Promise.all([]);assert(p in Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);"
theorem wrongOperator : verdict src_wrongOperator = "unsupported" := by kernel_rfl

private def src_resolverAlias := "var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.resolve.length,1);"
theorem resolverAlias : verdict src_resolverAlias = "unsupported" := by kernel_rfl

private def src_effectOnReturn := "class SubPromise extends Promise{}var instance=Promise.withResolvers.call(SubPromise);assert.sameValue(instance.promise.constructor,SubPromise);assert.sameValue(instance.promise instanceof Promise,true);instance.resolve(1);"
theorem effectOnReturn : verdict src_effectOnReturn = "unsupported" := by kernel_rfl

private def src_shadow := "var Promise=null;var instance=Promise.withResolvers();assert.sameValue(typeof instance.resolve,'function');assert.sameValue(instance.resolve.name,'');assert.sameValue(instance.resolve.length,1);assert.sameValue(typeof instance.reject,'function');assert.sameValue(instance.reject.name,'');assert.sameValue(instance.reject.length,1);"
theorem shadow : verdict src_shadow = "unsupported" := by kernel_rfl

private def src_completion := "assert.sameValue(typeof Promise.any,'function');$DONE();"
theorem completion : verdict src_completion = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseStatic.Tests

#print axioms JsProof.Test262.PromiseStatic.Method
#print axioms JsProof.Test262.PromiseStatic.Header
#print axioms JsProof.Test262.PromiseStatic.Trial
#print axioms JsProof.Test262.PromiseStatic.Signature
#print axioms JsProof.Test262.PromiseStatic.Owner
#print axioms JsProof.Test262.PromiseStatic.Owner.family
#print axioms JsProof.Test262.PromiseStatic.Check
#print axioms JsProof.Test262.PromiseStatic.File
#print axioms JsProof.Test262.PromiseStatic.Request
#print axioms JsProof.Test262.PromiseStatic.Check.request
#print axioms JsProof.Test262.PromiseStatic.Tokens
#print axioms JsProof.Test262.PromiseStatic.Reader
#print axioms JsProof.Test262.PromiseStatic.lexAll
#print axioms JsProof.Test262.PromiseStatic.method
#print axioms JsProof.Test262.PromiseStatic.annotation
#print axioms JsProof.Test262.PromiseStatic.readTrial
#print axioms JsProof.Test262.PromiseStatic.readTrials
#print axioms JsProof.Test262.PromiseStatic.readCustom
#print axioms JsProof.Test262.PromiseStatic.readInspect
#print axioms JsProof.Test262.PromiseStatic.readCounted
#print axioms JsProof.Test262.PromiseStatic.signature
#print axioms JsProof.Test262.PromiseStatic.readRecord
#print axioms JsProof.Test262.PromiseStatic.readNative
#print axioms JsProof.Test262.PromiseStatic.readIdentity
#print axioms JsProof.Test262.PromiseStatic.readPositive
#print axioms JsProof.Test262.PromiseStatic.readFile
#print axioms JsProof.Test262.PromiseStatic.parse
#print axioms JsProof.Test262.PromiseStatic.parse_iff
#print axioms JsProof.Test262.PromiseStatic.functionTag
#print axioms JsProof.Test262.PromiseStatic.Method.typeOf
#print axioms JsProof.Test262.PromiseStatic.Method.callable
#print axioms JsProof.Test262.PromiseStatic.prior
#print axioms JsProof.Test262.PromiseStatic.prior_iff
#print axioms JsProof.Test262.PromiseStatic.Trial.before
#print axioms JsProof.Test262.PromiseStatic.Trial.run
#print axioms JsProof.Test262.PromiseStatic.Trial.arguments
#print axioms JsProof.Test262.PromiseStatic.trials
#print axioms JsProof.Test262.PromiseStatic.Observed
#print axioms JsProof.Test262.PromiseStatic.trials_iff
#print axioms JsProof.Test262.PromiseStatic.Observed.untouched
#print axioms JsProof.Test262.PromiseStatic.Observed.expected
#print axioms JsProof.Test262.PromiseStatic.attempt
#print axioms JsProof.Test262.PromiseStatic.Attempted
#print axioms JsProof.Test262.PromiseStatic.attempt_iff
#print axioms JsProof.Test262.PromiseStatic.Method.before
#print axioms JsProof.Test262.PromiseStatic.Owner.allocate
#print axioms JsProof.Test262.PromiseStatic.Owner.native
#print axioms JsProof.Test262.PromiseStatic.Owner.events
#print axioms JsProof.Test262.PromiseStatic.Owner.trace
#print axioms JsProof.Test262.PromiseStatic.Resolver
#print axioms JsProof.Test262.PromiseStatic.Resolver.call
#print axioms JsProof.Test262.PromiseStatic.Resolver.metadata
#print axioms JsProof.Test262.PromiseStatic.Record
#print axioms JsProof.Test262.PromiseStatic.fields
#print axioms JsProof.Test262.PromiseStatic.distinct
#print axioms JsProof.Test262.PromiseStatic.exclusive
#print axioms JsProof.Test262.PromiseStatic.Reply
#print axioms JsProof.Test262.PromiseStatic.reserve
#print axioms JsProof.Test262.PromiseStatic.Method.execute
#print axioms JsProof.Test262.PromiseStatic.Method.record
#print axioms JsProof.Test262.PromiseStatic.Request.reply
#print axioms JsProof.Test262.PromiseStatic.invoke
#print axioms JsProof.Test262.PromiseStatic.Invoked
#print axioms JsProof.Test262.PromiseStatic.invoke_iff
#print axioms JsProof.Test262.PromiseStatic.collect
#print axioms JsProof.Test262.PromiseStatic.direct
#print axioms JsProof.Test262.PromiseStatic.reusable
#print axioms JsProof.Test262.PromiseStatic.Tasks
#print axioms JsProof.Test262.PromiseStatic.Method.answer
#print axioms JsProof.Test262.PromiseStatic.update
#print axioms JsProof.Test262.PromiseStatic.status
#print axioms JsProof.Test262.PromiseStatic.rejected
#print axioms JsProof.Test262.PromiseStatic.Changed
#print axioms JsProof.Test262.PromiseStatic.update_correct
#print axioms JsProof.Test262.PromiseStatic.Closed
#print axioms JsProof.Test262.PromiseStatic.finish_primitive
#print axioms JsProof.Test262.PromiseStatic.finish_array
#print axioms JsProof.Test262.PromiseStatic.finish_reject
#print axioms JsProof.Test262.PromiseStatic.Method.total
#print axioms JsProof.Test262.PromiseStatic.Method.effects
#print axioms JsProof.Test262.PromiseStatic.Method.prior
#print axioms JsProof.Test262.PromiseStatic.Request.answer
#print axioms JsProof.Test262.PromiseStatic.Invoked.changed
#print axioms JsProof.Test262.PromiseStatic.Invoked.creation
#print axioms JsProof.Test262.PromiseStatic.Signature.compare
#print axioms JsProof.Test262.PromiseStatic.Signature.correct
#print axioms JsProof.Test262.PromiseStatic.arity_exact
#print axioms JsProof.Test262.PromiseStatic.Resolver.checked
#print axioms JsProof.Test262.PromiseStatic.nativeChecks
#print axioms JsProof.Test262.PromiseStatic.native_iff
#print axioms JsProof.Test262.PromiseStatic.Check.valid
#print axioms JsProof.Test262.PromiseStatic.samePromise
#print axioms JsProof.Test262.PromiseStatic.samePromise_checked
#print axioms JsProof.Test262.PromiseStatic.Check.tests
#print axioms JsProof.Test262.PromiseStatic.Properties
#print axioms JsProof.Test262.PromiseStatic.Check.properties
#print axioms JsProof.Test262.PromiseStatic.File.run
#print axioms JsProof.Test262.PromiseStatic.File.Execution
#print axioms JsProof.Test262.PromiseStatic.File.run_iff
#print axioms JsProof.Test262.PromiseStatic.File.Success
#print axioms JsProof.Test262.PromiseStatic.File.check
#print axioms JsProof.Test262.PromiseStatic.File.check_iff
#print axioms JsProof.Test262.PromiseStatic.File.Execution.unique
#print axioms JsProof.Test262.PromiseStatic.noticed
#print axioms JsProof.Test262.PromiseStatic.Notification
#print axioms JsProof.Test262.PromiseStatic.notification_iff
#print axioms JsProof.Test262.PromiseStatic.File.diagnostic
#print axioms JsProof.Test262.PromiseStatic.File.diagnostic_iff
#print axioms JsProof.Test262.PromiseStatic.File.separate
#print axioms JsProof.Test262.PromiseStatic.preserved
#print axioms JsProof.Test262.PromiseStatic.Owner.count
#print axioms JsProof.Test262.PromiseStatic.Owner.saved
#print axioms JsProof.Test262.PromiseStatic.Owner.bounded
#print axioms JsProof.Test262.PromiseStatic.Invoked.saved
#print axioms JsProof.Test262.PromiseStatic.Observations
#print axioms JsProof.Test262.PromiseStatic.after_success
#print axioms JsProof.Test262.PromiseStatic.Facts
#print axioms JsProof.Test262.PromiseStatic.File.Execution.facts
#print axioms JsProof.Test262.PromiseStatic.File.Post
#print axioms JsProof.Test262.PromiseStatic.File.Success.post
#print axioms JsProof.Test262.PromiseStatic.Method.warns
#print axioms JsProof.Test262.PromiseStatic.Request.warning
#print axioms JsProof.Test262.PromiseStatic.File.warns
#print axioms JsProof.Test262.PromiseStatic.File.Execution.unhandled
#print axioms JsProof.Test262.PromiseStatic.File.diagnostic_reason
#print axioms JsProof.Test262.PromiseStatic.Pass
#print axioms JsProof.Test262.PromiseStatic.pass
#print axioms JsProof.Test262.PromiseStatic.Pass.checked
#print axioms JsProof.Test262.PromiseStatic.Pass.completed
#print axioms JsProof.Test262.PromiseStatic.Diagnostic
#print axioms JsProof.Test262.PromiseStatic.diagnose
#print axioms JsProof.Test262.PromiseStatic.Diagnostic.evidence
#print axioms JsProof.Test262.PromiseStatic.Tests.primitives
#print axioms JsProof.Test262.PromiseStatic.Tests.earlyConstructor
#print axioms JsProof.Test262.PromiseStatic.Tests.primitiveClass
#print axioms JsProof.Test262.PromiseStatic.Tests.unexpectedEvalClass
#print axioms JsProof.Test262.PromiseStatic.Tests.unexpectedUserError
#print axioms JsProof.Test262.PromiseStatic.Tests.stopAtSecond
#print axioms JsProof.Test262.PromiseStatic.Tests.typedThenProbe
#print axioms JsProof.Test262.PromiseStatic.Tests.typeMismatch
#print axioms JsProof.Test262.PromiseStatic.Tests.inherited
#print axioms JsProof.Test262.PromiseStatic.Tests.constructorMismatch
#print axioms JsProof.Test262.PromiseStatic.Tests.counterMismatch
#print axioms JsProof.Test262.PromiseStatic.Tests.captureMismatch
#print axioms JsProof.Test262.PromiseStatic.Tests.record
#print axioms JsProof.Test262.PromiseStatic.Tests.resolveType
#print axioms JsProof.Test262.PromiseStatic.Tests.resolveName
#print axioms JsProof.Test262.PromiseStatic.Tests.rejectName
#print axioms JsProof.Test262.PromiseStatic.Tests.rejectLength
#print axioms JsProof.Test262.PromiseStatic.Tests.rejectLengthZero
#print axioms JsProof.Test262.PromiseStatic.Tests.forwarding
#print axioms JsProof.Test262.PromiseStatic.Tests.wrongMember
#print axioms JsProof.Test262.PromiseStatic.Tests.wrongInherited
#print axioms JsProof.Test262.PromiseStatic.Tests.nativeBrand
#print axioms JsProof.Test262.PromiseStatic.Tests.nativePending
#print axioms JsProof.Test262.PromiseStatic.Tests.identity
#print axioms JsProof.Test262.PromiseStatic.Tests.unhandledEmpty
#print axioms JsProof.Test262.PromiseStatic.Tests.unhandledSubclass
#print axioms JsProof.Test262.PromiseStatic.Tests.noAssert
#print axioms JsProof.Test262.PromiseStatic.Tests.brokenTypeof
#print axioms JsProof.Test262.PromiseStatic.Tests.noSemicolon
#print axioms JsProof.Test262.PromiseStatic.Tests.differentGroup
#print axioms JsProof.Test262.PromiseStatic.Tests.otherConstructor
#print axioms JsProof.Test262.PromiseStatic.Tests.lineAfterThrow
#print axioms JsProof.Test262.PromiseStatic.Tests.noDeclaration
#print axioms JsProof.Test262.PromiseStatic.Tests.otherValue
#print axioms JsProof.Test262.PromiseStatic.Tests.arbitraryReceiver
#print axioms JsProof.Test262.PromiseStatic.Tests.sideEffectBefore
#print axioms JsProof.Test262.PromiseStatic.Tests.arrayItem
#print axioms JsProof.Test262.PromiseStatic.Tests.splitAdd
#print axioms JsProof.Test262.PromiseStatic.Tests.noSuper
#print axioms JsProof.Test262.PromiseStatic.Tests.changedForwarding
#print axioms JsProof.Test262.PromiseStatic.Tests.notForwarded
#print axioms JsProof.Test262.PromiseStatic.Tests.unboundName
#print axioms JsProof.Test262.PromiseStatic.Tests.noArgument
#print axioms JsProof.Test262.PromiseStatic.Tests.wrongHolder
#print axioms JsProof.Test262.PromiseStatic.Tests.alteredSecond
#print axioms JsProof.Test262.PromiseStatic.Tests.identityConstructor
#print axioms JsProof.Test262.PromiseStatic.Tests.wrongOperator
#print axioms JsProof.Test262.PromiseStatic.Tests.resolverAlias
#print axioms JsProof.Test262.PromiseStatic.Tests.effectOnReturn
#print axioms JsProof.Test262.PromiseStatic.Tests.shadow
#print axioms JsProof.Test262.PromiseStatic.Tests.completion
