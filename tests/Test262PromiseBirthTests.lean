import Test262Reflexivity
import Test262PromiseBirth
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseBirth.Tests

private def verdict (required : Modes) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if check required f then return "passed"
  return "failed"

private def src_sloppy := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,this);"
theorem sloppy : verdict .sloppy src_sloppy = "passed" := by kernel_rfl

private def src_strict := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,undefined);"
theorem strict : verdict .strict src_strict = "passed" := by kernel_rfl

private def src_modeStrict := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,this);"
theorem modeStrict : verdict .strict src_modeStrict = "failed" := by kernel_rfl

private def src_modeSloppy := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,undefined);"
theorem modeSloppy : verdict .sloppy src_modeSloppy = "failed" := by kernel_rfl

private def src_bothNotSloppy := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,this);"
theorem bothNotSloppy : verdict .both src_bothNotSloppy = "failed" := by kernel_rfl

private def src_bothNotStrict := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,undefined);"
theorem bothNotStrict : verdict .both src_bothNotStrict = "failed" := by kernel_rfl

private def src_globalThis := "var _this;new Promise(function(){_this=this;});assert.sameValue(typeof _this,'object');"
theorem globalThis : verdict .sloppy src_globalThis = "passed" := by kernel_rfl

private def src_undefinedType := "var _this;new Promise(function(){_this=this;});assert.sameValue(typeof _this,'undefined');"
theorem undefinedType : verdict .strict src_undefinedType = "passed" := by kernel_rfl

private def src_wrongNull := "var _this;new Promise(function(){_this=this;});assert.sameValue(_this,null);"
theorem wrongNull : verdict .both src_wrongNull = "failed" := by kernel_rfl

private def src_twoArgs := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,2);assert.notSameValue(resolve,reject);"
theorem twoArgs : verdict .both src_twoArgs = "passed" := by kernel_rfl

private def src_oneArg := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,1);"
theorem oneArg : verdict .both src_oneArg = "failed" := by kernel_rfl

private def src_oneArity := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(resolve.length,1);assert.sameValue(reject.length,1);"
theorem oneArity : verdict .both src_oneArity = "passed" := by kernel_rfl

private def src_twoArity := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(resolve.length,2);"
theorem twoArity : verdict .both src_twoArity = "failed" := by kernel_rfl

private def src_callbackTypes := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(typeof resolve,'function');assert.sameValue(typeof reject,'function');"
theorem callbackTypes : verdict .both src_callbackTypes = "passed" := by kernel_rfl

private def src_distinct := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(resolve,reject);"
theorem distinct : verdict .both src_distinct = "failed" := by kernel_rfl

private def src_aliased := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=a;argCount=arguments.length;});assert.sameValue(resolve,reject);"
theorem aliased : verdict .both src_aliased = "passed" := by kernel_rfl

private def src_aliasFail := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=a;argCount=arguments.length;});assert.notSameValue(resolve,reject);"
theorem aliasFail : verdict .both src_aliasFail = "failed" := by kernel_rfl

private def src_aliasSecond := "var resolve,reject,argCount;new Promise(function(a,b){resolve=b;reject=b;argCount=arguments.length;});assert.sameValue(resolve,reject);"
theorem aliasSecond : verdict .both src_aliasSecond = "passed" := by kernel_rfl

private def src_missing := "assert.throws(TypeError,function(){new Promise();});"
theorem missing : verdict .both src_missing = "passed" := by kernel_rfl

private def src_bool := "assert.throws(TypeError,function(){new Promise(false);});"
theorem bool : verdict .both src_bool = "passed" := by kernel_rfl

private def src_number := "assert.throws(TypeError,function(){new Promise(-2);});"
theorem number : verdict .both src_number = "passed" := by kernel_rfl

private def src_object := "assert.throws(TypeError,function(){new Promise({});});"
theorem object : verdict .both src_object = "passed" := by kernel_rfl

private def src_string := "assert.throws(TypeError,function(){new Promise('not a function');});"
theorem string : verdict .both src_string = "passed" := by kernel_rfl

private def src_nullish := "assert.throws(TypeError,function(){new Promise(null);});assert.throws(TypeError,function(){new Promise(undefined);});"
theorem nullish : verdict .both src_nullish = "passed" := by kernel_rfl

private def src_callable := "assert.throws(TypeError,function(){new Promise(function(){});});"
theorem callable : verdict .both src_callable = "failed" := by kernel_rfl

private def src_callableError := "assert.throws(Test262Error,function(){new Promise(null);});"
theorem callableError : verdict .both src_callableError = "failed" := by kernel_rfl

private def src_direct := "assert.throws(TypeError,function(){Promise(function(){});});"
theorem direct : verdict .both src_direct = "passed" := by kernel_rfl

private def src_callNull := "assert.throws(TypeError,function(){Promise.call(null,function(){});});"
theorem callNull : verdict .both src_callNull = "passed" := by kernel_rfl

private def src_callLive := "var p=new Promise(function(){});assert.throws(TypeError,function(){Promise.call(p,function(){});});"
theorem callLive : verdict .both src_callLive = "passed" := by kernel_rfl

private def src_directBad := "assert.throws(TypeError,function(){Promise(null);});"
theorem directBad : verdict .both src_directBad = "passed" := by kernel_rfl

private def src_lookupBlocked := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem lookupBlocked : verdict .both src_lookupBlocked = "passed" := by kernel_rfl

private def src_lookupBlockedString := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,['x'],bound);});"
theorem lookupBlockedString : verdict .both src_lookupBlockedString = "passed" := by kernel_rfl

private def src_lookupBlockedPlain := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[{}],bound);});"
theorem lookupBlockedPlain : verdict .both src_lookupBlockedPlain = "passed" := by kernel_rfl

private def src_lookupThrows := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){Reflect.construct(Promise,[function(){}],bound);});"
theorem lookupThrows : verdict .both src_lookupThrows = "passed" := by kernel_rfl

private def src_lookupRepeated := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){Reflect.construct(Promise,[function(){}],bound);});assert.throws(TypeError,function(){Reflect.construct(Promise,[1],bound);});assert.throws(Test262Error,function(){Reflect.construct(Promise,[function(){}],bound);});"
theorem lookupRepeated : verdict .both src_lookupRepeated = "passed" := by kernel_rfl

private def src_lookupPlusPending := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});var p=new Promise(function(){});assert.throws(Test262Error,function(){Reflect.construct(Promise,[function(){}],bound);});assert.throws(TypeError,function(){Promise.call(p,function(){});});"
theorem lookupPlusPending : verdict .both src_lookupPlusPending = "passed" := by kernel_rfl

private def src_wrongException := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[function(){}],bound);});"
theorem wrongException : verdict .both src_wrongException = "failed" := by kernel_rfl

private def src_wrongOrder := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(Test262Error,function(){Reflect.construct(Promise,[],bound);});"
theorem wrongOrder : verdict .both src_wrongOrder = "failed" := by kernel_rfl

private def src_missingPrior := "assert.throws(TypeError,function(){Promise.call(p,function(){});});"
theorem missingPrior : verdict .both src_missingPrior = "unsupported" := by kernel_rfl

private def src_latePrior := "assert.throws(TypeError,function(){Promise.call(p,function(){});});var p=new Promise(function(){});"
theorem latePrior : verdict .both src_latePrior = "unsupported" := by kernel_rfl

private def src_duplicate := "var p=new Promise(function(){});var p=new Promise(function(){});assert.throws(TypeError,function(){Promise.call(p,function(){});});"
theorem duplicate : verdict .both src_duplicate = "unsupported" := by kernel_rfl

private def src_missingBound := "assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem missingBound : verdict .both src_missingBound = "unsupported" := by kernel_rfl

private def src_throwLF := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw\nnew Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem throwLF : verdict .both src_throwLF = "unsupported" := by kernel_rfl

private def src_throwComment := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw/*\n*/new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem throwComment : verdict .both src_throwComment = "unsupported" := by kernel_rfl

private def src_wrongDescriptor := "var bound=(function(){}).bind();Object.defineProperty(bound,'other',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem wrongDescriptor : verdict .both src_wrongDescriptor = "unsupported" := by kernel_rfl

private def src_absentSite := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],p);});"
theorem absentSite : verdict .both src_absentSite = "unsupported" := by kernel_rfl

private def src_duplicateDescriptor := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:1,get:function(){throw new Test262Error();},});assert.throws(TypeError,function(){Reflect.construct(Promise,[],bound);});"
theorem duplicateDescriptor : verdict .both src_duplicateDescriptor = "unsupported" := by kernel_rfl

private def src_argumentsShadow := "var resolve,reject,argCount;new Promise(function(a,arguments){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,2);"
theorem argumentsShadow : verdict .both src_argumentsShadow = "unsupported" := by kernel_rfl

private def src_aliasedParam := "var resolve,reject,argCount;new Promise(function(a,a){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,2);"
theorem aliasedParam : verdict .both src_aliasedParam = "unsupported" := by kernel_rfl

private def src_wrongScope := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(_this,undefined);"
theorem wrongScope : verdict .both src_wrongScope = "unsupported" := by kernel_rfl

private def src_missingGlobal := "var _this;new Promise(function(){_this=this;});assert.sameValue(reject,undefined);"
theorem missingGlobal : verdict .both src_missingGlobal = "unsupported" := by kernel_rfl

private def src_notClosed := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,2);throw 1;"
theorem notClosed : verdict .both src_notClosed = "unsupported" := by kernel_rfl

private def src_unknownError := "assert.throws(Error,function(){new Promise(1);});"
theorem unknownError : verdict .both src_unknownError = "unsupported" := by kernel_rfl

private def src_noChecks := "var resolve,reject,argCount;new Promise(function(a,b){resolve=a;reject=b;argCount=arguments.length;});"
theorem noChecks : verdict .both src_noChecks = "unsupported" := by kernel_rfl

private def src_missingThrow := "var p=new Promise(function(){});"
theorem missingThrow : verdict .both src_missingThrow = "unsupported" := by kernel_rfl

private def src_noClaim := "var bound=(function(){}).bind();Object.defineProperty(bound,'prototype',{get:function(){throw new Test262Error();},});"
theorem noClaim : verdict .both src_noClaim = "unsupported" := by kernel_rfl

private def src_invocation := "var resolve,reject,argCount;new Promise(function(a,b){a();resolve=a;reject=b;argCount=arguments.length;});assert.sameValue(argCount,2);"
theorem invocation : verdict .both src_invocation = "unsupported" := by kernel_rfl

private def src_shadow := "var Promise=Object;assert.throws(TypeError,function(){Promise(function(){});});"
theorem shadow : verdict .both src_shadow = "unsupported" := by kernel_rfl

private def src_unknownSuffix := "assert.throws(TypeError,function(){new Promise('a');});p.x = 0;"
theorem unknownSuffix : verdict .both src_unknownSuffix = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseBirth.Tests

#print axioms JsProof.Test262.PromiseBirth.V
#print axioms JsProof.Test262.PromiseBirth.World
#print axioms JsProof.Test262.PromiseBirth.Memory
#print axioms JsProof.Test262.PromiseBirth.Modes
#print axioms JsProof.Test262.PromiseBirth.Tokens
#print axioms JsProof.Test262.PromiseBirth.Reader
#print axioms JsProof.Test262.PromiseBirth.lexAll
#print axioms JsProof.Test262.PromiseBirth.Site
#print axioms JsProof.Test262.PromiseBirth.Executor
#print axioms JsProof.Test262.PromiseBirth.Executor.callable
#print axioms JsProof.Test262.PromiseBirth.Error
#print axioms JsProof.Test262.PromiseBirth.Request
#print axioms JsProof.Test262.PromiseBirth.Action
#print axioms JsProof.Test262.PromiseBirth.Term
#print axioms JsProof.Test262.PromiseBirth.Check
#print axioms JsProof.Test262.PromiseBirth.Program
#print axioms JsProof.Test262.PromiseBirth.startWorld
#print axioms JsProof.Test262.PromiseBirth.global
#print axioms JsProof.Test262.PromiseBirth.initial
#print axioms JsProof.Test262.PromiseBirth.thisBinding
#print axioms JsProof.Test262.PromiseBirth.Trap
#print axioms JsProof.Test262.PromiseBirth.State
#print axioms JsProof.Test262.PromiseBirth.boundObject
#print axioms JsProof.Test262.PromiseBirth.getterObject
#print axioms JsProof.Test262.PromiseBirth.prototypeKey
#print axioms JsProof.Test262.PromiseBirth.install
#print axioms JsProof.Test262.PromiseBirth.prepare
#print axioms JsProof.Test262.PromiseBirth.throwTestError
#print axioms JsProof.Test262.PromiseBirth.State.call
#print axioms JsProof.Test262.PromiseBirth.State.resolve
#print axioms JsProof.Test262.PromiseBirth.State.read
#print axioms JsProof.Test262.PromiseBirth.ordinary_receiver
#print axioms JsProof.Test262.PromiseBirth.intrinsic_read
#print axioms JsProof.Test262.PromiseBirth.poisoned
#print axioms JsProof.Test262.PromiseBirth.bound
#print axioms JsProof.Test262.PromiseBirth.explosive
#print axioms JsProof.Test262.PromiseBirth.installed
#print axioms JsProof.Test262.PromiseBirth.Frame
#print axioms JsProof.Test262.PromiseBirth.frame
#print axioms JsProof.Test262.PromiseBirth.Frame.argument
#print axioms JsProof.Test262.PromiseBirth.Capture
#print axioms JsProof.Test262.PromiseBirth.Frame.execute
#print axioms JsProof.Test262.PromiseBirth.Event
#print axioms JsProof.Test262.PromiseBirth.Event.failure
#print axioms JsProof.Test262.PromiseBirth.Event.accessed
#print axioms JsProof.Test262.PromiseBirth.Receipt
#print axioms JsProof.Test262.PromiseBirth.State.heapAfter
#print axioms JsProof.Test262.PromiseBirth.failAccess
#print axioms JsProof.Test262.PromiseBirth.enter
#print axioms JsProof.Test262.PromiseBirth.resume
#print axioms JsProof.Test262.PromiseBirth.launch
#print axioms JsProof.Test262.PromiseBirth.construct
#print axioms JsProof.Test262.PromiseBirth.State.Read
#print axioms JsProof.Test262.PromiseBirth.Construct
#print axioms JsProof.Test262.PromiseBirth.launched
#print axioms JsProof.Test262.PromiseBirth.Construct.complete
#print axioms JsProof.Test262.PromiseBirth.resume_sound
#print axioms JsProof.Test262.PromiseBirth.construct_iff
#print axioms JsProof.Test262.PromiseBirth.Construct.unique
#print axioms JsProof.Test262.PromiseBirth.Construct.access
#print axioms JsProof.Test262.PromiseBirth.Construct.rejected
#print axioms JsProof.Test262.PromiseBirth.Construct.early
#print axioms JsProof.Test262.PromiseBirth.Construct.silent
#print axioms JsProof.Test262.PromiseBirth.Construct.issued
#print axioms JsProof.Test262.PromiseBirth.Construct.normally
#print axioms JsProof.Test262.PromiseBirth.Construct.exception
#print axioms JsProof.Test262.PromiseBirth.parameters
#print axioms JsProof.Test262.PromiseBirth.before_poison
#print axioms JsProof.Test262.PromiseBirth.enters_poison
#print axioms JsProof.Test262.PromiseBirth.Result
#print axioms JsProof.Test262.PromiseBirth.Result.prepend
#print axioms JsProof.Test262.PromiseBirth.pendingCount
#print axioms JsProof.Test262.PromiseBirth.advance
#print axioms JsProof.Test262.PromiseBirth.execute
#print axioms JsProof.Test262.PromiseBirth.Steps
#print axioms JsProof.Test262.PromiseBirth.thenSome
#print axioms JsProof.Test262.PromiseBirth.Steps.complete
#print axioms JsProof.Test262.PromiseBirth.steps_iff
#print axioms JsProof.Test262.PromiseBirth.Steps.unique
#print axioms JsProof.Test262.PromiseBirth.Steps.history
#print axioms JsProof.Test262.PromiseBirth.Steps.ledger
#print axioms JsProof.Test262.PromiseBirth.advance_total
#print axioms JsProof.Test262.PromiseBirth.advance_before
#print axioms JsProof.Test262.PromiseBirth.advance_after
#print axioms JsProof.Test262.PromiseBirth.Result.capture
#print axioms JsProof.Test262.PromiseBirth.Term.read
#print axioms JsProof.Test262.PromiseBirth.Check.holds
#print axioms JsProof.Test262.PromiseBirth.Program.run
#print axioms JsProof.Test262.PromiseBirth.Program.accept
#print axioms JsProof.Test262.PromiseBirth.Program.verify
#print axioms JsProof.Test262.PromiseBirth.check
#print axioms JsProof.Test262.PromiseBirth.Success
#print axioms JsProof.Test262.PromiseBirth.run_iff
#print axioms JsProof.Test262.PromiseBirth.Success.unique
#print axioms JsProof.Test262.PromiseBirth.verify_iff
#print axioms JsProof.Test262.PromiseBirth.check_iff
#print axioms JsProof.Test262.PromiseBirth.all_checks
#print axioms JsProof.Test262.PromiseBirth.Post
#print axioms JsProof.Test262.PromiseBirth.initial_memory
#print axioms JsProof.Test262.PromiseBirth.Success.post
#print axioms JsProof.Test262.PromiseBirth.Read.Scope
#print axioms JsProof.Test262.PromiseBirth.Read.parameter
#print axioms JsProof.Test262.PromiseBirth.Read.captured
#print axioms JsProof.Test262.PromiseBirth.Read.binding
#print axioms JsProof.Test262.PromiseBirth.Read.left
#print axioms JsProof.Test262.PromiseBirth.Read.right
#print axioms JsProof.Test262.PromiseBirth.Read.claim
#print axioms JsProof.Test262.PromiseBirth.Read.claims
#print axioms JsProof.Test262.PromiseBirth.Read.capture
#print axioms JsProof.Test262.PromiseBirth.Read.install
#print axioms JsProof.Test262.PromiseBirth.Read.arg
#print axioms JsProof.Test262.PromiseBirth.Read.args
#print axioms JsProof.Test262.PromiseBirth.Read.trial
#print axioms JsProof.Test262.PromiseBirth.Read.expect
#print axioms JsProof.Test262.PromiseBirth.Read.caught
#print axioms JsProof.Test262.PromiseBirth.Read.sequence
#print axioms JsProof.Test262.PromiseBirth.Read.trials
#print axioms JsProof.Test262.PromiseBirth.parse
#print axioms JsProof.Test262.PromiseBirth.Pass
#print axioms JsProof.Test262.PromiseBirth.pass
#print axioms JsProof.Test262.PromiseBirth.Pass.checked
#print axioms JsProof.Test262.PromiseBirth.Pass.completed
#print axioms JsProof.Test262.PromiseBirth.Tests.sloppy
#print axioms JsProof.Test262.PromiseBirth.Tests.strict
#print axioms JsProof.Test262.PromiseBirth.Tests.modeStrict
#print axioms JsProof.Test262.PromiseBirth.Tests.modeSloppy
#print axioms JsProof.Test262.PromiseBirth.Tests.bothNotSloppy
#print axioms JsProof.Test262.PromiseBirth.Tests.bothNotStrict
#print axioms JsProof.Test262.PromiseBirth.Tests.globalThis
#print axioms JsProof.Test262.PromiseBirth.Tests.undefinedType
#print axioms JsProof.Test262.PromiseBirth.Tests.wrongNull
#print axioms JsProof.Test262.PromiseBirth.Tests.twoArgs
#print axioms JsProof.Test262.PromiseBirth.Tests.oneArg
#print axioms JsProof.Test262.PromiseBirth.Tests.oneArity
#print axioms JsProof.Test262.PromiseBirth.Tests.twoArity
#print axioms JsProof.Test262.PromiseBirth.Tests.callbackTypes
#print axioms JsProof.Test262.PromiseBirth.Tests.distinct
#print axioms JsProof.Test262.PromiseBirth.Tests.aliased
#print axioms JsProof.Test262.PromiseBirth.Tests.aliasFail
#print axioms JsProof.Test262.PromiseBirth.Tests.aliasSecond
#print axioms JsProof.Test262.PromiseBirth.Tests.missing
#print axioms JsProof.Test262.PromiseBirth.Tests.bool
#print axioms JsProof.Test262.PromiseBirth.Tests.number
#print axioms JsProof.Test262.PromiseBirth.Tests.object
#print axioms JsProof.Test262.PromiseBirth.Tests.string
#print axioms JsProof.Test262.PromiseBirth.Tests.nullish
#print axioms JsProof.Test262.PromiseBirth.Tests.callable
#print axioms JsProof.Test262.PromiseBirth.Tests.callableError
#print axioms JsProof.Test262.PromiseBirth.Tests.direct
#print axioms JsProof.Test262.PromiseBirth.Tests.callNull
#print axioms JsProof.Test262.PromiseBirth.Tests.callLive
#print axioms JsProof.Test262.PromiseBirth.Tests.directBad
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupBlocked
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupBlockedString
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupBlockedPlain
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupThrows
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupRepeated
#print axioms JsProof.Test262.PromiseBirth.Tests.lookupPlusPending
#print axioms JsProof.Test262.PromiseBirth.Tests.wrongException
#print axioms JsProof.Test262.PromiseBirth.Tests.wrongOrder
#print axioms JsProof.Test262.PromiseBirth.Tests.missingPrior
#print axioms JsProof.Test262.PromiseBirth.Tests.latePrior
#print axioms JsProof.Test262.PromiseBirth.Tests.duplicate
#print axioms JsProof.Test262.PromiseBirth.Tests.missingBound
#print axioms JsProof.Test262.PromiseBirth.Tests.throwLF
#print axioms JsProof.Test262.PromiseBirth.Tests.throwComment
#print axioms JsProof.Test262.PromiseBirth.Tests.wrongDescriptor
#print axioms JsProof.Test262.PromiseBirth.Tests.absentSite
#print axioms JsProof.Test262.PromiseBirth.Tests.duplicateDescriptor
#print axioms JsProof.Test262.PromiseBirth.Tests.argumentsShadow
#print axioms JsProof.Test262.PromiseBirth.Tests.aliasedParam
#print axioms JsProof.Test262.PromiseBirth.Tests.wrongScope
#print axioms JsProof.Test262.PromiseBirth.Tests.missingGlobal
#print axioms JsProof.Test262.PromiseBirth.Tests.notClosed
#print axioms JsProof.Test262.PromiseBirth.Tests.unknownError
#print axioms JsProof.Test262.PromiseBirth.Tests.noChecks
#print axioms JsProof.Test262.PromiseBirth.Tests.missingThrow
#print axioms JsProof.Test262.PromiseBirth.Tests.noClaim
#print axioms JsProof.Test262.PromiseBirth.Tests.invocation
#print axioms JsProof.Test262.PromiseBirth.Tests.shadow
#print axioms JsProof.Test262.PromiseBirth.Tests.unknownSuffix
