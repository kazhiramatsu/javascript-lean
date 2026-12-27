import Test262Reflexivity
import Test262PromiseLift
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseLift.Tests

private def verdict (helper : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check helper then return "passed"
  if f.helper != helper then return "mismatch"
  return "failed"

private def src_prototypeBrand := "assert.throws(TypeError,function(){Promise.prototype.then.call(Promise.prototype,function(){},function(){});});"
theorem prototypeBrand : verdict false src_prototypeBrand = "passed" := by kernel_rfl

private def src_poisonBeforeBrand := "var object={get constructor(){throw new Test262Error();}};assert.throws(TypeError,function(){Promise.prototype.then.call(object);});"
theorem poisonBeforeBrand : verdict false src_poisonBeforeBrand = "passed" := by kernel_rfl

private def src_getterDidNotRun := "var object={get constructor(){throw new Test262Error();}};assert.throws(Test262Error,function(){Promise.prototype.then.call(object);});"
theorem getterDidNotRun : verdict false src_getterDidNotRun = "failed" := by kernel_rfl

private def src_nonObject := "var p=new Promise(function(){});assert.throws(TypeError,function(){p.then.call(null,function(){},function(){});});"
theorem nonObject : verdict false src_nonObject = "passed" := by kernel_rfl

private def src_primitiveNumber := "var p=new Promise(function(){});assert.throws(TypeError,function(){p.then.call(0,function(){},function(){});});"
theorem primitiveNumber : verdict false src_primitiveNumber = "passed" := by kernel_rfl

private def src_primitiveWrong := "var p=new Promise(function(){});assert.throws(Test262Error,function(){p.then.call(false,function(){},function(){});});"
theorem primitiveWrong : verdict false src_primitiveWrong = "failed" := by kernel_rfl

private def src_catchUndefined := "assert.throws(TypeError,function(){Promise.prototype.catch.call(undefined);});"
theorem catchUndefined : verdict false src_catchUndefined = "passed" := by kernel_rfl

private def src_finallyNull := "assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});"
theorem finallyNull : verdict false src_finallyNull = "passed" := by kernel_rfl

private def src_wrongThrow := "assert.throws(Test262Error,function(){Promise.prototype.catch.call(null);});"
theorem wrongThrow : verdict false src_wrongThrow = "failed" := by kernel_rfl

private def src_extraStatement := "assert.throws(TypeError,function(){Promise.prototype.catch.call(null);});void 0;"
theorem extraStatement : verdict false src_extraStatement = "unsupported" := by kernel_rfl

private def src_shadow := "var Promise = {};assert.throws(TypeError,function(){Promise.prototype.catch.call(undefined);});"
theorem shadow : verdict false src_shadow = "unsupported" := by kernel_rfl

private def src_badThrow := "var object={get constructor(){throw\nnew Test262Error();}};assert.throws(TypeError,function(){Promise.prototype.then.call(object);});"
theorem badThrow : verdict false src_badThrow = "unsupported" := by kernel_rfl

private def src_incorrectBrandMethod := "var object={get constructor(){throw new Test262Error();}};assert.throws(TypeError,function(){Promise.prototype.catch.call(object);});"
theorem incorrectBrandMethod : verdict false src_incorrectBrandMethod = "unsupported" := by kernel_rfl

private def src_empty := ""
theorem empty : verdict false src_empty = "unsupported" := by kernel_rfl

private def src_bareAssert := "assert(true);"
theorem bareAssert : verdict false src_bareAssert = "unsupported" := by kernel_rfl

private def src_tooMany := "assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});assert.throws(TypeError,function(){Promise.prototype.finally.call(null);});"
theorem tooMany : verdict false src_tooMany = "unsupported" := by kernel_rfl

private def src_nonCallable := "var symbol=Symbol();assert.throws(TypeError,function(){Promise.prototype.catch.call({});});assert.throws(TypeError,function(){Promise.prototype.catch.call({then: symbol});});assert.throws(TypeError,function(){Promise.prototype.catch.call({then:false});});assert.throws(TypeError,function(){Promise.prototype.catch.call({then:{}});});"
theorem nonCallable : verdict false src_nonCallable = "passed" := by kernel_rfl

private def src_wrongNonCallable := "var symbol=Symbol();assert.throws(Test262Error,function(){Promise.prototype.catch.call({then:0});});"
theorem wrongNonCallable : verdict false src_wrongNonCallable = "failed" := by kernel_rfl

private def src_unknownSymbol := "assert.throws(TypeError,function(){Promise.prototype.catch.call({then:symbol});});"
theorem unknownSymbol : verdict false src_unknownSymbol = "unsupported" := by kernel_rfl

private def src_declared := "var symbol=Symbol();var thrower=function(){throw new Test262Error();};var p=new Promise(function(){});p.then='';assert.throws(TypeError,function(){Promise.prototype.finally.call(p,thrower);});"
theorem declared : verdict false src_declared = "passed" := by kernel_rfl

private def src_unreachedThrower := "var symbol=Symbol();var thrower=function(){throw new Test262Error();};var p=new Promise(function(){});p.then='';assert.throws(Test262Error,function(){Promise.prototype.finally.call(p,thrower);});"
theorem unreachedThrower : verdict false src_unreachedThrower = "failed" := by kernel_rfl

private def src_unassignedThen := "var symbol=Symbol();var thrower=function(){throw new Test262Error();};var p=new Promise(function(){});assert.throws(TypeError,function(){Promise.prototype.finally.call(p,thrower);});"
theorem unassignedThen : verdict false src_unassignedThen = "unsupported" := by kernel_rfl

private def src_throwFromThenGetter := "var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Promise.prototype.catch.call(poisonedThen);});"
theorem throwFromThenGetter : verdict false src_throwFromThenGetter = "passed" := by kernel_rfl

private def src_throwFromFinallyGetter := "var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Promise.prototype.finally.call(poisonedThen);});"
theorem throwFromFinallyGetter : verdict false src_throwFromFinallyGetter = "passed" := by kernel_rfl

private def src_wrongGetter := "var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Promise.prototype.finally.call(poisonedThen);});"
theorem wrongGetter : verdict false src_wrongGetter = "failed" := by kernel_rfl

private def src_methodThrowsTwice := "var thrower=new Promise(function(){});thrower.then=function(){throw new Test262Error();};assert.throws(Test262Error,function(){thrower.finally();});assert.throws(Test262Error,function(){thrower.catch();});"
theorem methodThrowsTwice : verdict false src_methodThrowsTwice = "passed" := by kernel_rfl

private def src_methodThrowsWrong := "var thrower=new Promise(function(){});thrower.then=function(){throw new Test262Error();};assert.throws(TypeError,function(){thrower.finally();});"
theorem methodThrowsWrong : verdict false src_methodThrowsWrong = "failed" := by kernel_rfl

private def src_invalidGetter := "var poisonedThen=Object.defineProperty({},\"then\",{set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Promise.prototype.catch.call(poisonedThen);});"
theorem invalidGetter : verdict false src_invalidGetter = "unsupported" := by kernel_rfl

private def src_badSpeciesCtor := "var BadCtor=function(){throw new Test262Error();};var originalSpecies=Object.getOwnPropertyDescriptor(Promise,Symbol.species);Object.defineProperty(Promise,Symbol.species,{value:BadCtor});try{var p=new Promise(function(resolve){resolve();});assert.throws(Test262Error,function(){p.then();});}finally{Object.defineProperty(Promise,Symbol.species,originalSpecies);}"
theorem badSpeciesCtor : verdict false src_badSpeciesCtor = "passed" := by kernel_rfl

private def src_wrongCtorThrow := "var BadCtor=function(){throw new Test262Error();};var originalSpecies=Object.getOwnPropertyDescriptor(Promise,Symbol.species);Object.defineProperty(Promise,Symbol.species,{value:BadCtor});try{var p=new Promise(function(resolve){resolve();});assert.throws(TypeError,function(){p.then();});}finally{Object.defineProperty(Promise,Symbol.species,originalSpecies);}"
theorem wrongCtorThrow : verdict false src_wrongCtorThrow = "failed" := by kernel_rfl

private def src_cannotOmitRestore := "var BadCtor=function(){throw new Test262Error();};var originalSpecies=Object.getOwnPropertyDescriptor(Promise,Symbol.species);Object.defineProperty(Promise,Symbol.species,{value:BadCtor});try{var p=new Promise(function(resolve){resolve();});assert.throws(Test262Error,function(){p.then();});}"
theorem cannotOmitRestore : verdict false src_cannotOmitRestore = "unsupported" := by kernel_rfl

private def src_restoreOther := "var BadCtor=function(){throw new Test262Error();};var originalSpecies=Object.getOwnPropertyDescriptor(Promise,Symbol.species);Object.defineProperty(Promise,Symbol.species,{value:BadCtor});try{var p=new Promise(function(resolve){resolve();});assert.throws(Test262Error,function(){p.then();});}finally{Object.defineProperty(Promise,Symbol.species,{});}"
theorem restoreOther : verdict false src_restoreOther = "unsupported" := by kernel_rfl

private def src_nullCtor := "var p=new Promise(function(){});p.constructor=null;assert.throws(TypeError,function(){p.then();});"
theorem nullCtor : verdict false src_nullCtor = "passed" := by kernel_rfl

private def src_numericCtor := "var p=new Promise(function(){});p.constructor=13;assert.throws(TypeError,function(){p.then();});"
theorem numericCtor : verdict false src_numericCtor = "passed" := by kernel_rfl

private def src_undefinedCtor := "var p=new Promise(function(){});p.constructor=undefined;assert.throws(TypeError,function(){p.then();});"
theorem undefinedCtor : verdict false src_undefinedCtor = "failed" := by kernel_rfl

private def src_inherited := "var p1=new Promise(function(){});delete p1.constructor;var p2=p1.then();assert(p2 instanceof Promise);"
theorem inherited : verdict false src_inherited = "passed" := by kernel_rfl

private def src_erasedPrototype := "var p1=new Promise(function(){});delete Promise.prototype.constructor;var p2=p1.then();assert(p2 instanceof Promise);"
theorem erasedPrototype : verdict false src_erasedPrototype = "unsupported" := by kernel_rfl

private def src_eof := "assert.throws(TypeError,function(){Promise.prototype.finally.call({constructor:5})},\"invalid\")"
theorem eof : verdict false src_eof = "passed" := by kernel_rfl

private def src_noASI := "assert.throws(TypeError,function(){Promise.prototype.finally.call({constructor:5})},\"invalid\")foo()"
theorem noASI : verdict false src_noASI = "unsupported" := by kernel_rfl

private def src_emptyProxy := "var called=false;var p=new Proxy(Promise.resolve(),{});var oldThen=Promise.prototype.then;Promise.prototype.then=()=>{called=true;};Promise.prototype.finally.call(p);assert.sameValue(called,true);Promise.prototype.then=oldThen;"
theorem emptyProxy : verdict false src_emptyProxy = "passed" := by kernel_rfl

private def src_marked := "var called=false;var p=new Proxy(Promise.resolve(),{});var oldThen=Promise.prototype.then;Promise.prototype.then=()=>{called=true;};Promise.prototype.finally.call(p);assert.sameValue(called,false);Promise.prototype.then=oldThen;"
theorem marked : verdict false src_marked = "failed" := by kernel_rfl

private def src_missingRestore := "var called=false;var p=new Proxy(Promise.resolve(),{});var oldThen=Promise.prototype.then;Promise.prototype.then=()=>{called=true;};Promise.prototype.finally.call(p);assert.sameValue(called,true);"
theorem missingRestore : verdict false src_missingRestore = "unsupported" := by kernel_rfl

private def src_interceptedProxy := "var called=false;var p=new Proxy(Promise.resolve(),{get(){}});var oldThen=Promise.prototype.then;Promise.prototype.then=()=>{called=true;};Promise.prototype.finally.call(p);assert.sameValue(called,true);Promise.prototype.then=oldThen;"
theorem interceptedProxy : verdict false src_interceptedProxy = "unsupported" := by kernel_rfl

private def src_badArrow := "var called=false;var p=new Proxy(Promise.resolve(),{});var oldThen=Promise.prototype.then;Promise.prototype.then=()\n=>{called=true;};Promise.prototype.finally.call(p);assert.sameValue(called,true);Promise.prototype.then=oldThen;"
theorem badArrow : verdict false src_badArrow = "unsupported" := by kernel_rfl

private def src_inheritedThen := "var thenResult={};var Thenable=function(){};Thenable.prototype.then=function(){return thenResult;};assert.sameValue(Promise.prototype.finally.call(new Thenable()),thenResult);"
theorem inheritedThen : verdict false src_inheritedThen = "passed" := by kernel_rfl

private def src_returnASI := "var thenResult={};var Thenable=function(){};Thenable.prototype.then=function(){return\nthenResult;};assert.sameValue(Promise.prototype.finally.call(new Thenable()),thenResult);"
theorem returnASI : verdict false src_returnASI = "unsupported" := by kernel_rfl

private def src_subclass := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){super(a);callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.species]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,1);assert.sameValue(typeof getCapabilitiesExecutor,'function');assert.sameValue(getCapabilitiesExecutor.length,2);assert(p2 instanceof SpeciesConstructor);"
theorem subclass : verdict false src_subclass = "passed" := by kernel_rfl

private def src_badExecutorArity := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){super(a);callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.species]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,1);assert.sameValue(typeof getCapabilitiesExecutor,'function');assert.sameValue(getCapabilitiesExecutor.length,1);assert(p2 instanceof SpeciesConstructor);"
theorem badExecutorArity : verdict false src_badExecutorArity = "failed" := by kernel_rfl

private def src_badConstructorArity := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){super(a);callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.species]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,2);assert.sameValue(typeof getCapabilitiesExecutor,'function');assert.sameValue(getCapabilitiesExecutor.length,2);assert(p2 instanceof SpeciesConstructor);"
theorem badConstructorArity : verdict false src_badConstructorArity = "failed" := by kernel_rfl

private def src_badKind := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){super(a);callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.species]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,1);assert.sameValue(typeof getCapabilitiesExecutor,'object');assert.sameValue(getCapabilitiesExecutor.length,2);assert(p2 instanceof SpeciesConstructor);"
theorem badKind : verdict false src_badKind = "failed" := by kernel_rfl

private def src_missingSuper := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.species]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,1);assert.sameValue(typeof getCapabilitiesExecutor,'function');assert.sameValue(getCapabilitiesExecutor.length,2);assert(p2 instanceof SpeciesConstructor);"
theorem missingSuper : verdict false src_missingSuper = "unsupported" := by kernel_rfl

private def src_wrongSpecies := "var callCount=0;var thisValue,firstArg,argLength,getCapabilitiesExecutor;var executor=function(){};var p1=new Promise(function(){});var SpeciesConstructor=class extends Promise{constructor(a){super(a);callCount+=1;thisValue=this;getCapabilitiesExecutor=a;argLength=arguments.length;}};var p2;p1.constructor=function(){};p1.constructor[Symbol.iterator]=SpeciesConstructor;p2=p1.then();assert.sameValue(callCount,1);assert(thisValue instanceof SpeciesConstructor);assert.sameValue(argLength,1);assert.sameValue(typeof getCapabilitiesExecutor,'function');assert.sameValue(getCapabilitiesExecutor.length,2);assert(p2 instanceof SpeciesConstructor);"
theorem wrongSpecies : verdict false src_wrongSpecies = "unsupported" := by kernel_rfl

private def src_pairCatch := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.catch.call(target,'str',false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,undefined);assert.sameValue(secondArg,'str');assert.sameValue(result,returnValue);"
theorem pairCatch : verdict false src_pairCatch = "passed" := by kernel_rfl

private def src_pairFinally := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.finally.call(target,true,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,true);assert.sameValue(secondArg,true);assert.sameValue(result,returnValue);"
theorem pairFinally : verdict false src_pairFinally = "passed" := by kernel_rfl

private def src_wrongCatch := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.catch.call(target,true,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,true);assert.sameValue(secondArg,true);assert.sameValue(result,returnValue);"
theorem wrongCatch : verdict false src_wrongCatch = "failed" := by kernel_rfl

private def src_wrongFinally := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.finally.call(target,null,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,undefined);assert.sameValue(secondArg,null);assert.sameValue(result,returnValue);"
theorem wrongFinally : verdict false src_wrongFinally = "failed" := by kernel_rfl

private def src_freshObjects := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.finally.call(target,{},false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,{});assert.sameValue(secondArg,{});assert.sameValue(result,returnValue);"
theorem freshObjects : verdict false src_freshObjects = "unsupported" := by kernel_rfl

private def src_wrongArgs := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.finally.call(target,0,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,3);assert.sameValue(firstArg,0);assert.sameValue(secondArg,0);assert.sameValue(result,returnValue);"
theorem wrongArgs : verdict false src_wrongArgs = "failed" := by kernel_rfl

private def src_mutatedReturn := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;firstArg=a;secondArg=b;return target;};result=Promise.prototype.finally.call(target,0,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,0);assert.sameValue(secondArg,0);assert.sameValue(result,returnValue);"
theorem mutatedReturn : verdict false src_mutatedReturn = "unsupported" := by kernel_rfl

private def src_receiverInstead := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var firstArg=null;var secondArg=null;var result=null;target.then=function(a,b){callCount+=1;thisValue=target;argCount=arguments.length;firstArg=a;secondArg=b;return returnValue;};result=Promise.prototype.catch.call(target,0,false,0);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(firstArg,undefined);assert.sameValue(secondArg,0);assert.sameValue(result,returnValue);"
theorem receiverInstead : verdict false src_receiverInstead = "unsupported" := by kernel_rfl

private def src_newRejected := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem newRejected : verdict true src_newRejected = "passed" := by kernel_rfl

private def src_helperMissing := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem helperMissing : verdict false src_helperMissing = "mismatch" := by kernel_rfl

private def src_helperUnexpected := "var p=new Promise(function(){});p.constructor=null;assert.throws(TypeError,function(){p.then();});"
theorem helperUnexpected : verdict true src_helperUnexpected = "mismatch" := by kernel_rfl

private def src_wrongWrapperName := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'q');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem wrongWrapperName : verdict true src_wrongWrapperName = "failed" := by kernel_rfl

private def src_wrongWrapperArity := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,0);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem wrongWrapperArity : verdict true src_wrongWrapperArity = "failed" := by kernel_rfl

private def src_wrongWrapperKind := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),true);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem wrongWrapperKind : verdict true src_wrongWrapperKind = "failed" := by kernel_rfl

private def src_wrongWrapperError := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(Test262Error,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(result,returnValue);"
theorem wrongWrapperError : verdict true src_wrongWrapperError = "failed" := by kernel_rfl

private def src_notInvoked := "var target={};var returnValue={};var callCount=0;var thisValue=null;var argCount=null;var resolve=null;var reject=null;target.then=function(a,b){callCount+=1;thisValue=this;argCount=arguments.length;resolve=a;reject=b;return returnValue;};var originalFinallyHandler=function(){};var result=Promise.prototype.finally.call(target,originalFinallyHandler,7,8);assert.sameValue(callCount,1);assert.sameValue(thisValue,target);assert.sameValue(argCount,2);assert.sameValue(typeof resolve,'function');assert.notSameValue(resolve,originalFinallyHandler);assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(typeof reject,'function');assert.notSameValue(reject,originalFinallyHandler);assert.sameValue(reject.length,1);assert.sameValue(reject.name,'');assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{reject();});assert.sameValue(result,returnValue);"
theorem notInvoked : verdict true src_notInvoked = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseLift.Tests

#print axioms JsProof.Test262.PromiseLift.Val
#print axioms JsProof.Test262.PromiseLift.Tokens
#print axioms JsProof.Test262.PromiseLift.Reader
#print axioms JsProof.Test262.PromiseLift.lexAll
#print axioms JsProof.Test262.PromiseLift.target
#print axioms JsProof.Test262.PromiseLift.wrapped
#print axioms JsProof.Test262.PromiseLift.proto
#print axioms JsProof.Test262.PromiseLift.native
#print axioms JsProof.Test262.PromiseLift.carrier
#print axioms JsProof.Test262.PromiseLift.subclass
#print axioms JsProof.Test262.PromiseLift.fails
#print axioms JsProof.Test262.PromiseLift.ordinary
#print axioms JsProof.Test262.PromiseLift.getter
#print axioms JsProof.Test262.PromiseLift.poison
#print axioms JsProof.Test262.PromiseLift.watch
#print axioms JsProof.Test262.PromiseLift.thrower
#print axioms JsProof.Test262.PromiseLift.builtin
#print axioms JsProof.Test262.PromiseLift.original
#print axioms JsProof.Test262.PromiseLift.thenFinally
#print axioms JsProof.Test262.PromiseLift.catchFinally
#print axioms JsProof.Test262.PromiseLift.payload
#print axioms JsProof.Test262.PromiseLift.errorId
#print axioms JsProof.Test262.PromiseLift.initialArg
#print axioms JsProof.Test262.PromiseLift.otherArg
#print axioms JsProof.Test262.PromiseLift.child
#print axioms JsProof.Test262.PromiseLift.derivedProto
#print axioms JsProof.Test262.PromiseLift.executor
#print axioms JsProof.Test262.PromiseLift.objectProto
#print axioms JsProof.Test262.PromiseLift.wrapperProto
#print axioms JsProof.Test262.PromiseLift.number
#print axioms JsProof.Test262.PromiseLift.bool
#print axioms JsProof.Test262.PromiseLift.undef
#print axioms JsProof.Test262.PromiseLift.chars
#print axioms JsProof.Test262.PromiseLift.thenKey
#print axioms JsProof.Test262.PromiseLift.ctorKey
#print axioms JsProof.Test262.PromiseLift.speciesKey
#print axioms JsProof.Test262.PromiseLift.Method
#print axioms JsProof.Test262.PromiseLift.Target
#print axioms JsProof.Test262.PromiseLift.Ctor
#print axioms JsProof.Test262.PromiseLift.Member
#print axioms JsProof.Test262.PromiseLift.ErrorClass
#print axioms JsProof.Test262.PromiseLift.Check
#print axioms JsProof.Test262.PromiseLift.Trial
#print axioms JsProof.Test262.PromiseLift.File
#print axioms JsProof.Test262.PromiseLift.Event
#print axioms JsProof.Test262.PromiseLift.Registration
#print axioms JsProof.Test262.PromiseLift.Ledger
#print axioms JsProof.Test262.PromiseLift.Effects
#print axioms JsProof.Test262.PromiseLift.Heap
#print axioms JsProof.Test262.PromiseLift.ResultOf
#print axioms JsProof.Test262.PromiseLift.End
#print axioms JsProof.Test262.PromiseLift.voidHook
#print axioms JsProof.Test262.PromiseLift.emptyObject
#print axioms JsProof.Test262.PromiseLift.thenableCtor
#print axioms JsProof.Test262.PromiseLift.Target.value
#print axioms JsProof.Test262.PromiseLift.Target.location
#print axioms JsProof.Test262.PromiseLift.Target.branded
#print axioms JsProof.Test262.PromiseLift.Target.ledger
#print axioms JsProof.Test262.PromiseLift.Target.parent
#print axioms JsProof.Test262.PromiseLift.Member.descriptor
#print axioms JsProof.Test262.PromiseLift.withMember
#print axioms JsProof.Test262.PromiseLift.withCtor
#print axioms JsProof.Test262.PromiseLift.speciesDesc
#print axioms JsProof.Test262.PromiseLift.methodDesc
#print axioms JsProof.Test262.PromiseLift.Trial.baseNode
#print axioms JsProof.Test262.PromiseLift.Trial.prototypeNode
#print axioms JsProof.Test262.PromiseLift.Trial.ownerNode
#print axioms JsProof.Test262.PromiseLift.Trial.wrapperNode
#print axioms JsProof.Test262.PromiseLift.Trial.initial
#print axioms JsProof.Test262.PromiseLift.log
#print axioms JsProof.Test262.PromiseLift.calls
#print axioms JsProof.Test262.PromiseLift.read
#print axioms JsProof.Test262.PromiseLift.resume
#print axioms JsProof.Test262.PromiseLift.getter_this
#print axioms JsProof.Test262.PromiseLift.poisoned
#print axioms JsProof.Test262.PromiseLift.abrupt
#print axioms JsProof.Test262.PromiseLift.observe_access
#print axioms JsProof.Test262.PromiseLift.defaultCtor
#print axioms JsProof.Test262.PromiseLift.constructor
#print axioms JsProof.Test262.PromiseLift.select
#print axioms JsProof.Test262.PromiseLift.choose
#print axioms JsProof.Test262.PromiseLift.species
#print axioms JsProof.Test262.PromiseLift.undefined_default
#print axioms JsProof.Test262.PromiseLift.chosen
#print axioms JsProof.Test262.PromiseLift.invalid_species
#print axioms JsProof.Test262.PromiseLift.species_sequence
#print axioms JsProof.Test262.PromiseLift.species_error
#print axioms JsProof.Test262.PromiseLift.species_access_error
#print axioms JsProof.Test262.PromiseLift.next
#print axioms JsProof.Test262.PromiseLift.link
#print axioms JsProof.Test262.PromiseLift.pending_link
#print axioms JsProof.Test262.PromiseLift.settled_link
#print axioms JsProof.Test262.PromiseLift.executorBody
#print axioms JsProof.Test262.PromiseLift.execute
#print axioms JsProof.Test262.PromiseLift.constructed
#print axioms JsProof.Test262.PromiseLift.installed
#print axioms JsProof.Test262.PromiseLift.create
#print axioms JsProof.Test262.PromiseLift.perform
#print axioms JsProof.Test262.PromiseLift.entry_check
#print axioms JsProof.Test262.PromiseLift.poison_before_registration
#print axioms JsProof.Test262.PromiseLift.throwing_constructor
#print axioms JsProof.Test262.PromiseLift.registration
#print axioms JsProof.Test262.PromiseLift.isObject
#print axioms JsProof.Test262.PromiseLift.callable
#print axioms JsProof.Test262.PromiseLift.first
#print axioms JsProof.Test262.PromiseLift.second
#print axioms JsProof.Test262.PromiseLift.wrapper
#print axioms JsProof.Test262.PromiseLift.arguments
#print axioms JsProof.Test262.PromiseLift.functionOf
#print axioms JsProof.Test262.PromiseLift.generated
#print axioms JsProof.Test262.PromiseLift.routed
#print axioms JsProof.Test262.PromiseLift.noncallable
#print axioms JsProof.Test262.PromiseLift.dispatch
#print axioms JsProof.Test262.PromiseLift.invoke
#print axioms JsProof.Test262.PromiseLift.dispatch_denied
#print axioms JsProof.Test262.PromiseLift.capture
#print axioms JsProof.Test262.PromiseLift.throw_call
#print axioms JsProof.Test262.PromiseLift.invoke_object
#print axioms JsProof.Test262.PromiseLift.access_throw
#print axioms JsProof.Test262.PromiseLift.recover
#print axioms JsProof.Test262.PromiseLift.closing
#print axioms JsProof.Test262.PromiseLift.cleanup
#print axioms JsProof.Test262.PromiseLift.callGetter
#print axioms JsProof.Test262.PromiseLift.absent
#print axioms JsProof.Test262.PromiseLift.Trial.raw
#print axioms JsProof.Test262.PromiseLift.restore
#print axioms JsProof.Test262.PromiseLift.Trial.finish
#print axioms JsProof.Test262.PromiseLift.Trial.run
#print axioms JsProof.Test262.PromiseLift.cleanup_primitive
#print axioms JsProof.Test262.PromiseLift.cleanup_abrupt
#print axioms JsProof.Test262.PromiseLift.cleanup_wrapped
#print axioms JsProof.Test262.PromiseLift.cleanup_forward
#print axioms JsProof.Test262.PromiseLift.catch_forward
#print axioms JsProof.Test262.PromiseLift.restored
#print axioms JsProof.Test262.PromiseLift.Trial.preserve
#print axioms JsProof.Test262.PromiseLift.native_this
#print axioms JsProof.Test262.PromiseLift.proxyTrial
#print axioms JsProof.Test262.PromiseLift.proxyLog
#print axioms JsProof.Test262.PromiseLift.proxy_forwarded
#print axioms JsProof.Test262.PromiseLift.proxy_no_state
#print axioms JsProof.Test262.PromiseLift.catch_primitive
#print axioms JsProof.Test262.PromiseLift.poison_skipped
#print axioms JsProof.Test262.PromiseLift.Frame
#print axioms JsProof.Test262.PromiseLift.frames
#print axioms JsProof.Test262.PromiseLift.Frame.read
#print axioms JsProof.Test262.PromiseLift.generatedOf
#print axioms JsProof.Test262.PromiseLift.isFunction
#print axioms JsProof.Test262.PromiseLift.Check.frame
#print axioms JsProof.Test262.PromiseLift.ancestor
#print axioms JsProof.Test262.PromiseLift.instanceOf
#print axioms JsProof.Test262.PromiseLift.normal
#print axioms JsProof.Test262.PromiseLift.failure
#print axioms JsProof.Test262.PromiseLift.Check.raisesError
#print axioms JsProof.Test262.PromiseLift.Check.helper
#print axioms JsProof.Test262.PromiseLift.methodFunction
#print axioms JsProof.Test262.PromiseLift.Trial.frames
#print axioms JsProof.Test262.PromiseLift.Check.holds
#print axioms JsProof.Test262.PromiseLift.Trial.helper
#print axioms JsProof.Test262.PromiseLift.Trial.checked
#print axioms JsProof.Test262.PromiseLift.File.helper
#print axioms JsProof.Test262.PromiseLift.wrapper_check
#print axioms JsProof.Test262.PromiseLift.Action
#print axioms JsProof.Test262.PromiseLift.Selected
#print axioms JsProof.Test262.PromiseLift.selected_iff
#print axioms JsProof.Test262.PromiseLift.Call
#print axioms JsProof.Test262.PromiseLift.call_iff
#print axioms JsProof.Test262.PromiseLift.Call.unique
#print axioms JsProof.Test262.PromiseLift.Returned
#print axioms JsProof.Test262.PromiseLift.returned_iff
#print axioms JsProof.Test262.PromiseLift.Returned.final_state
#print axioms JsProof.Test262.PromiseLift.every
#print axioms JsProof.Test262.PromiseLift.empty
#print axioms JsProof.Test262.PromiseLift.Confirmed
#print axioms JsProof.Test262.PromiseLift.confirmed_iff
#print axioms JsProof.Test262.PromiseLift.runAll
#print axioms JsProof.Test262.PromiseLift.Runs
#print axioms JsProof.Test262.PromiseLift.thenSome
#print axioms JsProof.Test262.PromiseLift.Runs.complete
#print axioms JsProof.Test262.PromiseLift.runs_iff
#print axioms JsProof.Test262.PromiseLift.File.run
#print axioms JsProof.Test262.PromiseLift.File.check
#print axioms JsProof.Test262.PromiseLift.File.Execution
#print axioms JsProof.Test262.PromiseLift.File.run_iff
#print axioms JsProof.Test262.PromiseLift.File.check_iff
#print axioms JsProof.Test262.PromiseLift.File.Execution.unique
#print axioms JsProof.Test262.PromiseLift.atIndex
#print axioms JsProof.Test262.PromiseLift.Runs.length
#print axioms JsProof.Test262.PromiseLift.Runs.at_index
#print axioms JsProof.Test262.PromiseLift.Runs.covered
#print axioms JsProof.Test262.PromiseLift.Confirmed.no_hidden_throw
#print axioms JsProof.Test262.PromiseLift.Confirmed.exception
#print axioms JsProof.Test262.PromiseLift.File.Post
#print axioms JsProof.Test262.PromiseLift.File.Execution.post
#print axioms JsProof.Test262.PromiseLift.Read.word
#print axioms JsProof.Test262.PromiseLift.Read.numeral
#print axioms JsProof.Test262.PromiseLift.Read.string
#print axioms JsProof.Test262.PromiseLift.Read.flag
#print axioms JsProof.Test262.PromiseLift.Read.method
#print axioms JsProof.Test262.PromiseLift.Read.kind
#print axioms JsProof.Test262.PromiseLift.Read.lit
#print axioms JsProof.Test262.PromiseLift.Read.beginVar
#print axioms JsProof.Test262.PromiseLift.Read.setVar
#print axioms JsProof.Test262.PromiseLift.Read.same
#print axioms JsProof.Test262.PromiseLift.Read.compare
#print axioms JsProof.Test262.PromiseLift.Read.calls
#print axioms JsProof.Test262.PromiseLift.Read.equal
#print axioms JsProof.Test262.PromiseLift.Read.callback
#print axioms JsProof.Test262.PromiseLift.Read.helperSymbol
#print axioms JsProof.Test262.PromiseLift.Read.pending
#print axioms JsProof.Test262.PromiseLift.Read.pendingVar
#print axioms JsProof.Test262.PromiseLift.Read.poison
#print axioms JsProof.Test262.PromiseLift.Read.returning
#print axioms JsProof.Test262.PromiseLift.Read.throws
#print axioms JsProof.Test262.PromiseLift.Read.throwsEnd
#print axioms JsProof.Test262.PromiseLift.Read.access
#print axioms JsProof.Test262.PromiseLift.Read.call
#print axioms JsProof.Test262.PromiseLift.Read.annotation
#print axioms JsProof.Test262.PromiseLift.Read.one
#print axioms JsProof.Test262.PromiseLift.Read.series
#print axioms JsProof.Test262.PromiseLift.Read.group
#print axioms JsProof.Test262.PromiseLift.Read.nullish
#print axioms JsProof.Test262.PromiseLift.Read.attach
#print axioms JsProof.Test262.PromiseLift.Read.nullishCases
#print axioms JsProof.Test262.PromiseLift.Read.notCallable
#print axioms JsProof.Test262.PromiseLift.Read.reassigned
#print axioms JsProof.Test262.PromiseLift.Read.assignments
#print axioms JsProof.Test262.PromiseLift.Read.setupGetter
#print axioms JsProof.Test262.PromiseLift.Read.setupThrow
#print axioms JsProof.Test262.PromiseLift.Read.faultCall
#print axioms JsProof.Test262.PromiseLift.Read.fault
#print axioms JsProof.Test262.PromiseLift.Read.primitive
#print axioms JsProof.Test262.PromiseLift.Read.coercible
#print axioms JsProof.Test262.PromiseLift.Read.wrappers
#print axioms JsProof.Test262.PromiseLift.Read.fresh
#print axioms JsProof.Test262.PromiseLift.Read.arrow
#print axioms JsProof.Test262.PromiseLift.Read.present
#print axioms JsProof.Test262.PromiseLift.Read.proxy
#print axioms JsProof.Test262.PromiseLift.Read.wrapperChecks
#print axioms JsProof.Test262.PromiseLift.Read.declarations
#print axioms JsProof.Test262.PromiseLift.Read.capture
#print axioms JsProof.Test262.PromiseLift.Read.parameter
#print axioms JsProof.Test262.PromiseLift.Read.comparedArgs
#print axioms JsProof.Test262.PromiseLift.Read.send
#print axioms JsProof.Test262.PromiseLift.Read.speciesArgs
#print axioms JsProof.Test262.PromiseLift.Read.descriptor
#print axioms JsProof.Test262.PromiseLift.Read.getter
#print axioms JsProof.Test262.PromiseLift.Read.invalidSpecies
#print axioms JsProof.Test262.PromiseLift.Read.both
#print axioms JsProof.Test262.PromiseLift.Read.unbranded
#print axioms JsProof.Test262.PromiseLift.Read.wrongBase
#print axioms JsProof.Test262.PromiseLift.Read.absentStatic
#print axioms JsProof.Test262.PromiseLift.Read.preempt
#print axioms JsProof.Test262.PromiseLift.Read.chain
#print axioms JsProof.Test262.PromiseLift.Read.wrongConstructor
#print axioms JsProof.Test262.PromiseLift.Read.inherited
#print axioms JsProof.Test262.PromiseLift.Read.throwingCallback
#print axioms JsProof.Test262.PromiseLift.Read.failedRead
#print axioms JsProof.Test262.PromiseLift.Read.changeSpecies
#print axioms JsProof.Test262.PromiseLift.Read.failedConstruction
#print axioms JsProof.Test262.PromiseLift.Read.instanceCheck
#print axioms JsProof.Test262.PromiseLift.Read.constructed
#print axioms JsProof.Test262.PromiseLift.parse
#print axioms JsProof.Test262.PromiseLift.Pass
#print axioms JsProof.Test262.PromiseLift.pass
#print axioms JsProof.Test262.PromiseLift.Pass.checked
#print axioms JsProof.Test262.PromiseLift.Pass.completed
#print axioms JsProof.Test262.PromiseLift.Tests.prototypeBrand
#print axioms JsProof.Test262.PromiseLift.Tests.poisonBeforeBrand
#print axioms JsProof.Test262.PromiseLift.Tests.getterDidNotRun
#print axioms JsProof.Test262.PromiseLift.Tests.nonObject
#print axioms JsProof.Test262.PromiseLift.Tests.primitiveNumber
#print axioms JsProof.Test262.PromiseLift.Tests.primitiveWrong
#print axioms JsProof.Test262.PromiseLift.Tests.catchUndefined
#print axioms JsProof.Test262.PromiseLift.Tests.finallyNull
#print axioms JsProof.Test262.PromiseLift.Tests.wrongThrow
#print axioms JsProof.Test262.PromiseLift.Tests.extraStatement
#print axioms JsProof.Test262.PromiseLift.Tests.shadow
#print axioms JsProof.Test262.PromiseLift.Tests.badThrow
#print axioms JsProof.Test262.PromiseLift.Tests.incorrectBrandMethod
#print axioms JsProof.Test262.PromiseLift.Tests.empty
#print axioms JsProof.Test262.PromiseLift.Tests.bareAssert
#print axioms JsProof.Test262.PromiseLift.Tests.tooMany
#print axioms JsProof.Test262.PromiseLift.Tests.nonCallable
#print axioms JsProof.Test262.PromiseLift.Tests.wrongNonCallable
#print axioms JsProof.Test262.PromiseLift.Tests.unknownSymbol
#print axioms JsProof.Test262.PromiseLift.Tests.declared
#print axioms JsProof.Test262.PromiseLift.Tests.unreachedThrower
#print axioms JsProof.Test262.PromiseLift.Tests.unassignedThen
#print axioms JsProof.Test262.PromiseLift.Tests.throwFromThenGetter
#print axioms JsProof.Test262.PromiseLift.Tests.throwFromFinallyGetter
#print axioms JsProof.Test262.PromiseLift.Tests.wrongGetter
#print axioms JsProof.Test262.PromiseLift.Tests.methodThrowsTwice
#print axioms JsProof.Test262.PromiseLift.Tests.methodThrowsWrong
#print axioms JsProof.Test262.PromiseLift.Tests.invalidGetter
#print axioms JsProof.Test262.PromiseLift.Tests.badSpeciesCtor
#print axioms JsProof.Test262.PromiseLift.Tests.wrongCtorThrow
#print axioms JsProof.Test262.PromiseLift.Tests.cannotOmitRestore
#print axioms JsProof.Test262.PromiseLift.Tests.restoreOther
#print axioms JsProof.Test262.PromiseLift.Tests.nullCtor
#print axioms JsProof.Test262.PromiseLift.Tests.numericCtor
#print axioms JsProof.Test262.PromiseLift.Tests.undefinedCtor
#print axioms JsProof.Test262.PromiseLift.Tests.inherited
#print axioms JsProof.Test262.PromiseLift.Tests.erasedPrototype
#print axioms JsProof.Test262.PromiseLift.Tests.eof
#print axioms JsProof.Test262.PromiseLift.Tests.noASI
#print axioms JsProof.Test262.PromiseLift.Tests.emptyProxy
#print axioms JsProof.Test262.PromiseLift.Tests.marked
#print axioms JsProof.Test262.PromiseLift.Tests.missingRestore
#print axioms JsProof.Test262.PromiseLift.Tests.interceptedProxy
#print axioms JsProof.Test262.PromiseLift.Tests.badArrow
#print axioms JsProof.Test262.PromiseLift.Tests.inheritedThen
#print axioms JsProof.Test262.PromiseLift.Tests.returnASI
#print axioms JsProof.Test262.PromiseLift.Tests.subclass
#print axioms JsProof.Test262.PromiseLift.Tests.badExecutorArity
#print axioms JsProof.Test262.PromiseLift.Tests.badConstructorArity
#print axioms JsProof.Test262.PromiseLift.Tests.badKind
#print axioms JsProof.Test262.PromiseLift.Tests.missingSuper
#print axioms JsProof.Test262.PromiseLift.Tests.wrongSpecies
#print axioms JsProof.Test262.PromiseLift.Tests.pairCatch
#print axioms JsProof.Test262.PromiseLift.Tests.pairFinally
#print axioms JsProof.Test262.PromiseLift.Tests.wrongCatch
#print axioms JsProof.Test262.PromiseLift.Tests.wrongFinally
#print axioms JsProof.Test262.PromiseLift.Tests.freshObjects
#print axioms JsProof.Test262.PromiseLift.Tests.wrongArgs
#print axioms JsProof.Test262.PromiseLift.Tests.mutatedReturn
#print axioms JsProof.Test262.PromiseLift.Tests.receiverInstead
#print axioms JsProof.Test262.PromiseLift.Tests.newRejected
#print axioms JsProof.Test262.PromiseLift.Tests.helperMissing
#print axioms JsProof.Test262.PromiseLift.Tests.helperUnexpected
#print axioms JsProof.Test262.PromiseLift.Tests.wrongWrapperName
#print axioms JsProof.Test262.PromiseLift.Tests.wrongWrapperArity
#print axioms JsProof.Test262.PromiseLift.Tests.wrongWrapperKind
#print axioms JsProof.Test262.PromiseLift.Tests.wrongWrapperError
#print axioms JsProof.Test262.PromiseLift.Tests.notInvoked
