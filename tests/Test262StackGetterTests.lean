import Test262StackGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackGetter.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : origins.length = 16 := by rfl
example (h : StackAccess.Store) (r : StackAccess.Render) (x : StackAccess.V) :
    call .local_ r h x = call .foreign r h x := by rw [apply,apply]
example : Trap.proxy ≠ Trap.target := by decide

example : inspect .foreign "var getA=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,\"probe\");var errB=new realmB.Error(\"over\");assert.sameValue(typeof getA.call(errB),\"string\",\"probe\");var plainB=new realmB.Object();assert.sameValue(getA.call(plainB),undefined,\"probe\");assert.sameValue(getA.call(realmB.Error.prototype),undefined,\"probe\");var getB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,\"stack\").get;assert.sameValue(typeof getB,\"function\",\"probe\");assert.notSameValue(getA,getB,\"probe\");var errA=new Error(\"back\");assert.sameValue(typeof getB.call(errA),\"string\",\"probe\");" = some true := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = some true := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return Reflect.get(t,key,receiver);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,1,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");" = some true := by kernel_rfl
example : inspect .plain "var getA=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,\"probe\");var errB=new realmB.Error(\"over\");assert.sameValue(typeof getA.call(errB),\"string\",\"probe\");var plainB=new realmB.Object();assert.sameValue(getA.call(plainB),undefined,\"probe\");assert.sameValue(getA.call(realmB.Error.prototype),undefined,\"probe\");var getB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,\"stack\").get;assert.sameValue(typeof getB,\"function\",\"probe\");assert.notSameValue(getA,getB,\"probe\");var errA=new Error(\"back\");assert.sameValue(typeof getB.call(errA),\"string\",\"probe\");" = some false := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = some false := by kernel_rfl
example : inspect .foreign "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return Reflect.get(t,key,receiver);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,1,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");" = some false := by kernel_rfl
example : inspect .foreign "var getA=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,\"probe\");var errB=new realmB.Error(\"over\");assert.sameValue(typeof getB.call(errB),\"string\",\"probe\");var plainB=new realmB.Object();assert.sameValue(getA.call(plainB),undefined,\"probe\");assert.sameValue(getA.call(realmB.Error.prototype),undefined,\"probe\");var getB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,\"stack\").get;assert.sameValue(typeof getB,\"function\",\"probe\");assert.notSameValue(getA,getB,\"probe\");var errA=new Error(\"back\");assert.sameValue(typeof getB.call(errA),\"string\",\"probe\");" = none := by kernel_rfl
example : inspect .foreign "var getA=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,\"probe\");var errB=new realmB.Error(\"over\");assert.sameValue(typeof getA.call(errB),\"string\",\"probe\");var plainB=new realmB.Object();assert.sameValue(getA.call(plainB),undefined,\"probe\");assert.sameValue(getA.call(realmB.Error.prototype),undefined,\"probe\");var getB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,\"stack\").get;assert.sameValue(typeof getB,\"string\",\"probe\");assert.notSameValue(getA,getB,\"probe\");var errA=new Error(\"back\");assert.sameValue(typeof getB.call(errA),\"string\",\"probe\");" = some false := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){run();}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/g],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){boom();})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int16Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(get.call(value),undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .plain "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var receivers=[['base',{}],['base',{__proto__:null}],['base',[]],['base',function(){}],['base',/re/],['base',new Date()],['base',new Boolean(true)],['base',new Number(0)],['base',new String('')],typeof ArrayBuffer==='undefined'?null:['another',new ArrayBuffer(0)],typeof Map==='undefined'?null:['another',new Map()],typeof Set==='undefined'?null:['another',new Set()],typeof WeakMap==='undefined'?null:['another',new WeakMap()],typeof WeakSet==='undefined'?null:['another',new WeakSet()],typeof Promise==='undefined'?null:['another',new Promise(function(){})],typeof Int8Array==='undefined'?null:['another',new Int8Array()]];for(var i=0;i<receivers.length;++i){if(!receivers[i]) continue;var label=receivers[i][0];var value=receivers[i][1];assert.sameValue(value.stack,undefined,label);}var fakeError=Object.create(Error.prototype);assert.sameValue(get.call(fakeError),undefined,\"probe\");var fakeErrorWithStack=Object.create(Error.prototype);Object.defineProperty(fakeErrorWithStack,'stack',{value:'alt',writable:true,enumerable:true,configurable:true});assert.sameValue(get.call(fakeErrorWithStack),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return\nReflect.get(t,key,receiver);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,1,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return Reflect.get(t,key,t);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,1,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");" = none := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return Reflect.get(t,key,receiver);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,2,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");" = some false := by kernel_rfl
example : inspect .proxy "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;assert.sameValue(get.call(new Proxy(new Error('first'),allowProxyTraps(null,'A'))),undefined,\"probe\");var stackTrapCalls=0;var pB=new Proxy(new Error('second'),allowProxyTraps({get:function(t,key,receiver){if(key==='stack'){stackTrapCalls+=1;}return Reflect.get(t,key,receiver);}},'B'));assert.sameValue(pB.stack,undefined,\"probe\");assert.sameValue(stackTrapCalls,1,\"probe\");assert.sameValue(get.call(new Proxy({},allowProxyTraps(null,'C'))),undefined,\"probe\");extra()" = none := by kernel_rfl

end JsProof.Test262.StackGetter.Tests

#print axioms JsProof.Test262.StackGetter.foreign
#print axioms JsProof.Test262.StackGetter.plainB
#print axioms JsProof.Test262.StackGetter.errorB
#print axioms JsProof.Test262.StackGetter.otherB
#print axioms JsProof.Test262.StackGetter.localA
#print axioms JsProof.Test262.StackGetter.call
#print axioms JsProof.Test262.StackGetter.apply
#print axioms JsProof.Test262.StackGetter.bCtor
#print axioms JsProof.Test262.StackGetter.ctor
#print axioms JsProof.Test262.StackGetter.foreignStable
#print axioms JsProof.Test262.StackGetter.Across
#print axioms JsProof.Test262.StackGetter.across
#print axioms JsProof.Test262.StackGetter.Origin
#print axioms JsProof.Test262.StackGetter.origins
#print axioms JsProof.Test262.StackGetter.Origin.view
#print axioms JsProof.Test262.StackGetter.Build
#print axioms JsProof.Test262.StackGetter.Build.length
#print axioms JsProof.Test262.StackGetter.Build.keeps
#print axioms JsProof.Test262.StackGetter.Build.skips
#print axioms JsProof.Test262.StackGetter.prepare
#print axioms JsProof.Test262.StackGetter.fake
#print axioms JsProof.Test262.StackGetter.Imposters
#print axioms JsProof.Test262.StackGetter.imposters
#print axioms JsProof.Test262.StackGetter.Plain
#print axioms JsProof.Test262.StackGetter.plain
#print axioms JsProof.Test262.StackGetter.Trap.plain
#print axioms JsProof.Test262.StackGetter.Trap.push
#print axioms JsProof.Test262.StackGetter.Trap.freshError
#print axioms JsProof.Test262.StackGetter.Trap.withFirst
#print axioms JsProof.Test262.StackGetter.Trap.counter
#print axioms JsProof.Test262.StackGetter.Trap.cell
#print axioms JsProof.Test262.StackGetter.Trap.beforeSecond
#print axioms JsProof.Test262.StackGetter.Trap.countAt
#print axioms JsProof.Test262.StackGetter.Trap.target
#print axioms JsProof.Test262.StackGetter.Trap.method
#print axioms JsProof.Test262.StackGetter.Trap.handler
#print axioms JsProof.Test262.StackGetter.Trap.proxy
#print axioms JsProof.Test262.StackGetter.Trap.handlerBody
#print axioms JsProof.Test262.StackGetter.Trap.second
#print axioms JsProof.Test262.StackGetter.Trap.tick
#print axioms JsProof.Test262.StackGetter.Trap.final
#print axioms JsProof.Test262.StackGetter.Trap.hooks
#print axioms JsProof.Test262.StackGetter.Trap.forwarded
#print axioms JsProof.Test262.StackGetter.Trap.trapped
#print axioms JsProof.Test262.StackGetter.Trap.Checked
#print axioms JsProof.Test262.StackGetter.Trap.ticked
#print axioms JsProof.Test262.StackGetter.Trap.checked
#print axioms JsProof.Test262.StackGetter.scan
#print axioms JsProof.Test262.StackGetter.lex
#print axioms JsProof.Test262.StackGetter.Mode
#print axioms JsProof.Test262.StackGetter.Program
#print axioms JsProof.Test262.StackGetter.stringCheck
#print axioms JsProof.Test262.StackGetter.expectUndefined
#print axioms JsProof.Test262.StackGetter.different
#print axioms JsProof.Test262.StackGetter.protoB
#print axioms JsProof.Test262.StackGetter.callHead
#print axioms JsProof.Test262.StackGetter.callGet
#print axioms JsProof.Test262.StackGetter.realmHead
#print axioms JsProof.Test262.StackGetter.errB
#print axioms JsProof.Test262.StackGetter.newPlain
#print axioms JsProof.Test262.StackGetter.otherAccessor
#print axioms JsProof.Test262.StackGetter.foreignRead
#print axioms JsProof.Test262.StackGetter.body
#print axioms JsProof.Test262.StackGetter.makeTokens
#print axioms JsProof.Test262.StackGetter.featureRow
#print axioms JsProof.Test262.StackGetter.nextRow
#print axioms JsProof.Test262.StackGetter.inputs
#print axioms JsProof.Test262.StackGetter.takeItem
#print axioms JsProof.Test262.StackGetter.visit
#print axioms JsProof.Test262.StackGetter.created
#print axioms JsProof.Test262.StackGetter.plainRead
#print axioms JsProof.Test262.StackGetter.newProxy
#print axioms JsProof.Test262.StackGetter.guards
#print axioms JsProof.Test262.StackGetter.noTrap
#print axioms JsProof.Test262.StackGetter.proxyError
#print axioms JsProof.Test262.StackGetter.trap
#print axioms JsProof.Test262.StackGetter.beginProxy
#print axioms JsProof.Test262.StackGetter.proxyRead
#print axioms JsProof.Test262.StackGetter.parse
#print axioms JsProof.Test262.StackGetter.approved
#print axioms JsProof.Test262.StackGetter.Observed
#print axioms JsProof.Test262.StackGetter.approved_iff
#print axioms JsProof.Test262.StackGetter.Pass
#print axioms JsProof.Test262.StackGetter.verified
#print axioms JsProof.Test262.StackGetter.Pass.replay
