import Test262StackProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackProxy.Tests

open JsProof.Values
open GlobalVisibility (ascii)
open ErrorRender (text)


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : approved .pair (.pair [] ⟨1,ascii "gOPD",ascii "stack"⟩
  {expectedDefinition [] with configurable := false} [] [] (expectedSet []) []) = false := by kernel_rfl
example : approved .around (.wrap [] ⟨1,ascii "gOPD",ascii "stack"⟩
  {expectedSet [] with visited := false}) = false := by kernel_rfl
example : approved .errors (.wrap [] ⟨1,ascii "gOPD",ascii "stack"⟩
  (expectedSet [])) = false := by kernel_rfl
example : P.apply (ops outer) 0 wrap (.object outer.proxy) (text []) = none := by kernel_rfl

example : inspect .errors "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var pA=new Proxy({},{defineProperty:function(){return false;},});assert.throws(TypeError,function(){set.call(pA,'T');},'x');var pB=new Proxy({stack:'z'},{set:function(){return false;},});assert.throws(TypeError,function(){set.call(pB,'T');},'x');" = some true := by kernel_rfl
example : inspect .errors "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;function Sentinel(){}var pA=new Proxy({},{getOwnPropertyDescriptor:function(){throw new Sentinel();},});assert.throws(Sentinel,function(){set.call(pA,'T');},'x');var pB=new Proxy({},{defineProperty:function(){throw new Sentinel();},});assert.throws(Sentinel,function(){set.call(pB,'T');},'x');var pC=new Proxy({stack:'z'},{set:function(){throw new Sentinel();},});assert.throws(Sentinel,function(){set.call(pC,'T');},'x');" = some true := by kernel_rfl
example : inspect .around "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var trapLog=[];var p=new Proxy(Error.prototype,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},set:function(t,key,value){trapLog.push(['set',key,value]);return true;}}));set.call(p,'P');assert(trapLog.length>=2,'n');assert.sameValue(trapLog[0][0],'gOPD','m');assert.sameValue(trapLog[0][1],'stack','m');var sawSet=false;for(var i=0;i<trapLog.length;++i){if(trapLog[i][0]==='set'){sawSet=true;assert.sameValue(trapLog[i][1],'stack','m');assert.sameValue(trapLog[i][2],'P','m');}}assert.sameValue(sawSet,true,'m');" = some true := by kernel_rfl
example : inspect .pair "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var trapLog=[];var target1={};var p1=new Proxy(target1,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},defineProperty:function(t,key,desc){trapLog.push(['define',key,desc]);return Reflect.defineProperty(t,key,desc);}},'X'));set.call(p1,'init');assert(trapLog.length>=2,'n');assert.sameValue(trapLog[0][0],'gOPD','m');assert.sameValue(trapLog[0][1],'stack','m');var lastDefine=null;for(var i=0;i<trapLog.length;++i){if(trapLog[i][0]==='define'){lastDefine=trapLog[i];}}assert.notSameValue(lastDefine,null,'a');assert.sameValue(lastDefine[1],'stack','m');var passedDesc=lastDefine[2];assert.sameValue(passedDesc.value,'init','m');assert.sameValue(passedDesc.writable,true,'m');assert.sameValue(passedDesc.enumerable,true,'m');assert.sameValue(passedDesc.configurable,true,'m');assert.sameValue('get' in passedDesc,false,'m');assert.sameValue('set' in passedDesc,false,'m');assert.sameValue(target1.stack,'init','m');var trapLog2=[];var target2={stack:'prior'};var p2=new Proxy(target2,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog2.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},set:function(t,key,value){trapLog2.push(['set',key,value]);t[key]=value;return true;}},'Y'));set.call(p2,'final');var sawSet=false;for(var j=0;j<trapLog2.length;++j){if(trapLog2[j][0]==='set'){sawSet=true;assert.sameValue(trapLog2[j][1],'stack','m');assert.sameValue(trapLog2[j][2],'final','m');}}assert.sameValue(sawSet,true,'m');assert.sameValue(target2.stack,'final','m');" = some true := by kernel_rfl
example : inspect .errors "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;function Sentinel(){}var pA=new Proxy({},{getOwnPropertyDescriptor:function(){throw\nnew Sentinel();},});assert.throws(Sentinel,function(){set.call(pA,'T');},'x');var pB=new Proxy({},{defineProperty:function(){throw new Sentinel();},});assert.throws(Sentinel,function(){set.call(pB,'T');},'x');var pC=new Proxy({stack:'z'},{set:function(){throw new Sentinel();},});assert.throws(Sentinel,function(){set.call(pC,'T');},'x');" = none := by kernel_rfl
example : inspect .errors "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var pA=new Proxy({},{defineProperty:function(){return/*\n*/false;},});assert.throws(TypeError,function(){set.call(pA,'T');},'x');var pB=new Proxy({stack:'z'},{set:function(){return false;},});assert.throws(TypeError,function(){set.call(pB,'T');},'x');" = none := by kernel_rfl
example : inspect .around "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var trapLog=[];var p=new Proxy(Error.prototype,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},set:function(t,key,value){trapLog.push(['set',key,value]);return true;}}));set.call(p,'P');assert(trapLog.length>=3,'n');assert.sameValue(trapLog[0][0],'gOPD','m');assert.sameValue(trapLog[0][1],'stack','m');var sawSet=false;for(var i=0;i<trapLog.length;++i){if(trapLog[i][0]==='set'){sawSet=true;assert.sameValue(trapLog[i][1],'stack','m');assert.sameValue(trapLog[i][2],'P','m');}}assert.sameValue(sawSet,true,'m');" = some false := by kernel_rfl
example : inspect .around "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var trapLog=[];var p=new Proxy(Error.prototype,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},set:function(t,key,value){trapLog.push(['set',key,value]);t[key]=value;return true;}}));set.call(p,'P');assert(trapLog.length>=2,'n');assert.sameValue(trapLog[0][0],'gOPD','m');assert.sameValue(trapLog[0][1],'stack','m');var sawSet=false;for(var i=0;i<trapLog.length;++i){if(trapLog[i][0]==='set'){sawSet=true;assert.sameValue(trapLog[i][1],'stack','m');assert.sameValue(trapLog[i][2],'P','m');}}assert.sameValue(sawSet,true,'m');" = none := by kernel_rfl
example : inspect .errors "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var pA=new Proxy({},{defineProperty:function(){return false;},});assert.throws(RangeError,function(){set.call(pA,'T');},'x');var pB=new Proxy({stack:'z'},{set:function(){return false;},});assert.throws(TypeError,function(){set.call(pB,'T');},'x');" = none := by kernel_rfl
example : inspect .pair "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var trapLog=[];var target1={};var p1=new Proxy(target1,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},defineProperty:function(t,key,desc){trapLog.push(['define',key,desc]);return Reflect.defineProperty(t,key,desc);}},'X'));set.call(p1,'init');assert(trapLog.length>=2,'n');assert.sameValue(trapLog[0][0],'gOPD','m');assert.sameValue(trapLog[0][1],'stack','m');var lastDefine=null;for(var i=0;i<trapLog.length;++i){if(trapLog[i][0]==='define'){lastDefine=trapLog[i];}}assert.notSameValue(lastDefine,null,'a');assert.sameValue(lastDefine[1],'stack','m');var passedDesc=lastDefine[2];assert.sameValue(passedDesc.value,'init','m');assert.sameValue(passedDesc.writable,true,'m');assert.sameValue(passedDesc.enumerable,true,'m');assert.sameValue(passedDesc.configurable,true,'m');assert.sameValue('get' in passedDesc,true,'m');assert.sameValue('set' in passedDesc,false,'m');assert.sameValue(target1.stack,'init','m');var trapLog2=[];var target2={stack:'prior'};var p2=new Proxy(target2,allowProxyTraps({getOwnPropertyDescriptor:function(t,key){trapLog2.push(['gOPD',key]);return Object.getOwnPropertyDescriptor(t,key);},set:function(t,key,value){trapLog2.push(['set',key,value]);t[key]=value;return true;}},'Y'));set.call(p2,'final');var sawSet=false;for(var j=0;j<trapLog2.length;++j){if(trapLog2[j][0]==='set'){sawSet=true;assert.sameValue(trapLog2[j][1],'stack','m');assert.sameValue(trapLog2[j][2],'final','m');}}assert.sameValue(sawSet,true,'m');assert.sameValue(target2.stack,'final','m');" = some false := by kernel_rfl

end JsProof.Test262.StackProxy.Tests

#print axioms JsProof.Test262.StackProxy.P.desc
#print axioms JsProof.Test262.StackProxy.P.route
#print axioms JsProof.Test262.StackProxy.P.step
#print axioms JsProof.Test262.StackProxy.P.invoke
#print axioms JsProof.Test262.StackProxy.P.apply
#print axioms JsProof.Test262.StackProxy.P.Branch
#print axioms JsProof.Test262.StackProxy.P.Applied
#print axioms JsProof.Test262.StackProxy.P.branch_iff
#print axioms JsProof.Test262.StackProxy.P.applied_iff
#print axioms JsProof.Test262.StackProxy.P.no_home_dispatch
#print axioms JsProof.Test262.StackProxy.P.exhausted
#print axioms JsProof.Test262.StackProxy.Event
#print axioms JsProof.Test262.StackProxy.History
#print axioms JsProof.Test262.StackProxy.World
#print axioms JsProof.Test262.StackProxy.record
#print axioms JsProof.Test262.StackProxy.inert
#print axioms JsProof.Test262.StackProxy.hooks
#print axioms JsProof.Test262.StackProxy.bool
#print axioms JsProof.Test262.StackProxy.bag
#print axioms JsProof.Test262.StackProxy.canonical
#print axioms JsProof.Test262.StackProxy.fromFields
#print axioms JsProof.Test262.StackProxy.packed
#print axioms JsProof.Test262.StackProxy.Inspection
#print axioms JsProof.Test262.StackProxy.inspected
#print axioms JsProof.Test262.StackProxy.base
#print axioms JsProof.Test262.StackProxy.push
#print axioms JsProof.Test262.StackProxy.plain
#print axioms JsProof.Test262.StackProxy.old
#print axioms JsProof.Test262.StackProxy.sentinel
#print axioms JsProof.Test262.StackProxy.sentinelProto
#print axioms JsProof.Test262.StackProxy.main
#print axioms JsProof.Test262.StackProxy.proto
#print axioms JsProof.Test262.StackProxy.withSentinel
#print axioms JsProof.Test262.StackProxy.instanceNode
#print axioms JsProof.Test262.StackProxy.raise
#print axioms JsProof.Test262.StackProxy.Caught
#print axioms JsProof.Test262.StackProxy.created
#print axioms JsProof.Test262.StackProxy.Action
#print axioms JsProof.Test262.StackProxy.Setup
#print axioms JsProof.Test262.StackProxy.Setup.owner
#print axioms JsProof.Test262.StackProxy.Setup.proxy
#print axioms JsProof.Test262.StackProxy.label
#print axioms JsProof.Test262.StackProxy.Setup.fn
#print axioms JsProof.Test262.StackProxy.Setup.handlers
#print axioms JsProof.Test262.StackProxy.begin
#print axioms JsProof.Test262.StackProxy.Setup.arity
#print axioms JsProof.Test262.StackProxy.enter
#print axioms JsProof.Test262.StackProxy.Setup.active
#print axioms JsProof.Test262.StackProxy.select
#print axioms JsProof.Test262.StackProxy.links
#print axioms JsProof.Test262.StackProxy.fresh
#print axioms JsProof.Test262.StackProxy.reflectOwn
#print axioms JsProof.Test262.StackProxy.report
#print axioms JsProof.Test262.StackProxy.redefine
#print axioms JsProof.Test262.StackProxy.edit
#print axioms JsProof.Test262.StackProxy.call
#print axioms JsProof.Test262.StackProxy.ops
#print axioms JsProof.Test262.StackProxy.invoke
#print axioms JsProof.Test262.StackProxy.invoke_iff
#print axioms JsProof.Test262.StackProxy.throughOwn
#print axioms JsProof.Test262.StackProxy.throughDefine
#print axioms JsProof.Test262.StackProxy.throughSet
#print axioms JsProof.Test262.StackProxy.setup
#print axioms JsProof.Test262.StackProxy.spawn
#print axioms JsProof.Test262.StackProxy.claim
#print axioms JsProof.Test262.StackProxy.a₀
#print axioms JsProof.Test262.StackProxy.a
#print axioms JsProof.Test262.StackProxy.left
#print axioms JsProof.Test262.StackProxy.b₀
#print axioms JsProof.Test262.StackProxy.b
#print axioms JsProof.Test262.StackProxy.Refused
#print axioms JsProof.Test262.StackProxy.refused
#print axioms JsProof.Test262.StackProxy.query₀
#print axioms JsProof.Test262.StackProxy.query
#print axioms JsProof.Test262.StackProxy.thrown
#print axioms JsProof.Test262.StackProxy.add₀
#print axioms JsProof.Test262.StackProxy.addOne
#print axioms JsProof.Test262.StackProxy.adding
#print axioms JsProof.Test262.StackProxy.put₀
#print axioms JsProof.Test262.StackProxy.putOne
#print axioms JsProof.Test262.StackProxy.Abrupt
#print axioms JsProof.Test262.StackProxy.earlyThrow
#print axioms JsProof.Test262.StackProxy.midRead
#print axioms JsProof.Test262.StackProxy.midThrow
#print axioms JsProof.Test262.StackProxy.endRead
#print axioms JsProof.Test262.StackProxy.endThrow
#print axioms JsProof.Test262.StackProxy.earlyFailure
#print axioms JsProof.Test262.StackProxy.defineFailure
#print axioms JsProof.Test262.StackProxy.setFailure
#print axioms JsProof.Test262.StackProxy.pushLength
#print axioms JsProof.Test262.StackProxy.spawnLength
#print axioms JsProof.Test262.StackProxy.allocatedInOrder
#print axioms JsProof.Test262.StackProxy.abrupt
#print axioms JsProof.Test262.StackProxy.outer
#print axioms JsProof.Test262.StackProxy.wrap
#print axioms JsProof.Test262.StackProxy.seen
#print axioms JsProof.Test262.StackProxy.after
#print axioms JsProof.Test262.StackProxy.done
#print axioms JsProof.Test262.StackProxy.reported
#print axioms JsProof.Test262.StackProxy.accepted
#print axioms JsProof.Test262.StackProxy.homeObject
#print axioms JsProof.Test262.StackProxy.homeSlot
#print axioms JsProof.Test262.StackProxy.Wrapped
#print axioms JsProof.Test262.StackProxy.wrapped
#print axioms JsProof.Test262.StackProxy.direct
#print axioms JsProof.Test262.StackProxy.compact
#print axioms JsProof.Test262.StackProxy.projected
#print axioms JsProof.Test262.StackProxy.single
#print axioms JsProof.Test262.StackProxy.initial
#print axioms JsProof.Test262.StackProxy.consulted
#print axioms JsProof.Test262.StackProxy.logDefine
#print axioms JsProof.Test262.StackProxy.updated
#print axioms JsProof.Test262.StackProxy.absent
#print axioms JsProof.Test262.StackProxy.defineYes
#print axioms JsProof.Test262.StackProxy.defineInvoke
#print axioms JsProof.Test262.StackProxy.defineLog
#print axioms JsProof.Test262.StackProxy.Created
#print axioms JsProof.Test262.StackProxy.createdData
#print axioms JsProof.Test262.StackProxy.snapshot
#print axioms JsProof.Test262.StackProxy.compressed
#print axioms JsProof.Test262.StackProxy.next
#print axioms JsProof.Test262.StackProxy.second
#print axioms JsProof.Test262.StackProxy.inspectedOld
#print axioms JsProof.Test262.StackProxy.logged
#print axioms JsProof.Test262.StackProxy.final
#print axioms JsProof.Test262.StackProxy.secondLog
#print axioms JsProof.Test262.StackProxy.readOld
#print axioms JsProof.Test262.StackProxy.writeYes
#print axioms JsProof.Test262.StackProxy.updateInvoke
#print axioms JsProof.Test262.StackProxy.onTarget
#print axioms JsProof.Test262.StackProxy.Updated
#print axioms JsProof.Test262.StackProxy.updatedBoth
#print axioms JsProof.Test262.StackProxy.Event.handler
#print axioms JsProof.Test262.StackProxy.Event.row
#print axioms JsProof.Test262.StackProxy.rows
#print axioms JsProof.Test262.StackProxy.starts
#print axioms JsProof.Test262.StackProxy.setterRow
#print axioms JsProof.Test262.StackProxy.setterRows
#print axioms JsProof.Test262.StackProxy.defineRow
#print axioms JsProof.Test262.StackProxy.sawSet
#print axioms JsProof.Test262.StackProxy.lastDefine
#print axioms JsProof.Test262.StackProxy.SetterLog
#print axioms JsProof.Test262.StackProxy.setterLog
#print axioms JsProof.Test262.StackProxy.around
#print axioms JsProof.Test262.StackProxy.Logs
#print axioms JsProof.Test262.StackProxy.logs
#print axioms JsProof.Test262.StackProxy.InitialCheck
#print axioms JsProof.Test262.StackProxy.InitialCheck.ok
#print axioms JsProof.Test262.StackProxy.InitialCheck.accept
#print axioms JsProof.Test262.StackProxy.SetterCheck
#print axioms JsProof.Test262.StackProxy.expectedSet
#print axioms JsProof.Test262.StackProxy.Definition
#print axioms JsProof.Test262.StackProxy.expectedDefinition
#print axioms JsProof.Test262.StackProxy.Mode
#print axioms JsProof.Test262.StackProxy.Program
#print axioms JsProof.Test262.StackProxy.Run
#print axioms JsProof.Test262.StackProxy.executed
#print axioms JsProof.Test262.StackProxy.Tests
#print axioms JsProof.Test262.StackProxy.approved
#print axioms JsProof.Test262.StackProxy.Observed
#print axioms JsProof.Test262.StackProxy.accepts
#print axioms JsProof.Test262.StackProxy.approved_iff
#print axioms JsProof.Test262.StackProxy.lexStep
#print axioms JsProof.Test262.StackProxy.scan
#print axioms JsProof.Test262.StackProxy.lex
#print axioms JsProof.Test262.StackProxy.proxy
#print axioms JsProof.Test262.StackProxy.sent
#print axioms JsProof.Test262.StackProxy.falseOrThrow
#print axioms JsProof.Test262.StackProxy.errorCall
#print axioms JsProof.Test262.StackProxy.errorTail
#print axioms JsProof.Test262.StackProxy.rejects
#print axioms JsProof.Test262.StackProxy.sudden
#print axioms JsProof.Test262.StackProxy.arrayHead
#print axioms JsProof.Test262.StackProxy.allow
#print axioms JsProof.Test262.StackProxy.append
#print axioms JsProof.Test262.StackProxy.ownTrap
#print axioms JsProof.Test262.StackProxy.defineTrap
#print axioms JsProof.Test262.StackProxy.setTrap
#print axioms JsProof.Test262.StackProxy.close
#print axioms JsProof.Test262.StackProxy.readString
#print axioms JsProof.Test262.StackProxy.readBool
#print axioms JsProof.Test262.StackProxy.atIndex
#print axioms JsProof.Test262.StackProxy.initialCheck
#print axioms JsProof.Test262.StackProxy.here
#print axioms JsProof.Test262.StackProxy.loop
#print axioms JsProof.Test262.StackProxy.watch
#print axioms JsProof.Test262.StackProxy.wrapRead
#print axioms JsProof.Test262.StackProxy.descField
#print axioms JsProof.Test262.StackProxy.contains
#print axioms JsProof.Test262.StackProxy.definition
#print axioms JsProof.Test262.StackProxy.readFirst
#print axioms JsProof.Test262.StackProxy.readSecond
#print axioms JsProof.Test262.StackProxy.both
#print axioms JsProof.Test262.StackProxy.parse
#print axioms JsProof.Test262.StackProxy.Pass
#print axioms JsProof.Test262.StackProxy.verified
#print axioms JsProof.Test262.StackProxy.Pass.replay
