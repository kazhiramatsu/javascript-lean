import Test262StackBorrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackBorrow.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .cross "var setA=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,'foo');var errB=new realmB.Error('xyz');assert.sameValue(Object.prototype.hasOwnProperty.call(errB,'stack'),false,'_');setA.call(errB,'hello');verifyProperty(errB,'stack',{value:'hello',writable:true,enumerable:true,configurable:true,});var plainB=new realmB.Object();setA.call(plainB,'world');verifyProperty(plainB,'stack',{value:'world',writable:true,enumerable:true,configurable:true,});var setB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,'stack').set;assert.sameValue(typeof setB,'function','F');assert.notSameValue(setA,setB,'foo');assert.throws(realmB.TypeError,function(){setA.call(realmB.Error.prototype,'foo');},'X');assert.throws(TypeError,function(){setA.call(Error.prototype,'bar');},'X');" = some true := by kernel_rfl
example : inspect .delete "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');set.call(err,'ABC');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),true,Ctor.name+'1');assert.sameValue(err.stack,'ABC',Ctor.name+'1');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof err.stack,'string',Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');}" = some true := by kernel_rfl
example : inspect .assign "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var plain=Object.create(Error.prototype);plain.stack='X';verifyProperty(plain,'stack',{value:'X',writable:true,enumerable:true,configurable:true,});for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.throws(TypeError,function(){err.stack=null;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=0;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=undefined;},Ctor.name+'Y');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');err.stack='A';assert.sameValue(err.stack,'A',Ctor.name+'1');}assert.throws(TypeError,function(){Error.prototype.stack='B';});" = some true := by kernel_rfl
example : inspect .cross "var setA=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var realmB=$262.createRealm().global;assert.notSameValue(Error.prototype,realmB.Error.prototype,'foo');var errB=new realmB.Error('xyz');assert.sameValue(Object.prototype.hasOwnProperty.call(errB,'stack'),false,'_');setA.call(errB,'hello');verifyProperty(errB,'stack',{value:'hello',writable:true,enumerable:true,configurable:true,});var plainB=new realmB.Object();setA.call(plainB,'world');verifyProperty(plainB,'stack',{value:'world',writable:true,enumerable:true,configurable:true,});var setB=Object.getOwnPropertyDescriptor(realmB.Error.prototype,'stack').set;assert.sameValue(typeof setB,'function','F');assert.notSameValue(setA,setB,'foo');assert.throws(TypeError,function(){setA.call(realmB.Error.prototype,'foo');},'X');assert.throws(TypeError,function(){setA.call(Error.prototype,'bar');},'X');" = none := by kernel_rfl
example : inspect .delete "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.sameValue(delete err.stack,false,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');set.call(err,'ABC');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),true,Ctor.name+'1');assert.sameValue(err.stack,'ABC',Ctor.name+'1');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof err.stack,'string',Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');}" = some false := by kernel_rfl
example : inspect .assign "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var plain=Object.create(Error.prototype);plain.stack='X';verifyProperty(plain,'stack',{value:'X',writable:true,enumerable:true,configurable:true,});for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.throws(TypeError,function(){err.stack=null;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=1;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=undefined;},Ctor.name+'Y');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');err.stack='A';assert.sameValue(err.stack,'A',Ctor.name+'1');}assert.throws(TypeError,function(){Error.prototype.stack='B';});" = none := by kernel_rfl
example : inspect .assign "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');set.call(err,'ABC');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),true,Ctor.name+'1');assert.sameValue(err.stack,'ABC',Ctor.name+'1');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof err.stack,'string',Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');}" = some false := by kernel_rfl
example : inspect .delete "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');set.call(err,'ABC');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),true,Ctor.name+'1');assert.sameValue(err.stack,'ABC',Ctor.name+'1');assert.sameValue(delete err.stack,true,Ctor.name+'1');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'1');assert.sameValue(typeof err.stack,'object',Ctor.name+'1');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');}" = some false := by kernel_rfl
example : inspect .assign "var get=Object.getOwnPropertyDescriptor(Error.prototype,'stack').get;var plain=Object.create(Error.prototype);plain.stack='X';verifyProperty(plain,'stack',{value:'X',writable:true,enumerable:true,configurable:true,});for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('x');assert.throws(TypeError,function(){err.stack=null;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=0;},Ctor.name+'Y');assert.throws(TypeError,function(){err.stack=undefined;},Ctor.name+'Y');assert.sameValue(typeof get.call(err),'string',Ctor.name+'1');err.stack='A';assert.sameValue(err.stack,'bad',Ctor.name+'1');}assert.throws(TypeError,function(){Error.prototype.stack='B';});" = some false := by kernel_rfl

end JsProof.Test262.StackBorrow.Tests

#print axioms JsProof.Test262.StackBorrow.typeCtor
#print axioms JsProof.Test262.StackBorrow.typeProto
#print axioms JsProof.Test262.StackBorrow.fault
#print axioms JsProof.Test262.StackBorrow.convert
#print axioms JsProof.Test262.StackBorrow.borrow
#print axioms JsProof.Test262.StackBorrow.dispatch
#print axioms JsProof.Test262.StackBorrow.caught
#print axioms JsProof.Test262.StackBorrow.distinctCtor
#print axioms JsProof.Test262.StackBorrow.caughtIn
#print axioms JsProof.Test262.StackBorrow.rejectedElsewhere
#print axioms JsProof.Test262.StackBorrow.Errors
#print axioms JsProof.Test262.StackBorrow.localError
#print axioms JsProof.Test262.StackBorrow.asForeign
#print axioms JsProof.Test262.StackBorrow.foreignError
#print axioms JsProof.Test262.StackBorrow.foreignPath
#print axioms JsProof.Test262.StackBorrow.Across
#print axioms JsProof.Test262.StackBorrow.across
#print axioms JsProof.Test262.StackBorrow.Assign
#print axioms JsProof.Test262.StackBorrow.inherited
#print axioms JsProof.Test262.StackBorrow.rejected
#print axioms JsProof.Test262.StackBorrow.accepted
#print axioms JsProof.Test262.StackBorrow.homeFailure
#print axioms JsProof.Test262.StackBorrow.headroom
#print axioms JsProof.Test262.StackBorrow.values
#print axioms JsProof.Test262.StackBorrow.Unchanged
#print axioms JsProof.Test262.StackBorrow.three
#print axioms JsProof.Test262.StackBorrow.Written
#print axioms JsProof.Test262.StackBorrow.written
#print axioms JsProof.Test262.StackBorrow.fake
#print axioms JsProof.Test262.StackBorrow.afterPlain
#print axioms JsProof.Test262.StackBorrow.writesPlain
#print axioms JsProof.Test262.StackBorrow.Restored
#print axioms JsProof.Test262.StackBorrow.restore
#print axioms JsProof.Test262.StackBorrow.Op
#print axioms JsProof.Test262.StackBorrow.Step
#print axioms JsProof.Test262.StackBorrow.Loop
#print axioms JsProof.Test262.StackBorrow.action
#print axioms JsProof.Test262.StackBorrow.throughout
#print axioms JsProof.Test262.StackBorrow.Mode
#print axioms JsProof.Test262.StackBorrow.Program
#print axioms JsProof.Test262.StackBorrow.Runs
#print axioms JsProof.Test262.StackBorrow.runs
#print axioms JsProof.Test262.StackBorrow.Tests
#print axioms JsProof.Test262.StackBorrow.approved
#print axioms JsProof.Test262.StackBorrow.Observed
#print axioms JsProof.Test262.StackBorrow.approved_iff
#print axioms JsProof.Test262.StackBorrow.lex
#print axioms JsProof.Test262.StackBorrow.thrown
#print axioms JsProof.Test262.StackBorrow.cross
#print axioms JsProof.Test262.StackBorrow.own
#print axioms JsProof.Test262.StackBorrow.remove
#print axioms JsProof.Test262.StackBorrow.deleteRead
#print axioms JsProof.Test262.StackBorrow.tryValue
#print axioms JsProof.Test262.StackBorrow.assigned
#print axioms JsProof.Test262.StackBorrow.parse
#print axioms JsProof.Test262.StackBorrow.Pass
#print axioms JsProof.Test262.StackBorrow.verified
#print axioms JsProof.Test262.StackBorrow.Pass.replay
