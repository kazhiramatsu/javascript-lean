import Test262StackData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackData.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');set.call(err,'alpha');assert.sameValue(err.stack,'alpha',Ctor.name+'?');verifyProperty(err,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});}" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');Object.defineProperty(err,'stack',{value:'init',writable:true,enumerable:false,configurable:false,});set.call(err,'alpha');verifyProperty(err,'stack',{value:'alpha',writable:true,enumerable:false,configurable:false,});}" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');Object.defineProperty(err,'stack',{value:'init',writable:false,enumerable:false,configurable:true,});assert.throws(TypeError,function(){set.call(err,'alpha');},Ctor.name+'!');verifyProperty(err,'stack',{value:'init',writable:false,enumerable:false,configurable:true,});var frozen=new Ctor('Z');Object.defineProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});Object.preventExtensions(frozen);assert.throws(TypeError,function(){set.call(frozen,'alpha');},Ctor.name+'!');verifyProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});}" = some true := by kernel_rfl
example : inspect false "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var nullProto={__proto__:null};set.call(nullProto,'alpha');verifyProperty(nullProto,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});" = some true := by kernel_rfl
example : inspect false "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var plain={};set.call(plain,'alpha');verifyProperty(plain,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});var arr=[];set.call(arr,'alpha');verifyProperty(arr,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});var fn=function(){};set.call(fn,'alpha');verifyProperty(fn,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});var fakeError=Object.create(Error.prototype);set.call(fakeError,'alpha');verifyProperty(fakeError,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var nullProto={__proto__:null};set.call(nullProto,'alpha');verifyProperty(nullProto,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});" = some false := by kernel_rfl
example : inspect false "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var nullProto={prototype:null};set.call(nullProto,'alpha');verifyProperty(nullProto,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});" = none := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');set.call(err,'alpha');assert.sameValue(err.stack,'wrong',Ctor.name+'?');verifyProperty(err,'stack',{value:'alpha',writable:true,enumerable:true,configurable:true,});}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');Object.defineProperty(err,'stack',{value:'init',writable:true,enumerable:true,configurable:false,});set.call(err,'alpha');verifyProperty(err,'stack',{value:'alpha',writable:true,enumerable:false,configurable:false,});}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');Object.defineProperty(err,'stack',{value:'init',writable:true,enumerable:false,configurable:true,});assert.throws(TypeError,function(){set.call(err,'alpha');},Ctor.name+'!');verifyProperty(err,'stack',{value:'init',writable:false,enumerable:false,configurable:true,});var frozen=new Ctor('Z');Object.defineProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});Object.preventExtensions(frozen);assert.throws(TypeError,function(){set.call(frozen,'alpha');},Ctor.name+'!');verifyProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('Z');Object.defineProperty(err,'stack',{value:'init',writable:false,enumerable:false,configurable:true,});assert.throws(TypeError,function(){set.call(err,'alpha');},Ctor.name+'!');verifyProperty(err,'stack',{value:'init',writable:false,enumerable:false,configurable:true,});var frozen=new Ctor('Z');Object.defineProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});assert.throws(TypeError,function(){set.call(frozen,'alpha');},Ctor.name+'!');verifyProperty(frozen,'stack',{value:'init',writable:false,enumerable:false,configurable:false,});}" = none := by kernel_rfl

end JsProof.Test262.StackData.Tests

#print axioms JsProof.Test262.StackData.Parents
#print axioms JsProof.Test262.StackData.Parents.edited
#print axioms JsProof.Test262.StackData.Parents.finish
#print axioms JsProof.Test262.StackData.Enumerated
#print axioms JsProof.Test262.StackData.enumerate
#print axioms JsProof.Test262.StackData.root
#print axioms JsProof.Test262.StackData.up
#print axioms JsProof.Test262.StackData.ancestor
#print axioms JsProof.Test262.StackData.rootOf
#print axioms JsProof.Test262.StackData.toHome
#print axioms JsProof.Test262.StackData.basic
#print axioms JsProof.Test262.StackData.slot
#print axioms JsProof.Test262.StackData.restored
#print axioms JsProof.Test262.StackData.cleaned
#print axioms JsProof.Test262.StackData.Wrote
#print axioms JsProof.Test262.StackData.Deleted
#print axioms JsProof.Test262.StackData.Check
#print axioms JsProof.Test262.StackData.overwrite
#print axioms JsProof.Test262.StackData.original
#print axioms JsProof.Test262.StackData.probeWrite
#print axioms JsProof.Test262.StackData.probe
#print axioms JsProof.Test262.StackData.push
#print axioms JsProof.Test262.StackData.pushed
#print axioms JsProof.Test262.StackData.dropped
#print axioms JsProof.Test262.StackData.reset
#print axioms JsProof.Test262.StackData.installed
#print axioms JsProof.Test262.StackData.Round
#print axioms JsProof.Test262.StackData.trip
#print axioms JsProof.Test262.StackData.Spec
#print axioms JsProof.Test262.StackData.Spec.fresh
#print axioms JsProof.Test262.StackData.Spec.replaced
#print axioms JsProof.Test262.StackData.Spec.slot
#print axioms JsProof.Test262.StackData.Spec.Observe
#print axioms JsProof.Test262.StackData.Spec.attempt
#print axioms JsProof.Test262.StackData.Spec.after
#print axioms JsProof.Test262.StackData.replaced
#print axioms JsProof.Test262.StackData.prevent
#print axioms JsProof.Test262.StackData.Prevented
#print axioms JsProof.Test262.StackData.prepare
#print axioms JsProof.Test262.StackData.Existing
#print axioms JsProof.Test262.StackData.existing
#print axioms JsProof.Test262.StackData.Origin
#print axioms JsProof.Test262.StackData.Origin.view
#print axioms JsProof.Test262.StackData.ordinaryArray
#print axioms JsProof.Test262.StackData.Origin.parent
#print axioms JsProof.Test262.StackData.One
#print axioms JsProof.Test262.StackData.Request
#print axioms JsProof.Test262.StackData.Tested
#print axioms JsProof.Test262.StackData.one
#print axioms JsProof.Test262.StackData.Sequence
#print axioms JsProof.Test262.StackData.sequence
#print axioms JsProof.Test262.StackData.Matches
#print axioms JsProof.Test262.StackData.matchesAll
#print axioms JsProof.Test262.StackData.matches_iff
#print axioms JsProof.Test262.StackData.Change
#print axioms JsProof.Test262.StackData.Change.Matches
#print axioms JsProof.Test262.StackData.Change.accepts
#print axioms JsProof.Test262.StackData.Change.accepts_iff
#print axioms JsProof.Test262.StackData.Test
#print axioms JsProof.Test262.StackData.Action
#print axioms JsProof.Test262.StackData.Loop
#print axioms JsProof.Test262.StackData.action
#print axioms JsProof.Test262.StackData.across
#print axioms JsProof.Test262.StackData.Test.Matches
#print axioms JsProof.Test262.StackData.Test.accepts
#print axioms JsProof.Test262.StackData.Test.accepts_iff
#print axioms JsProof.Test262.StackData.Program
#print axioms JsProof.Test262.StackData.approved
#print axioms JsProof.Test262.StackData.Observed
#print axioms JsProof.Test262.StackData.approved_iff
#print axioms JsProof.Test262.StackData.lex
#print axioms JsProof.Test262.StackData.descriptor
#print axioms JsProof.Test262.StackData.valueHead
#print axioms JsProof.Test262.StackData.readSpec
#print axioms JsProof.Test262.StackData.verify
#print axioms JsProof.Test262.StackData.define
#print axioms JsProof.Test262.StackData.sent
#print axioms JsProof.Test262.StackData.oneArg
#print axioms JsProof.Test262.StackData.begin
#print axioms JsProof.Test262.StackData.other
#print axioms JsProof.Test262.StackData.bare
#print axioms JsProof.Test262.StackData.rejected
#print axioms JsProof.Test262.StackData.failed
#print axioms JsProof.Test262.StackData.changed
#print axioms JsProof.Test262.StackData.fresh
#print axioms JsProof.Test262.StackData.parse
#print axioms JsProof.Test262.StackData.Pass
#print axioms JsProof.Test262.StackData.verified
#print axioms JsProof.Test262.StackData.Pass.replay
