import Test262StackNative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackNative.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : ErrorIdentity.kinds.length = 9 := by kernel_rfl
example : Instances := instances
example : Prototypes := prototypes
example : (Args.one 7 6).args = [.object 7,ErrorRender.text sample] := by rfl
example : (Args.two 11 12).args = [.object 11,.object 12,ErrorRender.text sample] := by rfl
example : ((Args.one 7 6).object 9).own (GlobalVisibility.varKey "errors") =
    some (.data (.object 9) true false true) := by rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('ok');Object.defineProperty(err,'stack',{value:'mine',writable:true,enumerable:true,configurable:true,});assert.sameValue(err.stack,'mine',Ctor.name+'!');assert.sameValue(typeof get.call(err),'string',Ctor.name+'!');}" = some true := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var protoErr=new Ctor('ok');var o={__proto__:protoErr};assert.sameValue(get.call(o),undefined,Ctor.name+'!');assert.sameValue(o.stack,undefined,Ctor.name+'!');assert.sameValue(typeof get.call(protoErr),'string',Ctor.name+'!');}" = some true := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true),makeNativeError(Ctor,false)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];var err2=errors[i][2];assert.sameValue(typeof get.call(err),'string',name+'!');assert.sameValue(typeof err.stack,'string',name+'!');assert.sameValue(typeof get.call(err2),'string',name+'!');assert.sameValue(typeof get.call(err),'string',name+'!');}" = some true := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];prototypes.push([Ctor.name+'.prototype',Ctor.prototype]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(get.call(proto),undefined,label);}assert.sameValue(Error.prototype.stack,undefined,'prototype');" = some true := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;function NotAnError(){}for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var e=Reflect.construct(Ctor,['hey'],NotAnError);assert.sameValue(Object.getPrototypeOf(e),NotAnError.prototype,Ctor.name+'!');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(e.stack,undefined,Ctor.name+'!');}" = some true := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var Sub=class extends Ctor{};var e=new Sub('ok');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(typeof e.stack,'string',Ctor.name+'!');}" = some true := by kernel_rfl
example : inspect false "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;function NotAnError(){}for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var e=Reflect.construct(Ctor,['hey'],NotAnError);assert.sameValue(Object.getPrototypeOf(e),NotAnError.prototype,Ctor.name+'!');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(e.stack,undefined,Ctor.name+'!');}" = some false := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('ok');Object.defineProperty(err,'stack',{value:'other',writable:true,enumerable:true,configurable:true,});assert.sameValue(err.stack,'mine',Ctor.name+'!');assert.sameValue(typeof get.call(err),'string',Ctor.name+'!');}" = some false := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('ok');Object.defineProperty(err,'stack',{value:'mine',writable:false,enumerable:true,configurable:true,});assert.sameValue(err.stack,'mine',Ctor.name+'!');assert.sameValue(typeof get.call(err),'string',Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var protoErr=new Ctor('ok');var o={__proto__:protoErr};assert.sameValue(get.call(o),undefined,Ctor.name+'!');assert.sameValue(protoErr.stack,undefined,Ctor.name+'!');assert.sameValue(typeof get.call(protoErr),'string',Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var protoErr=new Ctor('ok');var o={__proto__:protoErr};assert.sameValue(get.call(protoErr),undefined,Ctor.name+'!');assert.sameValue(o.stack,undefined,Ctor.name+'!');assert.sameValue(typeof get.call(protoErr),'string',Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true),makeNativeError(Ctor,true)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];var err2=errors[i][2];assert.sameValue(typeof get.call(err),'string',name+'!');assert.sameValue(typeof err.stack,'string',name+'!');assert.sameValue(typeof get.call(err2),'string',name+'!');assert.sameValue(typeof get.call(err),'string',name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true),makeNativeError(Ctor,false)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];var err2=errors[i][0];assert.sameValue(typeof get.call(err),'string',name+'!');assert.sameValue(typeof err.stack,'string',name+'!');assert.sameValue(typeof get.call(err2),'string',name+'!');assert.sameValue(typeof get.call(err),'string',name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var errors=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];errors.push([Ctor.name,makeNativeError(Ctor,true),makeNativeError(Ctor,false)]);}for(var i=0;i<errors.length;++i){var name=errors[i][0];var err=errors[i][1];var err2=errors[i][2];assert.sameValue(typeof get.call(err),'object',name+'!');assert.sameValue(typeof err.stack,'string',name+'!');assert.sameValue(typeof get.call(err2),'string',name+'!');assert.sameValue(typeof get.call(err),'string',name+'!');}" = some false := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;var prototypes=[];for(var i=0;i<allErrorConstructors.length;++i){var Ctor=allErrorConstructors[i];prototypes.push([Ctor.name+'.prototype',Ctor]);}for(var i=0;i<prototypes.length;++i){var label=prototypes[i][0];var proto=prototypes[i][1];assert.sameValue(get.call(proto),undefined,label);}assert.sameValue(Error.prototype.stack,undefined,'prototype');" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;function NotAnError(){}for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var e=Reflect.construct(Ctor,['hey'],Ctor);assert.sameValue(Object.getPrototypeOf(e),NotAnError.prototype,Ctor.name+'!');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(e.stack,undefined,Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;function NotAnError(){}for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var e=Reflect.construct(Ctor,['hey'],NotAnError);assert.sameValue(Object.getPrototypeOf(e),Ctor.prototype,Ctor.name+'!');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(e.stack,undefined,Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var Sub=class extends Error{};var e=new Sub('ok');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(typeof e.stack,'string',Ctor.name+'!');}" = none := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var Sub=class extends Ctor{};var e=new Sub('ok');assert.sameValue(typeof get.call(e),'object',Ctor.name+'!');assert.sameValue(typeof e.stack,'string',Ctor.name+'!');}" = some false := by kernel_rfl
example : inspect true "var get=Object.getOwnPropertyDescriptor(Error.prototype,\"stack\").get;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var Sub=class extends Ctor{};var e=new Sub('ok');assert.sameValue(typeof get.call(e),'string',Ctor.name+'!');assert.sameValue(typeof e.stack,'string',Ctor.name+'!');}x();" = none := by kernel_rfl

end JsProof.Test262.StackNative.Tests

#print axioms JsProof.Test262.StackNative.Extends
#print axioms JsProof.Test262.StackNative.Extends.refl
#print axioms JsProof.Test262.StackNative.Extends.trans
#print axioms JsProof.Test262.StackNative.Extends.add
#print axioms JsProof.Test262.StackNative.frameEdit
#print axioms JsProof.Test262.StackNative.inheritStack
#print axioms JsProof.Test262.StackNative.hasString
#print axioms JsProof.Test262.StackNative.noString
#print axioms JsProof.Test262.StackNative.brandGet
#print axioms JsProof.Test262.StackNative.unbrandedGet
#print axioms JsProof.Test262.StackNative.keepLookup
#print axioms JsProof.Test262.StackNative.corePrototypes
#print axioms JsProof.Test262.StackNative.accessPrototypes
#print axioms JsProof.Test262.StackNative.array
#print axioms JsProof.Test262.StackNative.dense
#print axioms JsProof.Test262.StackNative.sample
#print axioms JsProof.Test262.StackNative.inner
#print axioms JsProof.Test262.StackNative.suppressed
#print axioms JsProof.Test262.StackNative.Args
#print axioms JsProof.Test262.StackNative.Args.kind
#print axioms JsProof.Test262.StackNative.Args.args
#print axioms JsProof.Test262.StackNative.Args.object
#print axioms JsProof.Test262.StackNative.Args.append
#print axioms JsProof.Test262.StackNative.Prepared
#print axioms JsProof.Test262.StackNative.MadeEnds
#print axioms JsProof.Test262.StackNative.available
#print axioms JsProof.Test262.StackNative.Consumed
#print axioms JsProof.Test262.StackNative.post
#print axioms JsProof.Test262.StackNative.consumed
#print axioms JsProof.Test262.StackNative.appended
#print axioms JsProof.Test262.StackNative.target
#print axioms JsProof.Test262.StackNative.target_default
#print axioms JsProof.Test262.StackNative.atPrototype
#print axioms JsProof.Test262.StackNative.reads
#print axioms JsProof.Test262.StackNative.prototype_chain
#print axioms JsProof.Test262.StackNative.attached
#print axioms JsProof.Test262.StackNative.Born
#print axioms JsProof.Test262.StackNative.born
#print axioms JsProof.Test262.StackNative.Pair
#print axioms JsProof.Test262.StackNative.createPair
#print axioms JsProof.Test262.StackNative.Entry
#print axioms JsProof.Test262.StackNative.Entry.array
#print axioms JsProof.Test262.StackNative.Entry.index
#print axioms JsProof.Test262.StackNative.Table
#print axioms JsProof.Test262.StackNative.Table.size
#print axioms JsProof.Test262.StackNative.Table.keeps
#print axioms JsProof.Test262.StackNative.Direct
#print axioms JsProof.Test262.StackNative.Check
#print axioms JsProof.Test262.StackNative.Pair.after
#print axioms JsProof.Test262.StackNative.Checked
#print axioms JsProof.Test262.StackNative.Table.observed
#print axioms JsProof.Test262.StackNative.table
#print axioms JsProof.Test262.StackNative.Accessed
#print axioms JsProof.Test262.StackNative.prototype
#print axioms JsProof.Test262.StackNative.Prototypes
#print axioms JsProof.Test262.StackNative.prototypes
#print axioms JsProof.Test262.StackNative.Instances
#print axioms JsProof.Test262.StackNative.instances
#print axioms JsProof.Test262.StackNative.child
#print axioms JsProof.Test262.StackNative.Inherited
#print axioms JsProof.Test262.StackNative.inherits
#print axioms JsProof.Test262.StackNative.define
#print axioms JsProof.Test262.StackNative.Shadow
#print axioms JsProof.Test262.StackNative.shadows
#print axioms JsProof.Test262.StackNative.subConstructor
#print axioms JsProof.Test262.StackNative.derived
#print axioms JsProof.Test262.StackNative.Subclass
#print axioms JsProof.Test262.StackNative.subclass
#print axioms JsProof.Test262.StackNative.custom
#print axioms JsProof.Test262.StackNative.p
#print axioms JsProof.Test262.StackNative.fn
#print axioms JsProof.Test262.StackNative.outside
#print axioms JsProof.Test262.StackNative.declared
#print axioms JsProof.Test262.StackNative.Foreign
#print axioms JsProof.Test262.StackNative.declared_ready
#print axioms JsProof.Test262.StackNative.Foreign.add
#print axioms JsProof.Test262.StackNative.ops
#print axioms JsProof.Test262.StackNative.collect
#print axioms JsProof.Test262.StackNative.allowed
#print axioms JsProof.Test262.StackNative.build
#print axioms JsProof.Test262.StackNative.redirect
#print axioms JsProof.Test262.StackNative.result
#print axioms JsProof.Test262.StackNative.reflected
#print axioms JsProof.Test262.StackNative.withArg
#print axioms JsProof.Test262.StackNative.Reflected
#print axioms JsProof.Test262.StackNative.reflectChecks
#print axioms JsProof.Test262.StackNative.Test
#print axioms JsProof.Test262.StackNative.Test.Ready
#print axioms JsProof.Test262.StackNative.Test.initial
#print axioms JsProof.Test262.StackNative.Step
#print axioms JsProof.Test262.StackNative.Loop
#print axioms JsProof.Test262.StackNative.one
#print axioms JsProof.Test262.StackNative.all
#print axioms JsProof.Test262.StackNative.Executes
#print axioms JsProof.Test262.StackNative.runs
#print axioms JsProof.Test262.StackNative.Program
#print axioms JsProof.Test262.StackNative.check
#print axioms JsProof.Test262.StackNative.accepted
#print axioms JsProof.Test262.StackNative.Run
#print axioms JsProof.Test262.StackNative.executed
#print axioms JsProof.Test262.StackNative.approved
#print axioms JsProof.Test262.StackNative.Observed
#print axioms JsProof.Test262.StackNative.accepted_iff
#print axioms JsProof.Test262.StackNative.approved_iff
#print axioms JsProof.Test262.StackNative.lex
#print axioms JsProof.Test262.StackNative.direct
#print axioms JsProof.Test262.StackNative.member
#print axioms JsProof.Test262.StackNative.stringCheck
#print axioms JsProof.Test262.StackNative.tagCheck
#print axioms JsProof.Test262.StackNative.missing
#print axioms JsProof.Test262.StackNative.newError
#print axioms JsProof.Test262.StackNative.last
#print axioms JsProof.Test262.StackNative.shadow
#print axioms JsProof.Test262.StackNative.inheritRead
#print axioms JsProof.Test262.StackNative.subRead
#print axioms JsProof.Test262.StackNative.ordinary
#print axioms JsProof.Test262.StackNative.reflectedRead
#print axioms JsProof.Test262.StackNative.tableHead
#print axioms JsProof.Test262.StackNative.again
#print axioms JsProof.Test262.StackNative.index
#print axioms JsProof.Test262.StackNative.prototypeRead
#print axioms JsProof.Test262.StackNative.rowCheck
#print axioms JsProof.Test262.StackNative.instanceRead
#print axioms JsProof.Test262.StackNative.parse
#print axioms JsProof.Test262.StackNative.Pass
#print axioms JsProof.Test262.StackNative.verified
#print axioms JsProof.Test262.StackNative.Pass.replay
