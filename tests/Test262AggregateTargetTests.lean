import Test262AggregateTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AggregateTarget.Tests

open JsProof.Values
open AggregateFields (p)


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : choose (.symbol 7) = p := by kernel_rfl
example : choose (.object 3) ≠ p := by decide
example : approved false .standard = true := by kernel_rfl
example : inspect false "var obj=AggregateError([],'custom');assert.sameValue(Object.getPrototypeOf(obj),AggregateError.prototype);assert(obj instanceof AggregateError);" = some true := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);" = some true := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const value of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = some true := by kernel_rfl
example : inspect true "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);" = some false := by kernel_rfl
example : inspect false "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const value of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = some false := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,76);" = some false := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return\ncustom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);" = none := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return /*\n*/t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);" = none := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],custom);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);" = none := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function('');for (const value of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = none := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const value in values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = none := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const other of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = none := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const value of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(t===\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = none := by kernel_rfl
example : inspect true "const values=[undefined,null,31,false,true,Symbol(),'q',AggregateError.prototype,];const NewTarget=new Function();for (const value of values) {const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p==\"prototype\"){return value;} return t[p];}});const error=Reflect.construct(AggregateError,[[]],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);}" = none := by kernel_rfl
example : inspect false "var obj=AggregateError([],'custom');assert.sameValue(Object.getPrototypeOf(obj),AggregateError.prototype);assert(AggregateError instanceof AggregateError);" = none := by kernel_rfl
example : inspect false "var custom={x:77};var newt=new Proxy(function(){},{get(t,p){if(p===\"prototype\"){return custom;} return t[p];}});var obj=Reflect.construct(AggregateError,[[]],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,77);void 0;" = none := by kernel_rfl

end JsProof.Test262.AggregateTarget.Tests

#print axioms JsProof.Test262.AggregateTarget.getKey
#print axioms JsProof.Test262.AggregateTarget.targetObject
#print axioms JsProof.Test262.AggregateTarget.handlerObject
#print axioms JsProof.Test262.AggregateTarget.Sites
#print axioms JsProof.Test262.AggregateTarget.Sites.hooks
#print axioms JsProof.Test262.AggregateTarget.Installed
#print axioms JsProof.Test262.AggregateTarget.Read
#print axioms JsProof.Test262.AggregateTarget.read
#print axioms JsProof.Test262.AggregateTarget.chain
#print axioms JsProof.Test262.AggregateTarget.choose
#print axioms JsProof.Test262.AggregateTarget.Chosen
#print axioms JsProof.Test262.AggregateTarget.choose_iff
#print axioms JsProof.Test262.AggregateTarget.unique
#print axioms JsProof.Test262.AggregateTarget.number
#print axioms JsProof.Test262.AggregateTarget.custom
#print axioms JsProof.Test262.AggregateTarget.payload
#print axioms JsProof.Test262.AggregateTarget.push
#print axioms JsProof.Test262.AggregateTarget.size
#print axioms JsProof.Test262.AggregateTarget.parent
#print axioms JsProof.Test262.AggregateTarget.target
#print axioms JsProof.Test262.AggregateTarget.functionPrototype
#print axioms JsProof.Test262.AggregateTarget.start
#print axioms JsProof.Test262.AggregateTarget.World
#print axioms JsProof.Test262.AggregateTarget.first
#print axioms JsProof.Test262.AggregateTarget.World.keep
#print axioms JsProof.Test262.AggregateTarget.oneArg
#print axioms JsProof.Test262.AggregateTarget.getter
#print axioms JsProof.Test262.AggregateTarget.added
#print axioms JsProof.Test262.AggregateTarget.owned
#print axioms JsProof.Test262.AggregateTarget.wrapper
#print axioms JsProof.Test262.AggregateTarget.inside
#print axioms JsProof.Test262.AggregateTarget.input
#print axioms JsProof.Test262.AggregateTarget.sites
#print axioms JsProof.Test262.AggregateTarget.Supplied
#print axioms JsProof.Test262.AggregateTarget.supplied
#print axioms JsProof.Test262.AggregateTarget.instanceObject
#print axioms JsProof.Test262.AggregateTarget.created
#print axioms JsProof.Test262.AggregateTarget.output
#print axioms JsProof.Test262.AggregateTarget.Created
#print axioms JsProof.Test262.AggregateTarget.create
#print axioms JsProof.Test262.AggregateTarget.newId
#print axioms JsProof.Test262.AggregateTarget.post
#print axioms JsProof.Test262.AggregateTarget.Constructed
#print axioms JsProof.Test262.AggregateTarget.construct
#print axioms JsProof.Test262.AggregateTarget.inherited
#print axioms JsProof.Test262.AggregateTarget.active
#print axioms JsProof.Test262.AggregateTarget.parentOf
#print axioms JsProof.Test262.AggregateTarget.instanceOps
#print axioms JsProof.Test262.AggregateTarget.member
#print axioms JsProof.Test262.AggregateTarget.Direct
#print axioms JsProof.Test262.AggregateTarget.direct
#print axioms JsProof.Test262.AggregateTarget.call_construct
#print axioms JsProof.Test262.AggregateTarget.default_invariant
#print axioms JsProof.Test262.AggregateTarget.Loop
#print axioms JsProof.Test262.AggregateTarget.loop_iff
#print axioms JsProof.Test262.AggregateTarget.Loop.progress
#print axioms JsProof.Test262.AggregateTarget.values
#print axioms JsProof.Test262.AggregateTarget.fallback
#print axioms JsProof.Test262.AggregateTarget.Custom
#print axioms JsProof.Test262.AggregateTarget.custom_iff
#print axioms JsProof.Test262.AggregateTarget.Program
#print axioms JsProof.Test262.AggregateTarget.Program.dynamic
#print axioms JsProof.Test262.AggregateTarget.approved
#print axioms JsProof.Test262.AggregateTarget.Observed
#print axioms JsProof.Test262.AggregateTarget.approved_iff
#print axioms JsProof.Test262.AggregateTarget.lex
#print axioms JsProof.Test262.AggregateTarget.proto
#print axioms JsProof.Test262.AggregateTarget.same
#print axioms JsProof.Test262.AggregateTarget.parentCheck
#print axioms JsProof.Test262.AggregateTarget.proxy
#print axioms JsProof.Test262.AggregateTarget.body
#print axioms JsProof.Test262.AggregateTarget.constructCall
#print axioms JsProof.Test262.AggregateTarget.customBody
#print axioms JsProof.Test262.AggregateTarget.loopBody
#print axioms JsProof.Test262.AggregateTarget.parse
#print axioms JsProof.Test262.AggregateTarget.Pass
#print axioms JsProof.Test262.AggregateTarget.verified
#print axioms JsProof.Test262.AggregateTarget.Pass.replay
