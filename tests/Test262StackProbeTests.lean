import Test262StackProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackProbe.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : (object .error [65]).own StackAccess.key = none := by rfl
example : keys (object .typeError []) = [] := by rfl
example : index [97] [[98],[99],[97]] = 2 := by kernel_rfl
example : Helper StackAccess.start (deleted StackAccess.start) := helper initial

example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor!==Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(err),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'function',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = some true := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = some true := by kernel_rfl
example : inspect .property "verifyPrimordialAccessorProperty(Error.prototype,'stack',{get:{name:'get stack',length:0},set:{name:'set stack',length:1},},{label:'trial'});" = some true := by kernel_rfl
example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .property "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor!==Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(err),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'function',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-2,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = none := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{ }',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=true;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign(err,{});assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = none := by kernel_rfl
example : inspect .names "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.keys(err).indexOf('stack'),-1,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyNames(err).indexOf('stack'),-1,Ctor.name+'#');var sawStack=false;for(var key in err){if (key==='stack') {sawStack=false;}}assert.sameValue(sawStack,false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.prototype.propertyIsEnumerable.call(Error.prototype,'stack'),false,Ctor.name+'#');assert.sameValue(JSON.stringify(err),'{}',Ctor.name+'#');var copy=Object.assign({},err);assert.sameValue(Object.prototype.hasOwnProperty.call(copy,'stack'),false,Ctor.name+'#');}" = none := by kernel_rfl
example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor===Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(err),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'function',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = none := by kernel_rfl
example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor!==Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(copy),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'function',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = none := by kernel_rfl
example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor!==Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(err),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'object',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .own "for(var i=0; i<nativeErrors.length; ++i){var Ctor=nativeErrors[i];var err=new Ctor('test');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),true,Ctor.name+'#');assert.sameValue(Object.getOwnPropertyDescriptor(err,'stack'),undefined,Ctor.name+'#');if(Ctor!==Error){assert.sameValue(Object.getOwnPropertyDescriptor(Object.getPrototypeOf(err),'stack'),undefined,Ctor.name+'#');}var desc=Object.getOwnPropertyDescriptor(Error.prototype,'stack');assert.notSameValue(desc,undefined,Ctor.name+'#');assert.sameValue(typeof desc.get,'function',Ctor.name+'#');assert.sameValue(typeof desc.set,'function',Ctor.name+'#');}" = some false := by kernel_rfl
example : inspect .property "verifyPrimordialAccessorProperty(Error.prototype,'stack',{get:{name:'get stack',length:0},set:{name:'set stack',length:0},},{label:'trial'});" = some false := by kernel_rfl
example : inspect .property "verifyPrimordialAccessorProperty(Error.prototype,'stack',{get:{name:'get stack',length:0},set:{name:'get stack',length:1},},{label:'trial'});" = some false := by kernel_rfl
example : inspect .property "verifyPrimordialAccessorProperty(Error.prototype,'stack',{get:{name:'get stack',length:0},set:{name:'set stack',length:1},},{restore:'trial'});" = none := by kernel_rfl
example : inspect .property "verifyPrimordialAccessorProperty(Error.prototype,'stack',{get:{name:'get stack',length:0},set:{name:'set stack',length:1},},{label:'trial'});sideEffect();" = none := by kernel_rfl

end JsProof.Test262.StackProbe.Tests

#print axioms JsProof.Test262.StackProbe.fields
#print axioms JsProof.Test262.StackProbe.address
#print axioms JsProof.Test262.StackProbe.constructor
#print axioms JsProof.Test262.StackProbe.object
#print axioms JsProof.Test262.StackProbe.data
#print axioms JsProof.Test262.StackProbe.message
#print axioms JsProof.Test262.StackProbe.group
#print axioms JsProof.Test262.StackProbe.group_order
#print axioms JsProof.Test262.StackProbe.Frame
#print axioms JsProof.Test262.StackProbe.initial
#print axioms JsProof.Test262.StackProbe.Frame.placed
#print axioms JsProof.Test262.StackProbe.Frame.root
#print axioms JsProof.Test262.StackProbe.Frame.proto
#print axioms JsProof.Test262.StackProbe.Frame.function
#print axioms JsProof.Test262.StackProbe.Frame.original
#print axioms JsProof.Test262.StackProbe.depth
#print axioms JsProof.Test262.StackProbe.Frame.find
#print axioms JsProof.Test262.StackProbe.own
#print axioms JsProof.Test262.StackProbe.Made
#print axioms JsProof.Test262.StackProbe.make
#print axioms JsProof.Test262.StackProbe.Made.lookup
#print axioms JsProof.Test262.StackProbe.home_names
#print axioms JsProof.Test262.StackProbe.keys
#print axioms JsProof.Test262.StackProbe.private_message
#print axioms JsProof.Test262.StackProbe.Walks
#print axioms JsProof.Test262.StackProbe.up
#print axioms JsProof.Test262.StackProbe.m
#print axioms JsProof.Test262.StackProbe.c
#print axioms JsProof.Test262.StackProbe.k
#print axioms JsProof.Test262.StackProbe.k_fresh
#print axioms JsProof.Test262.StackProbe.c_fresh
#print axioms JsProof.Test262.StackProbe.Frame.homeWalk
#print axioms JsProof.Test262.StackProbe.Frame.walk
#print axioms JsProof.Test262.StackProbe.Made.loop
#print axioms JsProof.Test262.StackProbe.Made.never
#print axioms JsProof.Test262.StackProbe.blank
#print axioms JsProof.Test262.StackProbe.Copied
#print axioms JsProof.Test262.StackProbe.copied
#print axioms JsProof.Test262.StackProbe.json
#print axioms JsProof.Test262.StackProbe.wrap
#print axioms JsProof.Test262.StackProbe.noHook
#print axioms JsProof.Test262.StackProbe.formatted
#print axioms JsProof.Test262.StackProbe.bag
#print axioms JsProof.Test262.StackProbe.current
#print axioms JsProof.Test262.StackProbe.desc
#print axioms JsProof.Test262.StackProbe.projected
#print axioms JsProof.Test262.StackProbe.Inspect
#print axioms JsProof.Test262.StackProbe.readonly
#print axioms JsProof.Test262.StackProbe.numberValue
#print axioms JsProof.Test262.StackProbe.alternate
#print axioms JsProof.Test262.StackProbe.FunctionChecks
#print axioms JsProof.Test262.StackProbe.function_checks
#print axioms JsProof.Test262.StackProbe.deleted
#print axioms JsProof.Test262.StackProbe.Helper
#print axioms JsProof.Test262.StackProbe.helper
#print axioms JsProof.Test262.StackProbe.OwnChecks
#print axioms JsProof.Test262.StackProbe.Made.own_checks
#print axioms JsProof.Test262.StackProbe.index
#print axioms JsProof.Test262.StackProbe.EnumChecks
#print axioms JsProof.Test262.StackProbe.Made.enum_checks
#print axioms JsProof.Test262.StackProbe.next
#print axioms JsProof.Test262.StackProbe.Each
#print axioms JsProof.Test262.StackProbe.visit
#print axioms JsProof.Test262.StackProbe.Mode
#print axioms JsProof.Test262.StackProbe.Program
#print axioms JsProof.Test262.StackProbe.approved
#print axioms JsProof.Test262.StackProbe.Observed
#print axioms JsProof.Test262.StackProbe.approved_iff
#print axioms JsProof.Test262.StackProbe.lex
#print axioms JsProof.Test262.StackProbe.loop
#print axioms JsProof.Test262.StackProbe.stk
#print axioms JsProof.Test262.StackProbe.endLabel
#print axioms JsProof.Test262.StackProbe.has
#print axioms JsProof.Test262.StackProbe.expected
#print axioms JsProof.Test262.StackProbe.missing
#print axioms JsProof.Test262.StackProbe.tag
#print axioms JsProof.Test262.StackProbe.ownRead
#print axioms JsProof.Test262.StackProbe.negative
#print axioms JsProof.Test262.StackProbe.enumRead
#print axioms JsProof.Test262.StackProbe.nativeRead
#print axioms JsProof.Test262.StackProbe.signature
#print axioms JsProof.Test262.StackProbe.property
#print axioms JsProof.Test262.StackProbe.parse
#print axioms JsProof.Test262.StackProbe.Pass
#print axioms JsProof.Test262.StackProbe.verified
#print axioms JsProof.Test262.StackProbe.Pass.replay
