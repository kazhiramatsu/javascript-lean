import Test262StackGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StackGuard.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : approved true (.integrity [] [] [] false true) = false := by kernel_rfl
example : approved true (.badInput true [0]) = true := by kernel_rfl
example : ((lex "get:function(){return\n'bad';},").toOption.bind (method "get")).isSome = false := by kernel_rfl
example : ((lex "get:function(){return 'ok';},").toOption.bind (method "get")).isSome = true := by kernel_rfl

example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('X');assert.throws(TypeError,function(){set.call(err);},Ctor.name);}" = some true := by kernel_rfl
example : inspect false "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('X');assert.throws(TypeError,function(){set.call(err);},Ctor.name);}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('X');assert.throws(TypeError,function(){set.call(err,1);},Ctor.name);}" = none := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var observed;var withSetter=new Ctor('1');Object.defineProperty(withSetter,'stack',{get:function(){return observed;},set:function(v){observed=v;},enumerable:false,configurable:true,});set.call(withSetter,'foo');assert.sameValue(observed,'foo',Ctor.name+'!');var withoutSetter=new Ctor('2');Object.defineProperty(withoutSetter,'stack',{get:function(){return 'B';},enumerable:false,configurable:true,});assert.throws(TypeError,function(){set.call(withoutSetter,'ignored');},Ctor.name+'x');}" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var observed;var withSetter=new Ctor('1');Object.defineProperty(withSetter,'stack',{get:function(){return observed;},set:function(v){observed=v;},enumerable:false,configurable:true,});set.call(withSetter,'foo');assert.sameValue(observed,'bar',Ctor.name+'!');var withoutSetter=new Ctor('2');Object.defineProperty(withoutSetter,'stack',{get:function(){return 'B';},enumerable:false,configurable:true,});assert.throws(TypeError,function(){set.call(withoutSetter,'ignored');},Ctor.name+'x');}" = some false := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var integrityLevels=[{name:'preventExtensions',fn:Object.preventExtensions},{name:'seal',fn:Object.seal},{name:'freeze',fn:Object.freeze}];for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];for(var j=0;j<integrityLevels.length;++j){var level=integrityLevels[j];var label=Ctor.name+'/'+level.name;var err=new Ctor('xx');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,label+'v');level.fn(err);assert.throws(TypeError,function(){set.call(err,'Hello');},label+'a');assert.sameValue(Object.prototype.hasOwnProperty.call(err,'stack'),false,label+'v');}}for(var k=0;k<integrityLevels.length;++k){var lvl=integrityLevels[k];var obj=lvl.fn({});assert.throws(TypeError,function(){set.call(obj,'world');},lvl.name+'x');}" = some true := by kernel_rfl
example : inspect true "var set=Object.getOwnPropertyDescriptor(Error.prototype,'stack').set;var coercible={toString:function(){return 'a';},valueOf:function(){return 'b';},};var badValues=[['0',undefined],['1',null],['2',true],['3',false],['4',1],['5',{}],['6',[]],['7',coercible],['8',new String('boxed')],typeof Symbol==='undefined'?null:['9',Symbol('s')],typeof BigInt==='undefined'?null:['10',BigInt(0)]];for(var i=0;i<nativeErrors.length;++i){var Ctor=nativeErrors[i];var err=new Ctor('new');for(var j=0;j<badValues.length;++j){if(!badValues[j])continue;var label=badValues[j][0];var value=badValues[j][1];assert.throws(TypeError,function(){set.call(err,value);},Ctor.name+'*'+label);}}" = some true := by kernel_rfl

end JsProof.Test262.StackGuard.Tests

#print axioms JsProof.Test262.StackGuard.protectedObject
#print axioms JsProof.Test262.StackGuard.changes
#print axioms JsProof.Test262.StackGuard.applied
#print axioms JsProof.Test262.StackGuard.absent
#print axioms JsProof.Test262.StackGuard.distinct_home
#print axioms JsProof.Test262.StackGuard.Blocked
#print axioms JsProof.Test262.StackGuard.stopped
#print axioms JsProof.Test262.StackGuard.plain
#print axioms JsProof.Test262.StackGuard.Protected
#print axioms JsProof.Test262.StackGuard.restrictOne
#print axioms JsProof.Test262.StackGuard.Levels
#print axioms JsProof.Test262.StackGuard.restrictAll
#print axioms JsProof.Test262.StackGuard.Hooks
#print axioms JsProof.Test262.StackGuard.P.Own
#print axioms JsProof.Test262.StackGuard.P.create
#print axioms JsProof.Test262.StackGuard.lookupOne
#print axioms JsProof.Test262.StackGuard.invoke
#print axioms JsProof.Test262.StackGuard.missing
#print axioms JsProof.Test262.StackGuard.forwardedThrow
#print axioms JsProof.Test262.StackGuard.observed
#print axioms JsProof.Test262.StackGuard.cell
#print axioms JsProof.Test262.StackGuard.env
#print axioms JsProof.Test262.StackGuard.opened
#print axioms JsProof.Test262.StackGuard.Scope
#print axioms JsProof.Test262.StackGuard.beginScope
#print axioms JsProof.Test262.StackGuard.Scope.alloc
#print axioms JsProof.Test262.StackGuard.assign
#print axioms JsProof.Test262.StackGuard.Scope.rebind
#print axioms JsProof.Test262.StackGuard.Scope.write
#print axioms JsProof.Test262.StackGuard.Scope.sees
#print axioms JsProof.Test262.StackGuard.Scope.edit
#print axioms JsProof.Test262.StackGuard.func
#print axioms JsProof.Test262.StackGuard.placed
#print axioms JsProof.Test262.StackGuard.Recorded
#print axioms JsProof.Test262.StackGuard.record
#print axioms JsProof.Test262.StackGuard.NoSetter
#print axioms JsProof.Test262.StackGuard.denied
#print axioms JsProof.Test262.StackGuard.bad
#print axioms JsProof.Test262.StackGuard.notString
#print axioms JsProof.Test262.StackGuard.Batch
#print axioms JsProof.Test262.StackGuard.rejects
#print axioms JsProof.Test262.StackGuard.invalid
#print axioms JsProof.Test262.StackGuard.Test
#print axioms JsProof.Test262.StackGuard.Test.Ready
#print axioms JsProof.Test262.StackGuard.Test.first
#print axioms JsProof.Test262.StackGuard.Step
#print axioms JsProof.Test262.StackGuard.Loop
#print axioms JsProof.Test262.StackGuard.single
#print axioms JsProof.Test262.StackGuard.across
#print axioms JsProof.Test262.StackGuard.Program
#print axioms JsProof.Test262.StackGuard.Program.code
#print axioms JsProof.Test262.StackGuard.Program.finished
#print axioms JsProof.Test262.StackGuard.Runs
#print axioms JsProof.Test262.StackGuard.runs
#print axioms JsProof.Test262.StackGuard.approved
#print axioms JsProof.Test262.StackGuard.Observed
#print axioms JsProof.Test262.StackGuard.approved_iff
#print axioms JsProof.Test262.StackGuard.lex
#print axioms JsProof.Test262.StackGuard.call
#print axioms JsProof.Test262.StackGuard.throwsCall
#print axioms JsProof.Test262.StackGuard.omitted
#print axioms JsProof.Test262.StackGuard.method
#print axioms JsProof.Test262.StackGuard.nonString
#print axioms JsProof.Test262.StackGuard.level
#print axioms JsProof.Test262.StackGuard.forLevel
#print axioms JsProof.Test262.StackGuard.label
#print axioms JsProof.Test262.StackGuard.absence
#print axioms JsProof.Test262.StackGuard.levels
#print axioms JsProof.Test262.StackGuard.defineHead
#print axioms JsProof.Test262.StackGuard.attributes
#print axioms JsProof.Test262.StackGuard.own
#print axioms JsProof.Test262.StackGuard.parse
#print axioms JsProof.Test262.StackGuard.Pass
#print axioms JsProof.Test262.StackGuard.verified
#print axioms JsProof.Test262.StackGuard.Pass.replay
