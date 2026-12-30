import Test262SmClassLabelsSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassLabels.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'original',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = some true := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'wrong',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = some false := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'original',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(BaseLabel,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = some false := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);testName(Child,'original',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = some false := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get,name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'original',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = none := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'other';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'original',false,false,false);let tmp={};let Anonymous=tmp.value=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = none := by kernel_rfl
example : inspect "function testName(C,name,hasValue,hasGetter,hasSetter,isFunction=false){if(isFunction){assert.sameValue(typeof C.name,'function');}else{assert.sameValue(C.name,name);}var desc=Object.getOwnPropertyDescriptor(C,'name');if(!hasValue&&!hasGetter&&!hasSetter){assert.sameValue(desc,undefined);return;}if(hasValue){assert.sameValue('value' in desc,true);if(isFunction){assert.sameValue(typeof desc.value,'function');}else{assert.sameValue(desc.value,name);}assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);assert.sameValue('get' in desc,false);assert.sameValue('set' in desc,false);return;}assert.sameValue('value' in desc,false);if(hasGetter){assert.sameValue('get' in desc,true);assert.sameValue(desc.get(),name);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('get' in desc,true);assert.sameValue(desc.get,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}if(hasSetter){assert.sameValue('set' in desc,true);assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}else{assert.sameValue('set' in desc,true);assert.sameValue(desc.set,undefined);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);}}class BaseLabel{static get name(){return 'original';}static set name(v){}}testName(BaseLabel,'original',false,true,true);function prop(){return 'name';}let Child=class Child extends BaseLabel{static set name(v){}};testName(Child,undefined,false,false,true);delete Child.name;testName(Child,'original',false,false,false);let tmp={};let Anonymous=class {};testName(Anonymous,'',true,false,false);class Other{static get [prop()](){return 'fresh'}}testName(Other,'fresh',false,true,false);class Method{static name(){}}testName(Method,'unused',true,false,false,true);" = none := by kernel_rfl

end JsProof.Test262.SmClassLabels.Tests

#print axioms JsProof.Test262.SmClassLabels.wordText
#print axioms JsProof.Test262.SmClassLabels.property
#print axioms JsProof.Test262.SmClassLabels.test
#print axioms JsProof.Test262.SmClassLabels.bool
#print axioms JsProof.Test262.SmClassLabels.contains
#print axioms JsProof.Test262.SmClassLabels.flags
#print axioms JsProof.Test262.SmClassLabels.typeName
#print axioms JsProof.Test262.SmClassLabels.branch
#print axioms JsProof.Test262.SmClassLabels.named
#print axioms JsProof.Test262.SmClassLabels.undefinedTest
#print axioms JsProof.Test262.SmClassLabels.header
#print axioms JsProof.Test262.SmClassLabels.valueRead
#print axioms JsProof.Test262.SmClassLabels.descriptor
#print axioms JsProof.Test262.SmClassLabels.early
#print axioms JsProof.Test262.SmClassLabels.missing
#print axioms JsProof.Test262.SmClassLabels.ownValue
#print axioms JsProof.Test262.SmClassLabels.dataChecks
#print axioms JsProof.Test262.SmClassLabels.accessor
#print axioms JsProof.Test262.SmClassLabels.getChecks
#print axioms JsProof.Test262.SmClassLabels.setChecks
#print axioms JsProof.Test262.SmClassLabels.content
#print axioms JsProof.Test262.SmClassLabels.lex
#print axioms JsProof.Test262.SmClassLabels.piece
#print axioms JsProof.Test262.SmClassLabels.scheme
#print axioms JsProof.Test262.SmClassLabels.Shape
#print axioms JsProof.Test262.SmClassLabels.Member
#print axioms JsProof.Test262.SmClassLabels.Layout
#print axioms JsProof.Test262.SmClassLabels.Claim
#print axioms JsProof.Test262.SmClassLabels.Command
#print axioms JsProof.Test262.SmClassLabels.Program
#print axioms JsProof.Test262.SmClassLabels.label
#print axioms JsProof.Test262.SmClassLabels.readMember
#print axioms JsProof.Test262.SmClassLabels.fields
#print axioms JsProof.Test262.SmClassLabels.namedClass
#print axioms JsProof.Test262.SmClassLabels.assign
#print axioms JsProof.Test262.SmClassLabels.booleanArg
#print axioms JsProof.Test262.SmClassLabels.check
#print axioms JsProof.Test262.SmClassLabels.statement
#print axioms JsProof.Test262.SmClassLabels.commands
#print axioms JsProof.Test262.SmClassLabels.parse
#print axioms JsProof.Test262.SmClassLabels.Env
#print axioms JsProof.Test262.SmClassLabels.Bodies
#print axioms JsProof.Test262.SmClassLabels.lookup
#print axioms JsProof.Test262.SmClassLabels.find
#print axioms JsProof.Test262.SmClassLabels.World
#print axioms JsProof.Test262.SmClassLabels.initial
#print axioms JsProof.Test262.SmClassLabels.Member.metadata
#print axioms JsProof.Test262.SmClassLabels.Member.allowed
#print axioms JsProof.Test262.SmClassLabels.place
#print axioms JsProof.Test262.SmClassLabels.Placed
#print axioms JsProof.Test262.SmClassLabels.place_iff
#print axioms JsProof.Test262.SmClassLabels.Placed.home
#print axioms JsProof.Test262.SmClassLabels.install
#print axioms JsProof.Test262.SmClassLabels.Installed
#print axioms JsProof.Test262.SmClassLabels.install_iff
#print axioms JsProof.Test262.SmClassLabels.Parent
#print axioms JsProof.Test262.SmClassLabels.heritage
#print axioms JsProof.Test262.SmClassLabels.heritage_read
#print axioms JsProof.Test262.SmClassLabels.Layout.name
#print axioms JsProof.Test262.SmClassLabels.startClass
#print axioms JsProof.Test262.SmClassLabels.anonymous
#print axioms JsProof.Test262.SmClassLabels.write
#print axioms JsProof.Test262.SmClassLabels.Wrote
#print axioms JsProof.Test262.SmClassLabels.write_iff
#print axioms JsProof.Test262.SmClassLabels.bindName
#print axioms JsProof.Test262.SmClassLabels.bound
#print axioms JsProof.Test262.SmClassLabels.storeIf
#print axioms JsProof.Test262.SmClassLabels.declare
#print axioms JsProof.Test262.SmClassLabels.Declared
#print axioms JsProof.Test262.SmClassLabels.declare_iff
#print axioms JsProof.Test262.SmClassLabels.returned
#print axioms JsProof.Test262.SmClassLabels.getters
#print axioms JsProof.Test262.SmClassLabels.pureGet
#print axioms JsProof.Test262.SmClassLabels.read_only
#print axioms JsProof.Test262.SmClassLabels.dispatch
#print axioms JsProof.Test262.SmClassLabels.Claim.wanted
#print axioms JsProof.Test262.SmClassLabels.Expected
#print axioms JsProof.Test262.SmClassLabels.Claim.target
#print axioms JsProof.Test262.SmClassLabels.compare
#print axioms JsProof.Test262.SmClassLabels.Compared
#print axioms JsProof.Test262.SmClassLabels.compare_iff
#print axioms JsProof.Test262.SmClassLabels.Test
#print axioms JsProof.Test262.SmClassLabels.Claim.plan
#print axioms JsProof.Test262.SmClassLabels.Claim.absent
#print axioms JsProof.Test262.SmClassLabels.Claim.count
#print axioms JsProof.Test262.SmClassLabels.counts
#print axioms JsProof.Test262.SmClassLabels.perform
#print axioms JsProof.Test262.SmClassLabels.Performed
#print axioms JsProof.Test262.SmClassLabels.perform_iff
#print axioms JsProof.Test262.SmClassLabels.Performed.getter
#print axioms JsProof.Test262.SmClassLabels.performAll
#print axioms JsProof.Test262.SmClassLabels.all_iff
#print axioms JsProof.Test262.SmClassLabels.own
#print axioms JsProof.Test262.SmClassLabels.Inspected
#print axioms JsProof.Test262.SmClassLabels.own_iff
#print axioms JsProof.Test262.SmClassLabels.Inspected.fresh
#print axioms JsProof.Test262.SmClassLabels.examine
#print axioms JsProof.Test262.SmClassLabels.Examined
#print axioms JsProof.Test262.SmClassLabels.examine_iff
#print axioms JsProof.Test262.SmClassLabels.remove
#print axioms JsProof.Test262.SmClassLabels.Deleted
#print axioms JsProof.Test262.SmClassLabels.remove_iff
#print axioms JsProof.Test262.SmClassLabels.revealed
#print axioms JsProof.Test262.SmClassLabels.inheritedGetter
#print axioms JsProof.Test262.SmClassLabels.temp
#print axioms JsProof.Test262.SmClassLabels.temp_fresh
#print axioms JsProof.Test262.SmClassLabels.step
#print axioms JsProof.Test262.SmClassLabels.Step
#print axioms JsProof.Test262.SmClassLabels.step_iff
#print axioms JsProof.Test262.SmClassLabels.execute
#print axioms JsProof.Test262.SmClassLabels.Executed
#print axioms JsProof.Test262.SmClassLabels.execute_iff
#print axioms JsProof.Test262.SmClassLabels.Executed.unique
#print axioms JsProof.Test262.SmClassLabels.Executed.append
#print axioms JsProof.Test262.SmClassLabels.approved
#print axioms JsProof.Test262.SmClassLabels.Runs
#print axioms JsProof.Test262.SmClassLabels.approved_iff
#print axioms JsProof.Test262.SmClassLabels.Pass
#print axioms JsProof.Test262.SmClassLabels.verified
#print axioms JsProof.Test262.SmClassLabels.Pass.replay
#print axioms JsProof.Test262.SmClassLabels.segment
#print axioms JsProof.Test262.SmClassLabels.segment_join
#print axioms JsProof.Test262.SmClassLabels.Fragment
#print axioms JsProof.Test262.SmClassLabels.Complete
#print axioms JsProof.Test262.SmClassLabels.Complete.add
#print axioms JsProof.Test262.SmClassLabels.Complete.nil
#print axioms JsProof.Test262.SmClassLabels.ending
#print axioms JsProof.Test262.SmClassLabels.checked
