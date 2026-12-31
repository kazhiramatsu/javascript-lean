import Test262SmClassMembers
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassMembers.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class TestClass{get f(){}set f(v){}static *k(){}1(){}static get 2(){}static set 2(x){}m(){}}function name(obj,property,get){let desc=Object.getOwnPropertyDescriptor(obj,property);return(get?desc.get:desc.set).name;}assert.sameValue(name(TestClass.prototype,'f',false),'set f');assert.sameValue(name(TestClass.prototype,'f',true),'get f');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(name(TestClass,'2',false),'set 2');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');" = some true := by kernel_rfl
example : inspect "class TestClass{get f(){}set f(v){}static *k(){}1(){}static get 2(){}static set 2(x){}m(){}}function name(obj,property,get){let desc=Object.getOwnPropertyDescriptor(obj,property);return(get?desc.get:desc.set).name;}assert.sameValue(name(TestClass.prototype,'f',false),'get f');assert.sameValue(name(TestClass.prototype,'f',true),'get f');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(name(TestClass,'2',false),'set 2');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');" = some false := by kernel_rfl
example : inspect "class TestClass{get f(){}set f(v){}static *k(){}1(){}static get 2(){}static set 2(x){}m(){}}function name(obj,property,get){let desc=Object.getOwnPropertyDescriptor(obj,property);return(get||desc.get:desc.set).name;}assert.sameValue(name(TestClass.prototype,'f',false),'set f');assert.sameValue(name(TestClass.prototype,'f',true),'get f');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(name(TestClass,'2',false),'set 2');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(TestClass.k.name,'k');assert.sameValue(TestClass.prototype.m.name,'m');assert.sameValue(name(TestClass,'2',true),'get 2');assert.sameValue(TestClass.prototype[1].name,'1');assert.sameValue(TestClass.prototype.m.name,'m');" = none := by kernel_rfl
example : inspect "class TestClass{constructor(){}*iter(){}static *m(){}g(){}get a(){}set a(v){}static h(){}}var test=new TestClass();var hasPrototype=[test.iter,TestClass.m,test.constructor,];for(var fun of hasPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),true)}var hasNoPrototype=[test.g,TestClass.h,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").set,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").get,test.g,TestClass.h];for(var fun of hasNoPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),false)}" = some true := by kernel_rfl
example : inspect "class TestClass{constructor(){}iter(){}static *m(){}g(){}get a(){}set a(v){}static h(){}}var test=new TestClass();var hasPrototype=[test.iter,TestClass.m,test.constructor,];for(var fun of hasPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),true)}var hasNoPrototype=[test.g,TestClass.h,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").set,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").get,test.g,TestClass.h];for(var fun of hasNoPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),false)}" = some false := by kernel_rfl
example : inspect "class TestClass{constructor(){} constructor(){}*iter(){}static *m(){}g(){}get a(){}set a(v){}static h(){}}var test=new TestClass();var hasPrototype=[test.iter,TestClass.m,test.constructor,];for(var fun of hasPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),true)}var hasNoPrototype=[test.g,TestClass.h,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").set,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").get,test.g,TestClass.h];for(var fun of hasNoPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),false)}" = none := by kernel_rfl
example : inspect "class TestClass{constructor(){}*iter(){}static *m(){}g(){}get a(){}set a(v){}static h(){}}var test=new TestClass();var hasPrototype=[test.iter,TestClass.m,test.constructor,];for(var fun of hasPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),true)}var hasNoPrototype=[test.g,TestClass.h,Object.getOwnPropertyDescriptor(test.z,\"a\").set,Object.getOwnPropertyDescriptor(test.__proto__,\"a\").get,test.g,TestClass.h];for(var fun of hasNoPrototype){assert.sameValue(fun.hasOwnProperty(\"prototype\"),false)}" = none := by kernel_rfl

end JsProof.Test262.SmClassMembers.Tests

#print axioms JsProof.Test262.SmClassMembers.same
#print axioms JsProof.Test262.SmClassMembers.endCheck
#print axioms JsProof.Test262.SmClassMembers.choice
#print axioms JsProof.Test262.SmClassMembers.piece
#print axioms JsProof.Test262.SmClassMembers.scheme
#print axioms JsProof.Test262.SmClassMembers.lex
#print axioms JsProof.Test262.SmClassMembers.Body
#print axioms JsProof.Test262.SmClassMembers.Entry
#print axioms JsProof.Test262.SmClassMembers.Constructor
#print axioms JsProof.Test262.SmClassMembers.Constructor.arity
#print axioms JsProof.Test262.SmClassMembers.Definition
#print axioms JsProof.Test262.SmClassMembers.Definition.arity
#print axioms JsProof.Test262.SmClassMembers.digit
#print axioms JsProof.Test262.SmClassMembers.digit_index
#print axioms JsProof.Test262.SmClassMembers.keyToken
#print axioms JsProof.Test262.SmClassMembers.methodBody
#print axioms JsProof.Test262.SmClassMembers.header
#print axioms JsProof.Test262.SmClassMembers.propertyName
#print axioms JsProof.Test262.SmClassMembers.args
#print axioms JsProof.Test262.SmClassMembers.afterPrefix
#print axioms JsProof.Test262.SmClassMembers.member
#print axioms JsProof.Test262.SmClassMembers.constructor
#print axioms JsProof.Test262.SmClassMembers.elements
#print axioms JsProof.Test262.SmClassMembers.definition
#print axioms JsProof.Test262.SmClassMembers.start
#print axioms JsProof.Test262.SmClassMembers.Entry.title
#print axioms JsProof.Test262.SmClassMembers.Entry.home
#print axioms JsProof.Test262.SmClassMembers.Entry.function
#print axioms JsProof.Test262.SmClassMembers.Entry.prepare
#print axioms JsProof.Test262.SmClassMembers.Entry.allocate
#print axioms JsProof.Test262.SmClassMembers.Entry.metadata
#print axioms JsProof.Test262.SmClassMembers.Entry.fresh
#print axioms JsProof.Test262.SmClassMembers.Closure
#print axioms JsProof.Test262.SmClassMembers.State
#print axioms JsProof.Test262.SmClassMembers.place
#print axioms JsProof.Test262.SmClassMembers.Placed
#print axioms JsProof.Test262.SmClassMembers.place_iff
#print axioms JsProof.Test262.SmClassMembers.install
#print axioms JsProof.Test262.SmClassMembers.Installed
#print axioms JsProof.Test262.SmClassMembers.install_iff
#print axioms JsProof.Test262.SmClassMembers.beginClass
#print axioms JsProof.Test262.SmClassMembers.define
#print axioms JsProof.Test262.SmClassMembers.Defined
#print axioms JsProof.Test262.SmClassMembers.define_iff
#print axioms JsProof.Test262.SmClassMembers.beginClass.links
#print axioms JsProof.Test262.SmClassMembers.Owner
#print axioms JsProof.Test262.SmClassMembers.Probe
#print axioms JsProof.Test262.SmClassMembers.Test
#print axioms JsProof.Test262.SmClassMembers.Group
#print axioms JsProof.Test262.SmClassMembers.Program
#print axioms JsProof.Test262.SmClassMembers.onClass
#print axioms JsProof.Test262.SmClassMembers.testKey
#print axioms JsProof.Test262.SmClassMembers.probeName
#print axioms JsProof.Test262.SmClassMembers.checks
#print axioms JsProof.Test262.SmClassMembers.descPrefix
#print axioms JsProof.Test262.SmClassMembers.names
#print axioms JsProof.Test262.SmClassMembers.descriptorTarget
#print axioms JsProof.Test262.SmClassMembers.accessor
#print axioms JsProof.Test262.SmClassMembers.probeProto
#print axioms JsProof.Test262.SmClassMembers.queries
#print axioms JsProof.Test262.SmClassMembers.group
#print axioms JsProof.Test262.SmClassMembers.prototypes
#print axioms JsProof.Test262.SmClassMembers.parse
#print axioms JsProof.Test262.SmClassMembers.dataFn
#print axioms JsProof.Test262.SmClassMembers.dataFn_iff
#print axioms JsProof.Test262.SmClassMembers.legacy
#print axioms JsProof.Test262.SmClassMembers.invokes
#print axioms JsProof.Test262.SmClassMembers.named
#print axioms JsProof.Test262.SmClassMembers.ctor
#print axioms JsProof.Test262.SmClassMembers.sites
#print axioms JsProof.Test262.SmClassMembers.locate
#print axioms JsProof.Test262.SmClassMembers.unchanged
#print axioms JsProof.Test262.SmClassMembers.reached
#print axioms JsProof.Test262.SmClassMembers.part
#print axioms JsProof.Test262.SmClassMembers.access
#print axioms JsProof.Test262.SmClassMembers.Access
#print axioms JsProof.Test262.SmClassMembers.access_iff
#print axioms JsProof.Test262.SmClassMembers.Access.fresh
#print axioms JsProof.Test262.SmClassMembers.select
#print axioms JsProof.Test262.SmClassMembers.Selected
#print axioms JsProof.Test262.SmClassMembers.select_iff
#print axioms JsProof.Test262.SmClassMembers.held
#print axioms JsProof.Test262.SmClassMembers.inspect
#print axioms JsProof.Test262.SmClassMembers.Inspected
#print axioms JsProof.Test262.SmClassMembers.inspect_iff
#print axioms JsProof.Test262.SmClassMembers.Inspected.first
#print axioms JsProof.Test262.SmClassMembers.gather
#print axioms JsProof.Test262.SmClassMembers.Gathered
#print axioms JsProof.Test262.SmClassMembers.gather_iff
#print axioms JsProof.Test262.SmClassMembers.Gathered.count
#print axioms JsProof.Test262.SmClassMembers.method
#print axioms JsProof.Test262.SmClassMembers.World
#print axioms JsProof.Test262.SmClassMembers.presence
#print axioms JsProof.Test262.SmClassMembers.Presence
#print axioms JsProof.Test262.SmClassMembers.presence_iff
#print axioms JsProof.Test262.SmClassMembers.visit
#print axioms JsProof.Test262.SmClassMembers.Visited
#print axioms JsProof.Test262.SmClassMembers.visit_iff
#print axioms JsProof.Test262.SmClassMembers.Visited.collected
#print axioms JsProof.Test262.SmClassMembers.exercise
#print axioms JsProof.Test262.SmClassMembers.Exercised
#print axioms JsProof.Test262.SmClassMembers.exercise_iff
#print axioms JsProof.Test262.SmClassMembers.execute
#print axioms JsProof.Test262.SmClassMembers.Executes
#print axioms JsProof.Test262.SmClassMembers.execute_iff
#print axioms JsProof.Test262.SmClassMembers.Executes.unique
#print axioms JsProof.Test262.SmClassMembers.approved
#print axioms JsProof.Test262.SmClassMembers.Runs
#print axioms JsProof.Test262.SmClassMembers.approved_iff
#print axioms JsProof.Test262.SmClassMembers.Pass
#print axioms JsProof.Test262.SmClassMembers.verified
#print axioms JsProof.Test262.SmClassMembers.Pass.replay
